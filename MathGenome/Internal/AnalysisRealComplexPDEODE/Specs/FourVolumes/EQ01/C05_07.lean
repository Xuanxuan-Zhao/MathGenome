import MathGenome.Internal.LinearPDE.P201.Hyperbolic.EnergyWaveCauchy
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Spatial
import MathGenome.Internal.LinearPDE.P201Specs.Hyperbolic.ConeEnergy
import MathGenome.Internal.MultivariableAnalysis.Specs.D04.C12.GaussDivergenceTheorem

noncomputable section
open Set MeasureTheory Metric P201Specs P201Specs.SmoothCone
open Specs.D04.C12.ClassicalRegularDomains.Model
open Specs.D04.C12.GaussDivergenceTheorem.Model
namespace FourVolumes.EQ01.C05_07.Spec

/-- Smooth representatives on the closed cylinder. The PDE is only imposed inside. -/
def fixed : Prop :=
  ∀ {d : ℕ} (D : Set (Space (d+1))), IsClassicalRegularDomain D →
  ∀ (l b : ℝ) (u v : ℝ → Space (d+1) → ℝ),
  (∀ z ∈ Icc l b ×ˢ closure D, ContDiffAt ℝ 2 (Function.uncurry u) z) →
  (∀ z ∈ Icc l b ×ˢ closure D, ContDiffAt ℝ 1 (Function.uncurry v) z) →
  (∀ t ∈ Ioo l b, ∀ x ∈ closure D, HasDerivAt (fun s => u s x) (v t x) t) →
  (∀ t ∈ Ioo l b, ∀ x ∈ D, HasDerivAt (fun s => v s x) (laplacian (u t) x) t) →
  (∀ t ∈ Icc l b, ∀ x ∈ frontier D, u t x = 0) →
  let E := fun t => ∫ x in D, (‖v t x‖ ^ 2 + ‖spatialGradient (u t) x‖ ^ 2) / 2
  ∀ t ∈ Icc l b, E t = E l

def moving : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ (a : Space n) (R T : ℝ) (u v : ℝ → Space n → ℝ),
  0 < R → 0 ≤ T → T < R → IsLocalSmoothWave 1 a R T u v 0 →
  AntitoneOn (localEnergy 1 a R u v) (Icc 0 T)

def flux : Prop :=
  ∀ {d : ℕ} (a : Space (d+1)) (R T : ℝ) (u v : ℝ → Space (d+1) → ℝ),
  T < R → IsLocalSmoothWave 1 a R T u v 0 →
  ∀ s ∈ Ioo 0 T, ∃ I : ℝ, HasDerivAt (localEnergy 1 a R u v) I s ∧
    HasDensityIntegral (d := d) (M := frontier (ball a (R - s))) (fun x =>
      let ν := (R - s)⁻¹ • (x.val - a)
      let g := spatialGradient (u s) x.val
      let p := inner ℝ g ν;
      -((v s x.val - p)^2 + ‖g - p • ν‖^2) / 2) I

def dependence : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ (a : Space n) (R : ℝ) (u v w z : ℝ → Space n → ℝ),
  0 < R →
  (∀ T ∈ Ico 0 R, IsLocalSmoothWave 1 a R T u v 0) →
  (∀ T ∈ Ico 0 R, IsLocalSmoothWave 1 a R T w z 0) →
  EqOn (u 0) (w 0) (ball a R) → EqOn (v 0) (z 0) (ball a R) →
  (∀ t ∈ Ico 0 R, EqOn (u t) (w t) (ball a (R-t))) ∧
  (ContinuousWithinAt (fun t => u t a) (Iic R) R →
   ContinuousWithinAt (fun t => w t a) (Iic R) R → u R a = w R a)

open P201Specs.Wave P201Specs.Wave.Cauchy P201Specs.Wave.Cone in
def energyDependence : Prop :=
  ∀ {n : ℕ}, 1 ≤ n →
  ∀ (g₁ g₂ : WholeH1 n ℝ) (h₁ h₂ : WholeL2 n ℝ)
    (u₁ u₂ : ℝ → WholeH1 n ℝ) (v₁ v₂ : ℝ → WholeL2 n ℝ),
  IsEnergySolution 1 g₁ h₁ 0 u₁ v₁ → IsEnergySolution 1 g₂ h₂ 0 u₂ v₂ →
  ∀ (a : Space n) (R : ℝ), 0 < R →
    EqualOn (ball a R) (hUnderlying ⊤ 1 g₁) (hUnderlying ⊤ 1 g₂) →
    EqualOn (ball a R) h₁ h₂ →
    ∀ t ∈ Ico 0 R, EqualOn (ball a (R-t)) (hUnderlying ⊤ 1 (u₁ t))
      (hUnderlying ⊤ 1 (u₂ t))

open P201Specs.Wave P201Specs.Wave.Cone
open ExpandedFA.Evolution.HilbertTripleSpec P201.Wave.Cauchy.Uniqueness

/-- The equation on (0,T) tested against products of compact smooth time and
space tests. At unit speed the form is the L² pairing of weak gradients. -/
def FiniteWave {n : ℕ} (T : ℝ) (g : WholeH1 n ℝ) (h : WholeL2 n ℝ)
    (u : ℝ → WholeH1 n ℝ) (v : ℝ → WholeL2 n ℝ) : Prop :=
  ContinuousOn u (Icc 0 T) ∧ ContinuousOn v (Icc 0 T) ∧
  (∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => hUnderlying ⊤ 1 (u s)) (v t) (Icc 0 T) t) ∧
  u 0 = g ∧ v 0 = h ∧
  ∀ ψ : P102.U4.WholeTests n ℝ, derivativeValue T
    (fun t => inner ℝ (v t) (hUnderlying ⊤ 1 (testH1 ψ)))
    (fun t => -waveForm n ℝ 1 (u t) (testH1 ψ))

def finiteEnergyDependence : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ T : ℝ, 0 < T →
  ∀ (g₁ g₂ : WholeH1 n ℝ) (h₁ h₂ : WholeL2 n ℝ)
    (u₁ u₂ : ℝ → WholeH1 n ℝ) (v₁ v₂ : ℝ → WholeL2 n ℝ),
  FiniteWave T g₁ h₁ u₁ v₁ → FiniteWave T g₂ h₂ u₂ v₂ →
  ∀ (a : Space n) (R : ℝ), 0 < R →
    EqualOn (ball a R) (hUnderlying ⊤ 1 g₁) (hUnderlying ⊤ 1 g₂) →
    EqualOn (ball a R) h₁ h₂ →
    ∀ t ∈ Icc 0 T, t < R → EqualOn (ball a (R-t)) (hUnderlying ⊤ 1 (u₁ t))
      (hUnderlying ⊤ 1 (u₂ t))

def finiteDependence : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ (a : Space n) (R T : ℝ) (u v w z : ℝ → Space n → ℝ),
  0 < R → 0 ≤ T → T < R →
  IsLocalSmoothWave 1 a R T u v 0 → IsLocalSmoothWave 1 a R T w z 0 →
  EqOn (u 0) (w 0) (ball a R) → EqOn (v 0) (z 0) (ball a R) →
  ∀ t ∈ Icc 0 T, EqOn (u t) (w t) (ball a (R-t))

/-- Interior smoothness and continuous traces of the spatial gradients,
acceleration and pure spatial second derivatives. No exterior values enter. -/
def fixedIntrinsic : Prop :=
  ∀ {d : ℕ} (D : Set (Space (d+1))), IsClassicalRegularDomain D →
  ∀ (l b : ℝ) (u v : ℝ → Space (d+1) → ℝ)
    (g w : ℝ → Space (d+1) → Space (d+1)) (a : ℝ → Space (d+1) → ℝ)
    (q : Fin (d+1) → ℝ → Space (d+1) → ℝ),
  let K := Icc l b ×ˢ closure D
  ContinuousOn (Function.uncurry u) K →
  ContinuousOn (Function.uncurry v) K →
  ContinuousOn (Function.uncurry g) K →
  ContinuousOn (Function.uncurry w) K →
  ContinuousOn (Function.uncurry a) K →
  (∀ i, ContinuousOn (Function.uncurry (q i)) K) →
  (∀ t ∈ Icc l b, EqOn (g t) (spatialGradient (u t)) D) →
  (∀ t ∈ Ioo l b, ∀ x ∈ closure D, HasDerivAt (fun s => u s x) (v t x) t) →
  (∀ t ∈ Ioo l b, ∀ x ∈ D,
    ContDiffAt ℝ 2 (Function.uncurry u) (t,x) ∧
    ContDiffAt ℝ 1 (Function.uncurry v) (t,x) ∧
    HasDerivAt (fun s => v s x) (a t x) t ∧ a t x = laplacian (u t) x ∧
    w t x = spatialGradient (v t) x ∧
    ∀ i, q i t x = fderiv ℝ (fun y => g t y i) x (coordinate _ i)) →
  (∀ t ∈ Icc l b, ∀ x ∈ frontier D, u t x = 0) →
  let E := fun t => ∫ x in D, (‖v t x‖ ^ 2 + ‖spatialGradient (u t) x‖ ^ 2) / 2
  ∀ t ∈ Icc l b, E t = E l

end FourVolumes.EQ01.C05_07.Spec
