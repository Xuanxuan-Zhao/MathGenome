import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.RealPrincipal
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.SobolevCore
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace JointExpansions.AN19.Transport
open RealPrincipal.Geometry SobolevCore

variable {n : ℕ}
def tau (z : E (n+1) × E (n+1)) := z.2 0
def timeVector (n : ℕ) : E (n+1) × E (n+1) := (EuclideanSpace.single 0 1, 0)
def shift (z : E (n+1) × E (n+1)) (r : ℝ) := z + r • timeVector n

def geometrySpec : Prop := ∀ (n : ℕ) (U : Set (E (n+1))) (z : E (n+1) × E (n+1)),
  (z ∈ characteristicSet U tau ↔ z.1 ∈ U ∧ z.2 0 = 0 ∧ ∃ j : Fin n, z.2 j.succ ≠ 0) ∧
  principalHamiltonField tau z = timeVector n ∧
  (∀ a b : ℝ, a ≤ b → z ∈ characteristicSet U tau →
    (∀ r ∈ Icc a b, (shift z (r-a)).1 ∈ U) →
    BicharacteristicSegment U tau (fun r => shift z (r-a)) a b) ∧
  ∀ γ a b, BicharacteristicSegment U tau γ a b → ∀ r ∈ Icc a b, γ r = shift (γ a) (r-a)

def Test (J : Set ℝ) (φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ J

def action (g φ : ℝ → ℝ) := ∫ t, φ t * g t

/-- Real components of tensor pairings, with the spatial test fixed.
Only linearity on tests is needed, so discontinuous functionals are allowed too. -/
def LinearTests (J : Set ℝ) (T : (ℝ → ℝ) → ℝ) : Prop :=
  ∀ φ ψ, Test J φ → Test J ψ → ∀ c d : ℝ,
    T (fun t => c * φ t - d * ψ t) = c * T φ - d * T ψ

/-- Local continuous representative of the scalar pairing near the initial time. -/
def Trace (J : Set ℝ) (T : (ℝ → ℝ) → ℝ) (t₀ v : ℝ) : Prop :=
  ∃ V : Set ℝ, IsOpen V ∧ t₀ ∈ V ∧ V ⊆ J ∧ ∃ g : ℝ → ℝ,
    ContinuousOn g V ∧ g t₀ = v ∧ ∀ φ, Test V φ → T φ = action g φ

def constantSpec : Prop := ∀ (J : Set ℝ), IsOpen J → J.OrdConnected →
  ∀ t₀ ∈ J, ∀ T, LinearTests J T → (∀ φ, Test J φ → T (deriv φ) = 0) →
  ∀ v, Trace J T t₀ v → ∀ φ, Test J φ → T φ = (∫ t, φ t) * v

/-- The normalized Fourier model for H^s, with continuous evaluation on every
Schwartz function (in particular on compactly supported smooth spatial tests). -/
def modelSpec : Prop := ∀ (n : ℕ) (s : ℝ), ∃ e : Hilbert n ≃ SobolevSpace n s,
  (∀ x y, (e (x+y)).val = (e x).val + (e y).val) ∧
  (∀ (c : ℂ) x, (e (c • x)).val = c • (e x).val) ∧
  (∀ x, sobolevNorm (e x) = ‖x‖) ∧
  ∀ ψ : SchwartzTests n, ∃ L : Hilbert n →L[ℂ] ℂ, ∀ x, L x = (e x).val ψ

def evolutionSpec : Prop := ∀ (n : ℕ) (J : Set ℝ), IsOpen J → J.OrdConnected →
  ∀ t₀ ∈ J, ∀ (x : Hilbert n) (f : ℝ → Hilbert n),
  (∀ a ∈ J, ∀ b ∈ J, IntervalIntegrable f volume a b) →
  let u := fun t => x + Complex.I • ∫ r in t₀..t, f r
  ContinuousOn u J ∧ u t₀ = x ∧
  (∀ t ∈ J, ‖u t‖ ≤ ‖x‖ + ∫ r in min t t₀..max t t₀, ‖f r‖) ∧
  ∀ L : Hilbert n →L[ℝ] ℝ,
    (∀ φ, Test J φ → action (L ∘ u) (deriv φ) = -action (fun r => L (Complex.I • f r)) φ) ∧
    ∀ T, LinearTests J T → Trace J T t₀ (L x) →
      (∀ φ, Test J φ → T (deriv φ) = -action (fun r => L (Complex.I • f r)) φ) →
      ∀ φ, Test J φ → T φ = action (L ∘ u) φ

def symbolSpec : Prop := ∀ (n : ℕ) (x ξ : E (n+1)),
  D 0 (fun y => Complex.exp (Complex.I * (dot y ξ : ℂ))) x =
    (tau (x,ξ) : ℂ) * Complex.exp (Complex.I * (dot x ξ : ℂ))

/-- The spatial distribution is paired with a test ψ and then either component
(or any real linear combination of the two) is taken. -/
def tensorSpec : Prop := ∀ (n : ℕ) (s : ℝ), ∃ e : Hilbert n ≃ SobolevSpace n s,
  (∀ x y, (e (x+y)).val = (e x).val + (e y).val) ∧
  (∀ (c : ℂ) x, (e (c • x)).val = c • (e x).val) ∧
  (∀ x, sobolevNorm (e x) = ‖x‖) ∧
  ∀ (J : Set ℝ), IsOpen J → J.OrdConnected →
  ∀ t₀ ∈ J, ∀ (x : Hilbert n) (f : ℝ → Hilbert n),
  (∀ a ∈ J, ∀ b ∈ J, IntervalIntegrable f volume a b) →
  let u := fun t => x + Complex.I • ∫ r in t₀..t, f r
  ContinuousOn u J ∧ u t₀ = x ∧
  (∀ t ∈ J, sobolevNorm (e (u t)) ≤ sobolevNorm (e x) +
    ∫ r in min t t₀..max t t₀, sobolevNorm (e (f r))) ∧
  ∀ (ψ : SchwartzTests n) (A : ℂ →L[ℝ] ℝ),
    let w := fun t => A ((e (u t)).val ψ)
    let g := fun t => A (Complex.I * (e (f t)).val ψ)
    Trace J (action w) t₀ (A ((e x).val ψ)) ∧
    (∀ φ, Test J φ → action w (deriv φ) = -action g φ) ∧
    ∀ T, LinearTests J T → Trace J T t₀ (A ((e x).val ψ)) →
      (∀ φ, Test J φ → T (deriv φ) = -action g φ) →
      ∀ φ, Test J φ → T φ = action w φ

/-- The equation itself gives a continuous representative for each tensor
pairing, even before prescribing a trace. -/
def classificationSpec : Prop := ∀ (J : Set ℝ), IsOpen J → J.OrdConnected →
  ∀ t₀ ∈ J, ∀ (w : ℝ → ℝ), ContinuousOn w J →
  ∀ T, LinearTests J T →
    (∀ φ, Test J φ → T (deriv φ) = action w (deriv φ)) →
    ∃ c : ℝ, Trace J T t₀ (w t₀ + c) ∧
      ∀ φ, Test J φ → T φ = action (fun r => w r + c) φ
end JointExpansions.AN19.Transport
