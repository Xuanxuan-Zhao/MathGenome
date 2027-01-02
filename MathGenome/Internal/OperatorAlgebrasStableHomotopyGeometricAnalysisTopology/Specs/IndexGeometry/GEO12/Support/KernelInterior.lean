import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.RicciFlow
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SmallNorm
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.LocalSchauder
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Pointed

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace IndexGeometry.GEO12.KernelInterior
open WeakCylinders Sobolev Parabolic.Systems IndexGeometry.GEO12.Localization Flat

variable {n : ℕ}

/-- Forward time is τ. Include the top but leave the initial and lateral faces open. -/
def cylinder (r : ℝ) (c : Point n) :=
  Ioc (c.1 - r^2) c.1 ×ˢ Metric.ball c.2 r

def weightedMass (r : ℝ) (c : Point n) (ρ u : Scalar n) :=
  ∫⁻ z, ENNReal.ofReal (ρ z * u z) ∂measureOn (Q r c)

/-- Divergence formulation after absorbing the volume gradient in the drift.
For conjugate heat the potential is -R. Multiplying by exp(-a(τ-τ₀+r²))
makes the potential nonpositive when a bounds it above. -/
def heatSubsolution (r l L D H : ℝ) (c : Point n) (u : Scalar n) : Prop :=
  ContinuousOn u (cylinder r c) ∧ (∀ z ∈ cylinder r c, 0 ≤ u z) ∧
  ∃ (A : Diffusion n) (B : Field n) (d a : ℝ), r*d ≤ D ∧ 0 ≤ a ∧ a*r^2 ≤ H ∧
    Coefficients (Q r c) l L d A B ∧
    ∃ g, LocalEnergy (Q r c) u g ∧ ∀ φ, Test (Q r c) φ → (∀ z, 0 ≤ φ z) →
      residual (Q r c) A B (fun z => a * u z) u g φ ≤ 0

def meanValue : Prop :=
  ∀ (n : ℕ) (l L D H m : ℝ), 0 < l → l ≤ L → 0 ≤ D → 0 ≤ H → 0 < m →
  ∃ C : ℝ, 0 < C ∧ ∀ (r : ℝ) (c : Point n) (ρ u : Scalar n), 0 < r →
    (∀ z ∈ Q r c, m ≤ ρ z) → heatSubsolution r l L D H c u →
    ∀ z ∈ cylinder (r/2) c, ENNReal.ofReal (u z) ≤
      ENNReal.ofReal (C / r^(n+2)) * weightedMass r c ρ u

/-- Unit-scale nondivergence coordinates, with zero forcing. -/
def classical (M : Manifold) (k : ℕ) (l L H α S : ℝ) (v : Fn M ℝ) :=
  let D := Metric.ball (0 : X M) 1
  let I := Icc (-1 : ℝ) 0
  (∃ A : Coeff M ℝ 1, bounds D I k α l L H A ∧
    solves D I A (fun _ => v) (fun _ _ => 0)) ∧
  Regular (M := M) D I 2 v ∧ localNorm (M := M) D I 2 α v < ⊤ ∧
  supCost (M := M) (D ×ˢ I) v ≤ ENNReal.ofReal S

def higher : Prop :=
  ∀ (M : Manifold) (k : ℕ) (l L H α r : ℝ), 0 < l → l ≤ L → 0 ≤ H →
  0 < α → α < 1 → 0 < r → r < 1 →
  ∃ C : ℝ, 0 < C ∧ ∀ S : ℝ, 0 ≤ S → ∀ v : Fn M ℝ, classical M k l L H α S v →
    controlled (M := M) (Metric.ball 0 r) (Icc (-(r^2)) 0) (k+2) α (C*S) v

/-- A countable family of rescaled pointed chart windows away from the pole.
Only eventual control is needed in each window and at each order.
The spatial mass bound is expressed with the pulled back volume density. -/
def windows (M : Manifold) (u : ℕ → Scalar M.dim) : Prop :=
  ∃ l L D H m R P : ℝ, 0 < l ∧ l ≤ L ∧ 0 ≤ D ∧ 0 ≤ H ∧ 0 < m ∧ 0 < P ∧
    (∀ᶠ i in atTop, heatSubsolution R l L D H 0 (u i) ∧
      ∃ ρ : Scalar M.dim, (∀ z ∈ Q R 0, m ≤ ρ z) ∧
        AEMeasurable (fun z => ρ z * u i z) (measureOn (Q R 0)) ∧
        ∀ t ∈ Ioo (-(R^2)) 0,
          (∫⁻ x in Metric.ball 0 R, ENNReal.ofReal (ρ (t,x) * u i (t,x))) ≤ ENNReal.ofReal P) ∧
    (∀ x : X M, ‖x‖ < 1 → ‖(WithLp.toLp 2 x : Space M.dim)‖ < R/2) ∧ 2 < R ∧
    ∀ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ i in atTop, ∃ S : ℝ,
      classical M k l L B (1/2) S (fun p => u i (p.2, WithLp.toLp 2 p.1))

def compactness : Prop :=
  ∀ (M : Manifold) (u : ℕ → ℕ → Scalar M.dim), (∀ j, windows M (u j)) →
  ∃ (σ : ℕ → ℕ) (v : ℕ → Fn M ℝ), StrictMono σ ∧ ∀ j : ℕ,
    let D := Metric.ball (0 : X M) (1/2)
    let I := Icc (-1/4 : ℝ) 0
    (∀ k, Regular (M := M) D I k (v j)) ∧
    ∀ a b : ℕ, TendstoUniformlyOn
      (fun i => mixed (M := M) D I a b (fun p => u j (σ i) (p.2, WithLp.toLp 2 p.1)))
      (mixed (M := M) D I a b (v j)) atTop (D ×ˢ I)


open Geometry
open scoped ContDiff _root_.Manifold InnerProductSpace
local instance (M : Manifold) : MeasurableSpace M := borel M

def pullGram {N : Manifold} (F : Space n → N) (g : RiemannianMetric N)
    (x : Space n) : Matrix (Fin n) (Fin n) ℝ :=
  let L := mfderiv 𝓘(ℝ, Space n) N.model F x
  Matrix.of fun i j => g.g (F x) (L (PiLp.single 2 i 1)) (L (PiLp.single 2 j 1))

def geometricMeanValue : Prop :=
  ∀ (n : ℕ) (l L D H m : ℝ), 0 < l → l ≤ L → 0 ≤ D → 0 ≤ H → 0 < m →
  ∃ C : ℝ, 0 < C ∧ ∀ (N : Manifold) (_ : N.dim = n)
    (G : ℝ → RiemannianMetric N) (I : Set ℝ) (u : ℝ → N → ℝ)
    (b r : ℝ) (c : Point n) (F : Space n → N),
    0 < r → MapsTo (fun s => b-s) (Ioc (c.1-r^2) c.1) I →
    RicciFlow.ConjugateHeat G I u →
    ContMDiffOn 𝓘(ℝ, Space n) N.model ∞ F (Metric.ball c.2 r) →
    InjOn F (Metric.ball c.2 r) →
    let w : Scalar n := fun z => u (b-z.1) (F z.2)
    let g := fun z : Point n => pullGram F (G (b-z.1)) z.2
    let ρ : Scalar n := fun z => Real.sqrt (g z).det
    (∀ z ∈ cylinder r c, 0 ≤ w z) →
    (∀ z ∈ Q r c, m ≤ ρ z ∧ -scalar (G (b-z.1)) (F z.2) * r^2 ≤ H) →
    ∀ (A : Diffusion n) (B : WeakCylinders.Field n),
    (∀ z ∈ Q r c,
      (∀ i j, (A z (PiLp.single 2 j 1)) i = (g z)⁻¹ i j) ∧
      ∀ v, ⟪B z, v⟫_ℝ = fderiv ℝ (fun x => Real.log (ρ (z.1,x))) z.2 (A z v)) →
    Coefficients (Q r c) l L (D/r) A B →
    ∀ z ∈ cylinder (r/2) c, ENNReal.ofReal (w z) ≤
      ENNReal.ofReal (C / r^(n+2)) * weightedMass r c ρ w

/-- The center time t is in the original flow variable. The rescaled
forward time s runs up to zero, including when t is the first flow time. -/
structure Patch (M : Manifold) (a b : ℝ) where
  origin : M
  center : X M
  t : ℝ
  scale : ℝ
  radius : ℝ
  pos : 0 < scale
  big : 2 < radius
  fits : ∀ x : X M, ‖x‖ < 1 → ‖(WithLp.toLp 2 x : Space M.dim)‖ < radius/2
  start : a ≤ t
  away : t + scale^2 * radius^2 < b
  inside : ∀ x : Space M.dim, ‖x‖ ≤ radius →
    center + scale • x.ofLp ∈ interior (chart origin).target

variable {M : Manifold} {A : ℕ → Manifold} {p : M} {q : ∀ i, A i} {a b : ℝ}

def samples (C : Pointed.Comparison p q) (u : ∀ i, ℝ → A i → ℝ)
    (W : Patch M a b) (i : ℕ) : Scalar M.dim := fun z =>
  u i (W.t - W.scale^2*z.1)
    (C.map i ((chart W.origin).symm (W.center + W.scale • z.2.ofLp)))

def kernels (G : ∀ i, ℝ → RiemannianMetric (A i)) (J : ℕ → Set ℝ)
    (b : ℝ) (u : ∀ i, ℝ → A i → ℝ) :=
  ∀ i, RicciFlow.IsFlow (G i) (J i) ∧
    RicciFlow.ConjugateHeat (G i) (J i ∩ Iio b) (u i) ∧
    ∀ t ∈ J i ∩ Iio b, (∀ x, 0 ≤ u i t x) ∧
      ∃ V : RicciFlow.Volume (G i t), (∫⁻ x, ENNReal.ofReal (u i t x) ∂V.measure.μ) ≤ 1

def geometricWindows : Prop :=
  ∀ {M : Manifold} {A : ℕ → Manifold} {p : M} {q : ∀ i, A i}
    (C : Pointed.Comparison p q) (J : ℕ → Set ℝ)
    (G : ∀ i, ℝ → RiemannianMetric (A i)) (a b : ℝ) (g : ℝ → RiemannianMetric M)
    (u : ∀ i, ℝ → A i → ℝ), Pointed.flowAlong C J G (Icc a b) g →
    kernels G J b u → ∀ W : Patch M a b, windows M (samples C u W)

def geometricCompactness : Prop :=
  ∀ {M : Manifold} {A : ℕ → Manifold} {p : M} {q : ∀ i, A i}
    (C : Pointed.Comparison p q) (J : ℕ → Set ℝ)
    (G : ∀ i, ℝ → RiemannianMetric (A i)) (a b : ℝ) (g : ℝ → RiemannianMetric M)
    (u : ∀ i, ℝ → A i → ℝ), Pointed.flowAlong C J G (Icc a b) g →
    kernels G J b u → ∀ W : ℕ → Patch M a b,
  ∃ (σ : ℕ → ℕ) (v : ℕ → Fn M ℝ), StrictMono σ ∧ ∀ j : ℕ,
    let D := Metric.ball (0 : X M) (1/2)
    let I := Icc (-1/4 : ℝ) 0
    (∀ k, Regular (M := M) D I k (v j)) ∧
    ∀ d e : ℕ, TendstoUniformlyOn
      (fun i => mixed (M := M) D I d e
        (fun z => samples C u (W j) (σ i) (z.2, WithLp.toLp 2 z.1)))
      (mixed (M := M) D I d e (v j)) atTop (D ×ˢ I)

end IndexGeometry.GEO12.KernelInterior
