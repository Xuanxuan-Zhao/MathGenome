import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.SmoothConvolution

noncomputable section
open MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal
namespace A056.LocalError
open Smoothing

variable {m : ℕ} {D : Set (E m)}
abbrev Mat (m : ℕ) := Fin m → E m
def axis (j : Fin m) : E m := EuclideanSpace.single j 1

def Small {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (μ : ℕ → LocalVectorMeasure D V) : Prop :=
  ∀ K : Set D, IsCompact K → Tendsto (fun i => (μ i).variation K) atTop (𝓝 0)

structure Data (D : Set (E m)) (f : ℕ → E m → ℝ) (b : ℝ)
    (G : ℕ → LocalVectorMeasure D (E m)) (M : ℕ → LocalVectorMeasure D (Mat m)) : Prop where
  loc : ∀ i, LocallyIntegrableOn (f i) D
  bound : ∀ K, IsCompact K → K ⊆ D → ∃ C : ℝ, ∀ i, (∫ x in K, ‖f i x‖) ≤ C
  weakLimit : ∀ φ : E m → ℝ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ D →
    Tendsto (fun i => byFunction D (f i) φ) atTop (𝓝 (b * ∫ x, φ x))
  smallG : Small G
  smallM : Small M
  equation : ∀ i (j : Fin m) (φ : E m → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ D →
    byFunction D (f i) (fun y => -diff [axis j] φ y) =
      byVector (G i) φ j - ∑ k, byVector (M i) (fun y => -diff [axis k] φ y) k j

def cutSmooth {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (U : RCOpen D) (μ : LocalVectorMeasure D V) (t : ℝ) (x : E m) : V :=
  ∫ᵛ y, scaledMollifier m t (x - y.val) ∂[ContinuousLinearMap.lsmul ℝ ℝ; μ.val U]

def Errors {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (K : Set (E m)) (g : ℕ → E m → V) : Prop :=
  (∀ i, ContDiff ℝ ∞ (g i) ∧ tsupport (g i) ⊆ K) ∧
  Tendsto (fun i => ∫ x, ‖g i x‖) atTop (𝓝 0)

def Averages (a : E m) (r s b : ℝ) (F : ℕ → E m → ℝ) : Prop :=
  ∀ ψ : E m → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → (∀ x, 0 ≤ ψ x) →
    (∫ x, ψ x) = 1 → (∀ x ∈ closedBall a r, tsupport (fun y => ψ (x-y)) ⊆ ball a s) →
    TendstoUniformlyOn (fun i x => byFunction Set.univ (F i) (fun y => ψ (x-y)))
      (fun _ => b) atTop (closedBall a r)

def Spec : Prop := ∀ {m : ℕ} {D : Set (E m)} {f : ℕ → E m → ℝ} {b : ℝ}
    {G : ℕ → LocalVectorMeasure D (E m)} {M : ℕ → LocalVectorMeasure D (Mat m)},
  IsOpen D → Data D f b G M → ∀ (a : E m) (r s R : ℝ), 0 ≤ r → r < s → s < R →
  closedBall a R ⊆ D →
  ∃ (U : RCOpen D) (t : ℕ → ℝ) (K : Set (E m)),
    (∀ y : D, y.val ∈ closedBall a R → y ∈ U.val) ∧
    (∀ i, 0 < t i) ∧ StrictAnti t ∧ Tendsto t atTop (𝓝 0) ∧ IsCompact K ∧
    let F := fun i => smooth (byFunction D (f i)) (t i)
    let g := fun i => cutSmooth U (G i) (t i)
    let e := fun i => cutSmooth U (M i) (t i)
    (∀ i, ContDiffOn ℝ ∞ (F i) (closedBall a R)) ∧
    Tendsto (fun i => eLpNorm (F i - f i) 1 (volume.restrict (closedBall a R))) atTop (𝓝 0) ∧
    Errors K g ∧ Errors K e ∧
    (∀ i, ∀ x ∈ ball a s, ∀ j : Fin m, diff [axis j] (F i) x =
      g i x j - ∑ k, diff [axis k] (e i) x k j) ∧ Averages a r s b F
end A056.LocalError
