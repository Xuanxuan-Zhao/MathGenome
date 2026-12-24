import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Scales
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-! The record-scale chart of §24 and the estimates used on selected rows in §25. -/

noncomputable section

open Filter
open scoped Function Topology

namespace Specs.YeChenExp.LRecordChart

abbrev recordChart_type := ℝ → ℝ → ℂ → ℂ → ℂ → ℂ

/-- The affine chart `Π(Z) = r (w + s ξ Z)` in the dynamical plane. -/
def recordChart : recordChart_type := fun r s w ξ Z =>
  (r : ℂ) * (w + (s : ℂ) * ξ * Z)

abbrev recordChartInv_type := recordChart_type

/-- The inverse of the affine chart when both scales and the direction are nonzero. -/
def recordChartInv : recordChartInv_type := fun r s w ξ z =>
  (z / (r : ℂ) - w) / ((s : ℂ) * ξ)

abbrev recordChartIterate_type := ℂ → ℝ → ℝ → ℂ → ℂ → ℕ → ℂ → ℂ

/-- The conjugate `Mⱼ = Π⁻¹ ∘ f^[j] ∘ Π`. -/
def recordChartIterate : recordChartIterate_type := fun c r s w ξ j Z =>
  recordChartInv r s w ξ ((Exp.f c)^[j] (recordChart r s w ξ Z))

abbrev recordPastPoint_type := ℂ → ℕ → ℂ → ℕ → ℂ

/-- The point at lag `j ≤ T` of the orbit segment starting at `yT`. -/
def recordPastPoint : recordPastPoint_type := fun c T yT j =>
  (Exp.f c)^[T - j] yT

abbrev RecordChartBounds_type := ℂ → ℝ → ℝ → ℝ → ℂ → ℕ → ℂ → ℝ → Prop

/-- The distance and modulus lower bounds of (24.2)–(24.3) with allowed deficit
`ε * s`. Each bound holds simultaneously for every lag in its stated range.
The forward orbit in the second modulus bound starts at `r * w`. -/
def RecordChartBounds : RecordChartBounds_type := fun c α r s w T yT ε =>
  (∀ j : ℕ, 0 < j → j < T →
    s - ε * s ≤ ‖recordPastPoint c T yT j / (r : ℂ) - w‖) ∧
  (∀ j : ℕ, j ≤ T →
    α - ε * s ≤ ‖recordPastPoint c T yT j‖ / r ∧
    α - ε * s ≤ ‖Scales.rescaledIterate c (fun _ => r) (fun _ => j) 0 w‖)

universe u

abbrev RecordChartHypotheses_type := {ι : Type u} → Filter ι → ℂ → ℝ → ℝ →
  (ι → ℝ) → (ι → ℝ) → (ι → ℂ) → (ι → ℂ) → (ι → ℝ) →
  (ι → ℕ) → (ι → ℕ) → (ι → ℂ) → Prop

/-- The local record hypotheses (24.1)–(24.3) along the chosen limit.

For the fixed-center construction use constant `w`, `ξ` and `βrow` and take
`s` from the outer coordinate and `r` from the inner coordinate of the iterated
filter. For the finite covers in §25 the center, direction and displacement
`βrow` can move. The translations and the past mark use its limiting value
`β`. The lower-bound errors are one-sided and uniform over the orbit segment. -/
def RecordChartHypotheses : RecordChartHypotheses_type.{u} :=
    fun {_} l c α β r s w ξ βrow p T yT =>
  0 < α ∧ β ∈ Set.Icc (0 : ℝ) 1 ∧ Tendsto βrow l (𝓝 β) ∧
  Tendsto r l (𝓝 0) ∧ Tendsto s l (𝓝 0) ∧
  (∀ᶠ i in l, 0 < r i ∧ 0 < s i ∧ ‖w i‖ = α ∧
    (ξ i = w i / (α : ℂ) ∨ ξ i = -(w i / (α : ℂ))) ∧
    βrow i ∈ Set.Icc (0 : ℝ) 1 ∧ 0 < p i ∧ p i < T i) ∧
  TendstoLocallyUniformly (fun i => recordChartIterate c (r i) (s i) (w i) (ξ i) (p i))
    (fun Z => Z + Complex.I) l ∧
  TendstoLocallyUniformly (fun i => recordChartIterate c (r i) (s i) (w i) (ξ i) (T i))
    (fun Z => Z - Complex.I * (β : ℂ)) l ∧
  Tendsto (fun i => recordChartInv (r i) (s i) (w i) (ξ i) (yT i))
    l (𝓝 (Complex.I * (β : ℂ))) ∧
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, RecordChartBounds c α (r i) (s i) (w i) (T i) (yT i) ε

def recordChart_leftInverse_type : Prop :=
  ∀ (r s : ℝ) (w ξ : ℂ), r ≠ 0 → s ≠ 0 → ξ ≠ 0 →
    Function.LeftInverse (recordChartInv r s w ξ) (recordChart r s w ξ)

def recordChart_rightInverse_type : Prop :=
  ∀ (r s : ℝ) (w ξ : ℂ), r ≠ 0 → s ≠ 0 → ξ ≠ 0 →
    Function.RightInverse (recordChartInv r s w ξ) (recordChart r s w ξ)

end Specs.YeChenExp.LRecordChart
