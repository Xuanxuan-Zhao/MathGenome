import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.TangentConeData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.RectifiableVarifoldData
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

open MeasureTheory Filter Topology
open scoped ENNReal
namespace A056.Varifold.TangentConeSpec

/-- Local Lᵖ on compact subsets, including p = ∞. -/
def theorem95 : Prop :=
  ∀ {N m : ℕ} {U : Set (E N)} (V : Varifold U m), 1 ≤ m → V.IsIntegral →
  ∀ H : U → E N, V.HasGeneralizedMeanCurvature H →
  ∀ p : ℝ≥0∞, (m : ℝ≥0∞) < p →
  (∀ K : Set U, IsCompact K → MemLp H p (V.weight.restrict K)) →
  ∀ a : U, a ∈ V.M →
  ∀ (r : ℕ → ℝ) (hr : ∀ i, 0 < r i), Tendsto r atTop (𝓝 0) →
    (∃ (φ : ℕ → ℕ) (C : Varifold (Set.univ : Set (E N)) m),
      StrictMono φ ∧ V.RescalesTo a.val (r ∘ φ) (fun i => hr (φ i)) C ∧
      C.val ≠ 0 ∧ C.Stationary ∧ C.IsIntegral ∧ C.IsCone ∧
      ∀ t : ℝ, 0 < t → C.ballMass 0 t = V.theta a.val * ω m * ENNReal.ofReal t ^ m) ∧
    ∀ C : Varifold (Set.univ : Set (E N)) m, V.RescalesTo a.val r hr C →
      ∀ (y : ℕ → E N) (b : E N), Tendsto y atTop (𝓝 b) →
        limsup (fun i => V.theta (a.val + r i • y i)) atTop ≤ C.theta b

end A056.Varifold.TangentConeSpec
