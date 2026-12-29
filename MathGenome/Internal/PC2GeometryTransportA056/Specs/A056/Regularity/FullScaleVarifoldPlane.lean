import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.FullDensityTangentPlane
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace A056
variable {N m : ℕ} {U : Set (E N)}

/-- Spatial projection weighted by the positive part of a plane test. -/
def planeMarginal (V : Varifold U m) (ψ : C(G N m, ℝ)) : Measure U :=
  (V.val.withDensity (fun z => ENNReal.ofReal (ψ z.2))).map Prod.fst

def fullScaleVarifoldPlaneSpec : Prop :=
  ∀ {N m : ℕ} {U : Set (E N)} (V : Varifold U m), 1 ≤ m →
  V.LocallyBoundedFirstVariation → (∀ᵐ x ∂V.weight, 0 < V.theta x.val) →
  ∃ ψ : ℕ → C(G N m, ℝ), DenseRange ψ ∧
  ∀ᵐ x ∂V.weight, ∃ P : G N m,
    V.HasTheta x.val (V.theta x.val) ∧ 0 < V.theta x.val ∧ V.theta x.val < ∞ ∧
    VaguelyConverges (𝓝[>] (0 : ℝ)) (fun r => if hr : 0 < r then
      (V.rescale x.val r hr).map
        (Prod.map (inclusion (subset_univ (η x.val r '' U))) id) else 0)
      (V.theta x.val • unitPlaneVarifold univ 0 P) ∧
    ∀ n, ((planeMarginal V (ψ n)).rnDeriv V.weight x).toReal -
      ((planeMarginal V (-(ψ n))).rnDeriv V.weight x).toReal = ψ n P
end A056
