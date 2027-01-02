import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Turbulent
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Topology.Algebra.Group.Basic

noncomputable section
namespace PC2D1.FND06.SummableAction
open Filter Topology Set Turbulent
abbrev X := ℕ → ℝ
abbrev L := lp (fun _ : ℕ => ℝ) 1
abbrev G := Multiplicative L

scoped instance translation : MulAction G X where
  smul g x := (g.toAdd : X) + x
  one_smul x := zero_add x
  mul_smul g h x := add_assoc (g.toAdd : X) (h.toAdd : X) x

abbrev O := ↥(MulAction.orbit G (0 : X))
def q (g : L) : O := ⟨Multiplicative.ofAdd g • (0 : X), Multiplicative.ofAdd g, rfl⟩
def e (n : ℕ) : L := lp.single 1 n 1
def quotientTopology := TopologicalSpace.coinduced q inferInstance

namespace Expected
def turbulent : Prop :=
  ∃ (_ : PolishSpace L) (_ : PolishSpace G) (_ : IsTopologicalGroup G)
    (_ : ContinuousSMul G X), IsTurbulent G X

def comparison : Prop :=
  Function.Bijective q ∧ Continuous q ∧
  (∀ W : Set O, IsOpen[quotientTopology] W ↔ IsOpen (q ⁻¹' W)) ∧
  quotientTopology < (inferInstance : TopologicalSpace O) ∧
  IsOpen[quotientTopology] (q '' Metric.ball 0 1) ∧
  q 0 ∈ q '' Metric.ball 0 1 ∧
  (∀ n, ‖e n‖ = 1 ∧ q (e n) ∉ q '' Metric.ball 0 1) ∧
  Tendsto (fun n => q (e n)) atTop (𝓝 (q 0)) ∧
  ¬ IsOpen (q '' Metric.ball 0 1)
end Expected
end PC2D1.FND06.SummableAction
