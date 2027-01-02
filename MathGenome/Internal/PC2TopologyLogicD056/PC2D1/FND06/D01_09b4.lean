import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D01_09b4
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.NoDescentRank
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09b2
namespace PC2D1.FND06.D01_09b4
open private universeSmall from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09b1
universe u

/-- If every branch fails, the bounded tables yield ranks decreasing
along every strict ancestor route, including routes ending off all branches. -/
theorem wellFoundedBranch_conditional
    (noDescent : D01_09b2.expected.{u}) : D01_09b4.expected.{u} := by
  intro t nice marked root
  by_contra fail
  have bad : BranchTables.Bad t := fun p h wf => fail ⟨p,h,wf⟩
  have base := D01_09b1.ambient t nice marked root 0 (fun _ _ => trivial)
  have small : D01_09b1.SmallSets (t.M 0) := by rw [root]; exact universeSmall
  obtain ⟨c,θ,a,hc,ha,_⟩ :=
    BranchTables.tables t nice marked base.1 base.2.1.1 small bad
  obtain ⟨_,_,_,X,r,_,_,d⟩ :=
    NoDescentRank.descent t nice marked base.1 base.2.1.1 small c θ a hc
      (fun p => ⟨(ha p).1,(ha p).2.1⟩)
  exact noDescent t nice marked root ⟨fun n => r n (X n),d⟩

end PC2D1.FND06.D01_09b4

universe v8_closure_d5cb46151cd1a9b0_u0
theorem _root_.«PC2D1».«FND06».«D01_09b4».«wellFoundedBranch» : _root_.«PC2D1».«FND06».«D01_09b4».«expected».{v8_closure_d5cb46151cd1a9b0_u0} :=
  @_root_.«PC2D1».«FND06».«D01_09b4».«wellFoundedBranch_conditional».{v8_closure_d5cb46151cd1a9b0_u0} (@_root_.«PC2D1».«FND06».«D01_09b2».«noDescent».{v8_closure_d5cb46151cd1a9b0_u0})
