import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalBranch
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalBranchRank
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalNoDescent

universe u

namespace PC2D1.FND06.InternalBranch

theorem cofinal : Expected.cofinal.{u} := by
  intro M inst E hZFC o ho t ht
  by_contra h
  apply InternalNoDescent.noDescent E hZFC o ho t ht
  -- The common rank gives descent on the original tree, including pads.
  apply (InternalBranchRank.rank E hZFC o ho t ht).2
  intro b hb
  exact Classical.byContradiction fun hgood => h ⟨b, hb, hgood⟩

end PC2D1.FND06.InternalBranch
