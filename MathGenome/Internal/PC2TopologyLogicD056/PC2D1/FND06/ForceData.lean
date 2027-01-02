import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ForceData

universe u
namespace PC2D1.FND06.ForceData.API

noncomputable section
abbrev Vmem := @PC2D1.FND06.ForceData.Vmem
abbrev name := @PC2D1.FND06.ForceData.name
abbrev setGround := @PC2D1.FND06.ForceData.setGround
abbrev ground := @PC2D1.FND06.ForceData.ground
abbrev forcing := @PC2D1.FND06.ForceData.forcing
abbrev generic := @PC2D1.FND06.ForceData.generic
abbrev stronger := @PC2D1.FND06.ForceData.stronger
abbrev dense := @PC2D1.FND06.ForceData.dense
abbrev filter := @PC2D1.FND06.ForceData.filter
abbrev maximalAntichain := @PC2D1.FND06.ForceData.maximalAntichain
abbrev checkName := @PC2D1.FND06.ForceData.checkName
abbrev valuation := @PC2D1.FND06.ForceData.valuation
abbrev genericName := @PC2D1.FND06.ForceData.genericName
abbrev compatible := @PC2D1.FND06.ForceData.compatible
abbrev maximalBelow := @PC2D1.FND06.ForceData.maximalBelow
abbrev cone := @PC2D1.FND06.ForceData.cone
abbrev restrictOrder := @PC2D1.FND06.ForceData.restrictOrder
abbrev restrictFilter := @PC2D1.FND06.ForceData.restrictFilter
abbrev restrictName := @PC2D1.FND06.ForceData.restrictName
abbrev codes := @PC2D1.FND06.ForceData.codes.{u}
abbrev extension := @PC2D1.FND06.ForceData.extension

theorem nameLaws : Expected.recursion.{u} :=
  JointFoundations.FND02.forcingExtension.{u}.choose_spec.choose_spec.1

theorem genericThrough : Expected.through.{u} := by
  intro M inst P R o p _ hP _ hpos hp
  exact JointFoundations.FND02.genericThrough M P R o p hP hpos hp

end
end PC2D1.FND06.ForceData.API
