import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Presented

namespace PC2D1.FND06.Presented
noncomputable section
universe u v

namespace Impl
abbrev Data := @PC2D1.FND06.Presented.Data.{u}
abbrev Recursive := @PC2D1.FND06.Presented.Recursive.{u}
abbrev Strict := @PC2D1.FND06.Presented.Strict.{u}
abbrev Eligible := @PC2D1.FND06.Presented.Eligible.{u}
abbrev canonical := @PC2D1.FND06.Presented.canonical.{u}
abbrev diagram := @PC2D1.FND06.Presented.diagram.{u}
abbrev SigmaOn := @PC2D1.FND06.Presented.SigmaOn.{u}
abbrev Sigma11 := @PC2D1.FND06.Presented.Sigma11.{u}
abbrev PiOn := @PC2D1.FND06.Presented.PiOn.{u}
abbrev Pi11 := @PC2D1.FND06.Presented.Pi11.{u}
abbrev DeltaOn := @PC2D1.FND06.Presented.DeltaOn.{u}
abbrev Delta11 := @PC2D1.FND06.Presented.Delta11.{u}
abbrev joined := @PC2D1.FND06.Presented.joined.{u}
abbrev HYP := @PC2D1.FND06.Presented.HYP.{u}
abbrev PointHYP := @PC2D1.FND06.Presented.PointHYP.{u,v}
end Impl

theorem least : Expected.least.{u} := by
  classical
  intro X t D x
  constructor
  · intro n
    exact Nat.find_spec (eligible_exists D x n)
  · intro n i hi
    exact Nat.find_min' (eligible_exists D x n) hi

end
end PC2D1.FND06.Presented
