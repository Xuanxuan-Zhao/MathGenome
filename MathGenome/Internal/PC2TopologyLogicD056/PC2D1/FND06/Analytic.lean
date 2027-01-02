import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Analytic

namespace PC2D1.FND06.Analytic
universe u

namespace Realization
abbrev dual := @PC2D1.FND06.Analytic.dual.{u}
abbrev project := @PC2D1.FND06.Analytic.project.{u}
abbrev analytic := @PC2D1.FND06.Analytic.analytic.{u}
abbrev coanalytic := @PC2D1.FND06.Analytic.coanalytic.{u}
abbrev standardAnalytic := @PC2D1.FND06.Analytic.standardAnalytic.{u}
abbrev standardCoanalytic := @PC2D1.FND06.Analytic.standardCoanalytic.{u}
end Realization

theorem analytic_iff_project {X : Type u} [TopologicalSpace X] [PolishSpace X] (A : Set X) :
    analytic A ↔ project IsClosed A := Iff.rfl

end PC2D1.FND06.Analytic
