import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Projective

namespace PC2D1.FND06.Projective
open PC2D1.FND06.Analytic
universe u

namespace Realization
abbrev sigma := @PC2D1.FND06.Projective.sigma.{u}
abbrev pi := @PC2D1.FND06.Projective.pi.{u}
abbrev delta := @PC2D1.FND06.Projective.delta.{u}
abbrev projective := @PC2D1.FND06.Projective.projective.{u}
end Realization

variable {X : Type u} [TopologicalSpace X] [PolishSpace X]

theorem sigma_one (A : Set X) : sigma 1 A ↔ analytic A := Iff.rfl

theorem sigma_succ (n : ℕ+) (A : Set X) :
    sigma (n + 1) A ↔ project (pi n) A := by
  obtain ⟨_ | k, h⟩ := n
  · exact (Nat.lt_irrefl 0 h).elim
  · exact Iff.rfl

end PC2D1.FND06.Projective
