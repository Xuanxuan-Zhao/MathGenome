import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C02_03
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.Matching

namespace PC2D1.FND05.C02_03

/-- Myhill's isomorphism theorem for arbitrary subsets of the natural numbers. -/
theorem myhill (A B : Set ℕ) (hab : Enumeration.OneOne A B) (hba : Enumeration.OneOne B A) :
    ∃ e : Equiv.Perm ℕ, Computable e ∧ Computable e.symm ∧ e '' A = B := by
  obtain ⟨f, ⟨cf, hf⟩, injf⟩ := hab
  obtain ⟨g, ⟨cg, hg⟩, injg⟩ := hba
  obtain ⟨e, ce, ci, connected, _⟩ := Matching.computableMatching f g cf cg injf injg
  have preserves (x : ℕ) : x ∈ A ↔ e x ∈ B := connected x A B hf hg
  refine ⟨e, ce, ci, Set.ext fun y => ?_⟩
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (preserves x).mp hx
  · intro hy
    obtain ⟨x, rfl⟩ := e.surjective y
    exact ⟨x, (preserves x).mpr hy, rfl⟩

end PC2D1.FND05.C02_03
