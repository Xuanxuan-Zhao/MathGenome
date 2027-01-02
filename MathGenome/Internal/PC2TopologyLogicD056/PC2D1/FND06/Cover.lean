import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Cover

namespace PC2D1.FND06.Cover
open GameRules
universe u v

namespace Realization
abbrev Strategies := @PC2D1.FND06.Cover.Strategies.{u}
abbrev Projection := @PC2D1.FND06.Cover.Projection.{u,v}
abbrev Transfer := @PC2D1.FND06.Cover.Transfer.{u,v}
abbrev KCover := @PC2D1.FND06.Cover.KCover.{u,v}
end Realization

/-- The names witnessing identity for the trees and projection work simultaneously
for every transferred strategy, at every earlier truncation. -/
theorem KCover.early_agreement {M : Type u} {N : Type v} {k : ℕ}
    {S : Game M} {T : Game N} (C : KCover k S T) :
    ∃ (i : M ↪ M ⊕ N) (j : N ↪ M ⊕ N),
      List.map i '' (through S.tree (2*k)).val = List.map j '' (through T.tree (2*k)).val ∧
      (∀ s : Subgame S, s.val.length ≤ 2*k → s.val.map i = (C.project s).val.map j) ∧
      ∀ p (A : Strategies S p) m, m ≤ 2*k →
        List.map i '' (through A.val m).val =
          List.map j '' (through ((C.transfer p).send A).val m).val := by
  obtain ⟨i, j, trees, proj⟩ := C.early
  refine ⟨i, j, trees, proj, ?_⟩
  intro p A m hm
  apply Set.Subset.antisymm
  · rintro _ ⟨s, ⟨hs, hlen⟩, rfl⟩
    let a : Subgame S := ⟨s, (A.property.1.2.1 hs).1⟩
    have ha : a.val.length ≤ 2*k := hlen.trans hm
    exact ⟨(C.project a).val, ⟨((C.transfer p).early A a ha).mpr hs,
      (C.length_eq a).le.trans hlen⟩, (proj a ha).symm⟩
  · rintro _ ⟨t, ⟨ht, hlen⟩, rfl⟩
    have hT : t ∈ T.tree.val := ((((C.transfer p).send A).property.1.2.1 ht).1)
    have h : t.map j ∈ List.map i '' (through S.tree (2*k)).val := by
      rw [trees]
      exact ⟨t, ⟨hT, hlen.trans hm⟩, rfl⟩
    obtain ⟨s, ⟨hs, hsk⟩, heq⟩ := h
    let a : Subgame S := ⟨s, hs⟩
    have e : (C.project a).val = t :=
      List.map_injective_iff.mpr j.injective ((proj a hsk).symm.trans heq)
    subst t
    exact ⟨s, ⟨((C.transfer p).early A a hsk).mp ht,
      (C.length_eq a).ge.trans hlen⟩, heq⟩

end PC2D1.FND06.Cover
