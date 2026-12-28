import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.IdealCompletion
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.C06_02

namespace JointFoundations.FND07

universe u v
open Order.Ideal

theorem idealExtension {P : Type u} {E : Type v} [PartialOrder P] [PartialOrder E]
    (hE : IsDcpo E) (f : P → E) (hf : Monotone f) :
    ∃ h : OrderIdeal P → E,
      @Continuous _ _ (Topology.scott (OrderIdeal P) Set.univ) (Topology.scott E Set.univ) h ∧
      (∀ p, h (principal p) = f p) ∧
      (∀ I : OrderIdeal P, IsJoin (f '' (I : Set P)) (h I)) ∧
      ∀ g : OrderIdeal P → E,
        @Continuous _ _ (Topology.scott (OrderIdeal P) Set.univ) (Topology.scott E Set.univ) g →
        (∀ p, g (principal p) = f p) → g = h := by
  have existsJoin (I : OrderIdeal P) : ∃ y, IsJoin (f '' (I : Set P)) y :=
    hE _ (dir_image_of_monotone hf ⟨I.nonempty, I.directed⟩)
  let h (I : OrderIdeal P) := (existsJoin I).choose
  have hj (I : OrderIdeal P) : IsJoin (f '' (I : Set P)) (h I) :=
    (existsJoin I).choose_spec
  have hm : Monotone h := by
    intro I J hij
    apply (hj I).2
    rintro _ ⟨p, hp, rfl⟩
    exact (hj J).1 ⟨p, hij hp, rfl⟩
  have dc : IsDcpo (OrderIdeal P) := (idealAlgebraic P).1
  refine ⟨h, ?_, ?_, hj, ?_⟩
  · apply (continuous_scott_iff dc hE h).mpr
    refine ⟨hm, ?_⟩
    intro D hd I hi y hy
    obtain ⟨U, hu, hmem⟩ := idealDirectedUnion D hd
    have eq : I = U := hi.unique hu
    subst I
    apply le_antisymm
    · apply (hj U).2
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨J, hJ, hpJ⟩ := (hmem p).mp hp
      exact ((hj J).1 ⟨p, hpJ, rfl⟩).trans (hy.1 ⟨J, hJ, rfl⟩)
    · apply hy.2
      rintro _ ⟨J, hJ, rfl⟩
      exact hm (hu.1 hJ)
  · intro p
    apply le_antisymm
    · apply (hj (principal p)).2
      rintro _ ⟨q, hq, rfl⟩
      exact hf (mem_principal.mp hq)
    · exact (hj (principal p)).1 ⟨p, mem_principal_self, rfl⟩
  · intro g hg he
    funext I
    obtain ⟨hd, hi, _⟩ := idealPrincipalUnion I
    apply ((continuous_scott_iff dc hE g).mp hg).2 _ hd I hi (h I)
    rw [Set.image_image, show (fun p : P => g (principal p)) = f from funext he]
    exact hj I

end JointFoundations.FND07
