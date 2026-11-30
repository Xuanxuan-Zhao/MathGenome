import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Congruences.CompatibleRelations
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Congruences.TermConditions

universe s u

namespace UniversalAlgebra.Congruence

variable {S : Signature.{s}} {A : Type u} {M : Algebra S A}

private theorem reverse_comp (α β : Congruence M) {a c : A}
    (h : Relation.Comp α β a c) : Relation.Comp β α c a := by
  obtain ⟨b, hab, hbc⟩ := h
  exact ⟨b, β.toSetoid.symm' hbc, α.toSetoid.symm' hab⟩

/-- One inclusion of congruence composites suffices for permutability. -/
theorem permutes_iff_comp_le (α β : Congruence M) :
    α.Permutes β ↔ (∀ ⦃a c : A⦄, Relation.Comp α β a c → Relation.Comp β α a c) := by
  change Relation.Comp α β = Relation.Comp β α ↔ _
  constructor
  · intro h a c hac
    rw [← h]
    exact hac
  · intro h
    funext a c
    exact propext ⟨fun hac => h hac, fun hac => reverse_comp β α (h (reverse_comp β α hac))⟩

/-- Two congruences permute precisely when their composite is the relation of their join. -/
theorem permutes_iff_comp_eq_sup (α β : Congruence M) :
    α.Permutes β ↔ Relation.Comp α β = (α ⊔ β).r := by
  constructor
  · intro h
    change Relation.Comp α β = Relation.Comp β α at h
    have swap := (permutes_iff_comp_le β α).mp h.symm
    let composite : Congruence M :=
      { r := Relation.Comp α β
        iseqv :=
          { refl := fun a => ⟨a, α.toSetoid.refl' a, β.toSetoid.refl' a⟩
            symm := fun hac => swap (reverse_comp α β hac)
            trans := by
              rintro a c e ⟨b, hab, hbc⟩ ⟨d, hcd, hde⟩
              obtain ⟨w, hbw, hwd⟩ := swap ⟨c, hbc, hcd⟩
              exact ⟨w, α.toSetoid.trans' hab hbw, β.toSetoid.trans' hwd hde⟩ }
        compatible := Compatible.comp α.compatible β.compatible }
    have hα : α ≤ composite := fun _ c hac => ⟨c, hac, β.toSetoid.refl' c⟩
    have hβ : β ≤ composite := fun a _ hac => ⟨a, α.toSetoid.refl' a, hac⟩
    have join_le : α ⊔ β ≤ composite := sup_le hα hβ
    have left_le : α ≤ α ⊔ β := le_sup_left
    have right_le : β ≤ α ⊔ β := le_sup_right
    funext a c
    apply propext
    constructor
    · rintro ⟨b, hab, hbc⟩
      exact (α ⊔ β).toSetoid.trans' (le_iff.mp left_le hab) (le_iff.mp right_le hbc)
    · intro hac
      exact le_iff.mp join_le hac
  · intro h
    apply (permutes_iff_comp_le α β).mpr
    intro a c hac
    apply reverse_comp α β
    rw [h]
    rw [h] at hac
    exact (α ⊔ β).toSetoid.symm' hac

end UniversalAlgebra.Congruence
