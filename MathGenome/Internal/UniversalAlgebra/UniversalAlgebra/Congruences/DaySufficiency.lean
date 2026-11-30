import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Congruences.DayShifting

universe s u

namespace UniversalAlgebra.IsDaySequence

variable {S : Signature.{s}} {A : Type u} {M : Algebra S A}

/-- The relation with one initial `β` step followed by `k` pairs of `γ` and `β` steps. -/
private def alternatingRel (β γ : Congruence M) : ℕ → A → A → Prop
  | 0 => β.r
  | k + 1 => Relation.Comp (alternatingRel β γ k) (Relation.Comp γ.r β.r)

private theorem alternatingRel_contains_left (β γ : Congruence M) (k : ℕ)
    {a b : A} (hab : β a b) : alternatingRel β γ k a b := by
  induction k with
  | zero => exact hab
  | succ k ih => exact ⟨b, ih, b, γ.iseqv.refl b, β.iseqv.refl b⟩

private theorem alternatingRel_compatible (β γ : Congruence M) (k : ℕ) :
    Compatible M (alternatingRel β γ k) := by
  induction k with
  | zero => exact β.compatible
  | succ k ih => exact ih.comp (γ.compatible.comp β.compatible)

private theorem sup_rel_iff_exists_alternating (β γ : Congruence M) (a b : A) :
    (β ⊔ γ) a b ↔ ∃ k, alternatingRel β γ k a b := by
  constructor
  · intro hab
    have chain := (Congruence.sup_rel_iff β γ a b).1 hab
    clear hab
    induction chain with
    | refl => exact ⟨0, β.iseqv.refl a⟩
    | @tail b c _ hbc ih =>
        obtain ⟨k, hab⟩ := ih
        obtain hbc | hbc := hbc
        · exact ⟨k + 1, b, hab, b, γ.iseqv.refl b, hbc⟩
        · exact ⟨k + 1, b, hab, c, hbc, β.iseqv.refl c⟩
  · rintro ⟨k, h⟩
    have hβ := Congruence.le_iff.mp (le_sup_left : β ≤ β ⊔ γ)
    have hγ := Congruence.le_iff.mp (le_sup_right : γ ≤ β ⊔ γ)
    induction k generalizing b with
    | zero => exact hβ h
    | succ k ih =>
        obtain ⟨x, hax, y, hxy, hyb⟩ := h
        exact (β ⊔ γ).iseqv.trans (ih x hax) ((β ⊔ γ).iseqv.trans (hγ hxy) (hβ hyb))

/-- An algebra satisfying the Day identities has a modular congruence lattice. -/
theorem congruenceModular {n : ℕ} {m : Fin (n + 1) → Term S (Fin 4)}
    (h : IsDaySequence M m) : M.CongruenceModular := by
  intro α β γ hγα
  let δ := (α ⊓ β) ⊔ γ
  have hγδ : γ ≤ δ := le_sup_right
  have hInter (k : ℕ) : ∀ ⦃a c : A⦄, alternatingRel β γ k a c ∧ α a c → δ a c := by
    induction k with
    | zero =>
        rintro a c ⟨hβ, hα⟩
        exact Congruence.le_iff.mp (le_sup_left : α ⊓ β ≤ δ)
          ((Congruence.inf_rel_iff α β a c).2 ⟨hα, hβ⟩)
    | succ k ih =>
        rintro a c ⟨⟨b, hab, d, hbd, hdc⟩, hac⟩
        have hRefl (x : A) : alternatingRel β γ k x x :=
          alternatingRel_contains_left β γ k (β.iseqv.refl x)
        have hcd : alternatingRel β γ k c d :=
          alternatingRel_contains_left β γ k (β.iseqv.symm hdc)
        exact h.shift hRefl (alternatingRel_compatible β γ k) α δ hab hcd hac
          (Congruence.le_iff.mp hγα hbd) ih (Congruence.le_iff.mp hγδ hbd)
  apply le_antisymm
  · apply Congruence.le_iff.mpr
    intro a c hac
    obtain ⟨hα, hJoin⟩ := (Congruence.inf_rel_iff α (β ⊔ γ) a c).1 hac
    obtain ⟨k, hRel⟩ := (sup_rel_iff_exists_alternating β γ a c).1 hJoin
    exact hInter k ⟨hRel, hα⟩
  · exact sup_le (inf_le_inf_left α le_sup_left) (le_inf hγα le_sup_right)

end UniversalAlgebra.IsDaySequence
