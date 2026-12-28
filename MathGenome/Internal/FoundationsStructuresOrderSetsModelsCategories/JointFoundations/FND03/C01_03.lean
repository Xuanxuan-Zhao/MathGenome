import Mathlib.ModelTheory.ElementarySubstructures

open FirstOrder FirstOrder.Language
universe u v w w'
namespace JointFoundations.FND03

theorem witnessCriterion {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    (A : L.Substructure M) [Nonempty A] :
    A.IsElementary ↔
      ∀ {α : Type} {n : ℕ} (p : L.BoundedFormula α (n + 1)) (s : α → A) (a : Fin n → A),
        p.ex.Realize (Subtype.val ∘ s) (Subtype.val ∘ a) →
          ∃ b : A, p.Realize (Subtype.val ∘ s) (Fin.snoc (Subtype.val ∘ a) (b : M)) := by
  constructor
  · intro h α n p s a hex
    let i : A ↪ₑ[L] M := ⟨Subtype.val, h⟩
    obtain ⟨b, hb⟩ := BoundedFormula.realize_ex.mp ((i.map_boundedFormula p.ex s a).mp hex)
    refine ⟨b, ?_⟩
    have ht := (i.map_boundedFormula p s (Fin.snoc a b)).mpr hb
    rw [Fin.comp_snoc] at ht
    exact ht
  · intro h
    apply A.isElementary_of_exists
    intro n p a x hx
    have ht := h p default a
    rw [Unique.eq_default (Subtype.val ∘ (default : Empty → A))] at ht
    exact ht (BoundedFormula.realize_ex.mpr ⟨x, hx⟩)

theorem elementaryIffRange {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    {N : Type w'} [L.Structure N] [Nonempty N] (f : M ↪[L] N) :
    (∀ {α : Type} (p : L.Formula α) (a : α → M), p.Realize (f ∘ a) ↔ p.Realize a) ↔
      f.toHom.range.IsElementary := by
  constructor
  · intro h n p a
    let b := f.equivRange.symm ∘ a
    have he : f.equivRange ∘ b = a := by
      funext j
      exact f.equivRange.apply_symm_apply (a j)
    rw [← he]
    exact (h p b).trans (StrongHomClass.realize_formula f.equivRange p).symm
  · intro h α p a
    let i : f.toHom.range ↪ₑ[L] N := ⟨Subtype.val, h⟩
    exact (i.map_formula p (f.equivRange ∘ a)).trans
      (StrongHomClass.realize_formula f.equivRange p)

end JointFoundations.FND03
