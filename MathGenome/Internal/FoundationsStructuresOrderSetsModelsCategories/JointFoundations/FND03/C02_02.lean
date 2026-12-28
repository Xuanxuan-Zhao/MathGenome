import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.C02_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Compactness
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.C01_03
import Mathlib.Logic.Equiv.Set

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
universe u v w z
namespace JointFoundations.FND03

variable (L : Language.{u,v}) (M : Type w) [L.Structure M] [Nonempty M]
  (N : Type z) [L.Structure N] [Nonempty N] [L[[M]].Structure N]
  [(L.lhomWithConstants M).IsExpansionOn N]

omit [Nonempty M] [Nonempty N] in
private theorem liftNames (f : M ↪[L] N) (hf : ∀ a, f a = (L.con a : N)) :
    Nonempty (M ↪[L[[M]]] N) := by
  refine ⟨{ toEmbedding := f.toEmbedding
            map_fun' := ?_
            map_rel' := ?_ }⟩
  · intro n F x
    change f (funMap F x) = funMap F (f ∘ x)
    cases F with
    | inl g =>
      rw [withConstants_funMap_sumInl, withConstants_funMap_sumInl]
      exact StrongHomClass.map_fun f g x
    | inr c =>
      cases n with
      | succ n => exact isEmptyElim c
      | zero =>
        rw [Unique.eq_default (f ∘ x)]
        exact hf c
  · intro n R x
    change RelMap R (f ∘ x) ↔ RelMap R x
    cases R with
    | inl r =>
      rw [withConstants_relMap_sumInl, withConstants_relMap_sumInl]
      exact StrongHomClass.map_rel f r x
    | inr c => cases c

theorem atomicDiagramIff :
    N ⊨ ({σ | (M ⊨ σ) ∧ (σ.IsAtomic ∨
      ∃ τ : L[[M]].Sentence, τ.IsAtomic ∧ σ = τ.not)} : L[[M]].Theory) ↔
      ∃ f : M ↪[L] N, ∀ a, f a = (L.con a : N) := by
  rw [Theory.model_iff]
  constructor
  · intro h
    have test (σ : L[[M]].Sentence) (ha : σ.IsAtomic) : N ⊨ σ ↔ M ⊨ σ := by
      refine ⟨fun hn => ?_, fun hm => h σ ⟨hm, Or.inl ha⟩⟩
      by_contra hm
      exact (Sentence.realize_not N).mp (h σ.not
        ⟨(Sentence.realize_not M).mpr hm, Or.inr ⟨σ, ha, rfl⟩⟩) hn
    let t : M → L[[M]].Term (Empty ⊕ Fin 0) := fun a => (L.con a).term
    let j : M → N := fun a => (L.con a : N)
    refine ⟨{ toFun := j
              inj' := ?_
              map_fun' := ?_
              map_rel' := ?_ }, fun _ => rfl⟩
    · intro a b hab
      have ht := test _ (.equal (t a) (t b))
      simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_bdEqual,
        t, Term.realize_constants] at ht
      exact ht.mp hab
    · intro n g x
      have ht := test _ (.equal (t (funMap g x))
        (Term.func ((L.lhomWithConstants M).onFunction g) (t ∘ x)))
      simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_bdEqual,
        Term.realize_func, Function.comp_apply, t, Term.realize_constants,
        LHom.map_onFunction] at ht
      exact ht.mpr rfl
    · intro n r x
      have ht := test _ (.rel ((L.lhomWithConstants M).onRelation r) (t ∘ x))
      simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_rel,
        Function.comp_apply, t, Term.realize_constants, LHom.map_onRelation] at ht
      exact ht
  · rintro ⟨f,hf⟩
    obtain ⟨g⟩ := liftNames L M N f hf
    have test (σ : L[[M]].Sentence) (ha : σ.IsAtomic) : N ⊨ σ ↔ M ⊨ σ := by
      have ht := ha.isQF.realize_embedding g (v := default) (xs := default)
      rw [Unique.eq_default (g ∘ (default : Empty → M)),
        Unique.eq_default (g ∘ (default : Fin 0 → M))] at ht
      exact ht
    rintro σ ⟨hm, ha | ⟨τ, ha, rfl⟩⟩
    · exact (test σ ha).mpr hm
    · exact (Sentence.realize_not N).mpr (mt (test τ ha).mp ((Sentence.realize_not M).mp hm))

theorem elementaryDiagramIff :
    N ⊨ L.elementaryDiagram M ↔ ∃ f : M ↪ₑ[L] N, ∀ a, f a = (L.con a : N) := by
  constructor
  · intro h
    exact ⟨ElementaryEmbedding.ofModelsElementaryDiagram L M N, fun _ => rfl⟩
  · rintro ⟨f,hf⟩
    apply (Theory.model_iff _).mpr
    intro σ hm
    apply (Formula.realize_equivSentence_symm_con N σ).mp
    rw [← funext hf]
    exact (f.map_formula _ id).mpr ((Formula.realize_equivSentence_symm_con M σ).mpr hm)

theorem diagramExtension : N ⊨ L.elementaryDiagram M →
    ∃ (C : Type z) (_ : L.Structure (M ⊕ C)) (e : (M ⊕ C) ≃[L] N)
      (i : M ↪[L] (M ⊕ C)), i.toHom.range.IsElementary ∧
      ∀ a, i a = Sum.inl a ∧ e (Sum.inl a) = (L.con a : N) := by
  classical
  intro h
  obtain ⟨f,hf⟩ := (elementaryDiagramIff L M N).mp h
  let C := ↥((Set.range f)ᶜ : Set N)
  let b : (M ⊕ C) ≃ N :=
    (Equiv.sumCongr (Equiv.ofInjective f f.injective) (Equiv.refl C)).trans
      (Equiv.Set.sumCompl (Set.range f))
  let : L.Structure (M ⊕ C) := b.symm.inducedStructure
  let e : (M ⊕ C) ≃[L] N := b.symm.inducedStructureEquiv.symm
  let i := e.symm.toElementaryEmbedding.comp f
  refine ⟨C, inferInstance, e, i.toEmbedding, (elementaryIffRange i.toEmbedding).mp
    (fun p a => i.map_formula p a), fun a => ⟨?_, hf a⟩⟩
  exact b.symm_apply_apply (Sum.inl a)

end JointFoundations.FND03
