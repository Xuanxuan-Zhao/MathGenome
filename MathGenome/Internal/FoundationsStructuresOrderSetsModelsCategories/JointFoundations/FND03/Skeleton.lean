import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Extraction
import Mathlib.ModelTheory.Satisfiability
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language Cardinal
universe u v w z i j
namespace JointFoundations.FND03
open private ofTypeEq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Extraction

open Structure Term
variable {L : Language.{u,v}}

private abbrev incL (L : Language) : L →ᴸ L.sum L.skolem₁ := LHom.sumInl

private def witnessSymbol {n : ℕ} (φ : L.BoundedFormula Empty (n+1)) :
    (L.sum L.skolem₁).Functions n :=
  (LHom.sumInr : L.skolem₁ →ᴸ L.sum L.skolem₁).onFunction φ

private def witnessSentence {n : ℕ} (φ : L.BoundedFormula Empty (n+1)) :
    (L.sum L.skolem₁).Sentence :=
  let g : (L.sum L.skolem₁).BoundedFormula Empty (n+1) :=
    (var (Sum.inr (Fin.last n))).bdEqual
      (func (witnessSymbol φ) (fun i => var (Sum.inr i.castSucc)))
  (((incL L).onBoundedFormula φ.ex).imp
    (g.imp ((incL L).onBoundedFormula φ)).all).alls

private theorem witnessSemantics {n : ℕ} (φ : L.BoundedFormula Empty (n+1))
    (M : Type w) [L.Structure M] [(L.sum L.skolem₁).Structure M]
    [(incL L).IsExpansionOn M] :
    M ⊨ witnessSentence φ ↔ ∀ x : Fin n → M, φ.ex.Realize default x →
      φ.Realize default (Fin.snoc x (funMap (witnessSymbol φ) x)) := by
  simp only [witnessSentence, Sentence.Realize, BoundedFormula.realize_alls,
    BoundedFormula.realize_imp, LHom.realize_onBoundedFormula, BoundedFormula.realize_all,
    BoundedFormula.realize_bdEqual, Term.realize, Sum.elim_inr, Fin.snoc_last,
    Fin.snoc_castSucc, forall_eq]

private theorem expandedCountable (L : Language.{u,v}) [Countable L.Symbols] :
    Countable (L.sum L.skolem₁).Symbols := by
  have : Countable (Σ n, (L.sum L.skolem₁).Functions n) := by
    apply mk_le_aleph0_iff.mp
    exact card_functions_sum_skolem₁_le.trans (max_le le_rfl mk_le_aleph0)
  have : Countable (Σ n, L.Relations n) := Function.Injective.countable
    (f := (Sum.inr : (Σ n, L.Relations n) → L.Symbols)) Sum.inr_injective
  have (n : ℕ) : Countable (L.Relations n) :=
    Function.Injective.countable (f := Sigma.mk n) sigma_mk_injective
  have (n : ℕ) : Countable ((L.sum L.skolem₁).Relations n) := by
    change Countable (L.Relations n ⊕ Empty)
    infer_instance
  unfold Symbols
  infer_instance

private theorem hullSize {K : Language.{u,v}} [Countable K.Symbols] {M : Type w}
    [K.Structure M] (A : Set M) [Infinite (Substructure.closure K A)] :
    #(Substructure.closure K A) = max ℵ₀ #A := by
  refine le_antisymm (lift_le.mp (Substructure.lift_card_closure_le.trans ?_))
    (max_le (aleph0_le_mk _) (mk_le_mk_of_subset Substructure.subset_closure))
  rw [lift_max, lift_aleph0]
  exact max_le (le_max_left _ _) (add_le_of_le (le_max_left _ _) (le_max_right _ _)
    ((lift_le_aleph0.mpr mk_le_aleph0).trans (le_max_left _ _)))

private theorem sampleFormula {K : Language.{u,v}} {M : Type w} [K.Structure M] [Nonempty M]
    {I : Type i} [LinearOrder I] {J : Type j} [LinearOrder J]
    {s : I → Unit → M} {r : J → Unit → M}
    (h : IsFinitelyBasedOver K ∅ s r) {n : ℕ} {y : Fin n → J} (hy : StrictMono y)
    (φ : K.Formula (Fin n)) :
    ∃ x : Fin n → I, StrictMono x ∧
      (φ.Realize (fun a => r (y a) ()) ↔ φ.Realize (fun a => s (x a) ())) := by
  classical
  let ψ := (K.lhomWithConstants (∅ : Set M)).onFormula
    (φ.relabel (fun a => (a, ())))
  let b := decide (ψ.Realize (subtuple r y))
  have hb : ψ.Realize (subtuple r y) ↔ b = true := decide_eq_true_iff.symm
  obtain ⟨x,hx,hψ⟩ := h n y hy [(ψ,b)] (by simp only [List.mem_singleton]; rintro _ rfl; exact hb)
  refine ⟨x,hx,?_⟩
  have he := hb.trans (hψ (ψ,b) (by simp)).symm
  simp only [ψ, LHom.realize_onFormula, Formula.realize_relabel] at he
  exact he

private theorem constantSample {K : Language.{u,v}} {M : Type w} [K.Structure M] [Nonempty M]
    {I : Type i} [LinearOrder I] {J : Type j} [LinearOrder J]
    {s : I → Unit → M} {r : J → Unit → M}
    (h : IsFinitelyBasedOver K ∅ s r) (hs : ∀ a b, s a () = s b ()) :
    ∀ a b, r a () = r b () := by
  have aux (a b : J) (hab : a < b) : r a () = r b () := by
    have hy : StrictMono (![a,b] : Fin 2 → J) := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      exact (Subsingleton.elim i 0) ▸ (show (![a,b] : Fin 2 → J) (0 : Fin 1).castSucc <
        (![a,b] : Fin 2 → J) (0 : Fin 1).succ from hab)
    obtain ⟨x,_,he⟩ := sampleFormula h hy ((var 0).equal (var 1))
    rw [Formula.realize_equal, Formula.realize_equal] at he
    exact he.mpr (hs _ _)
  intro a b
  rcases lt_trichotomy a b with hab|hab|hab
  · exact aux a b hab
  · rw [hab]
  · exact (aux b a hab).symm

private theorem originalTypes {M : Type w} [L.Structure M] [Nonempty M]
    {I : Type i} [LinearOrder I] {s : I → M}
    (hs : IsIndiscernibleOver L ∅ (fun a (_ : Unit) => s a))
    {n : ℕ} {x y : Fin n → I} (hx : StrictMono x) (hy : StrictMono y)
    (φ : L.Formula (Fin n)) : φ.Realize (s ∘ x) ↔ φ.Realize (s ∘ y) := by
  have h := ofTypeEq (hs n x y hx hy) ((L.lhomWithConstants (∅ : Set M)).onFormula
    (φ.relabel (fun a => (a, ()))))
  simp only [LHom.realize_onFormula, Formula.realize_relabel] at h
  exact h

private theorem infiniteOfComplete {T : L.Theory} (hT : T.IsComplete)
    (P : Type z) [L.Structure P] [P ⊨ T] [Infinite P]
    (M : Type w) [L.Structure M] [Nonempty M] [M ⊨ T] : Infinite M := by
  have he : P ≅[L] M := elementarilyEquivalent_iff.mpr fun φ =>
    (hT.realize_sentence_iff φ P).trans (hT.realize_sentence_iff φ M).symm
  exact he.infinite_iff.mp inferInstance

theorem stretchSkeleton :
  ∀ {L : Language.{u,v}} [Countable L.Symbols] (T : L.Theory), T.IsComplete →
    ∀ (P : Type z) [L.Structure P] [P ⊨ T] [Infinite P]
      {M : Type w} [L.Structure M] [Nonempty M] [M ⊨ T]
      {I : Type i} [LinearOrder I] [Infinite I] (s : I → M),
    IsIndiscernibleOver L ∅ (fun i (_ : Unit) => s i) →
    ∀ (J : Type j) [LinearOrder J] [Infinite J],
    Countable (L.sum L.skolem₁).Symbols ∧
    ∃ (N : Type (max u v w j)) (_ : (L.sum L.skolem₁).Structure N) (_ : Nonempty N)
      (r : J → N),
      IsIndiscernibleOver (L.sum L.skolem₁) ∅ (fun j (_ : Unit) => r j) ∧
      (Function.Injective s → Function.Injective r) ∧
      ((∀ a b, s a = s b) → ∀ a b, r a = r b) ∧
      let ι : L →ᴸ L.sum L.skolem₁ := LHom.sumInl
      letI := ι.reduct N
      let H := Substructure.closure (L.sum L.skolem₁) (Set.range r)
      N ⊨ T ∧
      (∀ (n : ℕ) (x : Fin n → I) (y : Fin n → J), StrictMono x → StrictMono y →
        ∀ φ : L.Formula (Fin n), φ.Realize (r ∘ y) ↔ φ.Realize (s ∘ x)) ∧
      (∀ (n : ℕ) (φ : L.BoundedFormula Empty (n+1)) (x : Fin n → N),
        φ.ex.Realize default x →
        φ.Realize default (Fin.snoc x (Structure.funMap
          ((LHom.sumInr : L.skolem₁ →ᴸ L.sum L.skolem₁).onFunction φ) x))) ∧
      (ι.substructureReduct H).IsElementary ∧
      #H = max ℵ₀ #(Set.range r) ∧
      (Function.Injective r → #H = lift.{max u v w} #J) ∧
      ((∀ a b, r a = r b) → #H = ℵ₀) := by
  intro L hL T hT P _ _ _ M _ _ _ I _ _ s hs J _ _
  have hK := expandedCountable L
  refine ⟨hK, ?_⟩
  obtain ⟨N, st, ne, e, r, hi, hb, hinj, _⟩ :=
    extractIndiscernible (L.sum L.skolem₁) ∅ (fun a (_ : Unit) => s a) J
  rw [Set.image_empty] at hi hb
  let t := fun b => r b ()
  refine ⟨N, st, ne, t, hi, hinj (), fun h => constantSample hb (fun a b =>
    congrArg e (h a b)), ?_⟩
  let _ := (incL L).reduct N
  let f : M ↪ₑ[L] N := {
    toFun := e
    map_formula' := by
      intro n φ x
      exact ((incL L).realize_onFormula φ).symm.trans
        ((e.map_formula ((incL L).onFormula φ) x).trans ((incL L).realize_onFormula φ)) }
  have hN : N ⊨ T := (f.theory_model_iff T).mp inferInstance
  have hw (n : ℕ) (φ : L.BoundedFormula Empty (n+1)) (x : Fin n → N)
      (hx : φ.ex.Realize default x) :
      φ.Realize default (Fin.snoc x (funMap (witnessSymbol φ) x)) := by
    apply (witnessSemantics φ N).mp _ x hx
    apply (e.map_sentence _).mp
    apply (witnessSemantics φ M).mpr
    intro y hy
    exact Classical.epsilon_spec (p := fun a => φ.Realize default (Fin.snoc y a))
      (BoundedFormula.realize_ex.mp hy)
  let H := Substructure.closure (L.sum L.skolem₁) (Set.range t)
  have he : ((incL L).substructureReduct H).IsElementary := by
    apply Substructure.isElementary_of_exists
    intro n φ x a ha
    refine ⟨⟨funMap (witnessSymbol φ) (Subtype.val ∘ x),
      H.fun_mem _ _ (fun i => (x i).property)⟩, ?_⟩
    exact hw n φ _ (BoundedFormula.realize_ex.mpr ⟨a, ha⟩)
  let E : L.ElementarySubstructure N := ⟨_,he⟩
  have : Nonempty E := by
    obtain ⟨b⟩ := (inferInstance : Nonempty J)
    exact ⟨⟨t b, Substructure.subset_closure (Set.mem_range_self b)⟩⟩
  have : E ⊨ T := (E.subtype.theory_model_iff T).mpr hN
  have : Infinite H := infiniteOfComplete hT P E
  have hsize := hullSize (K := L.sum L.skolem₁) (Set.range t)
  refine ⟨hN, ?_, hw, he, hsize, ?_, ?_⟩
  · intro n x y hx hy φ
    obtain ⟨a, ha, hφ⟩ := sampleFormula hb hy ((incL L).onFormula φ)
    rw [LHom.realize_onFormula, LHom.realize_onFormula] at hφ
    exact hφ.trans ((f.map_formula φ (s ∘ a)).trans (originalTypes hs ha hx φ))
  · intro ht
    have hr := mk_range_eq_of_injective ht
    rw [lift_id'.{j, max u v w}, lift_umax.{j, max u v w}] at hr
    rw [hsize, hr, max_eq_right (aleph0_le_lift.mpr (aleph0_le_mk _))]
  · intro ht
    rw [hsize, max_eq_left]
    apply le_aleph0_iff_set_countable.mpr
    apply Set.Subsingleton.countable
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
    exact ht a b

end JointFoundations.FND03
