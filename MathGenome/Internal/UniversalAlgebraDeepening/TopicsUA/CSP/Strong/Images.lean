import Batteries.Tactic.OpenPrivate
import Mathlib.Data.Fintype.EquivFin
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Strong.Images
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Strong.SingleStepImage
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.ChainIntersection

import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.SingleStepImage
/-! Surjective images of strong chains and multiple dividing steps (SA03). -/

namespace TopicsUA.CSP.Strong

open UniversalAlgebra
open OperationIdentitiesSpec (signature)
open private strongIn_appendWeakStep from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.ChainIntersection

universe u v

variable {n : ℕ} {A : Type u} {A' : Type v} [Finite A] [Finite A']
    {M : Algebra (signature n) A} {N : Algebra (signature n) A'}

private theorem appendImageStep (imageStep : SingleStepImageSpec.singleStepImage.{u, v})
    (f : Hom M N) (hf : Function.Surjective f) {B C : Set A} {D' : Set A'}
    {T : StepType M} (ht : StepType.IsChainType T) (hB : IsStrong M () B)
    (hs : IsStep () T C B) (hc : IsStrongIn N () (f '' B) D') :
    IsStrongIn N () (f '' C) D' := by
  have hsingle : ∀ t, T ≠ .multiple t := by
    intro t he
    subst T
    exact ht
  rcases imageStep f hf hsingle hB hs with he | hS | ⟨hT, _⟩
  · simpa only [he] using hc
  · exact strongIn_appendWeakStep (T := .S) hc trivial (Or.inr hS)
  · cases T with
    | BA => exact strongIn_appendWeakStep (T := .BA) hc trivial (Or.inr hT)
    | C => exact strongIn_appendWeakStep (T := .C) hc trivial (Or.inr hT)
    | S => exact strongIn_appendWeakStep (T := .S) hc trivial (Or.inr hT)
    | D σ =>
      rcases hT with ⟨τ, hτ⟩
      exact strongIn_appendWeakStep (T := .D τ) hc trivial (Or.inr hτ)
    | L σ => exact ht.elim
    | PC σ => exact ht.elim
    | multiple t => exact ht.elim

theorem strong_chain_image_conditional.{a, b}
    (imageStep : SingleStepImageSpec.singleStepImage.{a, b}) :
    ImagesSpec.strongChainImage.{a, b} := by
  intro n A A' _ _ M N f hf B C hB hCB
  obtain ⟨c⟩ := hCB
  have top : IsNonemptySubalgebra M B := c.first ▸ c.subalgebra 0
  have hN := IsStrongAmbient.of_surjective c.ambient f hf
  have h (j : Fin (c.length + 1)) :
      IsStrong M () (c.domain j) ∧ IsStrongIn N () (f '' c.domain j) (f '' B) := by
    induction j using Fin.induction with
    | zero =>
      rw [c.first]
      exact ⟨hB, IsStrongIn.refl hN ⟨f.isSubuniverse_image top.1, top.2.image f⟩⟩
    | succ j ih =>
      exact ⟨strongIn_appendWeakStep ih.1 (c.chainType j) (Or.inr (c.step j)),
        appendImageStep imageStep f hf (c.chainType j) ih.1 (c.step j) ih.2⟩
  change IsStrongIn N () (f '' C) (f '' B)
  rw [← c.last]
  exact (h (Fin.last c.length)).2

private def dividingLabel (t : DividingType) (σ : Congruence M) : StepType M :=
  match t with
  | .D => .D σ
  | .L => .L σ
  | .PC => .PC σ

private theorem dividingLabel_step {t : DividingType} {σ : Congruence M} {U B : Set A} :
    IsStep () (dividingLabel t σ) U B ↔ IsDividingStep () t σ U B := by
  cases t <;> rfl

private theorem imageDividingStep (imageStep : SingleStepImageSpec.singleStepImage.{u, v})
    (f : Hom M N) (hf : Function.Surjective f) {t : DividingType} {σ : Congruence M}
    {U B : Set A} (hB : IsStrong M () B)
    (hFree : ∀ hB' : IsSubuniverse N (f '' B), IsSFree () hB')
    (hU : IsDividingStep () t σ U B) (hne : f '' U ≠ f '' B) :
    (∃ τ : Congruence N, IsDividingStep () t τ (f '' U) (f '' B)) ∧
      (∀ x y : B, f.ker x.val y.val → σ x.val y.val) := by
  have hsingle : ∀ s, dividingLabel t σ ≠ .multiple s := by
    intro s
    cases t <;> simp [dividingLabel]
  rcases imageStep f hf hsingle hB (dividingLabel_step.mpr hU) with he | hS | ⟨hT, hk⟩
  · exact (hne he).elim
  · obtain ⟨_, hproper, hB', G, hG, hsim⟩ := hS
    exact (hFree hB' G (lt_of_le_of_lt hG hproper.2) hsim).elim
  · refine ⟨?_, hk σ ?_⟩
    · cases t <;> exact hT
    · cases t <;> rfl

omit [Finite A'] in
private theorem mem_dividingClass_of_ker {f : Hom M N} {t : DividingType}
    {σ : Congruence M} {B U : Set A} (hU : IsDividingStep () t σ U B)
    (hk : ∀ x y : B, f.ker x.val y.val → σ x.val y.val)
    {x : A} (hx : x ∈ B) (hfx : f x ∈ f '' U) : x ∈ U := by
  obtain ⟨q, hq⟩ := hU.2.2.2
  obtain ⟨y, hy, hyx⟩ := hfx
  rw [hq] at hy ⊢
  refine ⟨hx, ?_⟩
  change σ.quotientMap x = q
  exact ((σ.quotientMap_eq_iff y x).mpr (hk ⟨y, hy.1⟩ ⟨x, hx⟩ hyx)).symm.trans hy.2

/-- Keep only the indices that still specify a proper step as the parent shrinks. -/
private theorem imageOfDividingIntersection
    (imageStep : SingleStepImageSpec.singleStepImage.{u, v})
    (f : Hom M N) (hf : Function.Surjective f) {t : DividingType}
    {C : Set A} (hC : IsNonemptySubalgebra M C) {I : Type}
    (σ : I → Congruence M) (s : Finset I) {B : Set A} (U : I → Set A)
    (hB : IsStrong M () B)
    (hFree : ∀ hB' : IsSubuniverse N (f '' B), IsSFree () hB')
    (hU : ∀ i ∈ s, IsDividingStep () t (σ i) (U i) B)
    (hCap : C = B ∩ {x | ∀ i ∈ s, x ∈ U i}) :
    IsWeakStep (M := N) () (.multiple t) (f '' C) (f '' B) := by
  classical
  induction s using Finset.strongInductionOn generalizing B U
  rename_i s ih
  have hCB : C ⊆ B := hCap ▸ Set.inter_subset_left
  have hCU (j : I) (hj : j ∈ s) : C ⊆ U j := fun x hx => (hCap ▸ hx).2 j hj
  have hM : IsStrongAmbient M () := by
    obtain ⟨c⟩ := hB
    exact c.ambient
  have hN := IsStrongAmbient.of_surjective hM f hf
  have hBc : IsNonemptySubalgebra M B := by
    obtain ⟨c⟩ := hB
    exact c.last ▸ c.subalgebra (Fin.last c.length)
  by_cases hEq : f '' C = f '' B
  · exact Or.inl ⟨hEq, hN, f.isSubuniverse_image hBc.1, hBc.2.image f⟩
  by_cases hFull : ∃ i ∈ s, f '' U i = f '' B
  · obtain ⟨i, hi, hImage⟩ := hFull
    have hUiD : IsStep () (.D (σ i)) (U i) B := by
      have h := hU i hi
      exact ⟨h.1, h.1.2.1, h.2.2⟩
    have hUi : IsStrong M () (U i) :=
      strongIn_appendWeakStep (T := .D (σ i)) hB trivial (Or.inr hUiD)
    let V (j : I) := U j ∩ U i
    let r := (s.erase i).filter (fun j => V j ≠ U i)
    have hrs : r ⊂ s :=
      Finset.ssubset_of_subset_of_ssubset (Finset.filter_subset _ _) (Finset.erase_ssubset hi)
    have hVr (j : I) (hj : j ∈ r) : IsDividingStep () t (σ j) (V j) (U i) := by
      obtain ⟨hj', hne⟩ := Finset.mem_filter.mp hj
      have hjs := (Finset.mem_erase.mp hj').2
      have hnonempty : (V j).Nonempty :=
        hC.2.mono (Set.subset_inter (hCU j hjs) (hCU i hi))
      have hs := restrictStrongStep hB hUi (dividingLabel_step.mpr (hU j hjs))
      rcases hs with hEmpty | ⟨he, _, _⟩ | hStep
      · exact (hnonempty.ne_empty hEmpty).elim
      · exact (hne (he.trans (Set.inter_eq_right.mpr hUiD.properSubalgebra.2.le))).elim
      · rw [Set.inter_eq_right.mpr hUiD.properSubalgebra.2.le] at hStep
        exact dividingLabel_step.mp hStep
    have hCap' : C = U i ∩ {x | ∀ j ∈ r, x ∈ V j} := by
      ext x
      constructor
      · intro hx
        refine ⟨hCU i hi hx, fun j hj => ⟨?_, hCU i hi hx⟩⟩
        exact hCU j (hrs.le hj) hx
      · intro hx
        rw [hCap]
        refine ⟨hUiD.properSubalgebra.2.le hx.1, fun j hj => ?_⟩
        by_cases hji : j = i
        · exact hji ▸ hx.1
        by_cases he : V j = U i
        · exact ((he.symm ▸ hx.1 : x ∈ V j)).1
        · exact (hx.2 j (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hji, hj⟩, he⟩)).1
    have hFree' : ∀ hU' : IsSubuniverse N (f '' U i), IsSFree () hU' := by
      rwa [hImage]
    simpa only [hImage] using ih r hrs V hUi hFree' hVr hCap'
  · have hSteps (i : s) :
        (∃ τ : Congruence N, IsDividingStep () t τ (f '' U i.val) (f '' B)) ∧
          (∀ x y : B, f.ker x.val y.val → σ i.val x.val y.val) :=
      imageDividingStep imageStep f hf hB hFree (hU i.val i.property)
        (fun he => hFull ⟨i.val, i.property, he⟩)
    let e := s.equivFin.symm
    choose τ hτ using fun j => (hSteps (e j)).1
    refine Or.inr ⟨hN, f.isSubuniverse_image hBc.1,
      ⟨⟨f.isSubuniverse_image hC.1, hC.2.image f⟩,
        lt_of_le_of_ne (Set.image_mono hCB) hEq⟩,
      s.card, τ, (fun j => f '' U (e j).val), hτ, ?_⟩
    ext y
    simp only [Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hCB hx, rfl⟩, fun j => ⟨x, hCU _ (e j).property hx, rfl⟩⟩
    · rintro ⟨⟨x, hx, rfl⟩, hAll⟩
      refine ⟨x, ?_, rfl⟩
      rw [hCap]
      refine ⟨hx, fun i hi => ?_⟩
      obtain ⟨j, hj⟩ := e.surjective ⟨i, hi⟩
      have hfx := hAll j
      rw [hj] at hfx
      exact mem_dividingClass_of_ker (hU i hi) (hSteps ⟨i, hi⟩).2 hx hfx

theorem multiple_step_image_conditional.{a, b}
    (imageStep : SingleStepImageSpec.singleStepImage.{a, b}) :
    ImagesSpec.multipleStepImage.{a, b} := by
  classical
  intro n A A' _ _ M N f hf B C t hB hFree hStep
  rcases hStep with ⟨rfl, hM, hBc⟩ | ⟨_, _, hC, k, σ, U, hU, hCap⟩
  · exact Or.inl ⟨rfl, IsStrongAmbient.of_surjective hM f hf,
      f.isSubuniverse_image hBc.1, hBc.2.image f⟩
  apply imageOfDividingIntersection imageStep f hf hC.1 σ Finset.univ U hB hFree
  · exact fun i _ => hU i
  · rw [hCap]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Finset.mem_univ, true_implies]

end TopicsUA.CSP.Strong

universe v8_closure_a2471c35a6007976_u0 v8_closure_a2471c35a6007976_u1
theorem _root_.«TopicsUA».«CSP».«Strong».«multiple_step_image» : _root_.«TopicsUA».«CSP».«Strong».«ImagesSpec».«multipleStepImage».{v8_closure_a2471c35a6007976_u0, v8_closure_a2471c35a6007976_u1} :=
  @_root_.«TopicsUA».«CSP».«Strong».«multiple_step_image_conditional».{v8_closure_a2471c35a6007976_u0, v8_closure_a2471c35a6007976_u1} (@_root_.«TopicsUA».«CSP».«Strong».«single_step_image».{v8_closure_a2471c35a6007976_u0, v8_closure_a2471c35a6007976_u1})
theorem _root_.«TopicsUA».«CSP».«Strong».«strong_chain_image» : _root_.«TopicsUA».«CSP».«Strong».«ImagesSpec».«strongChainImage».{v8_closure_a2471c35a6007976_u0, v8_closure_a2471c35a6007976_u1} :=
  @_root_.«TopicsUA».«CSP».«Strong».«strong_chain_image_conditional».{v8_closure_a2471c35a6007976_u0, v8_closure_a2471c35a6007976_u1} (@_root_.«TopicsUA».«CSP».«Strong».«single_step_image».{v8_closure_a2471c35a6007976_u0, v8_closure_a2471c35a6007976_u1})
