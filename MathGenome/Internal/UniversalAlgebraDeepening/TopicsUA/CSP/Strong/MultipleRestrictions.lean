import Mathlib.Data.Fintype.EquivFin
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Strong.MultipleRestrictions
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.Images
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.SurjectivePreimages

import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.ChainCongruenceSaturation
/-! Multiple restrictions and their coordinate projections (SA14). -/

namespace TopicsUA.CSP.Strong

open UniversalAlgebra
open OperationIdentitiesSpec (signature)
open SurjectivePreimagesSpec (relationRestriction)

section MultipleStep

universe u

variable {n : ℕ} {A : Type u} [Finite A] {M : Algebra (signature n) A}

private theorem multipleStep_witnesses {B C : Set A} {t : DividingType}
    (h : IsWeakStep (M := M) () (.multiple t) C B) :
    ∃ (k : ℕ) (σ : Fin k → Congruence M) (U : Fin k → Set A),
      (∀ j, IsDividingStep () t (σ j) (U j) B) ∧ C = B ∩ ⋂ j, U j := by
  rcases h with ⟨rfl, _, _⟩ | h
  · exact ⟨0, Fin.elim0, Fin.elim0, (fun j => Fin.elim0 j), by simp⟩
  · exact h.2.2.2

private theorem restrictDividingStep {B C D : Set A} {t : DividingType} {σ : Congruence M}
    (hB : IsStrong M () B) (hD : IsStrong M () D) (hs : IsDividingStep () t σ C B)
    (hne : (C ∩ D).Nonempty) :
    C ∩ D = B ∩ D ∨ IsDividingStep () t σ (C ∩ D) (B ∩ D) := by
  have extract {T : StepType M}
      (h : IsStep () T (C ∩ D) (B ∩ D) → IsDividingStep () t σ (C ∩ D) (B ∩ D))
      (hs' : IsStep () T C B) :
      C ∩ D = B ∩ D ∨ IsDividingStep () t σ (C ∩ D) (B ∩ D) := by
    rcases restrictStrongStep hB hD hs' with he | hw
    · exact (hne.ne_empty he).elim
    · exact hw.elim (fun he => Or.inl he.1) (fun hstep => Or.inr (h hstep))
  cases t with
  | D => exact extract (T := .D σ) id hs
  | L => exact extract (T := .L σ) id hs
  | PC => exact extract (T := .PC σ) id hs

private def HasDividingSteps {B C : Set A} (t : DividingType) (c : Chain M () C B) : Prop :=
  ∀ j : Fin c.length, ∃ σ : Congruence M, c.label j = .D σ ∧
    IsDividingStep () t σ (c.domain j.succ) (c.domain j.castSucc)

private theorem appendDividingStep {B H L : Set A} {t : DividingType} {σ : Congruence M}
    (c : Chain M () H B) (hc : HasDividingSteps t c) (hs : IsDividingStep () t σ L H) :
    ∃ d : Chain M () L B, HasDividingSteps t d := by
  let domain : Fin (c.length + 2) → Set A := Fin.snoc c.domain L
  let label : Fin (c.length + 1) → StepType M := Fin.snoc c.label (.D σ)
  have hlabel (j) : ∃ τ : Congruence M, label j = .D τ ∧
      IsDividingStep () t τ (domain j.succ) (domain j.castSucc) := by
    refine Fin.lastCases ?_ (fun j => ?_) j
    · change ∃ τ : Congruence M, label (Fin.last c.length) = .D τ ∧
        IsDividingStep () t τ (domain (Fin.last (c.length + 1)))
          (domain (Fin.last c.length).castSucc)
      exact ⟨σ, Fin.snoc_last _ _, by
        simpa only [domain, Fin.snoc_last, Fin.snoc_castSucc, c.last] using hs⟩
    · simpa only [label, domain, ← Fin.castSucc_succ, Fin.snoc_castSucc] using hc j
  have hL : StepsSpec.nonemptySubalgebra M L := hs.properSubalgebra.1
  refine ⟨{
    ambient := c.ambient
    length := c.length + 1
    domain := domain
    first := (Fin.snoc_castSucc _ _ 0).trans c.first
    last := Fin.snoc_last _ _
    subalgebra := fun j => Fin.lastCases
      (by simpa only [domain, Fin.snoc_last] using hL)
      (fun k => by simpa only [domain, Fin.snoc_castSucc] using c.subalgebra k) j
    label := label
    chainType := fun j => ?_
    step := fun j => ?_ }, hlabel⟩
  · obtain ⟨τ, hτ, _⟩ := hlabel j
    rw [hτ]
    trivial
  · obtain ⟨τ, hτ, hstep⟩ := hlabel j
    change IsStep () (label j) (domain j.succ) (domain j.castSucc)
    rw [hτ]
    exact (show IsDividingStep () .D τ _ _ from ⟨hstep.1, hstep.1.2.1, hstep.2.2⟩)

theorem multiple_step_chain_conditional.{a}
    (_ : ChainCongruenceSaturationSpec.dividingStepSaturation.{a})
    (_ : ChainCongruenceSaturationSpec.strongChainSaturation.{a}) :
    MultipleRestrictionsSpec.multipleStepChain.{a} := by
  classical
  intro n A _ M B C t hB hC
  obtain ⟨k, σ, U, hs, hCU⟩ := multipleStep_witnesses hC
  have hCne : C.Nonempty := by
    rcases hC with ⟨rfl, _, h⟩ | h
    · exact h.2
    · exact h.2.2.1.1.2
  let H (J : Finset (Fin k)) : Set A := {x | x ∈ B ∧ ∀ j ∈ J, x ∈ U j}
  have hCH (J) : C ⊆ H J := by
    intro x hx
    rw [hCU] at hx
    exact ⟨hx.1, fun j _ => Set.mem_iInter.mp hx.2 j⟩
  have hchain (J) : ∃ c : Chain M () (H J) B, HasDividingSteps t c := by
    induction J using Finset.induction_on with
    | empty =>
      have he : H ∅ = B := by ext x; simp [H]
      rw [he]
      have b := hB.some
      have hBsub := b.last ▸ b.subalgebra (Fin.last b.length)
      exact ⟨{
        ambient := b.ambient
        length := 0
        domain := fun _ => B
        first := rfl
        last := rfl
        subalgebra := fun _ => hBsub
        label := Fin.elim0
        chainType := fun j => Fin.elim0 j
        step := fun j => Fin.elim0 j }, fun j => Fin.elim0 j⟩
    | insert j J _ ih =>
      obtain ⟨c, hc⟩ := ih
      have hH : IsStrong M () (H J) := IsStrongIn.trans ⟨c⟩ hB
      have hnew : H (insert j J) = U j ∩ H J := by
        ext x
        simp [H, and_left_comm, and_assoc]
      have hparent : B ∩ H J = H J := Set.inter_eq_right.mpr (fun _ hx => hx.1)
      have hne : (U j ∩ H J).Nonempty := hnew ▸ hCne.mono (hCH (insert j J))
      have hr := restrictDividingStep hB hH (hs j) hne
      rw [← hnew, hparent] at hr
      rcases hr with he | hstep
      · rw [he]
        exact ⟨c, hc⟩
      · exact appendDividingStep c hc hstep
  have he : H Finset.univ = C := by
    rw [hCU]
    ext x
    simp [H]
  rw [← he]
  exact hchain Finset.univ

end MultipleStep

section Subdirect

private theorem relationRestriction_mono {I : Type*} {X : I → Type*}
    {R : Set (∀ j, X j)} {B C : ∀ j, Set (X j)} (h : ∀ j, C j ⊆ B j) :
    relationRestriction (R := R) C ⊆ relationRestriction B :=
  fun _ hx j => h j (hx j)

theorem relation_strong_chains_conditional.{a, b}
    (_ : ChainCongruenceSaturationSpec.dividingStepSaturation.{a})
    (_ : ChainCongruenceSaturationSpec.strongChainSaturation.{a}) :
    MultipleRestrictionsSpec.relationStrongChains.{a, b} := by
  intro I X n P R _ _ hR B C hn hsur hB hC hBne hCne
  have hBs := isStrong_relationRestriction hR B hn hsur hB hBne
  have hCs := isStrong_relationRestriction hR C hn hsur
    (fun j => IsStrongIn.trans (hC j) (hB j)) hCne
  have he : relationRestriction C ∩ relationRestriction B = relationRestriction (R := R) C :=
    Set.inter_eq_left.mpr (relationRestriction_mono fun j => IsStrongIn.subset (hC j))
  have hCB := (strongIntersection hCs hBs (he.symm ▸ hCne)).2
  rw [he] at hCB
  exact ⟨hCB, fun j => strong_chain_image (relationProjection hR j) (hsur j) hBs hCB⟩

theorem relation_multiple_steps_conditional.{a, b}
    (_ : ChainCongruenceSaturationSpec.dividingStepSaturation.{a})
    (_ : ChainCongruenceSaturationSpec.strongChainSaturation.{a}) :
    MultipleRestrictionsSpec.relationMultipleSteps.{a, b} := by
  classical
  intro I X n P R _ _ hR B C t hn hsur hB hC hBne hCne
  let D : Set R := relationRestriction B
  let E : Set R := relationRestriction C
  have hDs : IsStrong hR.algebra () D := isStrong_relationRestriction hR B hn hsur hB hBne
  have d := hDs.some
  have hDsub : IsNonemptySubalgebra hR.algebra D :=
    d.last ▸ d.subalgebra (Fin.last d.length)
  have hE : IsWeakStep (M := hR.algebra) () (.multiple t) E D := by
    by_cases he : E = D
    · exact Or.inl ⟨he, d.ambient, hDsub⟩
    choose k σ U hstep hCeq using fun j => multipleStep_witnesses (hC j)
    have hCsub (j : I) : C j ⊆ B j := by
      rw [hCeq j]
      exact Set.inter_subset_left
    have hED : E ⊆ D := relationRestriction_mono hCsub
    let W (p : Σ j, Fin (k j)) : Set R := (relationProjection hR p.1 ⁻¹' U p.1 p.2) ∩ D
    have hEW (p : Σ j, Fin (k j)) : E ⊆ W p := by
      intro x hx
      have hxj : x.val p.1 ∈ C p.1 := hx p.1
      rw [hCeq p.1] at hxj
      exact ⟨Set.mem_iInter.mp hxj.2 p.2, hED hx⟩
    -- Keep the pulled-back blocks that properly restrict the parent.
    let K := {p : Σ j, Fin (k j) // W p ≠ D}
    let τ (p : K) : Congruence hR.algebra :=
      Congruence.comap (relationProjection hR p.val.1) (σ p.val.1 p.val.2)
    have hW (p : K) : IsDividingStep () t (τ p) (W p.val) D := by
      let f := relationProjection hR p.val.1
      have hp := IsStrong.preimage f (hsur p.val.1) d.ambient (hB p.val.1)
      have hs := (hstep p.val.1 p.val.2).preimage f (hsur p.val.1) d.ambient
      have hparent : f ⁻¹' B p.val.1 ∩ D = D :=
        Set.inter_eq_right.mpr (fun x hx => hx p.val.1)
      have hr := restrictDividingStep hp hDs hs (hCne.mono (hEW p.val))
      rw [hparent] at hr
      exact hr.resolve_left p.property
    let _ := Fintype.ofFinite K
    let e := (Fintype.equivFin K).symm
    have hCap : E = D ∩ ⋂ q, W (e q).val := by
      ext x
      refine ⟨fun hx => ⟨hED hx, Set.mem_iInter.mpr (fun q => hEW (e q).val hx)⟩, ?_⟩
      intro hx j
      rw [hCeq j]
      refine ⟨hx.1 j, Set.mem_iInter.mpr (fun l => ?_)⟩
      by_cases hl : W ⟨j, l⟩ = D
      · have hw : x ∈ W ⟨j, l⟩ := hl.symm ▸ hx.1
        exact hw.1
      · have hw := Set.mem_iInter.mp hx.2 (e.symm ⟨⟨j, l⟩, hl⟩)
        rw [e.apply_symm_apply] at hw
        exact hw.1
    have hEsub : IsSubuniverse hR.algebra E := by
      rw [hCap]
      intro op x hx
      exact ⟨hDsub.1 op x (fun l => (hx l).1), Set.mem_iInter.mpr fun q =>
        (hW (e q)).properSubalgebra.1.1 op x (fun l => Set.mem_iInter.mp (hx l).2 q)⟩
    exact Or.inr ⟨d.ambient, hDsub.1, ⟨⟨hEsub, hCne⟩, Set.ssubset_iff_subset_ne.mpr ⟨hED, he⟩⟩,
      _, τ ∘ e, (fun q => W (e q).val), (fun q => hW (e q)), hCap⟩
  exact ⟨hE, fun j hfree => multiple_step_image (relationProjection hR j) (hsur j) hDs hfree hE⟩

end Subdirect

theorem saturate_strong_chain_conditional.{u}
    (_ : ChainCongruenceSaturationSpec.dividingStepSaturation.{u})
    (h : ChainCongruenceSaturationSpec.strongChainSaturation.{u}) :
    MultipleRestrictionsSpec.strongChainSaturation.{u} := h

theorem saturate_dividing_step_conditional.{u}
    (h : ChainCongruenceSaturationSpec.dividingStepSaturation.{u})
    (_ : ChainCongruenceSaturationSpec.strongChainSaturation.{u}) :
    MultipleRestrictionsSpec.dividingStepSaturation.{u} := h

end TopicsUA.CSP.Strong

universe v8_closure_aebf6c713d31144f_u0 v8_closure_aebf6c713d31144f_u1
theorem _root_.«TopicsUA».«CSP».«Strong».«multiple_step_chain» : _root_.«TopicsUA».«CSP».«Strong».«MultipleRestrictionsSpec».«multipleStepChain».{v8_closure_aebf6c713d31144f_u0} :=
  @_root_.«TopicsUA».«CSP».«Strong».«multiple_step_chain_conditional».{v8_closure_aebf6c713d31144f_u0} (@_root_.«TopicsUA».«CSP».«Strong».«dividing_step_saturation».{v8_closure_aebf6c713d31144f_u0}) (@_root_.«TopicsUA».«CSP».«Strong».«strong_chain_saturation».{v8_closure_aebf6c713d31144f_u0})
theorem _root_.«TopicsUA».«CSP».«Strong».«relation_multiple_steps» : _root_.«TopicsUA».«CSP».«Strong».«MultipleRestrictionsSpec».«relationMultipleSteps».{v8_closure_aebf6c713d31144f_u0, v8_closure_aebf6c713d31144f_u1} :=
  @_root_.«TopicsUA».«CSP».«Strong».«relation_multiple_steps_conditional».{v8_closure_aebf6c713d31144f_u0, v8_closure_aebf6c713d31144f_u1} (@_root_.«TopicsUA».«CSP».«Strong».«dividing_step_saturation».{v8_closure_aebf6c713d31144f_u0}) (@_root_.«TopicsUA».«CSP».«Strong».«strong_chain_saturation».{v8_closure_aebf6c713d31144f_u0})
theorem _root_.«TopicsUA».«CSP».«Strong».«relation_strong_chains» : _root_.«TopicsUA».«CSP».«Strong».«MultipleRestrictionsSpec».«relationStrongChains».{v8_closure_aebf6c713d31144f_u0, v8_closure_aebf6c713d31144f_u1} :=
  @_root_.«TopicsUA».«CSP».«Strong».«relation_strong_chains_conditional».{v8_closure_aebf6c713d31144f_u0, v8_closure_aebf6c713d31144f_u1} (@_root_.«TopicsUA».«CSP».«Strong».«dividing_step_saturation».{v8_closure_aebf6c713d31144f_u0}) (@_root_.«TopicsUA».«CSP».«Strong».«strong_chain_saturation».{v8_closure_aebf6c713d31144f_u0})
theorem _root_.«TopicsUA».«CSP».«Strong».«saturate_dividing_step» : _root_.«TopicsUA».«CSP».«Strong».«MultipleRestrictionsSpec».«dividingStepSaturation».{v8_closure_aebf6c713d31144f_u0} :=
  @_root_.«TopicsUA».«CSP».«Strong».«saturate_dividing_step_conditional».{v8_closure_aebf6c713d31144f_u0} (@_root_.«TopicsUA».«CSP».«Strong».«dividing_step_saturation».{v8_closure_aebf6c713d31144f_u0}) (@_root_.«TopicsUA».«CSP».«Strong».«strong_chain_saturation».{v8_closure_aebf6c713d31144f_u0})
theorem _root_.«TopicsUA».«CSP».«Strong».«saturate_strong_chain» : _root_.«TopicsUA».«CSP».«Strong».«MultipleRestrictionsSpec».«strongChainSaturation».{v8_closure_aebf6c713d31144f_u0} :=
  @_root_.«TopicsUA».«CSP».«Strong».«saturate_strong_chain_conditional».{v8_closure_aebf6c713d31144f_u0} (@_root_.«TopicsUA».«CSP».«Strong».«dividing_step_saturation».{v8_closure_aebf6c713d31144f_u0}) (@_root_.«TopicsUA».«CSP».«Strong».«strong_chain_saturation».{v8_closure_aebf6c713d31144f_u0})
