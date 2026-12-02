import Batteries.Tactic.OpenPrivate
import Mathlib.Data.Set.Card
import Mathlib.Order.Minimal
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Strong.MultipleRestrictions
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Strong.SeparatorMeet
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.MinimalObstructions

import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.MultipleRestrictions
/-! The separation by the full meet in SA09, conditional on SA14. -/

namespace TopicsUA.CSP.Strong

open UniversalAlgebra
open OperationIdentitiesSpec (signature)
open MinimalObstructionsSpec (individual)
open SeparatorMeetSpec (separatorCongruence)

open private strongIn_appendWeakStep bottom_subset_domain chainPrefix from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.ChainIntersection

universe u

variable {n : ℕ} {A : Type u} [Finite A] {M : Algebra (signature n) A}

omit [Finite A] in
private theorem separatorCongruence_antitone (t : DividingType) {B E : Set A}
    (h : B ⊆ E) : separatorCongruence (M := M) t B ≤ separatorCongruence t E := by
  apply le_sInf
  rintro σ ⟨ht, hE⟩
  exact sInf_le ⟨ht, fun p hp => hE ⟨h hp.1, h hp.2⟩⟩

private theorem separatorCongruence_le {B C : Set A} {t : DividingType} {σ : Congruence M}
    (h : IsDividingStep () t σ C B) : separatorCongruence t B ≤ σ :=
  sInf_le ⟨h.2.1, h.1.2.2.1⟩

omit [Finite A] in
private theorem saturation_mono {B C : Set A} {α σ : Congruence M}
    (hα : α ≤ σ) (hB : B ⊆ C) : saturation α B ⊆ saturation σ C := by
  intro x hx
  obtain ⟨y, hy, hyx⟩ := (mem_saturation_iff α B x).mp hx
  exact (mem_saturation_iff σ C x).mpr ⟨y, hB hy, hα hyx⟩

private theorem saturation_strong (sat : MultipleRestrictionsSpec.strongChainSaturation.{u})
    (σ : Congruence M) {B : Set A} (hB : IsStrong M () B) :
    IsStrong M () (saturation σ B) := by
  obtain ⟨b⟩ := hB
  have hA : IsStrong M () (Set.univ : Set A) :=
    IsStrongIn.refl b.ambient (b.first ▸ b.subalgebra 0)
  obtain ⟨c, _⟩ := sat σ hA b
  have hu : saturation σ (Set.univ : Set A) = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    exact (mem_saturation_iff σ Set.univ x).mpr ⟨x, Set.mem_univ _, σ.toSetoid.refl' x⟩
  change Chain M () (saturation σ B) (saturation σ Set.univ) at c
  rw [hu] at c
  exact ⟨c⟩

omit [Finite A] in
private theorem dividingClass_saturation_inter {B C : Set A} {σ : Congruence M}
    (h : IsDividingClass σ C B) : saturation σ C ∩ B = C := by
  obtain ⟨q, rfl⟩ := h
  ext x
  constructor
  · rintro ⟨hx, hxB⟩
    obtain ⟨y, hy, hyx⟩ := (mem_saturation_iff σ _ x).mp hx
    have hxy := (σ.quotientMap_eq_iff y x).mpr hyx
    exact ⟨hxB, hxy.symm.trans hy.2⟩
  · intro hx
    exact ⟨(mem_saturation_iff σ _ x).mpr ⟨x, hx, σ.toSetoid.refl' x⟩, hx.1⟩

private theorem dividingStep_multiple {B C : Set A} {t : DividingType} {σ : Congruence M}
    (h : IsDividingStep () t σ C B) (hB : IsSubuniverse M B) :
    IsMultipleStep (M := M) () t C B := by
  refine ⟨h.1.1, hB, h.properSubalgebra, 1, fun _ => σ, fun _ => C, fun _ => h, ?_⟩
  ext x
  constructor
  · intro hx
    exact ⟨h.properSubalgebra.2.le hx, Set.mem_iInter.mpr (fun _ => hx)⟩
  · exact fun hx => Set.mem_iInter.mp hx.2 0

/-- An individual label specifies a dividing type allowed by the multiple restriction. -/
private def recordsType (t : DividingType) : StepType M → Prop
  | .L _ => t ≠ .PC
  | .PC _ => t ≠ .L
  | _ => False

private theorem recordDividingType {B C : Set A} {t : DividingType} {σ : Congruence M}
    (h : IsDividingStep () t σ C B) :
    ∃ T : StepType M, individual T ∧ IsStep () T C B ∧ recordsType t T := by
  cases t with
  | D =>
    rcases isLinear_or_isPolynomialType h.1.2.1 with hL | hPC
    · exact ⟨.L σ, trivial, ⟨h.1, hL, h.2.2⟩, by simp [recordsType]⟩
    · exact ⟨.PC σ, trivial, ⟨h.1, hPC, h.2.2⟩, by simp [recordsType]⟩
  | L => exact ⟨.L σ, trivial, h, by simp [recordsType]⟩
  | PC => exact ⟨.PC σ, trivial, h, by simp [recordsType]⟩

private theorem recordChainType {B C : Set A} {T : StepType M}
    (ht : StepsSpec.isChainType T) (h : IsStep () T C B) :
    ∃ V : StepType M, individual V ∧ IsStep () V C B := by
  cases T with
  | BA => exact ⟨.BA, trivial, h⟩
  | C => exact ⟨.C, trivial, h⟩
  | S => exact ⟨.S, trivial, h⟩
  | D σ =>
    obtain ⟨V, hv, hs, _⟩ := recordDividingType (t := .D) (σ := σ) h
    exact ⟨V, hv, hs⟩
  | L | PC | multiple => exact False.elim ht

private theorem dividingStep_of_recordsType {B C : Set A} {t : DividingType} {T : StepType M}
    (ht : recordsType t T) (h : IsStep () T C B) :
    ∃ σ : Congruence M, IsDividingStep () t σ C B := by
  cases T with
  | L σ =>
    cases t with
    | D => exact ⟨σ, h.1, h.1.2.1, h.2.2⟩
    | L => exact ⟨σ, h⟩
    | PC => exact False.elim (ht rfl)
  | PC σ =>
    cases t with
    | D => exact ⟨σ, h.1, h.1.2.1, h.2.2⟩
    | L => exact False.elim (ht rfl)
    | PC => exact ⟨σ, h⟩
  | BA | C | S | D | multiple => exact False.elim ht

/-- A smallest incompatible subfamily contains the distinguished restriction
and at least one of the other restrictions. SA07 then identifies its type. -/
private theorem recordsType_of_incompatible {I : Type} [Finite I] {P : Set A}
    (i₀ : I) (X : I → Set A) (T : I → StepType M) (t : DividingType)
    (hP : IsStrong M () P) (hind : ∀ i, individual (T i))
    (hstep : ∀ i, IsWeakStep () (T i) (X i) P)
    (hne : ∀ i, ∃ x ∈ P, x ∈ X i)
    (hempty : ¬∃ x ∈ P, ∀ i, x ∈ X i)
    (hothers : ∃ x ∈ P, ∀ i, i ≠ i₀ → x ∈ X i)
    (ht : ∀ i, i ≠ i₀ → recordsType t (T i)) :
    recordsType t (T i₀) := by
  classical
  let _ := Fintype.ofFinite I
  let incompatible (J : Finset I) := ¬∃ x ∈ P, ∀ i ∈ J, x ∈ X i
  obtain ⟨J, hJ⟩ := exists_minimalFor_of_wellFoundedLT incompatible Finset.card
    ⟨Finset.univ, fun ⟨x, hxP, hx⟩ => hempty ⟨x, hxP, fun i => hx i (Finset.mem_univ i)⟩⟩
  have h₀ : i₀ ∈ J := by
    obtain ⟨x, hxP, hx⟩ := hothers
    by_contra h
    exact hJ.prop ⟨x, hxP, fun j hj => hx j (fun e => h (e ▸ hj))⟩
  have h₁ : ∃ j ∈ J, j ≠ i₀ := by
    by_contra! h
    obtain ⟨x, hxP, hx⟩ := hne i₀
    exact hJ.prop ⟨x, hxP, fun j hj => (h j hj).symm ▸ hx⟩
  have omissionWitness (i : I) (hi : i ∈ J) : ∃ x ∈ P, ∀ j ∈ J.erase i, x ∈ X j := by
    simpa only [incompatible, not_not] using hJ.not_prop_of_lt (Finset.card_erase_lt_of_mem hi)
  have proper (i : I) (hi : i ∈ J) : IsStep () (T i) (X i) P := by
    rcases hstep i with ⟨he, _, _⟩ | hs
    · obtain ⟨x, hxP, hx⟩ := omissionWitness i hi
      refine False.elim (hJ.prop ⟨x, hxP, fun j hj => ?_⟩)
      by_cases hj' : j = i
      · exact hj'.symm ▸ he.symm ▸ hxP
      · exact hx j (Finset.mem_erase.mpr ⟨hj', hj⟩)
    · exact hs
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (↥J)
  let f (j : Fin m) : I := (e.symm j).val
  have hf (j : Fin m) : f j ∈ J := (e.symm j).property
  have hf_inj : Function.Injective f := Subtype.val_injective.comp e.symm.injective
  have hf_apply (j : I) (hj : j ∈ J) : f (e ⟨j, hj⟩) = j :=
    congrArg Subtype.val (e.symm_apply_apply _)
  have he : ¬∃ x, ∀ j, x ∈ X (f j) := by
    rintro ⟨x, hx⟩
    have hxP := (IsStep.properSubalgebra (proper i₀ h₀)).2.le
      (hf_apply i₀ h₀ ▸ hx (e ⟨i₀, h₀⟩))
    exact hJ.prop ⟨x, hxP, fun j hj => hf_apply j hj ▸ hx (e ⟨j, hj⟩)⟩
  have ho (i : Fin m) : ∃ x ∈ P, ∀ j : Fin m, j ≠ i → x ∈ X (f j) := by
    obtain ⟨x, hxP, hx⟩ := omissionWitness (f i) (hf i)
    exact ⟨x, hxP, fun j hj => hx (f j)
      (Finset.mem_erase.mpr ⟨fun h => hj (hf_inj h), hf j⟩)⟩
  obtain ⟨j, hj, hj₀⟩ := h₁
  have htj := ht j hj₀
  rcases minimalStrongObstruction (T := fun i => T (f i))
    (fun i => hind (f i)) (fun _ => hP) (fun i => proper _ (hf i)) he ho with
    hBA | ⟨σ, hL, _⟩ | ⟨_, hC⟩ | ⟨_, σ, hPC⟩
  · rw [← hf_apply j hj, hBA] at htj
    exact False.elim htj
  · rw [← hf_apply j hj, hL] at htj
    rw [← hf_apply i₀ h₀, hL]
    exact htj
  · rw [← hf_apply j hj, hC] at htj
    exact False.elim htj
  · rw [← hf_apply j hj, hPC] at htj
    rw [← hf_apply i₀ h₀, hPC]
    exact htj

/-- A chain link that loses the common intersection of the dividing classes
has the same dividing type as the multiple restriction. -/
private theorem dividingStep_of_first_failure
    {k : ℕ} {D E F : Set A} {t : DividingType} {L : StepType M}
    {σ : Fin k → Congruence M} {Q V : Fin k → Set A}
    (hD : IsStrong M () D) (hE : IsStrong M () E) (hQ : ∀ i, IsStrong M () (Q i))
    (hV : ∀ i, IsDividingStep () t (σ i) (V i) (Q i))
    (hL : StepsSpec.isChainType L) (hF : IsStep () L F E)
    (hmeet : ((D ∩ ⋂ i, V i) ∩ E).Nonempty)
    (hmiss : Disjoint (D ∩ ⋂ i, V i) F)
    (hfeasible : ((F ∩ D) ∩ ⋂ i, Q i).Nonempty) :
    ∃ τ : Congruence M, IsDividingStep () t τ F E := by
  classical
  obtain ⟨a, ha⟩ := hmeet
  obtain ⟨b, hb⟩ := hfeasible
  let P := E ∩ (D ∩ ⋂ i, Q i)
  have haP : a ∈ P := ⟨ha.2, ha.1.1, Set.mem_iInter.mpr fun i =>
    (hV i).properSubalgebra.2.le (Set.mem_iInter.mp ha.1.2 i)⟩
  have hbP : b ∈ P := ⟨(IsStep.properSubalgebra hF).2.le hb.1.1, hb.1.2, hb.2⟩
  have hamb : IsStrongAmbient M () := by
    obtain ⟨c⟩ := hE
    exact c.ambient
  have hQi : IsStrong M () (⋂ i, Q i) := isStrong_iInter hamb Q hQ ⟨a, haP.2.2⟩
  have hP : IsStrong M () P := hE.inter (hD.inter hQi ⟨a, haP.2⟩) ⟨a, haP⟩
  obtain ⟨T₀, hi₀, hT₀⟩ := recordChainType hL hF
  choose T' hi' hT' ht' using fun j => recordDividingType (hV j)
  let X : Option (Fin k) → Set A
    | none => F ∩ P
    | some j => V j ∩ P
  let T : Option (Fin k) → StepType M
    | none => T₀
    | some j => T' j
  have hind (i : Option (Fin k)) : individual (T i) := by
    cases i
    · exact hi₀
    · exact hi' _
  have hne (i : Option (Fin k)) : ∃ x ∈ P, x ∈ X i := by
    cases i with
    | none => exact ⟨b, hbP, hb.1.1, hbP⟩
    | some j => exact ⟨a, haP, Set.mem_iInter.mp ha.1.2 j, haP⟩
  have restrict {K Y : Set A} {U : StepType M} (hK : IsStrong M () K)
      (hY : IsStep () U Y K) (hPK : P ⊆ K) (hne' : (Y ∩ P).Nonempty) :
      IsWeakStep () U (Y ∩ P) P := by
    rcases restrictStrongStep hK hP hY with hempty | hw
    · exact False.elim (hne'.ne_empty hempty)
    · rw [Set.inter_eq_right.mpr hPK] at hw
      exact hw
  have hstep (i : Option (Fin k)) : IsWeakStep () (T i) (X i) P := by
    obtain ⟨x, _, hx⟩ := hne i
    cases i with
    | none => exact restrict hE hT₀ (fun _ h => h.1) ⟨x, hx⟩
    | some j =>
      exact restrict (hQ j) (hT' j) (fun _ h => Set.mem_iInter.mp h.2.2 j) ⟨x, hx⟩
  have he : ¬∃ x ∈ P, ∀ i, x ∈ X i := by
    rintro ⟨x, hxP, hx⟩
    have hxW : x ∈ D ∩ ⋂ i, V i :=
      ⟨hxP.2.1, Set.mem_iInter.mpr fun j => (hx (some j)).1⟩
    exact Set.disjoint_left.mp hmiss hxW (hx none).1
  have ho : ∃ x ∈ P, ∀ i, i ≠ none → x ∈ X i := by
    refine ⟨a, haP, fun i hi => ?_⟩
    cases i with
    | none => exact False.elim (hi rfl)
    | some j => exact ⟨Set.mem_iInter.mp ha.1.2 j, haP⟩
  have ht (i : Option (Fin k)) (hi : i ≠ none) : recordsType t (T i) := by
    cases i with
    | none => exact False.elim (hi rfl)
    | some j => exact ht' j
  exact dividingStep_of_recordsType (recordsType_of_incompatible none X T t hP hind hstep hne
    he ho ht) hT₀

/-- The separation by the full meet of covering congruences, using the
specified SA14 premises in their contract order. -/
theorem separator_meet_conditional.{v} :
    MultipleRestrictionsSpec.multipleStepChain.{v} →
    MultipleRestrictionsSpec.relationMultipleSteps.{v, v} →
    MultipleRestrictionsSpec.relationStrongChains.{v, v} →
    MultipleRestrictionsSpec.dividingStepSaturation.{v} →
    MultipleRestrictionsSpec.strongChainSaturation.{v} →
    SeparatorMeetSpec.separatorMeet.{v} := by
  classical
  intro _ _ _ satStep satChain n A _ M t
  -- A larger parent has a smaller complement.
  have separate (m : ℕ) : ∀ {B C D : Set A}, (Bᶜ).ncard = m →
      IsStrong M () B → IsStrong M () D → IsMultipleStep (M := M) () t C B →
      Disjoint C D → (B ∩ D).Nonempty →
      Disjoint (saturation (separatorCongruence (M := M) t B) C) D := by
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro B C D hm hB hD hCB hCD hBD
      obtain ⟨hamb, _, _, k, σ, U, hU, hC⟩ := hCB
      let V (i : Fin k) := saturation (σ i) (U i)
      let Q (i : Fin k) := saturation (σ i) B
      let W := D ∩ ⋂ i, V i
      have hsubU (i : Fin k) : C ⊆ U i := by
        rw [hC]
        exact fun _ hx => Set.mem_iInter.mp hx.2 i
      have hsubB : C ⊆ B := by
        rw [hC]
        exact Set.inter_subset_left
      refine Set.disjoint_left.mpr fun x hx hxD => ?_
      have hxW : x ∈ W :=
        ⟨hxD, Set.mem_iInter.mpr fun i =>
          saturation_mono (separatorCongruence_le (hU i)) (hsubU i) hx⟩
      have hQ (i : Fin k) : IsStrong M () (Q i) := saturation_strong satChain (σ i) hB
      have hV (i : Fin k) : IsDividingStep () t (σ i) (V i) (Q i) :=
        satStep le_rfl (hU i)
      have hVs (i : Fin k) : IsStrong M () (V i) :=
        strongIn_appendWeakStep (T := .D (σ i)) (hQ i) trivial
          (Or.inr ⟨(hV i).1, (hV i).1.2.1, (hV i).2.2⟩)
      have hWi : IsStrong M () (⋂ i, V i) := isStrong_iInter hamb V hVs ⟨x, hxW.2⟩
      have hW : IsStrong M () W := hD.inter hWi ⟨x, hxW⟩
      have hWB : Disjoint W B := Set.disjoint_left.mpr fun y hyW hyB => by
        have hyC : y ∈ C := by
          rw [hC]
          refine ⟨hyB, Set.mem_iInter.mpr fun i => ?_⟩
          rw [← dividingClass_saturation_inter (hU i).2.2.2]
          exact ⟨Set.mem_iInter.mp hyW.2 i, hyB⟩
        exact Set.disjoint_left.mp hCD hyC hyW.1
      obtain ⟨b⟩ := hB
      have hfirst : ∃ i : Fin b.length,
          (W ∩ b.domain i.castSucc).Nonempty ∧ Disjoint W (b.domain i.succ) := by
        by_contra! h
        have hall (j : Fin (b.length + 1)) : (W ∩ b.domain j).Nonempty := by
          induction j using Fin.induction with
          | zero => exact ⟨x, hxW, b.first.symm ▸ Set.mem_univ _⟩
          | succ j ih' => exact Set.not_disjoint_iff_nonempty_inter.mp (h j ih')
        exact (hall (Fin.last b.length)).not_disjoint (b.last.symm ▸ hWB)
      obtain ⟨i, hmeet, hmiss⟩ := hfirst
      let E := b.domain i.castSucc
      let F := b.domain i.succ
      have hE : IsStrong M () E := ⟨chainPrefix b i.castSucc⟩
      have hBF : B ⊆ F := bottom_subset_domain b i.succ
      have hFE : F ⊂ E := (IsStep.properSubalgebra (b.step i)).2
      have hBE : B ⊂ E := lt_of_le_of_lt hBF hFE
      have hfeasible : ((F ∩ D) ∩ ⋂ j, Q j).Nonempty := by
        obtain ⟨y, hyB, hyD⟩ := hBD
        refine ⟨y, ⟨hBF hyB, hyD⟩, Set.mem_iInter.mpr fun j => ?_⟩
        exact (mem_saturation_iff (σ j) B y).mpr ⟨y, hyB, (σ j).toSetoid.refl' y⟩
      obtain ⟨τ, hτ⟩ := dividingStep_of_first_failure hD hE hQ hV (b.chainType i)
        (b.step i) hmeet hmiss hfeasible
      have hlt : (Eᶜ).ncard < m :=
        hm ▸ Set.ncard_lt_ncard (compl_lt_compl_iff_lt.mpr hBE)
      have hEW : (E ∩ W).Nonempty := by
        obtain ⟨y, hy⟩ := hmeet
        exact ⟨y, hy.2, hy.1⟩
      have hsep := ih (Eᶜ).ncard hlt rfl hE hW
        (dividingStep_multiple hτ (b.subalgebra i.castSucc).1) hmiss.symm hEW
      exact Set.disjoint_left.mp hsep
        (saturation_mono (separatorCongruence_antitone t hBE.le) (hsubB.trans hBF) hx) hxW
  intro B C D hB hD hCB hCD hBD
  exact separate (Bᶜ).ncard rfl hB hD hCB hCD hBD

end TopicsUA.CSP.Strong

universe v8_closure_2bb941a99d623ae7_u0
theorem _root_.«TopicsUA».«CSP».«Strong».«separator_meet» : _root_.«TopicsUA».«CSP».«Strong».«SeparatorMeetSpec».«separatorMeet».{v8_closure_2bb941a99d623ae7_u0} :=
  @_root_.«TopicsUA».«CSP».«Strong».«separator_meet_conditional».{v8_closure_2bb941a99d623ae7_u0} (@_root_.«TopicsUA».«CSP».«Strong».«multiple_step_chain».{v8_closure_2bb941a99d623ae7_u0}) (@_root_.«TopicsUA».«CSP».«Strong».«relation_multiple_steps».{v8_closure_2bb941a99d623ae7_u0, v8_closure_2bb941a99d623ae7_u0}) (@_root_.«TopicsUA».«CSP».«Strong».«relation_strong_chains».{v8_closure_2bb941a99d623ae7_u0, v8_closure_2bb941a99d623ae7_u0}) (@_root_.«TopicsUA».«CSP».«Strong».«saturate_dividing_step».{v8_closure_2bb941a99d623ae7_u0}) (@_root_.«TopicsUA».«CSP».«Strong».«saturate_strong_chain».{v8_closure_2bb941a99d623ae7_u0})
