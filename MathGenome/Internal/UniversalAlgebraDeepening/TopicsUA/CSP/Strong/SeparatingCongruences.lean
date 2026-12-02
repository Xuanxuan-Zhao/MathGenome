import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Strong.SeparatingCongruences
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.SeparatorMeet
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.SingleStepImage

namespace TopicsUA.CSP.Strong

open UniversalAlgebra
open OperationIdentitiesSpec (signature)
open Bridges.Spec (congruenceGraph quotientPairMap)
open SeparatorMeetSpec (separatorCongruence)
open ChainIntersectionSpec (dividingMeet)
open MinimalObstructionsSpec (individual)

open private chainPrefix bottom_subset_domain dividingMeet_rel strongIn_appendWeakStep
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.ChainIntersection
open private recordDividingType dividingStep_of_first_failure saturation_strong
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.SeparatorMeet
open private leftLinkingCongruence from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.ExistenceOfDividingStep
open private sameClassOfDividingClass memDividingClassOfEq from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.ChainSaturation
open private leftLinking_composite_iff full_quotient_image_iff
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.ComparingCongruences
open private imageHom imageHom_surjective from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.SingleStepImage
open private binaryAbsorber_preimage from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.SurjectivePreimages

universe u

variable {n : ℕ} {A : Type u} [Finite A] {M : Algebra (signature n) A}

private theorem strong_image {Y : Type u} [Finite Y] {N : Algebra (signature n) Y}
    (f : Hom M N) (hf : Function.Surjective f) {B : Set A} (hB : IsStrong M () B) :
    IsStrong N () (f '' B) := by
  obtain ⟨chain⟩ := hB
  have hu : IsStrong M () (Set.univ : Set A) :=
    IsStrongIn.refl chain.ambient (chain.first ▸ chain.subalgebra 0)
  have h := strong_chain_image f hf hu (show IsStrongIn M () B Set.univ from ⟨chain⟩)
  rwa [Set.image_univ, hf.range_eq] at h

omit [Finite A] in
private theorem image_disjoint_iff (δ : Congruence M) (C D : Set A) :
    Disjoint (quotientImage δ C) (quotientImage δ D) ↔ Disjoint (saturation δ C) D := by
  simp only [Set.disjoint_left]
  constructor
  · intro h x hx hxD
    exact h hx ⟨x, hxD, rfl⟩
  · rintro h q ⟨c, hc, hcq⟩ ⟨d, hd, hdq⟩
    exact h (a := d) ⟨c, hc, hcq.trans hdq.symm⟩ hd

private theorem finish_separation (δ : Congruence M) {B C D : Set A}
    {t : DividingType} {G : Set (Quotient δ.toSetoid)}
    (hB : IsStrong M () B) (hD : IsStrong M () D) (hBD : (B ∩ D).Nonempty)
    (hG : IsMultipleStep (M := δ.quotientAlgebra) () t G (quotientImage δ B))
    (hCG : quotientImage δ C ⊆ G) (hGD : Disjoint G (quotientImage δ D))
    (hmax : ∀ η : Congruence M, δ ≤ η → Disjoint (saturation η C) D → η ≤ δ) :
    ∃ Γ : Set (Congruence M),
      (∀ τ ∈ Γ, IsOfDividingType t τ ∧ B ×ˢ B ⊆ leastExtension τ) ∧ δ = sInf Γ := by
  let f := δ.quotientMap
  have hf := δ.quotientMap_surjective
  have hB' : IsStrong δ.quotientAlgebra () (quotientImage δ B) := strong_image f hf hB
  have hD' : IsStrong δ.quotientAlgebra () (quotientImage δ D) := strong_image f hf hD
  obtain ⟨x, hxB, hxD⟩ := hBD
  have hBD' : (quotientImage δ B ∩ quotientImage δ D).Nonempty :=
    ⟨f x, ⟨x, hxB, rfl⟩, ⟨x, hxD, rfl⟩⟩
  have hsep := separator_meet hB' hD' hG hGD hBD'
  let P : Set (Congruence δ.quotientAlgebra) :=
    {τ | IsOfDividingType t τ ∧
      quotientImage δ B ×ˢ quotientImage δ B ⊆ leastExtension τ}
  let Γ := Congruence.comap f '' P
  have hlower : δ ≤ sInf Γ := by
    apply le_sInf
    rintro _ ⟨τ, _, rfl⟩ a b hab
    change τ (f a) (f b)
    rw [(δ.quotientMap_eq_iff a b).mpr hab]
  refine ⟨Γ, ?_, le_antisymm hlower (hmax _ hlower ?_)⟩
  · rintro _ ⟨τ, ⟨ht, hcover⟩, rfl⟩
    refine ⟨(isOfDividingType_comap_iff f hf t τ).mpr ht, ?_⟩
    rw [leastExtension_comap f hf]
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    exact hcover ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩
  · apply Set.disjoint_left.mpr
    intro d hd hdD
    obtain ⟨c, hc, hcd⟩ := (mem_saturation_iff _ _ _).mp hd
    have h : (sInf P) (f c) (f d) := by
      apply (Congruence.sInf_rel_iff P _ _).mpr
      intro τ hτ
      exact (Congruence.sInf_rel_iff Γ _ _).mp hcd _ ⟨τ, hτ, rfl⟩
    have hs : f d ∈ saturation (separatorCongruence t (quotientImage δ B)) G :=
      (mem_saturation_iff _ _ _).mpr ⟨f c, hCG ⟨c, hc, rfl⟩, h⟩
    exact Set.disjoint_left.mp hsep hs ⟨d, hdD, rfl⟩

private theorem separation_of_free_image (δ : Congruence M) {B C D : Set A}
    {t : DividingType} (hB : IsStrong M () B) (hD : IsStrong M () D)
    (hCB : IsMultipleStep (M := M) () t C B)
    (hBD : (B ∩ D).Nonempty) (hδ : Disjoint (saturation δ C) D)
    (hmax : ∀ η : Congruence M, δ ≤ η → Disjoint (saturation η C) D → η ≤ δ)
    (hfree : ∀ h : IsSubuniverse δ.quotientAlgebra (quotientImage δ B), IsSFree () h) :
    ∃ Γ : Set (Congruence M),
      (∀ τ ∈ Γ, IsOfDividingType t τ ∧ B ×ˢ B ⊆ leastExtension τ) ∧ δ = sInf Γ := by
  have hsep := (image_disjoint_iff δ C D).mpr hδ
  have hw := multiple_step_image δ.quotientMap δ.quotientMap_surjective hB hfree
    (Or.inr hCB : IsWeakStep (M := M) () (.multiple t) C B)
  rcases hw with ⟨heq, _, _⟩ | hproper
  · obtain ⟨x, hxB, hxD⟩ := hBD
    have h : δ.quotientMap x ∈ quotientImage δ C := by
      change δ.quotientMap x ∈ δ.quotientMap '' C
      rw [heq]
      exact ⟨x, hxB, rfl⟩
    exact (Set.disjoint_left.mp hsep h ⟨x, hxD, rfl⟩).elim
  · exact finish_separation δ hB hD hBD hproper (fun _ h => h) hsep hmax

private theorem dividing_label_of_conflict {B C E F : Set A} {σ : Congruence M}
    {T : StepType M} (hB : IsStrong M () B) (hE : IsStrong M () E)
    (hC : IsDividingStep () .D σ C B) (hT : StepsSpec.isChainType T) (hF : IsStep () T F E)
    (hCF : C ∩ F = ∅) (hCE : (C ∩ E).Nonempty) (hBF : (B ∩ F).Nonempty) :
    ∃ τ, T = .D τ := by
  obtain ⟨V, hv, hV, htype⟩ := recordDividingType hC
  have hVba : V ≠ .BA := by rintro rfl; exact htype
  have hVc : V ≠ .C := by rintro rfl; exact htype
  have reject (hi : individual T) (hnL : ∀ τ : Congruence M, T ≠ .L τ)
      (hnPC : ∀ τ : Congruence M, T ≠ .PC τ) : False := by
    rcases strongPairObstruction hv hi hB hE hV hF hCF hCE hBF with
      ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, τ, _, h, _⟩ | ⟨_, τ, _, h, _⟩
    · exact hVba h
    · exact hVc h
    · exact hnL τ h
    · exact hnPC τ h
  cases T with
  | D τ => exact ⟨τ, rfl⟩
  | BA | C | S => exact (reject trivial (by simp) (by simp)).elim
  | L | PC | multiple => exact hT.elim

omit [Finite A] in
private theorem mem_class_of_rel {σ : Congruence M} {C B : Set A}
    (hclass : IsDividingClass σ C B) {a b : A} (ha : a ∈ C) (hb : b ∈ B) (hab : σ a b) :
    b ∈ C :=
  memDividingClassOfEq hclass hb ha ((σ.quotientMap_eq_iff a b).mpr hab).symm

/-- Saturation by the selected dividers and the chain's dividing congruences
preserves separation from a strong set meeting the parent. -/
private theorem saturation_of_class_cap_disjoint {k : ℕ} {B C D : Set A}
    (b : Chain M () B Set.univ) (hD : IsStrong M () D)
    (σ : Fin k → Congruence M) (U : Fin k → Set A)
    (hU : ∀ i, IsDividingStep () .D (σ i) (U i) B)
    (hC : C = B ∩ ⋂ i, U i) (hCne : C.Nonempty) (hBD : (B ∩ D).Nonempty)
    (hCD : Disjoint C D) :
    Disjoint (saturation (dividingMeet b ⊓ ⨅ i, σ i) C) D := by
  classical
  let β := dividingMeet b ⊓ ⨅ i, σ i
  let X := saturation β C
  let W := D ∩ X
  have hB : IsStrong M () B := ⟨b⟩
  have hsubset (i : Fin k) : C ⊆ U i := by
    rw [hC]
    exact fun _ hx => Set.mem_iInter.mp hx.2 i
  have hXC : X ∩ B ⊆ C := by
    rintro x ⟨hx, hxB⟩
    obtain ⟨c, hc, hcx⟩ := (mem_saturation_iff β C x).mp hx
    rw [hC]
    refine ⟨hxB, Set.mem_iInter.mpr fun i => ?_⟩
    exact mem_class_of_rel (hU i).2.2.2 (hsubset i hc) hxB
      ((show β ≤ σ i from inf_le_right.trans (iInf_le σ i)) hcx)
  apply Set.disjoint_left.mpr
  intro x hxX hxD
  have hxW : x ∈ W := ⟨hxD, hxX⟩
  have hWB : Disjoint W B := Set.disjoint_left.mpr
    fun _ hy hyB => Set.disjoint_left.mp hCD (hXC ⟨hy.2, hyB⟩) hy.1
  obtain ⟨j, hmeet, hmiss⟩ : ∃ j : Fin b.length,
      (W ∩ b.domain j.castSucc).Nonempty ∧ Disjoint W (b.domain j.succ) := by
    by_contra! h
    have hall (j : Fin (b.length + 1)) : (W ∩ b.domain j).Nonempty := by
      induction j using Fin.induction with
      | zero => exact ⟨x, hxW, b.first.symm ▸ Set.mem_univ _⟩
      | succ j ih => exact Set.not_disjoint_iff_nonempty_inter.mp (h j ih)
    exact (hall (Fin.last b.length)).not_disjoint (b.last.symm ▸ hWB)
  let E := b.domain j.castSucc
  let F := b.domain j.succ
  have hE : IsStrong M () E := ⟨chainPrefix b j.castSucc⟩
  have hBF := bottom_subset_domain b j.succ
  let L := {i : Fin b.length // ∃ τ : Congruence M, b.label i = .D τ}
  choose τ hτ using fun i : L => i.property
  let I := L ⊕ Fin k
  let η : I → Congruence M := Sum.elim τ σ
  let P : I → Set A := Sum.elim (fun i => b.domain i.val.castSucc) (fun _ => B)
  let K : I → Set A := Sum.elim (fun i => b.domain i.val.succ) U
  have hstep (i : I) : IsDividingStep () .D (η i) (K i) (P i) := by
    cases i with
    | inl i =>
      have hs := b.step i.val
      rw [hτ i] at hs
      exact hs
    | inr i => exact hU i
  have hP (i : I) : IsStrong M () (P i) := by
    cases i with
    | inl i => exact ⟨chainPrefix b i.val.castSucc⟩
    | inr i => exact hB
  have hBP (i : I) : B ⊆ P i := by
    cases i with
    | inl i => exact bottom_subset_domain b i.val.castSucc
    | inr i => exact Set.Subset.rfl
  have hβ (a c : A) : β a c ↔ ∀ i : I, η i a c := by
    rw [Congruence.inf_rel_iff]
    constructor
    · rintro ⟨hb, hσ⟩ (i | i)
      · exact (Congruence.sInf_rel_iff _ _ _).mp hb _ ⟨i.val, hτ i⟩
      · exact (Congruence.iInf_rel_iff _ _ _).mp hσ i
    · intro h
      refine ⟨(Congruence.sInf_rel_iff _ _ _).mpr ?_, (Congruence.iInf_rel_iff _ _ _).mpr ?_⟩
      · rintro γ ⟨i, hi⟩
        let l : L := ⟨i, γ, hi⟩
        have he : τ l = γ := by
          have e : StepType.D (τ l) = StepType.D γ := (hτ l).symm.trans hi
          exact StepsSpec.StepType.D.inj e
        exact he ▸ h (Sum.inl l)
      · exact fun i => h (Sum.inr i)
  obtain ⟨c, hc⟩ := hCne
  have hcK (i : I) : c ∈ K i := by
    cases i with
    | inl i => exact bottom_subset_domain b i.val.succ ((hC ▸ hc).1)
    | inr i => exact hsubset i hc
  have hxe (y : A) : y ∈ X ↔ ∀ i : I, y ∈ saturation (η i) (K i) := by
    constructor
    · rintro ⟨a, ha, hay⟩ i
      have haK : a ∈ K i := by
        cases i with
        | inl i => exact bottom_subset_domain b i.val.succ ((hC ▸ ha).1)
        | inr i => exact hsubset i ha
      exact (mem_saturation_iff _ _ _).mpr ⟨a, haK,
        (hβ _ _).mp ((β.quotientMap_eq_iff _ _).mp hay) i⟩
    · intro h
      refine (mem_saturation_iff _ _ _).mpr ⟨c, hc, (hβ _ _).mpr fun i => ?_⟩
      obtain ⟨a, ha, hay⟩ := (mem_saturation_iff _ _ _).mp (h i)
      exact (η i).toSetoid.trans' (sameClassOfDividingClass (hstep i).2.2.2 (hcK i) ha) hay
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  let V' (i : Fin m) := saturation (η (e.symm i)) (K (e.symm i))
  let Q' (i : Fin m) := saturation (η (e.symm i)) (P (e.symm i))
  have heX : X = ⋂ i, V' i := by
    ext y
    rw [hxe, Set.mem_iInter]
    constructor
    · exact fun h i => h (e.symm i)
    · intro h i
      simpa only [V', e.symm_apply_apply] using h (e i)
  have hW : W = D ∩ ⋂ i, V' i := congrArg (D ∩ ·) heX
  have hfeasible : ((F ∩ D) ∩ ⋂ i, Q' i).Nonempty := by
    obtain ⟨z, hzB, hzD⟩ := hBD
    exact ⟨z, ⟨hBF hzB, hzD⟩, Set.mem_iInter.mpr fun i =>
      (mem_saturation_iff _ _ _).mpr ⟨z, hBP (e.symm i) hzB, (η (e.symm i)).toSetoid.refl' z⟩⟩
  obtain ⟨γ, hγ⟩ := dividingStep_of_first_failure (t := .D) hD hE
    (fun i => saturation_strong saturate_strong_chain (η (e.symm i)) (hP (e.symm i)))
    (show ∀ i, IsDividingStep () .D (η (e.symm i)) (V' i) (Q' i) from
      fun i => saturate_dividing_step (M := M) (t := .D) le_rfl (hstep (e.symm i))) (b.chainType j)
    (b.step j) (hW ▸ hmeet) (hW ▸ hmiss) hfeasible
  obtain ⟨a, ha⟩ := hγ.2.2.1
  have haE : a ∈ E := hγ.properSubalgebra.2.le ha
  have hnt := hγ.1.2.2.2.2.1
  let := hnt
  let qa : quotientImage γ E := ⟨γ.quotientMap a, a, haE, rfl⟩
  obtain ⟨q', hq'⟩ := exists_ne qa
  let F' := E ∩ γ.quotientMap ⁻¹' {q'.val}
  have hF'ne : F'.Nonempty := by
    obtain ⟨z, hz, hzq⟩ := q'.property
    exact ⟨z, hz, hzq⟩
  have hF' : IsDividingStep () .D γ F' E := ⟨hγ.1, hγ.2.1, hF'ne, q'.val, rfl⟩
  have hF'F : F' ∩ F = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro z ⟨hz', hz⟩
    exact hq' (Subtype.ext (hz'.2.symm.trans
      ((γ.quotientMap_eq_iff z a).mpr (sameClassOfDividingClass hγ.2.2.2 hz ha))))
  obtain ⟨ζ, hζ⟩ := dividing_label_of_conflict hE hE hF' (b.chainType j) (b.step j)
    hF'F (hF'ne.mono fun _ h => ⟨h, h.1⟩) (⟨a, haE, ha⟩ : (E ∩ F).Nonempty)
  have hF : IsDividingStep () .D ζ F E := by
    have hs := b.step j
    rw [hζ] at hs
    exact hs
  obtain ⟨y, hyW, hyE⟩ := hmeet
  obtain ⟨c', hc', hcy⟩ := (mem_saturation_iff β C y).mp hyW.2
  have hβζ : β ≤ ζ := inf_le_left.trans (sInf_le ⟨j, hζ⟩)
  have hc'F := hBF ((hC ▸ hc').1)
  exact Set.disjoint_left.mp hmiss hyW (mem_class_of_rel hF.2.2.2 hc'F hyE (hβζ hcy))

private def Meets (R : Set (A × A)) (B D : Set A) : Prop :=
  ∃ a ∈ B, ∃ b ∈ D, (a, b) ∈ R

omit [Finite A] in
private theorem Meets.mono {R : Set (A × A)} {B D B' D' : Set A}
    (h : Meets R B D) (hB : B ⊆ B') (hD : D ⊆ D') : Meets R B' D' := by
  obtain ⟨a, ha, d, hd, had⟩ := h
  exact ⟨a, hB ha, d, hD hd, had⟩

private def relationLeft {R : Set (A × A)} (hR : IsCompatibleRelation M M R) :
    Hom hR.algebra M :=
  (Hom.prodFst M M).comp hR.inclusion

private def relationRight {R : Set (A × A)} (hR : IsCompatibleRelation M M R) :
    Hom hR.algebra M :=
  (Hom.prodSnd M M).comp hR.inclusion

omit [Finite A] in
private theorem diagonal_surjects {R : Set (A × A)} (hR : IsCompatibleRelation M M R)
    (hd : ∀ a, (a, a) ∈ R) :
    Function.Surjective (relationLeft hR) ∧ Function.Surjective (relationRight hR) :=
  ⟨fun a => ⟨⟨(a, a), hd a⟩, rfl⟩, fun a => ⟨⟨(a, a), hd a⟩, rfl⟩⟩

omit [Finite A] in
private theorem relation_ambient {R : Set (A × A)} (hR : IsCompatibleRelation M M R)
    (hM : IsStrongAmbient M ()) : IsStrongAmbient hR.algebra () := by
  have hf (i : Fin ((signature n).arity ())) (x y : A × A) :
      ((M.prod M).op () (oneException i x y)).1 = M.op () (oneException i x.1 y.1) := by
    change M.op () (fun j => (oneException i x y j).1) = _
    congr 1
    funext j
    simp only [oneException, apply_ite Prod.fst]
  have hs (i : Fin ((signature n).arity ())) (x y : A × A) :
      ((M.prod M).op () (oneException i x y)).2 = M.op () (oneException i x.2 y.2) := by
    change M.op () (fun j => (oneException i x y j).2) = _
    congr 1
    funext j
    simp only [oneException, apply_ite Prod.snd]
  have hProd : IsStrongAmbient (M.prod M) () := by
    refine ⟨fun s => ⟨(hM.1 s).1, fun x => Prod.ext ((hM.1 s).2 x.1) ((hM.1 s).2 x.2)⟩,
      ⟨⟨hM.2.1.1, ⟨hM.2.1.2.1.1, fun x => Prod.ext (hM.2.1.2.1.2 x.1)
        (hM.2.1.2.1.2 x.2)⟩, ?_⟩, ?_⟩⟩
    · intro x y i j
      apply Prod.ext
      · rw [hf, hf]
        exact hM.2.1.2.2 x.1 y.1 i j
      · rw [hs, hs]
        exact hM.2.1.2.2 x.2 y.2 i j
    · intro i x y
      apply Prod.ext
      · rw [hf, hf]
        exact hM.2.2 i x.1 y.1
      · rw [hs, hs]
        exact hM.2.2 i x.2 y.2
  exact hProd.subuniverse hR

private theorem single_class_saturation_disjoint {B C D : Set A} {σ : Congruence M}
    (b : Chain M () B Set.univ) (hC : IsDividingStep () .D σ C B)
    (hD : IsStrong M () D) (hBD : (B ∩ D).Nonempty) (hCD : Disjoint C D) :
    Disjoint (saturation (dividingMeet b ⊓ σ) C) D := by
  have he : C = B ∩ ⋂ _ : Fin 1, C := by
    ext x
    constructor
    · intro hx
      exact ⟨hC.properSubalgebra.2.le hx, Set.mem_iInter.mpr fun _ => hx⟩
    · intro hx
      exact Set.mem_iInter.mp hx.2 0
  simpa only [iInf_const] using saturation_of_class_cap_disjoint b hD
    (fun _ : Fin 1 => σ) (fun _ => C) (fun _ => hC) he hC.2.2.1 hBD hCD

private theorem no_edge_to_saturated_class {R : Set (A × A)} {B C D : Set A}
    {σ : Congruence M} (hR : IsCompatibleRelation M M R) (hd : ∀ a, (a, a) ∈ R)
    (b : Chain M () B Set.univ) (hC : IsDividingStep () .D σ C B)
    (hD : IsStrong M () D) (hBD : Meets R B D) (hCD : ¬ Meets R C D) :
    ¬ Meets R (saturation (dividingMeet b ⊓ σ) C) D := by
  let X := relationLeft hR '' ((relationRight hR) ⁻¹' D)
  have hx (a : A) : a ∈ X ↔ ∃ d ∈ D, (a, d) ∈ R := by
    constructor
    · rintro ⟨⟨⟨x, y⟩, hxy⟩, hy, rfl⟩
      exact ⟨y, hy, hxy⟩
    · rintro ⟨d, hdD, had⟩
      exact ⟨⟨(a, d), had⟩, hdD, rfl⟩
  obtain ⟨hl, hr⟩ := diagonal_surjects hR hd
  have hX : IsStrong M () X := strong_image _ hl (hD.preimage _ hr (relation_ambient hR b.ambient))
  have hBX : (B ∩ X).Nonempty := by
    obtain ⟨a, ha, d, hD, had⟩ := hBD
    exact ⟨a, ha, (hx a).mpr ⟨d, hD, had⟩⟩
  have hCX : Disjoint C X := Set.disjoint_left.mpr fun a ha haX => by
    obtain ⟨d, hdD, had⟩ := (hx a).mp haX
    exact hCD ⟨a, ha, d, hdD, had⟩
  rintro ⟨a, ha, d, hdD, had⟩
  exact Set.disjoint_left.mp (single_class_saturation_disjoint b hC hX hBX hCX) ha
    ((hx a).mpr ⟨d, hdD, had⟩)

omit [Finite A] in
private theorem edge_at_linking_start {R : Set (A × A)} {a b : A}
    (h : leftLinking R a b) : ∃ d, (a, d) ∈ R := by
  induction h with
  | single h =>
    obtain ⟨d, had, _⟩ := h
    exact ⟨d, had⟩
  | tail _ _ ih => exact ih

private theorem saturated_class_same_rel {B C : Set A} {σ : Congruence M}
    (b : Chain M () B Set.univ) (h : IsDividingStep () .D σ C B) {a a' : A}
    (ha : a ∈ C) (ha' : a' ∈ C) :
    (dividingMeet b ⊓ σ) a a' :=
  (Congruence.inf_rel_iff _ _ _ _).mpr
    ⟨dividingMeet_rel b (h.properSubalgebra.2.le ha) (h.properSubalgebra.2.le ha'),
      sameClassOfDividingClass h.2.2.2 ha ha'⟩

/-- A link between two selected classes gives an edge when both mixed
restrictions have edges. Only reflexive relations on the ambient square are needed. -/
private theorem two_class_cuts_meet {R : Set (A × A)} {B C E F : Set A}
    {σ τ : Congruence M} (hR : IsCompatibleRelation M M R) (hd : ∀ a, (a, a) ∈ R)
    (b : Chain M () B Set.univ) (e : Chain M () E Set.univ)
    (hC : IsDividingStep () .D σ C B) (hF : IsDividingStep () .D τ F E)
    (hCE : Meets R C E) (hBF : Meets R B F)
    (hlink : ∃ a ∈ C, ∃ d ∈ F, leftLinking R a d) : Meets R C F := by
  classical
  by_contra hmiss
  let α := dividingMeet b ⊓ σ
  let γ := dividingMeet e ⊓ τ
  let B' := saturation α B
  let C' := saturation α C
  let F' := saturation γ F
  have expansive (θ : Congruence M) (X : Set A) : X ⊆ saturation θ X :=
    fun x hx => (mem_saturation_iff _ _ _).mpr ⟨x, hx, θ.toSetoid.refl' x⟩
  have hF's : IsStrong M () F' :=
    saturation_strong saturate_strong_chain γ
      (strongIn_appendWeakStep (T := .D τ) ⟨e⟩ trivial (Or.inr hF))
  have hmissCF' : ¬ Meets R C F' := by
    let Rrev : Set (A × A) := {p | (p.2, p.1) ∈ R}
    have ht : IsCompatibleRelation M M Rrev := by
      intro s p hp
      exact hR s (fun i => ((p i).2, (p i).1)) hp
    have hswap (X Y : Set A) : Meets Rrev X Y ↔ Meets R Y X := by
      constructor <;> rintro ⟨x, hx, y, hy, hxy⟩ <;> exact ⟨y, hy, x, hx, hxy⟩
    exact fun h => (no_edge_to_saturated_class ht hd e hF
      (strongIn_appendWeakStep (T := .D σ) ⟨b⟩ trivial (Or.inr hC))
      ((hswap E C).mpr hCE) (fun h => hmiss ((hswap F C).mp h))) ((hswap F' C).mpr h)
  have hmiss' : ¬ Meets R C' F' :=
    no_edge_to_saturated_class hR hd b hC hF's
      (hBF.mono Set.Subset.rfl (expansive γ F)) hmissCF'
  let Q : Set (A × A) := {p | Relation.Comp α (Relation.Comp (fun a b => (a, b) ∈ R) γ) p.1 p.2}
  have hQ : IsCompatibleRelation M M Q := by
    have hr : Compatible M (fun a b => (a, b) ∈ R) :=
      fun s a b h => hR s (fun i => (a i, b i)) h
    exact fun s p hp => (α.compatible.comp (hr.comp γ.compatible)) s (fun i => (p i).1)
      (fun i => (p i).2) hp
  have hRQ : R ⊆ Q := by
    rintro ⟨a, d⟩ h
    exact ⟨a, α.toSetoid.refl' a, d, h, γ.toSetoid.refl' d⟩
  have hdiag (a : A) : (a, a) ∈ Q := hRQ (hd a)
  have noQ : ¬ Meets Q C' F' := by
    rintro ⟨a, ha, d, hdF, x, hax, y, hxy, hyd⟩
    obtain ⟨c, hc, hca⟩ := (mem_saturation_iff α C a).mp ha
    obtain ⟨f, hf, hfd⟩ := (mem_saturation_iff γ F d).mp hdF
    exact hmiss' ⟨x, (mem_saturation_iff _ _ _).mpr ⟨c, hc, α.toSetoid.trans' hca hax⟩,
      y, (mem_saturation_iff _ _ _).mpr ⟨f, hf, γ.toSetoid.trans' hfd (γ.toSetoid.symm' hyd)⟩, hxy⟩
  have hB's : IsStrong M () B' := saturation_strong saturate_strong_chain α ⟨b⟩
  have hC' : IsDividingStep () .D σ C' B' :=
    saturate_dividing_step (M := M) (t := .D) inf_le_right hC
  have hmeet : (Q ∩ (B' ×ˢ F')).Nonempty := by
    obtain ⟨a, ha, d, hdF, had⟩ := hBF
    exact ⟨(a, d), hRQ had, expansive α B ha, expansive γ F hdF⟩
  let link := leftLinkingCongruence hQ hdiag
  have hnfull : quotientPairMap σ σ '' (congruenceGraph link ∩ (B' ×ˢ B')) ≠
      quotientImage σ B' ×ˢ quotientImage σ B' := by
    intro hfull
    obtain ⟨hBc, _, hBA, hCenter⟩ := hC'.1.2.2.2
    have hsub : IsSubdirect Q :=
      (isSubdirect_iff _).mpr ⟨fun a => ⟨a, hdiag a⟩, fun a => ⟨a, hdiag a⟩⟩
    have retained := retainedLinking σ hBc hQ hsub hB's hF's hmeet hBA hCenter
      ((full_quotient_image_iff σ link).mp hfull)
    obtain ⟨c, hc⟩ := hC'.2.2.1
    let q : quotientImage σ B' := ⟨σ.quotientMap c, c, hC'.properSubalgebra.2.le hc, rfl⟩
    obtain ⟨a, ha, _, _, hqa, _, hlinked⟩ := retained q q
    obtain ⟨d, had⟩ := edge_at_linking_start hlinked
    have haC : a ∈ C' :=
      mem_class_of_rel hC'.2.2.2 hc ha ((σ.quotientMap_eq_iff c a).mp hqa.symm)
    exact noQ ⟨a, haC, d, had.2.2, had.1⟩
  obtain ⟨b', a', ha'B, d', hd'F, ha'd'⟩ : ∃ b' : Chain M () B' Set.univ,
      ∃ a' ∈ B, ∃ d' ∈ F, (a', d') ∈ R := ⟨hB's.some, hBF⟩
  have hk := (compareCongruences b' hC'.1 hnfull).2.2.1
  obtain ⟨a, haC, d, hdF, had⟩ := hlink
  have hdQ : (d, d') ∈ Q :=
    ⟨d, α.toSetoid.refl' d, d, hd d, saturated_class_same_rel e hF hdF hd'F⟩
  have had' : leftLinking Q a d := by
    apply Relation.TransGen.mono _ a d had
    rintro x y ⟨z, hxz, hyz⟩
    exact ⟨z, hRQ hxz, hRQ hyz⟩
  have hada' : leftLinking Q a a' := had'.trans (.single ⟨d', hdQ, hRQ ha'd'⟩)
  have haB' : a ∈ B' := expansive α B (hC.properSubalgebra.2.le haC)
  have ha'B' : a' ∈ B' := expansive α B ha'B
  have hσ := hk ⟨a, haB'⟩ ⟨a', ha'B'⟩ hada'
  exact noQ ⟨a', mem_class_of_rel hC'.2.2.2 (expansive α C haC) ha'B' hσ,
    d', expansive γ F hd'F, hRQ ha'd'⟩

private theorem class_cut_meets {R : Set (A × A)} {B C D : Set A} {σ : Congruence M}
    (hR : IsCompatibleRelation M M R) (hd : ∀ a, (a, a) ∈ R)
    (b : Chain M () B Set.univ) (d : Chain M () D Set.univ)
    (hC : IsDividingStep () .D σ C B) (hBD : Meets R B D)
    (hlink : ∃ a ∈ C, ∃ y ∈ D, leftLinking R a y) :
    Meets R C D := by
  classical
  by_contra hCD
  obtain ⟨i, hCE, hCF⟩ : ∃ i : Fin d.length,
      Meets R C (d.domain i.castSucc) ∧ ¬ Meets R C (d.domain i.succ) := by
    by_contra! h
    have hall (j : Fin (d.length + 1)) : Meets R C (d.domain j) := by
      induction j using Fin.induction with
      | zero =>
        obtain ⟨a, ha⟩ := hC.2.2.1
        exact ⟨a, ha, a, d.first.symm ▸ Set.mem_univ a, hd a⟩
      | succ j ih => exact h j ih
    exact hCD (d.last ▸ hall (Fin.last d.length))
  let E := d.domain i.castSucc
  let F := d.domain i.succ
  have hDF : D ⊆ F := bottom_subset_domain d i.succ
  have hBF := hBD.mono Set.Subset.rfl hDF
  have hE : IsStrong M () E := ⟨chainPrefix d i.castSucc⟩
  let l := relationLeft hR
  let r := relationRight hR
  obtain ⟨hl, hr⟩ := diagonal_surjects hR hd
  have hP := relation_ambient hR b.ambient
  have hs := hC.preimage l hl hP
  have hse := IsStep.preimage r hr hP (d.step i)
  have htype : StepsSpec.isChainType (stepTypeComap r (d.label i)) := by
    cases hLabel : d.label i with
    | BA | C | S | D => trivial
    | L | PC | multiple =>
      have h := d.chainType i
      rw [hLabel] at h
      exact h.elim
  have hEq : (l ⁻¹' C) ∩ (r ⁻¹' F) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro ⟨⟨a, y⟩, hay⟩ ⟨ha, hy⟩
    exact hCF ⟨a, ha, y, hy, hay⟩
  have hCE' : ((l ⁻¹' C) ∩ (r ⁻¹' E)).Nonempty := by
    obtain ⟨a, ha, y, hy, hay⟩ := hCE
    exact ⟨⟨(a, y), hay⟩, ha, hy⟩
  have hBF' : ((l ⁻¹' B) ∩ (r ⁻¹' F)).Nonempty := by
    obtain ⟨a, ha, y, hy, hay⟩ := hBF
    exact ⟨⟨(a, y), hay⟩, ha, hy⟩
  obtain ⟨ρ, hρ⟩ := dividing_label_of_conflict
    (IsStrong.preimage l hl hP ⟨b⟩) (hE.preimage r hr hP)
    hs htype hse hEq hCE' hBF'
  obtain ⟨τ, hτ⟩ : ∃ τ, d.label i = .D τ := by
    cases h : d.label i with
    | D τ => exact ⟨τ, rfl⟩
    | BA | C | S | L | PC | multiple => simp [h, SurjectivePreimagesSpec.stepTypeComap] at hρ
  have hF : IsDividingStep () .D τ F E := by
    have hs := d.step i
    rw [hτ] at hs
    exact hs
  obtain ⟨a, ha, y, hy, hay⟩ := hlink
  exact hCF (two_class_cuts_meet hR hd b (chainPrefix d i.castSucc)
    hC hF hCE hBF ⟨a, ha, y, hDF hy, hay⟩)

private theorem multiple_class_cut_meets {R : Set (A × A)} {B C D : Set A}
    {t : DividingType} (hR : IsCompatibleRelation M M R) (hd : ∀ a, (a, a) ∈ R)
    (hB : IsStrong M () B) (d : Chain M () D Set.univ)
    (hC : IsMultipleStep (M := M) () t C B) (hBD : Meets R B D)
    (hlink : ∃ a ∈ C, ∃ y ∈ D, leftLinking R a y) : Meets R C D := by
  obtain ⟨c, hc⟩ := multiple_step_chain hB
    (Or.inr hC : IsWeakStep (M := M) () (.multiple t) C B)
  obtain ⟨a, ha, y, hy, hay⟩ := hlink
  have hall (j : Fin (c.length + 1)) :
      IsStrong M () (c.domain j) ∧ Meets R (c.domain j) D := by
    induction j using Fin.induction with
    | zero =>
      rw [c.first]
      exact ⟨hB, hBD⟩
    | succ j ih =>
      obtain ⟨σ, _, hs⟩ := hc j
      have hstep : IsDividingStep () .D σ (c.domain j.succ) (c.domain j.castSucc) :=
        ⟨hs.1, hs.1.2.1, hs.2.2⟩
      exact ⟨strongIn_appendWeakStep (T := .D σ) ih.1 trivial (Or.inr hstep),
        class_cut_meets hR hd ih.1.some d hstep ih.2
          ⟨a, bottom_subset_domain c j.succ ha, y, hy, hay⟩⟩
  exact c.last ▸ (hall (Fin.last c.length)).2

/-- The meet of the class congruences and the chain's dividing congruences
is below any maximal separator. -/
private theorem class_meet_le_separator (δ : Congruence M) {k : ℕ} {B C D : Set A}
    {t : DividingType} (b : Chain M () B Set.univ) (d : Chain M () D Set.univ)
    (hCB : IsMultipleStep (M := M) () t C B)
    (σ : Fin k → Congruence M) (U : Fin k → Set A)
    (hU : ∀ i, IsDividingStep () t (σ i) (U i) B)
    (hC : C = B ∩ ⋂ i, U i)
    (hBD : (B ∩ D).Nonempty) (hδ : Disjoint (saturation δ C) D)
    (hmax : ∀ η : Congruence M, δ ≤ η → Disjoint (saturation η C) D → η ≤ δ) :
    dividingMeet b ⊓ ⨅ i, σ i ≤ δ := by
  let β := dividingMeet b ⊓ ⨅ i, σ i
  have hD' : IsStrong M () (saturation δ D) :=
    saturation_strong saturate_strong_chain δ ⟨d⟩
  have hBD' : (B ∩ saturation δ D).Nonempty := by
    obtain ⟨x, hxB, hxD⟩ := hBD
    exact ⟨x, hxB, (mem_saturation_iff δ D x).mpr ⟨x, hxD, δ.toSetoid.refl' x⟩⟩
  have hCD' : Disjoint C (saturation δ D) := by
    apply Set.disjoint_left.mpr
    intro c hc hc'
    obtain ⟨y, hy, hyc⟩ := (mem_saturation_iff δ D c).mp hc'
    exact Set.disjoint_left.mp hδ
      ((mem_saturation_iff δ C y).mpr ⟨c, hc, δ.toSetoid.symm' hyc⟩) hy
  have hβ : Disjoint (saturation β C) (saturation δ D) :=
    saturation_of_class_cap_disjoint b hD' σ U (fun i => ⟨(hU i).1, (hU i).1.2.1, (hU i).2.2⟩)
      hC hCB.2.2.1.1.2 hBD' hCD'
  let R : Set (A × A) := {p | Relation.Comp β δ p.1 p.2}
  have hR : IsCompatibleRelation M M R :=
    fun s p hp => (β.compatible.comp δ.compatible) s (fun i => (p i).1) (fun i => (p i).2) hp
  have hd (a : A) : (a, a) ∈ R := ⟨a, β.toSetoid.refl' a, δ.toSetoid.refl' a⟩
  have hBR : Meets R B D := by
    obtain ⟨x, hxB, hxD⟩ := hBD
    exact ⟨x, hxB, x, hxD, hd x⟩
  have hjoin : Disjoint (saturation (β ⊔ δ) C) D := by
    apply Set.disjoint_left.mpr
    intro y hy hyD
    obtain ⟨x, hx, hxy⟩ := (mem_saturation_iff _ _ _).mp hy
    have hlink : leftLinking R x y := (leftLinking_composite_iff β δ).mpr hxy
    obtain ⟨c, hc, z, hz, a, hca, haz⟩ :=
      multiple_class_cut_meets hR hd ⟨b⟩ d hCB hBR ⟨x, hx, y, hyD, hlink⟩
    exact Set.disjoint_left.mp hβ ((mem_saturation_iff β C a).mpr ⟨c, hc, hca⟩)
      ((mem_saturation_iff δ D a).mpr ⟨z, hz, δ.toSetoid.symm' haz⟩)
  exact le_sup_left.trans (hmax _ le_sup_right hjoin)

/-- Each fiber of the class meet within the parent is strong and therefore
meets the pullback of any simultaneous witness in the quotient image. -/
private theorem free_image_of_class_meet_le (δ : Congruence M) {k : ℕ} {B : Set A}
    {t : DividingType} (b : Chain M () B Set.univ) {hB : IsSubuniverse M B}
    (σ : Fin k → Congruence M) {U : Fin k → Set A}
    (hU : ∀ i, IsDividingStep () t (σ i) (U i) B)
    (hle : dividingMeet b ⊓ ⨅ i, σ i ≤ δ)
    (hB' : IsSubuniverse δ.quotientAlgebra (quotientImage δ B)) :
    IsSFree () hB' := by
  intro G hproper hG
  let f := δ.quotientMap
  let V := B ∩ f ⁻¹' G
  let g := imageHom f hB
  have hg := imageHom_surjective f hB
  have e : subsetIn V B = g ⁻¹' subsetIn G (quotientImage δ B) := by
    ext x
    exact ⟨fun hx => hx.2, fun hx => ⟨x.property, hx⟩⟩
  have hamb := (show IsStrongAmbient M () from b.ambient).subuniverse hB
  have hV : IsSimultaneous () hB V := by
    refine ⟨⟨Set.inter_subset_left, ?_⟩, ⟨Set.inter_subset_left, ?_⟩⟩
    · rw [e]
      exact binaryAbsorber_preimage g hg hG.1.2
    · rw [e]
      exact isCenter_preimage g (fun s => (hamb.1 s).2) hamb.2 hG.2.2 (Or.inr hg)
  apply hproper.not_ge
  rintro _ ⟨x, hx, rfl⟩
  let X (i : Fin k) := B ∩ (σ i).quotientMap ⁻¹' {(σ i).quotientMap x}
  have hxX (i : Fin k) : x ∈ X i := ⟨hx, rfl⟩
  have hX (i : Fin k) : IsStrong M () (X i) := by
    have hs : IsDividingStep () .D (σ i) (X i) B :=
      ⟨(hU i).1, (hU i).1.2.1, ⟨x, hxX i⟩, (σ i).quotientMap x, rfl⟩
    exact strongIn_appendWeakStep (T := .D (σ i)) ⟨b⟩ trivial (Or.inr hs)
  let K := B ∩ ⋂ i, X i
  have hxK : x ∈ K := ⟨hx, Set.mem_iInter.mpr hxX⟩
  have hK : IsStrong M () K := (show IsStrong M () B from ⟨b⟩).inter
    (isStrong_iInter b.ambient X hX ⟨x, hxK.2⟩) ⟨x, hxK⟩
  obtain ⟨y, hyV, hyK⟩ := simultaneousMeetsStrong (show IsStrong M () B from ⟨b⟩)
    hK ⟨x, hx, hxK⟩ hV
  have hxy : δ x y := hle ((Congruence.inf_rel_iff _ _ _ _).mpr
    ⟨dividingMeet_rel b hx hyK.1, (Congruence.iInf_rel_iff _ _ _).mpr fun i =>
      ((σ i).quotientMap_eq_iff x y).mp
        (show (σ i).quotientMap y = (σ i).quotientMap x from (Set.mem_iInter.mp hyK.2 i).2).symm⟩)
  rw [(δ.quotientMap_eq_iff x y).mpr hxy]
  exact hyV.2

/-- SA09: maximal separators are meets of type-preserving covering congruences. -/
theorem separating_congruences : SeparatingCongruencesSpec.separatingCongruences.{u} := by
  intro n A _ M t B C D δ hB hD hCB _ hBD hδ hmax
  obtain ⟨b⟩ := hB
  obtain ⟨d⟩ := hD
  have h := hCB
  obtain ⟨_, hBc, _, k, σ, U, hU, hC⟩ := h
  have hle := class_meet_le_separator δ b d hCB σ U hU hC hBD hδ hmax
  exact separation_of_free_image δ ⟨b⟩ ⟨d⟩ hCB hBD hδ hmax
    (free_image_of_class_meet_le δ b (hB := hBc) σ hU hle)

end TopicsUA.CSP.Strong
