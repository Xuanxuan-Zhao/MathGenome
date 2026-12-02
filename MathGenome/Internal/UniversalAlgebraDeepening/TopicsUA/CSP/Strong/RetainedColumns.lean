import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Strong.RetainedColumns
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.SurjectivePreimages

/-! Full columns modulo a congruence persist under a strong restriction on the right. -/

namespace TopicsUA.CSP.Strong

open UniversalAlgebra
open OperationIdentitiesSpec (signature)
open private pi_strongAmbient binaryAbsorbsIn_preimage centerIn_preimage
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.SurjectivePreimages
open private chainDomain_mono strongInOfChainIndices memDividingClassOfEq
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.ChainSaturation

universe u v

variable {n : ℕ} {A : Type u} {B : Type v}
  {M : Algebra (signature n) A} {N : Algebra (signature n) B}
  {R : Set (A × B)} {C : Set A} {H L : Set B}

private theorem prodAmbient (hM : IsStrongAmbient M ()) (hN : IsStrongAmbient N ()) :
    IsStrongAmbient (M.prod N) () := by
  have hid : IsIdempotentAlgebra (M.prod N) :=
    fun f => ⟨(hM.1 f).1, fun a => Prod.ext ((hM.1 f).2 a.1) ((hN.1 f).2 a.2)⟩
  have hex (i : Fin ((signature n).arity ())) (x y : A × B) :
      (M.prod N).op () (oneException i x y) =
        (M.op () (oneException i x.1 y.1), N.op () (oneException i x.2 y.2)) := by
    refine Prod.ext ?_ ?_
    · change M.op () (fun j => (oneException i x y j).1) = M.op () (oneException i x.1 y.1)
      apply congrArg (M.op ())
      funext j
      by_cases hj : j = i <;> simp [oneException, hj]
    · change N.op () (fun j => (oneException i x y j).2) = N.op () (oneException i x.2 y.2)
      apply congrArg (N.op ())
      funext j
      by_cases hj : j = i <;> simp [oneException, hj]
  refine ⟨hid, ⟨hM.2.1.1, hid (), ?_⟩, ?_⟩
  · intro x y i j
    rw [hex, hex]
    exact Prod.ext (hM.2.1.2.2 x.1 y.1 i j) (hN.2.1.2.2 x.2 y.2 i j)
  · intro i x y
    simp only [hex, hM.2.2, hN.2.2]

private theorem exists_oneOperationAlgebra {X : Type*} (P : Algebra (signature n) X) :
    ∃ w : (Fin n → X) → X, P = oneOperationAlgebra w :=
  ⟨P.op (), rfl⟩

private theorem centerImage {X Y : Type*} [Finite X] [Finite Y]
    {P : Algebra (signature n) X} {Q : Algebra (signature n) Y}
    (f : Hom P Q) {V : Set X} (hf : Function.Surjective f)
    (hQ : IsSpecialWNU (Q.op ())) (hV : IsCenter P () V) (hne : V.Nonempty) :
    IsCenter Q () (f '' V) := by
  obtain ⟨w, rfl⟩ := exists_oneOperationAlgebra P
  obtain ⟨v, rfl⟩ := exists_oneOperationAlgebra Q
  exact isOneOperationCenter_image f hf hQ hV hne

private def hasColumn (σ : Congruence M) (R : Set (A × B)) (C : Set A) (H : Set B) :
    Prop :=
  ∃ b ∈ H, ∀ z : quotientImage σ C, ∃ a ∈ C,
    σ.quotientMap a = z.val ∧ (a, b) ∈ R

private theorem hasColumn_mono (σ : Congruence M) (hLH : L ⊆ H) :
    hasColumn σ R C L → hasColumn σ R C H :=
  fun ⟨b, hb, h⟩ => ⟨b, hLH hb, h⟩

private def columnWitnesses (σ : Congruence M) (R : Set (A × B)) (C : Set A)
    (H : Set B) : Set ((quotientImage σ C → C) × H) :=
  {z | ∀ i, ((z.1 i).val, z.2.val) ∈ R}

private theorem columnWitnesses_closed (σ : Congruence M)
    (hR : IsCompatibleRelation M N R) (hC : IsSubuniverse M C) (hH : IsSubuniverse N H) :
    IsSubuniverse ((Algebra.pi fun _ : quotientImage σ C => hC.algebra).prod hH.algebra)
      (columnWitnesses σ R C H) := by
  intro f a ha i
  exact hR f (fun j => (((a j).1 i).val, (a j).2.val)) (fun j => ha j i)

private def witnessTuple (σ : Congruence M)
    (hR : IsCompatibleRelation M N R) (hC : IsSubuniverse M C) (hH : IsSubuniverse N H) :
    Hom (columnWitnesses_closed σ hR hC hH).algebra
      (Algebra.pi fun _ : quotientImage σ C => quotientImageAlgebra σ hC) :=
  ⟨fun x i => quotientImageMap σ hC (x.val.1 i),
    fun f a => funext fun i => (quotientImageMap σ hC).map_op f (fun j => (a j).val.1 i)⟩

private def witnessNeighbor (σ : Congruence M)
    (hR : IsCompatibleRelation M N R) (hC : IsSubuniverse M C) (hH : IsSubuniverse N H) :
    Hom (columnWitnesses_closed σ hR hC hH).algebra hH.algebra :=
  ⟨fun x => x.val.2, fun _ _ => rfl⟩

private theorem witnessTuple_surjective_iff (σ : Congruence M)
    (hR : IsCompatibleRelation M N R) (hC : IsSubuniverse M C) (hH : IsSubuniverse N H) :
    Function.Surjective (witnessTuple σ hR hC hH) ↔ hasColumn σ R C H := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := h id
    exact ⟨x.val.2.val, x.val.2.property, fun i =>
      ⟨(x.val.1 i).val, (x.val.1 i).property, congrArg Subtype.val (congrFun hx i), x.property i⟩⟩
  · rintro ⟨b, hb, hall⟩ y
    choose a haC haq haR using fun i => hall (y i)
    exact ⟨⟨⟨fun i => ⟨a i, haC i⟩, ⟨b, hb⟩⟩, haR⟩, funext fun i => Subtype.ext (haq i)⟩

variable [Finite A] [Finite B]

private theorem retainColumnByRestriction (σ : Congruence M)
    (hR : IsCompatibleRelation M N R) (hC : IsSubuniverse M C) (hH : IsSubuniverse N H)
    (hM : IsStrongAmbient M ()) (hN : IsStrongAmbient N ())
    (hFree : HasNoProperBinaryAbsorber (quotientImageAlgebra σ hC) ∧
      HasNoProperCenter (quotientImageAlgebra σ hC) ())
    (hL : BinaryAbsorbsIn hH L ∨ CenterIn () hH L) (hne : (R ∩ (C ×ˢ L)).Nonempty)
    (hcol : hasColumn σ R C H) :
    hasColumn σ R C L := by
  let p := witnessTuple σ hR hC hH
  let q := witnessNeighbor σ hR hC hH
  let F := q ⁻¹' subsetIn L H
  have hp : Function.Surjective p := (witnessTuple_surjective_iff σ hR hC hH).mpr hcol
  have hLH : L ⊆ H := hL.elim And.left And.left
  have hFn : F.Nonempty := by
    obtain ⟨⟨a, b⟩, hab, ha, hb⟩ := hne
    exact ⟨⟨⟨fun _ => ⟨a, ha⟩, ⟨b, hLH hb⟩⟩, fun _ => hab⟩, hb⟩
  have hU := hM.quotientImage σ hC
  have hW := pi_strongAmbient hU.2.1.1 (fun _ : quotientImage σ C => hU)
  have hProduct := @noProperBinaryAbsorber_and_noProperCenter_pi (signature n)
    (quotientImage σ C) inferInstance (fun _ => quotientImage σ C)
    (fun _ => inferInstance) (fun i => ⟨i⟩)
    (fun _ : quotientImage σ C => quotientImageAlgebra σ hC) ()
    (fun _ f => (hU.1 f).2) (fun _ => hU.2) (fun _ => hFree)
  have hfull : p '' F = Set.univ := by
    rcases hL with hBA | hCenter
    · obtain ⟨hclosed, _, t, ht⟩ := hBA.2
      obtain ⟨hFc, _, hFt⟩ := binaryAbsorption_preimage q hclosed ht hFn
      obtain ⟨hc, hne, ht⟩ := binaryAbsorption_image p hp hFc hFn hFt
      exact hProduct.1 _ ⟨hc, hne, t, ht⟩
    · have hsrc := (prodAmbient
        (pi_strongAmbient hM.2.1.1 (fun _ : quotientImage σ C => hM.subuniverse hC))
        (hN.subuniverse hH)).subuniverse (columnWitnesses_closed σ hR hC hH)
      have hF := isCenter_preimage q (fun f => (hsrc.1 f).2) hsrc.2 hCenter.2 (Or.inl hFn)
      exact hProduct.2 _ (centerImage p hp hW.2 hF hFn) (hFn.image p)
  have hi : id ∈ p '' F := hfull.symm ▸ Set.mem_univ id
  obtain ⟨x, hxL, hx⟩ := hi
  exact ⟨x.val.2.val, hxL, fun i =>
    ⟨(x.val.1 i).val, (x.val.1 i).property, congrArg Subtype.val (congrFun hx i), x.property i⟩⟩

private theorem retainColumnByDividing (σ : Congruence M) {η : Congruence N}
    (hR : IsCompatibleRelation M N R) (hC : IsSubuniverse M C) (hH : IsSubuniverse N H)
    (hM : IsStrongAmbient M ()) (hFree : HasNoProperBinaryAbsorber (quotientImageAlgebra σ hC))
    (hstep : IsDividingStep () .D η L H) (hne : (R ∩ (C ×ˢ L)).Nonempty)
    (himage : let J := quotientImage η ((fun r : R => r.val.2) ''
        {r : R | r.val.2 ∈ H ∧ r.val.1 ∈ C})
      J = quotientImage η H ∨ ∃ z, J = {z})
    (hcol : hasColumn σ R C H) :
    hasColumn σ R C L := by
  obtain ⟨⟨a₀, b₀⟩, hr₀, ha₀, hb₀⟩ := hne
  have hLH := hstep.properSubalgebra.2.le
  let i₀ := quotientImageMap σ hC ⟨a₀, ha₀⟩
  let J := quotientImage η ((fun r : R => r.val.2) '' {r : R | r.val.2 ∈ H ∧ r.val.1 ∈ C})
  have hj₀ : η.quotientMap b₀ ∈ J :=
    ⟨b₀, ⟨⟨(a₀, b₀), hr₀⟩, ⟨hLH hb₀, ha₀⟩, rfl⟩, rfl⟩
  change J = quotientImage η H ∨ ∃ z, J = {z} at himage
  rcases himage with hfull | ⟨z, hz⟩
  · let p := witnessTuple σ hR hC hH
    let q := (quotientImageMap η hH).comp (witnessNeighbor σ hR hC hH)
    let T := Set.range (q.prodLift p)
    have hT := (q.prodLift p).isSubuniverse_range
    have hp := (witnessTuple_surjective_iff σ hR hC hH).mpr hcol
    have hq : Function.Surjective q := by
      intro y
      have hy : y.val ∈ J := by rw [hfull]; exact y.property
      obtain ⟨_, ⟨r, hr, rfl⟩, he⟩ := hy
      exact ⟨⟨⟨fun _ => ⟨r.val.1, hr.2⟩, ⟨r.val.2, hr.1⟩⟩, fun _ => r.property⟩,
        Subtype.ext he⟩
    have hsub : IsSubdirect T := (isSubdirect_iff T).mpr ⟨fun y => by
      obtain ⟨x, rfl⟩ := hq y
      exact ⟨p x, x, rfl⟩, fun y => by
      obtain ⟨x, rfl⟩ := hp y
      exact ⟨q x, x, rfl⟩⟩
    have hrows : (fullRows T).Nonempty := by
      obtain ⟨b, hbH, hb⟩ := hcol
      refine ⟨quotientImageMap η hH ⟨b, hbH⟩, fun y => ?_⟩
      choose a haC haσ haR using fun i => hb (y i)
      refine ⟨⟨⟨fun i => ⟨a i, haC i⟩, ⟨b, hbH⟩⟩, haR⟩,
        Prod.ext rfl (funext fun i => Subtype.ext (haσ i))⟩
    obtain ⟨hN, _, _, _, _, _, hc⟩ := hstep.1
    have hQ := hN.quotientImage η hH
    have hU := hM.quotientImage σ hC
    have hW := pi_strongAmbient hU.2.1.1 (fun _ : quotientImage σ C => hU)
    have hBA : HasNoProperBinaryAbsorber
        (Algebra.pi fun _ : quotientImage σ C => quotientImageAlgebra σ hC) :=
      noProperBinaryAbsorberPi_of_idempotent _ (fun _ f => (hU.1 f).2) (fun _ => hFree)
    let : Nonempty (quotientImage σ C → quotientImage σ C) := ⟨id⟩
    have hcenter := isCenter_of_witness (fun f => (hQ.1 f).2) hQ.2 hW.2 hBA hT hsub
    have hall := hc _ hcenter hrows
    let y₀ := quotientImageMap η hH ⟨b₀, hLH hb₀⟩
    have hy₀ : y₀ ∈ fullRows T := hall.symm ▸ Set.mem_univ y₀
    obtain ⟨x, hx⟩ := hy₀ id
    have he : η.quotientMap x.val.2.val = η.quotientMap b₀ :=
      congrArg (fun z => z.1.val) hx
    refine ⟨x.val.2.val, memDividingClassOfEq hstep.2.2.2 x.val.2.property hb₀ he, fun i => ?_⟩
    exact ⟨(x.val.1 i).val, (x.val.1 i).property,
      congrArg (fun z => (z.2 i).val) hx, x.property i⟩
  · obtain ⟨b, hbH, hb⟩ := hcol
    obtain ⟨a, haC, _, hab⟩ := hb i₀
    have hj : η.quotientMap b ∈ J :=
      ⟨b, ⟨⟨(a, b), hab⟩, ⟨hbH, haC⟩, rfl⟩, rfl⟩
    have he := (Set.mem_singleton_iff.mp (hz ▸ hj)).trans
      (Set.mem_singleton_iff.mp (hz ▸ hj₀)).symm
    exact ⟨b, memDividingClassOfEq hstep.2.2.2 hbH hb₀ he, hb⟩

theorem retainedFullColumn : RetainedColumnsSpec.retainedFullColumn := by
  intro n A B _ _ M N R C D σ hC hR hsub hCstrong hDstrong hne hBA hCenter hcol
  obtain ⟨leftChain⟩ := hCstrong
  obtain ⟨rightChain⟩ := hDstrong
  let f := (Hom.prodFst M N).comp hR.inclusion
  let g := (Hom.prodSnd M N).comp hR.inclusion
  have hf : Function.Surjective f := hsub.1
  have hg : Function.Surjective g := hsub.2
  have hM := leftChain.ambient
  have hN := rightChain.ambient
  have hRamb := (prodAmbient hM hN).subuniverse hR
  have hLeft := IsStrong.preimage f hf hRamb ⟨leftChain⟩
  have hRight (j : Fin (rightChain.length + 1)) : IsStrong N () (rightChain.domain j) := by
    have h := strongInOfChainIndices rightChain (Fin.zero_le j)
    rwa [rightChain.first] at h
  have hneAt (j : Fin (rightChain.length + 1)) : (R ∩ (C ×ˢ rightChain.domain j)).Nonempty := by
    have hs := chainDomain_mono rightChain (Fin.le_last j)
    rw [rightChain.last] at hs
    obtain ⟨r, hr, ha, hb⟩ := hne
    exact ⟨r, hr, ha, hs hb⟩
  have hkeep (j : Fin (rightChain.length + 1)) : hasColumn σ R C (rightChain.domain j) := by
    induction j using Fin.induction with
    | zero =>
      rw [rightChain.first]
      obtain ⟨b, hb⟩ := hcol
      exact ⟨b, Set.mem_univ _, hb⟩
    | succ j ih =>
      have htype := rightChain.chainType j
      have hstep := rightChain.step j
      let H := rightChain.domain j.castSucc
      let L := rightChain.domain j.succ
      have hGstrong := (hRight j.castSucc).preimage g hg hRamb
      have hcapne : (g ⁻¹' H ∩ f ⁻¹' C).Nonempty := by
        obtain ⟨r, hr, ha, hb⟩ := hneAt j.castSucc
        exact ⟨⟨r, hr⟩, hb, ha⟩
      cases ht : rightChain.label j with
      | BA =>
        rw [ht] at hstep
        obtain ⟨_, _, hH, habs⟩ := hstep
        exact retainColumnByRestriction σ hR hC hH hM hN ⟨hBA, hCenter⟩
          (Or.inl habs) (hneAt j.succ) ih
      | C =>
        rw [ht] at hstep
        obtain ⟨_, _, hH, hcen⟩ := hstep
        exact retainColumnByRestriction σ hR hC hH hM hN ⟨hBA, hCenter⟩
          (Or.inr hcen) (hneAt j.succ) ih
      | S =>
        rw [ht] at hstep
        obtain ⟨_, _, hH, G, hGL, hG⟩ := hstep
        have hGpre : IsSimultaneous () (g.isSubuniverse_preimage hH) (g ⁻¹' G) :=
          ⟨binaryAbsorbsIn_preimage g hg hG.1, centerIn_preimage g hg hRamb hG.2⟩
        obtain ⟨r, hgG, hfC⟩ := simultaneousMeetsStrong hGstrong hLeft hcapne hGpre
        have hGne : (R ∩ (C ×ˢ G)).Nonempty := ⟨r.val, r.property, hfC, hgG⟩
        exact hasColumn_mono σ hGL (retainColumnByRestriction σ hR hC hH hM hN
          ⟨hBA, hCenter⟩ (Or.inl hG.1) hGne ih)
      | D η =>
        rw [ht] at hstep
        have hdiv : IsDividingStep () .D η L H := hstep
        have himage := strongPreimage_dividingImage g hg (hRight j.castSucc)
          (hGstrong.inter hLeft hcapne) Set.inter_subset_left η hdiv.1
        exact retainColumnByDividing σ hR hC (rightChain.subalgebra j.castSucc).1
          hM hBA hdiv (hneAt j.succ) himage ih
      | L _ | PC _ | multiple _ =>
        rw [ht] at htype
        exact False.elim htype
  change hasColumn σ R C D
  rw [← rightChain.last]
  exact hkeep (Fin.last rightChain.length)

end TopicsUA.CSP.Strong
