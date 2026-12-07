import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ChowTameStalkComparison
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperPushforwardOnChow
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory TopologicalSpace Topology
open scoped AlgebraicGeometry

universe u

namespace SchemeFoundations.ChowTameStalkComparison

open Specs.SchemeFoundations.ChowTameStalkComparison
open ChowCycleSpecs DivisorSpecs
open private pointDim_add_coheight map_apply_eq_finsum residueDegree_preimmersion
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperPushforwardOnChow
open private flat_fromSpecStalk isIso_stalkMap_of_flat_preimmersion
  stalkFractionOrder ord_ringEquiv from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PrincipalDivisorsOnProperIntegralCurves
open private pointDim_closedImmersion
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCycleGroups

noncomputable section

attribute [local instance] specializationOrder
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

variable {X Z : Scheme.{u}}

private theorem strictMono_of_isEmbedding {i : Z ⟶ X} (hi : IsEmbedding i) :
    StrictMono i := by
  have hle (a b : Z) : i a ≤ i b ↔ a ≤ b := hi.isInducing.specializes_iff
  exact fun a b h ↦ lt_iff_le_not_ge.mpr
    ⟨(hle a b).mpr h.le, fun h' ↦ h.not_ge ((hle b a).mp h')⟩

theorem generizationHeight : generizationHeightType.{u} := by
  intro X y P
  rw [idealHeight_eq_coheight]
  let j := X.fromSpecStalk y
  have hm := strictMono_of_isEmbedding j.isEmbedding
  refine Order.coheight_eq_of_strictMono j hm (fun a b hab ↦ ?_) P
  have ha : j a ∈ Set.range j := Set.mem_range_self a
  rw [Scheme.range_fromSpecStalk] at ha
  have hb : b ⤳ y := (show b ⤳ j a from hab.le).trans ha
  have hmem : b ∈ Set.range j := by rwa [Scheme.range_fromSpecStalk]
  obtain ⟨a', rfl⟩ := hmem
  have hle : ∀ c d : Spec (X.presheaf.stalk y), j c ≤ j d ↔ c ≤ d :=
    fun _ _ ↦ j.isEmbedding.isInducing.specializes_iff
  exact ⟨a', lt_iff_le_not_ge.mpr
    ⟨(hle _ _).mp hab.le, fun hc ↦ hab.not_ge ((hle _ _).mpr hc)⟩, rfl⟩

theorem heightOneCyclePoints : heightOneCyclePointsType.{u} := by
  intro X k _ _ p _ _ r hd y
  have hr : 0 ≤ r - 1 := y.property.1
  have hgrade (x : X) :
      HasDimension (pointDim x) r ↔ Order.coheight x = 1 := by
    obtain ⟨d, h, hdim, hco, hs⟩ := pointDim_add_coheight p (r + 1).toNat hd.2 x
    constructor
    · intro hx
      have he : d = r.toNat := by exact_mod_cast hdim.symm.trans hx.2
      have hh : h = 1 := by omega
      simpa [hh] using hco
    · intro hx
      have hh : h = 1 := by exact_mod_cast hco.symm.trans hx
      have he : d = r.toNat := by omega
      exact ⟨by omega, he ▸ hdim⟩
  constructor
  · obtain ⟨d, h, hdim, hco, hs⟩ := pointDim_add_coheight p (r + 1).toNat hd.2 y.val
    have he : d = (r - 1).toNat := by exact_mod_cast hdim.symm.trans y.property.2
    have hh : h = 2 := by omega
    rw [ringKrullDim_stalk_eq_coheight, hco, hh]
    norm_num
  · let j := X.fromSpecStalk y.val
    let e : {P : Spec (X.presheaf.stalk y.val) // P.asIdeal.height = 1} →
        {x : CyclePoint X r // x.val ⤳ y.val} := fun P ↦
      ⟨⟨j P.val, (hgrade _).2 ((generizationHeight y.val P.val).symm.trans P.property)⟩,
        by
          have hm := Set.mem_range_self (f := j) P.val
          rwa [Scheme.range_fromSpecStalk] at hm⟩
    refine ⟨Equiv.ofBijective e ⟨?_, ?_⟩, fun _ ↦ rfl⟩
    · intro a b h
      exact Subtype.ext (j.isEmbedding.injective (congrArg (fun t ↦ t.val.val) h))
    · intro x
      have hm : x.val.val ∈ Set.range j := by
        rw [Scheme.range_fromSpecStalk]
        exact x.property
      obtain ⟨P, hP⟩ := hm
      have hh := generizationHeight y.val P
      change P.asIdeal.height = Order.coheight (j P) at hh
      rw [hP] at hh
      exact ⟨⟨P, hh.trans ((hgrade _).mp x.val.property)⟩, Subtype.ext (Subtype.ext hP)⟩

private theorem stalkSpecializes_stalkMap_fromSpecStalk (y : X)
    (P : Spec (X.presheaf.stalk y)) :
    toGenerization y P ≫ (X.fromSpecStalk y).stalkMap P = StructureSheaf.toStalk _ P := by
  apply Spec.map_injective
  apply (cancel_mono (X.fromSpecStalk y)).mp
  rw [Spec.map_comp, Category.assoc]
  rw [Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
    Scheme.SpecMap_stalkMap_fromSpecStalk, ← Spec.fromSpecStalk_eq']

private def localizationStalkIso (y : X) (P : Spec (X.presheaf.stalk y)) :
    CommRingCat.of (Localization.AtPrime P.asIdeal) ≅ X.presheaf.stalk (X.fromSpecStalk y P) := by
  letI : Flat (X.fromSpecStalk y) := flat_fromSpecStalk X y
  letI := isIso_stalkMap_of_flat_preimmersion (X.fromSpecStalk y) P
  exact (Spec.stalkIso _ P).symm ≪≫ (asIso ((X.fromSpecStalk y).stalkMap P)).symm

private theorem localizationStalkIso_comp (y : X) (P : Spec (X.presheaf.stalk y)) :
    CommRingCat.ofHom (algebraMap (X.presheaf.stalk y) (Localization.AtPrime P.asIdeal)) ≫
      (localizationStalkIso y P).hom = toGenerization y P := by
  letI : Flat (X.fromSpecStalk y) := flat_fromSpecStalk X y
  letI := isIso_stalkMap_of_flat_preimmersion (X.fromSpecStalk y) P
  apply (cancel_mono ((X.fromSpecStalk y).stalkMap P)).mp
  rw [stalkSpecializes_stalkMap_fromSpecStalk]
  simp only [localizationStalkIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    asIso_inv, IsIso.inv_hom_id, Category.comp_id, Spec.algebraMap_stalkIso_inv]
  rfl

private theorem transported_order [IsIntegral X] [IsLocallyNoetherian X]
    (x : X) (hx : Order.coheight x = 1) {A : Type u} [CommRing A]
    (e : A ≃+* X.presheaf.stalk x) (a b : A) (f : X.functionFieldˣ) (hb : b ≠ 0)
    (h : f.val * algebraMap (X.presheaf.stalk x) X.functionField (e b) =
      algebraMap (X.presheaf.stalk x) X.functionField (e a)) :
    Scheme.ord f.val x = ((Ring.ord A a).toNat : ℤ) - ((Ring.ord A b).toNat : ℤ) := by
  have hb' : e b ≠ 0 := (map_ne_zero_iff e e.injective).2 hb
  have hd : algebraMap (X.presheaf.stalk x) X.functionField (e b) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hb'
  have ha' : e a ≠ 0 := by
    intro ha
    rw [ha, map_zero] at h
    exact (mul_ne_zero f.ne_zero hd) h
  have hf := (eq_div_iff_mul_eq hd).2 h
  rw [hf, stalkFractionOrder x hx ha' hb', ord_ringEquiv, ord_ringEquiv]

theorem stalkLocalization : stalkLocalizationType.{u} := by
  intro X _ _ y P
  letI := P.isPrime
  let e := (localizationStalkIso y P).commRingCatIsoToRingEquiv
  have hbase (s : X.presheaf.stalk y) :
      e (algebraMap (X.presheaf.stalk y) (Localization.AtPrime P.asIdeal) s) =
        toGenerization y P s :=
    congrArg (fun m : X.presheaf.stalk y ⟶ _ ↦ m s) (localizationStalkIso_comp y P)
  refine ⟨e, IsLocalRing.ResidueField.mapEquiv e.symm, hbase, ?_, ?_, ?_⟩
  · intro s
    rw [hbase]
    change (toGenerization y P ≫
      X.presheaf.stalkSpecializes (genericPoint_specializes (X.fromSpecStalk y P))) s =
      X.presheaf.stalkSpecializes (genericPoint_specializes y) s
    simp [toGenerization]
  · intro s
    haveI : IsLocalHom e.symm.toRingHom := ⟨fun _ hs ↦ (MulEquiv.isUnit_map e.symm).mp hs⟩
    change IsLocalRing.ResidueField.map e.symm.toRingHom
      (IsLocalRing.residue _ (e s)) = _
    rw [IsLocalRing.ResidueField.map_residue]
    exact congrArg (IsLocalRing.residue (Localization.AtPrime P.asIdeal)) (e.symm_apply_apply s)
  · exact fun hP a b f hb h ↦ transported_order _ ((generizationHeight y P).symm.trans hP)
      e a b f hb h

private theorem range_reducedClosure (x : X) :
    Set.range (reducedClosureι x) = closure ({x} : Set X) := by
  rw [reducedClosureι, Scheme.IdealSheafData.range_subschemeι, reducedClosureIdeal,
    Scheme.IdealSheafData.coe_support_vanishingIdeal]
  rfl

private theorem closure_genericImage (x : X) [IsIntegral (reducedClosure x)] :
    reducedClosureι x (genericPoint (reducedClosure x)) = x := by
  let i := reducedClosureι x
  have hg : IsGenericPoint (i (genericPoint (reducedClosure x))) (closure ({x} : Set X)) := by
    change closure ({i (genericPoint (reducedClosure x))} : Set X) = closure ({x} : Set X)
    rw [← Set.image_singleton, i.isClosedEmbedding.closure_image_eq]
    have h := (genericPoint_spec (reducedClosure x)).def
    rw [h, Set.image_univ]
    exact range_reducedClosure x
  exact hg.eq isGenericPoint_closure

private theorem closure_stalk_surjective (x y : X) (z : reducedClosure x)
    (hz : reducedClosureι x z = y) :
    Function.Surjective (closureStalkMap x y z hz) :=
  (reducedClosureι x).stalkMap_surjective z |>.comp
    (ConcreteCategory.bijective_of_isIso
      (X.presheaf.stalkCongr (Inseparable.of_eq hz.symm)).hom).surjective

private theorem closure_map_to_field (y : X) (P : Spec (X.presheaf.stalk y))
    [IsIntegral (reducedClosure (X.fromSpecStalk y P))]
    (z : reducedClosure (X.fromSpecStalk y P))
    (hz : reducedClosureι (X.fromSpecStalk y P) z = y) (s : X.presheaf.stalk y) :
    let x := X.fromSpecStalk y P
    let Z := reducedClosure x
    algebraMap (Z.presheaf.stalk z) Z.functionField (closureStalkMap x y z hz s) =
      closureStalkMap x x (genericPoint Z) (closure_genericImage x) (toGenerization y P s) := by
  dsimp only
  let x := X.fromSpecStalk y P
  let Z := reducedClosure x
  let i := reducedClosureι x
  let h : genericPoint Z ⤳ z := genericPoint_specializes z
  have hn := i.stalkSpecializes_stalkMap_apply (genericPoint Z) z h
    ((X.presheaf.stalkCongr (Inseparable.of_eq hz.symm)).hom s)
  have hcomp :
      (X.presheaf.stalkCongr (Inseparable.of_eq hz.symm)).hom ≫
        X.presheaf.stalkSpecializes (i.base.hom.map_specializes h) =
      toGenerization y P ≫
        (X.presheaf.stalkCongr (Inseparable.of_eq (closure_genericImage x).symm)).hom := by
    simp only [TopCat.Presheaf.stalkCongr_hom, toGenerization,
      TopCat.Presheaf.stalkSpecializes_comp]
  have hs := congrArg (fun m : X.presheaf.stalk y ⟶
    X.presheaf.stalk (i (genericPoint Z)) ↦ m s) hcomp
  change X.presheaf.stalkSpecializes (i.base.hom.map_specializes h)
      ((X.presheaf.stalkCongr (Inseparable.of_eq hz.symm)).hom s) =
      (X.presheaf.stalkCongr (Inseparable.of_eq (closure_genericImage x).symm)).hom
        (toGenerization y P s) at hs
  rw [hs] at hn
  exact hn.symm

private theorem closure_coheight_one (x y : X) (hx : Order.coheight x = 1)
    (hy : Order.coheight y = 2) [IsIntegral (reducedClosure x)]
    (z : reducedClosure x) (hz : reducedClosureι x z = y) : Order.coheight z = 1 := by
  let i := reducedClosureι x
  have hg := closure_genericImage x
  have hm := strictMono_of_isEmbedding i.isEmbedding
  have hgl : z < genericPoint (reducedClosure x) := by
    apply lt_of_le_of_ne (show z ≤ genericPoint (reducedClosure x) from le_top)
    intro he
    have hxy : y = x := hz.symm.trans ((congrArg i he).trans hg)
    rw [hxy, hx] at hy
    norm_num at hy
  refine le_antisymm (Order.coheight_le_coe_iff.mpr fun w hw ↦ ?_) ?_
  · by_cases he : w = genericPoint (reducedClosure x)
    · subst w
      change Order.coheight (⊤ : reducedClosure x) < (1 : ℕ∞)
      simp
    have hwg : w < genericPoint (reducedClosure x) := lt_of_le_of_ne le_top he
    have h := (add_le_add_left (Order.coheight_add_one_le (hm hwg)) 1).trans
      (Order.coheight_add_one_le (hm hw))
    change Order.coheight (i (genericPoint (reducedClosure x))) + 1 + 1 ≤
      Order.coheight (i z) at h
    rw [hg, hz, hx, hy] at h
    norm_num at h
  · have h := Order.coheight_add_one_le hgl
    change Order.coheight (⊤ : reducedClosure x) + 1 ≤ Order.coheight z at h
    simpa using h

theorem closureComparison : closureComparisonType.{u} := by
  intro X _ _ y hy P hP
  let R := X.presheaf.stalk y
  letI := P.isPrime
  let x := X.fromSpecStalk y P
  let Z := reducedClosure x
  let i := reducedClosureι x
  letI : IsIntegral Z := ChowCycleGroups.reducedClosureIntegral x
  have hgen := closure_genericImage x
  have hyR : y ∈ Set.range i := by
    rw [range_reducedClosure, ← specializes_iff_mem_closure]
    have hm : x ∈ Set.range (X.fromSpecStalk y) := ⟨P, rfl⟩
    rwa [Scheme.range_fromSpecStalk] at hm
  obtain ⟨z₀, hz₀⟩ := hyR
  let γ := closureStalkMap x x (genericPoint Z) hgen
  have hγ : Function.Surjective γ := closure_stalk_surjective x x _ hgen
  haveI : IsLocalHom γ.hom := by
    haveI := isLocalHom_of_isIso (X.presheaf.stalkCongr (Inseparable.of_eq hgen.symm)).hom
    change IsLocalHom (((i.stalkMap (genericPoint Z)).hom).comp
      (X.presheaf.stalkCongr (Inseparable.of_eq hgen.symm)).hom.hom)
    infer_instance
  let F := IsLocalRing.ResidueField.lift γ.hom
  let f : X.residueField x ≃+* Z.functionField :=
    RingEquiv.ofBijective F ⟨F.injective, fun a ↦ by
      obtain ⟨s, hs⟩ := hγ a
      exact ⟨X.residue x s, hs⟩⟩
  have hf (s : X.presheaf.stalk x) : f (X.residue x s) = γ s := rfl
  obtain ⟨e, eκ, he, _, heκ, _⟩ := stalkLocalization y P
  have hres (s : R) :
      eκ (X.residue x (toGenerization y P s)) = algebraMap R P.asIdeal.ResidueField s := by
    rw [← he, heκ]
    exact (IsScalarTower.algebraMap_apply R (Localization.AtPrime P.asIdeal)
      P.asIdeal.ResidueField s).symm
  have hcomm (z : Z) (hz : i z = y) (s : R) :
      algebraMap (Z.presheaf.stalk z) Z.functionField (closureStalkMap x y z hz s) =
        f (X.residue x (toGenerization y P s)) :=
    (closure_map_to_field y P z hz s).trans (hf _).symm
  have hker (z : Z) (hz : i z = y) :
      RingHom.ker (closureStalkMap x y z hz).hom = P.asIdeal := by
    ext s
    rw [RingHom.mem_ker, ← map_eq_zero_iff _
      (IsFractionRing.injective (Z.presheaf.stalk z) Z.functionField)]
    change algebraMap (Z.presheaf.stalk z) Z.functionField
      (closureStalkMap x y z hz s) = 0 ↔ s ∈ P.asIdeal
    rw [hcomm, map_eq_zero_iff f f.injective, ← map_eq_zero_iff eκ eκ.injective, hres]
    exact Ideal.algebraMap_residueField_eq_zero
  have hq (z : Z) (hz : i z = y) :
      ∃ q : (R ⧸ P.asIdeal) ≃+* Z.presheaf.stalk z,
        ∀ s : R, q (Ideal.Quotient.mk _ s) = closureStalkMap x y z hz s := by
    let m := (closureStalkMap x y z hz).hom
    let l := Ideal.Quotient.lift P.asIdeal m (fun a ha ↦ RingHom.mem_ker.mp ((hker z hz).symm ▸ ha))
    refine ⟨RingEquiv.ofBijective l ⟨?_, ?_⟩, fun _ ↦ rfl⟩
    · exact (Ideal.injective_lift_iff _).2 (hker z hz)
    · exact Ideal.Quotient.lift_surjective_of_surjective _ _ (closure_stalk_surjective x y z hz)
  refine ⟨⟨z₀, hz₀, fun z hz ↦ i.isEmbedding.injective (hz.trans hz₀.symm)⟩, inferInstance,
    hgen, fun z hz ↦ ⟨closure_coheight_one x y ((generizationHeight y P).symm.trans hP)
      hy z hz, hq z hz⟩, ?_⟩
  obtain ⟨q₀, hq₀⟩ := hq z₀ hz₀
  let A := R ⧸ P.asIdeal
  let K := Z.functionField
  letI : Algebra A K := ((algebraMap (Z.presheaf.stalk z₀) K).comp q₀.toRingHom).toAlgebra
  letI : IsFractionRing A K := IsFractionRing.of_ringEquiv_left q₀ (fun _ ↦ rfl)
  let g := IsLocalization.algEquiv (nonZeroDivisors A) K P.asIdeal.ResidueField
  have hg₀ (s : R) :
      g (algebraMap (Z.presheaf.stalk z₀) K (closureStalkMap x y z₀ hz₀ s)) =
        algebraMap R P.asIdeal.ResidueField s := by
    rw [← hq₀]
    exact g.commutes (Ideal.Quotient.mk _ s)
  refine ⟨f, g.toRingEquiv, hf, ?_, ?_⟩
  · intro s
    exact (congrArg g (hcomm z₀ hz₀ s).symm).trans (hg₀ s)
  · intro z hz s
    have heq : z = z₀ := i.isEmbedding.injective (hz.trans hz₀.symm)
    subst z
    exact hg₀ s

private theorem principalImage_coefficient [IsNoetherian X] (i : Z ⟶ X)
    [IsClosedImmersion i] (r : ℤ) (y : CyclePoint X r) (D : WeilDiv Z) (z : Z)
    (hz : i z = y.val) :
    principalImage r i D y = weilCoefficient D z := by
  classical
  change AlgebraicCycle.map i pointDim pointDim D.val y.val = D.val z
  rw [map_apply_eq_finsum]
  let b : {t : Z // i t = y.val} := ⟨z, hz⟩
  letI : Unique {t : Z // i t = y.val} :=
    ⟨⟨b⟩, fun t ↦ Subtype.ext (i.isEmbedding.injective (t.property.trans hz.symm))⟩
  rw [finsum_unique]
  change (AlgebraicCycle.mapCoeff i pointDim pointDim z : ℤ) * D.val z = _
  simp [AlgebraicCycle.mapCoeff, pointDim_closedImmersion i z, residueDegree_preimmersion]

theorem principalImageAt : principalImageAtType.{u} := by
  intro X _ r y P _ _ _ _ _ z hz hco q w D hD a b hb h
  letI : IsLocallyNoetherian (reducedClosure (X.fromSpecStalk y.val P)) :=
    LocallyOfFiniteType.isLocallyNoetherian (reducedClosureι (X.fromSpecStalk y.val P))
  rw [principalImage_coefficient _ _ _ _ z hz, hD]
  exact transported_order z hco q a b w hb h

theorem principalImageAway : principalImageAwayType.{u} := by
  intro X _ r y x D h
  classical
  change AlgebraicCycle.map (reducedClosureι x) pointDim pointDim D.val y.val = 0
  rw [map_apply_eq_finsum]
  apply finsum_eq_zero_of_forall_eq_zero
  intro z
  exfalso
  apply h
  have hm : y.val ∈ Set.range (reducedClosureι x) := ⟨z.val, z.property⟩
  rwa [range_reducedClosure, ← specializes_iff_mem_closure] at hm

end

end SchemeFoundations.ChowTameStalkComparison
