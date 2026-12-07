import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.NormalizationAffineComparison
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.NormalSchemes
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.IntegralSchemeNormalization
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteIntegralClosureOfAffineDomain
import Mathlib.Algebra.Category.Ring.Constructions

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry nonZeroDivisors

namespace SchemeFoundations.NormalizationAffineComparison

open IntegralSchemeNormalization

universe u

variable (X : Scheme.{u}) [IsIntegral X]

private theorem genericPoint_mem (U : X.Opens) [Nonempty U] : genericPoint X ∈ U :=
  ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›)

private theorem genericPreimage (U : X.Opens) [Nonempty U] :
    (genericPointMorphism X) ⁻¹ᵁ U = ⊤ :=
  Scheme.preimage_eq_top_of_closedPoint_mem _ (by
    simpa [genericPointMorphism] using genericPoint_mem X U)

private noncomputable def ambientIso (U : X.Opens) [Nonempty U] :
    Γ(Spec X.functionField, (genericPointMorphism X) ⁻¹ᵁ U) ≅ X.functionField :=
  (Spec X.functionField).presheaf.mapIso (eqToIso (genericPreimage X U).symm).op ≪≫
    Scheme.ΓSpecIso X.functionField

private theorem app_ambientIso (U : X.Opens) [Nonempty U] :
    (genericPointMorphism X).app U ≫ (ambientIso X U).hom = X.germToFunctionField U := by
  apply (ambientIso X U).eq_comp_inv.mp
  rw [ambientIso]
  change (X.fromSpecStalk (genericPoint X)).app U =
    _ ≫ ((Spec X.functionField).presheaf.mapIso _ ≪≫ _).inv
  rw [X.fromSpecStalk_app (genericPoint_mem X U)]
  simp only [Iso.trans_inv, Functor.mapIso_inv, Iso.op_inv]
  rfl

private noncomputable def ambientAlgEquiv (U : X.Opens) [Nonempty U] :
    letI := ((genericPointMorphism X).app U).hom.toAlgebra
    Γ(Spec X.functionField, (genericPointMorphism X) ⁻¹ᵁ U) ≃ₐ[Γ(X, U)] X.functionField := by
  letI := ((genericPointMorphism X).app U).hom.toAlgebra
  refine AlgEquiv.ofRingEquiv (f := (ambientIso X U).commRingCatIsoToRingEquiv) ?_
  intro x
  exact congr($(app_ambientIso X U) x)

set_option backward.isDefEq.respectTransparency false in
/-- The section isomorphism identifies both maps with the inclusions into the integral
closure and into the function field. -/
theorem affineSections (U : X.Opens) [Nonempty U] (hU : IsAffineOpen U) :
    ∃ e : Γ(normalization X, (fromNormalization X) ⁻¹ᵁ U) ≅
        CommRingCat.of (integralClosure Γ(X, U) X.functionField),
      (fromNormalization X).app U ≫ e.hom = CommRingCat.ofHom (algebraMap _ _) ∧
      e.hom ≫ CommRingCat.ofHom (integralClosure Γ(X, U) X.functionField).val.toRingHom =
        (genericPointMorphism X).toNormalization.appLE ((fromNormalization X) ⁻¹ᵁ U) ⊤
          (by
            rw [← Scheme.Hom.comp_preimage, Scheme.Hom.toNormalization_fromNormalization,
              genericPreimage X U]) ≫
          (Scheme.ΓSpecIso X.functionField).hom := by
  let g := genericPointMorphism X
  let := (g.app U).hom.toAlgebra
  let e₀ := g.normalizationObjIso hU
  let e₁ := (ambientAlgEquiv X U).mapIntegralClosure.toRingEquiv.toCommRingCatIso
  refine ⟨e₀ ≪≫ e₁, ?_, ?_⟩
  · change g.fromNormalization.app U ≫ e₀.hom ≫ e₁.hom = _
    rw [g.fromNormalization_app hU, Category.assoc, Iso.inv_hom_id_assoc]
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change (ambientAlgEquiv X U).mapIntegralClosure (algebraMap _ _ x) = algebraMap _ _ x
    exact (ambientAlgEquiv X U).mapIntegralClosure.commutes x
  · have h₁ : e₁.hom ≫ CommRingCat.ofHom (integralClosure Γ(X, U) X.functionField).val.toRingHom =
        CommRingCat.ofHom (integralClosure Γ(X, U) Γ(Spec X.functionField, g ⁻¹ᵁ U)).val.toRingHom ≫
          (ambientIso X U).hom := rfl
    rw [Iso.trans_hom, Category.assoc]
    rw [h₁, ← Category.assoc, g.normalizationObjIso_hom_val hU]
    simp [ambientIso, Scheme.Hom.appLE_map_assoc, g, fromNormalization]

private theorem affineRestriction_comm (U : X.Opens) [Nonempty U] (hU : IsAffineOpen U)
    (e : Γ(normalization X, (fromNormalization X) ⁻¹ᵁ U) ≅
      CommRingCat.of (integralClosure Γ(X, U) X.functionField))
    (he : (fromNormalization X).app U ≫ e.hom = CommRingCat.ofHom (algebraMap _ _)) :
    ((hU.preimage (fromNormalization X)).isoSpec ≪≫ Scheme.Spec.mapIso e.symm.op).hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U)
          (integralClosure Γ(X, U) X.functionField))) =
      (fromNormalization X ∣_ U) ≫ hU.isoSpec.hom := by
  rw [Iso.trans_hom, Category.assoc]
  change _ ≫ Spec.map e.inv ≫ Spec.map _ = _
  rw [← Spec.map_comp, ← he, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact Scheme.Opens.toSpecΓ_naturality _ _

/-- On a nonempty affine open, the normalization morphism is the spectrum of the
inclusion into the integral closure in the function field. -/
theorem affineRestriction (U : X.Opens) [Nonempty U] (hU : IsAffineOpen U) :
    ∃ e : ((fromNormalization X) ⁻¹ᵁ U).toScheme ≅
        Spec (CommRingCat.of (integralClosure Γ(X, U) X.functionField)),
      e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U)
          (integralClosure Γ(X, U) X.functionField))) =
        (fromNormalization X ∣_ U) ≫ hU.isoSpec.hom := by
  obtain ⟨e, he, _⟩ := affineSections X U hU
  exact ⟨_, affineRestriction_comm X U hU e he⟩

/-- The relative normalization of the function-field spectrum is integral. -/
theorem integral_normalization : IsIntegral (normalization X) :=
  inferInstanceAs (IsIntegral (genericPointMorphism X).normalization)

/-- The normalization is normal at each point. -/
theorem normal_normalization : (normalization X).IsNormal := by
  let := integral_normalization X
  intro x
  obtain ⟨_, ⟨U : X.Opens, hU, rfl⟩, hx, _⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (fromNormalization X x)) isOpen_univ
  let : Nonempty U := ⟨⟨_, hx⟩⟩
  obtain ⟨e, _, _⟩ := affineSections X U hU
  let := functionField_isFractionRing_of_isAffineOpen X U hU
  let : IsIntegrallyClosed (integralClosure Γ(X, U) X.functionField) :=
    integralClosure.isIntegrallyClosedOfFiniteExtension X.functionField
  let : IsIntegrallyClosed Γ(normalization X, (fromNormalization X) ⁻¹ᵁ U) :=
    IsIntegrallyClosed.of_equiv e.symm.commRingCatIsoToRingEquiv
  let W := (fromNormalization X) ⁻¹ᵁ U
  let y : W := ⟨x, hx⟩
  let hW := hU.preimage (fromNormalization X)
  let : Nonempty W := ⟨y⟩
  let := (normalization X).presheaf.algebra_section_stalk y
  let := hW.isLocalization_stalk y
  refine ⟨inferInstance, isIntegrallyClosed_of_isLocalization _ (hW.primeIdealOf y).asIdeal.primeCompl ?_⟩
  intro a ha
  exact mem_nonZeroDivisors_iff_ne_zero.mpr fun h => ha (h.symm ▸ (hW.primeIdealOf y).asIdeal.zero_mem)

set_option backward.isDefEq.respectTransparency false in
/-- Normalization of an integral scheme of finite type over a field is finite. -/
theorem finite_fromNormalization (k : Type u) [Field k] (X : Scheme.{u}) [IsIntegral X]
    (f : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] : IsFinite (fromNormalization X) := by
  refine { toIsAffineHom := inferInstance, finite_app := fun U hU ↦ ?_ }
  rcases U.1.eq_empty_or_nonempty with h | h
  · have hU₀ : U = ⊥ := SetLike.ext' h
    subst U
    apply RingHom.Finite.of_surjective
    have : Subsingleton Γ(normalization X, (fromNormalization X) ⁻¹ᵁ ⊥) := by
      rw [Scheme.Hom.preimage_bot]
      infer_instance
    exact fun b ↦ ⟨0, Subsingleton.elim _ b⟩
  · let : Nonempty U := by simpa using h
    let := functionField_isFractionRing_of_isAffineOpen X U hU
    let a : CommRingCat.of k ⟶ Γ(X, U) := (Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U le_top
    let := a.hom.toAlgebra
    have ha : a.hom.FiniteType :=
      (f.finiteType_appLE (isAffineOpen_top _) hU le_top).comp
        (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv.finite.finiteType
    let : Algebra.FiniteType k Γ(X, U) := ha
    obtain ⟨e, he, _⟩ := affineSections X U hU
    have hfinite : (algebraMap Γ(X, U) (integralClosure Γ(X, U) X.functionField)).Finite :=
      RingHom.finite_algebraMap.mpr
        (SchemeFoundations.finiteAffineNormalization k Γ(X, U) X.functionField)
    have hf : (fromNormalization X).app U =
        CommRingCat.ofHom (algebraMap Γ(X, U) (integralClosure Γ(X, U) X.functionField)) ≫ e.inv :=
      e.eq_comp_inv.mpr he
    rw [hf]
    exact e.symm.commRingCatIsoToRingEquiv.finite.comp hfinite

/-- The generic point lies in the image, and the integral structure morphism has closed image. -/
theorem surjective_fromNormalization : Function.Surjective (fromNormalization X) := by
  let g := genericPointMorphism X
  have : IsDominant g := by
    constructor
    refine (dense_iff_closure_eq.mpr (genericPoint_spec X)).mono ?_
    rw [Set.singleton_subset_iff]
    exact ⟨IsLocalRing.closedPoint X.functionField, X.fromSpecStalk_closedPoint⟩
  have : IsDominant (g.toNormalization ≫ g.fromNormalization) :=
    g.toNormalization_fromNormalization.symm ▸ ‹IsDominant g›
  have : IsDominant g.fromNormalization := IsDominant.of_comp g.toNormalization _
  exact (inferInstance : AlgebraicGeometry.Surjective g.fromNormalization).surj

/-- Inverting the nonzero elements of the original domain in its integral closure
gives the original function field. -/
private theorem isLocalization_integralClosure (A K : Type u) [CommRing A] [IsDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K] :
    IsLocalization (A⁰.map (algebraMap A (integralClosure A K))) K := by
  let B := integralClosure A K
  refine (isLocalization_iff _ _).mpr ⟨?_, ?_, ?_⟩
  · rintro ⟨_, a, ha, rfl⟩
    change IsUnit (algebraMap B K (algebraMap A B a))
    rw [← IsScalarTower.algebraMap_apply]
    exact IsLocalization.map_units K (⟨a, ha⟩ : A⁰)
  · intro z
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj A⁰ z
    refine ⟨⟨algebraMap A B a, ⟨algebraMap A B s, ⟨s, s.2, rfl⟩⟩⟩, ?_⟩
    change z * algebraMap B K (algebraMap A B (s : A)) = algebraMap B K (algebraMap A B a)
    simpa only [← IsScalarTower.algebraMap_apply A B K] using hs
  · intro a b hab
    have hab' : a = b := Subtype.ext hab
    exact ⟨1, by rw [hab']⟩

set_option backward.isDefEq.respectTransparency false in
/-- Base change of normalization along the canonical function-field point is the identity. -/
theorem genericPullback :
    IsPullback (genericPointMorphism X).toNormalization (𝟙 (Spec X.functionField))
      (fromNormalization X) (genericPointMorphism X) := by
  let η := genericPoint X
  obtain ⟨_, ⟨U : X.Opens, hU, rfl⟩, hη, _⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ η) isOpen_univ
  let : Nonempty U := ⟨⟨η, hη⟩⟩
  let g := genericPointMorphism X
  let ν := fromNormalization X
  let W := ν ⁻¹ᵁ U
  let K := X.functionField
  let A := Γ(X, U)
  let B := CommRingCat.of (integralClosure A K)
  let i : A ⟶ B := CommRingCat.ofHom (algebraMap A B)
  let j : B ⟶ K := CommRingCat.ofHom (integralClosure A K).val.toRingHom
  let a : A ⟶ K := X.germToFunctionField U
  obtain ⟨e, he, heK⟩ := affineSections X U hU
  let E : W.toScheme ≅ Spec B :=
    (hU.preimage ν).isoSpec ≪≫ Scheme.Spec.mapIso e.symm.op
  have hE : E.hom ≫ Spec.map i = (ν ∣_ U) ≫ hU.isoSpec.hom :=
    affineRestriction_comm X U hU e he
  let T : (Spec K).Opens := ⊤
  have hT : T ≤ g.toNormalization ⁻¹ᵁ W := by
    change _ ≤ g.toNormalization ⁻¹ᵁ g.fromNormalization ⁻¹ᵁ U
    rw [← Scheme.Hom.comp_preimage, g.toNormalization_fromNormalization, genericPreimage X U]
  have heApp : e.inv ≫ g.toNormalization.appLE W T hT =
      j ≫ (Scheme.ΓSpecIso K).inv := by
    rw [← cancel_mono (Scheme.ΓSpecIso K).hom, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, ← heK, Iso.inv_hom_id_assoc]
  have hSpec : g.toNormalization.resLE W T hT ≫ E.hom = T.ι ≫ Spec.map j := by
    change _ ≫ (W.toSpecΓ ≫ Spec.map e.inv) = _
    rw [← Category.assoc, ← Scheme.Opens.toSpecΓ_SpecMap_appLE, Category.assoc, ← Spec.map_comp,
      heApp, Spec.map_comp, ← Category.assoc]
    change ((⊤ : (Spec K).Opens).toSpecΓ ≫ Spec.map (Scheme.ΓSpecIso K).inv) ≫ _ = _
    simp [Scheme.Opens.toSpecΓ_top, Category.assoc, T]
  have hLift : Spec.map j ≫ E.inv ≫ W.ι = g.toNormalization := by
    let : IsIso T.ι := (Spec K).topIso.isIso_hom
    rw [← cancel_epi T.ι, ← Category.assoc, ← hSpec, Category.assoc,
      Iso.hom_inv_id_assoc, Scheme.Hom.resLE_comp_ι]
  have hg : Spec.map a ≫ hU.fromSpec = g := by
    exact hU.fromSpecStalk_eq_fromSpecStalk (genericPoint_mem X U)

  let : IsFractionRing A K := functionField_isFractionRing_of_isAffineOpen X U hU
  let : IsLocalization (A⁰.map i.hom) K := isLocalization_integralClosure A K
  have hp : IsPushout i a j (𝟙 K) :=
    CommRingCat.isPushout_of_isLocalization i.hom (RingHom.id K) rfl A⁰
  have hLeft : IsPullback (Spec.map j) (𝟙 (Spec K)) (Spec.map i) (Spec.map a) := by
    simpa using isPullback_SpecMap_of_isPushout i a j (𝟙 K) hp
  have hRight : IsPullback (E.inv ≫ W.ι) (Spec.map i) ν hU.fromSpec := by
    refine (isPullback_morphismRestrict ν U).flip.of_iso
      E (Iso.refl _) hU.isoSpec (Iso.refl _) ?_ ?_ ?_ ?_
    · simp [W]
    · simpa using hE.symm
    · simp
    · simp
  simpa only [hLift, hg] using hLeft.paste_horiz hRight

/-- The projection from the generic fibre to the spectrum of the generic residue field
is an isomorphism. -/
theorem genericFiber :
    IsIso ((fromNormalization X).fiberToSpecResidueField (genericPoint X)) := by
  have := isIso_genericResidue X
  let i := asIso (Spec.map (X.residue (genericPoint X)))
  have h := (genericPullback X).of_iso' i (Iso.refl _) i (Iso.refl _)
    (fst' := i.hom ≫ (genericPointMorphism X).toNormalization) (snd' := 𝟙 _)
    (f' := fromNormalization X) (g' := X.fromSpecResidueField (genericPoint X))
    (by simp) (by simp) (by simp) (by simpa [i] using (fromSpecResidueField_eq X).symm)
  change IsIso (pullback.snd (fromNormalization X) (X.fromSpecResidueField (genericPoint X)))
  have hproj : pullback.snd _ _ = h.isoPullback.inv := by
    rw [← cancel_epi h.isoPullback.hom, h.isoPullback_hom_snd, Iso.hom_inv_id]
  rw [hproj]
  infer_instance

end SchemeFoundations.NormalizationAffineComparison
