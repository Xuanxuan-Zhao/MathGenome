import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Normalization
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteNormalizationTheorem
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry nonZeroDivisors
open SchemeFoundations SchemeFoundations.IntegralSchemeNormalization
open private genericPreimage ambientIso app_ambientIso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.NormalizationAffineComparison
open private genericPointMorphism_dominant from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.NormalizationDominantFactorization
universe u
noncomputable section
namespace GeoVolumeTwo.Normalization

theorem ordinary : Specs.GeoVolumeTwo.Normalization.ordinary.{u} :=
  FiniteNormalizationTheorem.finiteNormalization

variable (X : Scheme.{u}) [IsIntegral X] (L : Type u) [Field L] [Algebra X.functionField L]

private lemma preimageTop (U : X.Opens) [Nonempty U] :
    extensionPoint X L ⁻¹ᵁ U = ⊤ := by
  rw [extensionPoint, Scheme.Hom.comp_preimage, genericPreimage X U, Scheme.Hom.preimage_top]

private def fieldIso (U : X.Opens) [Nonempty U] :
    Γ(Spec (.of L), extensionPoint X L ⁻¹ᵁ U) ≅ CommRingCat.of L :=
  (Spec (.of L)).presheaf.mapIso (eqToIso (preimageTop X L U).symm).op ≪≫
    Scheme.ΓSpecIso (.of L)

private lemma fieldIso_app (U : X.Opens) [Nonempty U] :
    (extensionPoint X L).app U ≫ (fieldIso X L U).hom =
      X.germToFunctionField U ≫ CommRingCat.ofHom (algebraMap X.functionField L) := by
  let a := Spec.map (CommRingCat.ofHom (algebraMap X.functionField L))
  have h : (genericPointMorphism X).appLE U ⊤ (genericPreimage X U).ge ≫
      (Scheme.ΓSpecIso X.functionField).hom = X.germToFunctionField U :=
    app_ambientIso X U
  change (a ≫ genericPointMorphism X).appLE U ⊤ (preimageTop X L U).ge ≫
    (Scheme.ΓSpecIso (.of L)).hom = _
  have c := Scheme.Hom.appLE_comp_appLE a (genericPointMorphism X) U ⊤ ⊤
    (genericPreimage X U).ge (by rw [Scheme.Hom.preimage_top])
  rw [← c, ← h]
  exact (Category.assoc _ _ _).trans ((congrArg
    (fun z => (genericPointMorphism X).appLE U ⊤ (genericPreimage X U).ge ≫ z)
    (Scheme.ΓSpecIso_naturality (R := X.functionField) (S := .of L)
      (CommRingCat.ofHom (algebraMap X.functionField L)))).trans (Category.assoc _ _ _).symm)

set_option backward.isDefEq.respectTransparency false in
lemma sections (U : X.Opens) [Nonempty U] (hU : IsAffineOpen U) :
    let p := extensionPoint X L
    let := ((algebraMap X.functionField L).comp (X.germToFunctionField U).hom).toAlgebra
    ∃ e : Γ(p.normalization, p.fromNormalization ⁻¹ᵁ U) ≅
        CommRingCat.of (integralClosure Γ(X,U) L),
        p.fromNormalization.app U ≫ e.hom = CommRingCat.ofHom (algebraMap _ _) := by
  intro p
  let := ((algebraMap X.functionField L).comp (X.germToFunctionField U).hom).toAlgebra
  let := (p.app U).hom.toAlgebra
  let b : Γ(Spec (.of L), p ⁻¹ᵁ U) ≃ₐ[Γ(X,U)] L :=
    AlgEquiv.ofRingEquiv (f := (fieldIso X L U).commRingCatIsoToRingEquiv)
      (fun x => congr($(fieldIso_app X L U) x))
  refine ⟨p.normalizationObjIso hU ≪≫ b.mapIntegralClosure.toRingEquiv.toCommRingCatIso, ?_⟩
  rw [Iso.trans_hom, p.fromNormalization_app hU, Category.assoc, Iso.inv_hom_id_assoc]
  apply CommRingCat.hom_ext
  exact RingHom.ext fun x => b.mapIntegralClosure.commutes x

set_option backward.isDefEq.respectTransparency false in
omit [IsIntegral X] in
lemma liftGeneric {T Y : Scheme.{u}} [IsIntegral Y] (hY : Y.IsNormal)
    (ν : T ⟶ X) [IsIntegralHom ν] (f : Y ⟶ X)
    (b : Spec Y.functionField ⟶ T) (hb : b ≫ ν = genericPointMorphism Y ≫ f) :
    ∃! g : Y ⟶ T, g ≫ ν = f ∧ genericPointMorphism Y ≫ g = b := by
  let q := genericPointMorphism Y
  have := NormalizationDominantFactorization.isIso_fromNormalization_of_isNormal hY
  have := genericPointMorphism_dominant Y
  let w := pullback.lift b q hb
  have hw : q = w ≫ pullback.snd ν f := (pullback.lift_snd _ _ _).symm
  let d := q.normalizationDesc w _ hw
  let g := inv (fromNormalization Y) ≫ d ≫ pullback.fst ν f
  have hd : d ≫ pullback.snd ν f = fromNormalization Y := q.normalizationDesc_comp w _ hw
  have hg : g ≫ ν = f := by
    dsimp only [g]
    rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc d, hd,
      IsIso.inv_hom_id_assoc]
  have hg' : q ≫ g = b := by
    have hq : q ≫ inv (fromNormalization Y) = q.toNormalization :=
      (IsIso.comp_inv_eq _).mpr q.toNormalization_fromNormalization.symm
    dsimp only [g]
    rw [← Category.assoc, hq, ← Category.assoc, q.toNormalization_normalizationDesc w _ hw]
    exact pullback.lift_fst _ _ _
  exact ⟨g, ⟨hg, hg'⟩, fun g' h => ext_of_isDominant_of_isSeparated ν
    (h.1.trans hg.symm) q (h.2.trans hg'.symm)⟩

variable [Module.Finite X.functionField L]

lemma normalExtension : (extensionPoint X L).normalization.IsNormal := by
  let p := extensionPoint X L
  intro x
  obtain ⟨_, ⟨U, hU, rfl⟩, hx, _⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (p.fromNormalization x)) isOpen_univ
  let : Nonempty U := ⟨⟨_, hx⟩⟩
  let := ((algebraMap X.functionField L).comp (X.germToFunctionField U).hom).toAlgebra
  let : IsScalarTower Γ(X,U) X.functionField L := IsScalarTower.of_algebraMap_eq' rfl
  let := functionField_isFractionRing_of_isAffineOpen X U hU
  obtain ⟨e, _⟩ := sections X L U hU
  let W := p.fromNormalization ⁻¹ᵁ U
  let y : W := ⟨x, hx⟩
  let : Nonempty W := ⟨y⟩
  let : IsIntegrallyClosed (integralClosure Γ(X,U) L) :=
    integralClosure.isIntegrallyClosedOfFiniteExtension X.functionField
  let : IsIntegrallyClosed Γ(p.normalization,W) :=
    IsIntegrallyClosed.of_equiv e.symm.commRingCatIsoToRingEquiv
  let hW := hU.preimage p.fromNormalization
  let := p.normalization.presheaf.algebra_section_stalk y
  let := hW.isLocalization_stalk y
  refine ⟨inferInstance, isIntegrallyClosed_of_isLocalization _
    (hW.primeIdealOf y).asIdeal.primeCompl ?_⟩
  exact fun _ ha => mem_nonZeroDivisors_iff_ne_zero.mpr fun h =>
    ha (h.symm ▸ (hW.primeIdealOf y).asIdeal.zero_mem)

set_option backward.isDefEq.respectTransparency false in
lemma finiteExtension (k : Type u) [Field k] (s : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType s] [QuasiCompact s] : IsFinite (extensionPoint X L).fromNormalization := by
  let p := extensionPoint X L
  refine { toIsAffineHom := inferInstance, finite_app := fun U hU => ?_ }
  rcases U.1.eq_empty_or_nonempty with h | h
  · have h0 : U = ⊥ := SetLike.ext' h
    subst U
    have : Subsingleton Γ(p.normalization, p.fromNormalization ⁻¹ᵁ ⊥) := by
      rw [Scheme.Hom.preimage_bot]
      infer_instance
    exact RingHom.Finite.of_surjective _ fun b => ⟨0, Subsingleton.elim _ b⟩
  let : Nonempty U := by simpa using h
  let a : CommRingCat.of k ⟶ Γ(X,U) := (Scheme.ΓSpecIso (.of k)).inv ≫ s.appLE ⊤ U le_top
  let := a.hom.toAlgebra
  have ha : a.hom.FiniteType := (s.finiteType_appLE (isAffineOpen_top _) hU le_top).comp
    (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv.finite.finiteType
  let : Algebra.FiniteType k Γ(X,U) := ha
  let := functionField_isFractionRing_of_isAffineOpen X U hU
  let := ((algebraMap X.functionField L).comp (X.germToFunctionField U).hom).toAlgebra
  let : IsScalarTower Γ(X,U) X.functionField L := IsScalarTower.of_algebraMap_eq' rfl
  let := ((algebraMap Γ(X,U) L).comp (algebraMap k Γ(X,U))).toAlgebra
  let : IsScalarTower k Γ(X,U) L := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨e, he⟩ := sections X L U hU
  have hf : p.fromNormalization.app U =
      CommRingCat.ofHom (algebraMap Γ(X,U) (integralClosure Γ(X,U) L)) ≫ e.inv :=
    e.eq_comp_inv.mpr he
  change (p.fromNormalization.app U).hom.Finite
  rw [hf]
  exact e.symm.commRingCatIsoToRingEquiv.finite.comp (RingHom.finite_algebraMap.mpr
    (finiteIntegralClosureOfAffineDomain k Γ(X,U) X.functionField L).1)

theorem extension : Specs.GeoVolumeTwo.Normalization.extension.{u} := by
  intro X _ L _ _ _ p
  refine ⟨inferInstance, normalExtension X L, inferInstance, ?_, sections X L, ?_,
    finiteExtension X L⟩
  · have : IsDominant p := by
      constructor
      apply dense_iff_inter_open.mpr
      intro U ho hn
      let V : X.Opens := ⟨U, ho⟩
      let : Nonempty V := hn.to_subtype
      let x := IsLocalRing.closedPoint L
      exact ⟨p x, show x ∈ p ⁻¹ᵁ V by rw [show p ⁻¹ᵁ V = ⊤ from preimageTop X L V]; trivial,
        Set.mem_range_self x⟩
    have : IsDominant (p.toNormalization ≫ p.fromNormalization) := by
      rw [p.toNormalization_fromNormalization]; infer_instance
    have : IsDominant p.fromNormalization := IsDominant.of_comp p.toNormalization _
    exact (inferInstance : AlgebraicGeometry.Surjective p.fromNormalization).surj
  · intro Y _ hY f _ a ha
    exact liftGeneric X hY p.fromNormalization f (a ≫ p.toNormalization)
      (by rw [Category.assoc, p.toNormalization_fromNormalization, ha])

private lemma normalAffine (V : X.Opens) [Nonempty V] (hV : IsAffineOpen V)
    (hn : (V : Set X) ⊆ X.normalLocus) : IsIso (fromNormalization X ∣_ V) := by
  have : IsIntegrallyClosed Γ(X,V) := by
    apply IsIntegrallyClosed.of_localization_maximal
    intro P _ hp
    let q : PrimeSpectrum Γ(X,V) := ⟨P, hp.isPrime⟩
    have hv : hV.fromSpec q ∈ V := by
      have hq : hV.fromSpec q ∈ hV.fromSpec.opensRange := Set.mem_range_self q
      rwa [hV.opensRange_fromSpec] at hq
    let := X.presheaf.algebra_section_stalk (⟨_,hv⟩ : V)
    have : IsLocalization.AtPrime (X.presheaf.stalk (hV.fromSpec q)) P :=
      hV.isLocalization_stalk' q hv
    have : IsIntegrallyClosed (X.presheaf.stalk (hV.fromSpec q)) := (hn hv).2
    exact IsIntegrallyClosed.of_equiv
      (IsLocalization.algEquiv P.primeCompl (X.presheaf.stalk (hV.fromSpec q))
        (Localization.AtPrime P)).toRingEquiv
  have := functionField_isFractionRing_of_isAffineOpen X V hV
  obtain ⟨e, he⟩ := NormalizationAffineComparison.affineRestriction X V hV
  have : IsIso (Spec.map (CommRingCat.ofHom
      (algebraMap Γ(X,V) (integralClosure Γ(X,V) X.functionField)))) := by
    apply isIso_SpecMap_iff.mpr
    refine ⟨fun _ _ h => IsFractionRing.injective Γ(X,V) X.functionField
      (congrArg Subtype.val h), fun b => ?_⟩
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral b.property
    exact ⟨a, Subtype.ext ha⟩
  have : IsIso ((fromNormalization X ∣_ V) ≫ hV.isoSpec.hom) := he ▸ inferInstance
  exact IsIso.of_isIso_comp_right _ hV.isoSpec.hom

theorem normalOpen : Specs.GeoVolumeTwo.Normalization.normalOpen.{u} := by
  intro X _ U hn
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := .isomorphisms _) fun x => ?_
  obtain ⟨_, ⟨V,hV,rfl⟩, hx, hsub⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open x.2 U.2
  let : Nonempty V := ⟨⟨_,hx⟩⟩
  let W := U.ι ⁻¹ᵁ V
  have him : U.ι ''ᵁ W = V := by
    unfold W
    rw [U.ι.image_preimage_eq_opensRange_inf, U.opensRange_ι]
    exact inf_eq_right.mpr hsub
  exact ⟨W, hx, ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff
    (morphismRestrictRestrict (fromNormalization X) U W ≪≫ morphismRestrictEq _ him)).mpr
      (normalAffine X V hV (Set.Subset.trans hsub hn))⟩

open Polynomial

lemma integralPi {A ι : Type u} [CommRing A] [Finite ι] {F : ι → Type u}
    [∀ i, CommRing (F i)] [∀ i, Algebra A (F i)] (x : ∀ i, F i) :
    _root_.IsIntegral A x ↔ ∀ i, _root_.IsIntegral A (x i) := by
  classical
  let := Fintype.ofFinite ι
  constructor
  · rintro ⟨f,hm,h⟩ i
    exact ⟨f,hm, (aeval_pi_apply₂ x f i).symm.trans (congrFun h i)⟩
  · intro h
    choose f hm hf using h
    refine ⟨∏ i, f i, monic_prod_of_monic _ _ (fun i _ => hm i), ?_⟩
    funext i
    change aeval x (∏ j, f j) i = 0
    rw [aeval_pi_apply₂, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hf i)

lemma finitePiClosure {A ι : Type u} [CommRing A] [IsNoetherianRing A] [Finite ι]
    (F : ι → Type u) [∀ i, CommRing (F i)] [∀ i, Algebra A (F i)]
    [∀ i, Module.Finite A (integralClosure A (F i))] :
    Module.Finite A (integralClosure A (∀ i, F i)) := by
  let f : integralClosure A (∀ i, F i) →ₗ[A] (∀ i, integralClosure A (F i)) :=
    { toFun := fun x i => ⟨x.val i, (integralPi x.val).mp x.property i⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_injective f fun x y h =>
    Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))

lemma finiteComponent {A : Type u} [CommRing A] [IsNoetherianRing A]
    (k : Type u) [Field k] [Algebra k A] [Algebra.FiniteType k A] (p : minimalPrimes A) :
    Module.Finite A (integralClosure A (componentField p)) := by
  let : p.val.IsPrime := p.property.isPrime
  have tower := IsScalarTower.of_algebraMap_eq' (R := A) (S := A ⧸ p.val) (A := componentField p) rfl
  let := finiteAffineNormalization k (A ⧸ p.val) (componentField p)
  let B := integralClosure (A ⧸ p.val) (componentField p)
  have : Module.Finite A B := Module.Finite.trans (A ⧸ p.val) B
  let f : integralClosure A (componentField p) →ₗ[A] B :=
    { toFun := fun x => ⟨x.val, IsIntegral.tower_top (R := A) x.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_injective f fun _ _ h => Subtype.ext (congrArg (fun z : B => z.val) h)

theorem reducedCharts : Specs.GeoVolumeTwo.Normalization.reducedCharts.{u} := by
  intro A _ _ _
  let : Finite (minimalPrimes A) := (minimalPrimes.finite_of_isNoetherianRing A).to_subtype
  constructor
  · intro x
    rw [integralPi]
    apply forall_congr'
    intro p
    have tower := IsScalarTower.of_algebraMap_eq' (R := A) (S := A ⧸ p.val) (A := componentField p) rfl
    exact ⟨fun h => h.tower_top, isIntegral_trans _⟩
  · intro k _ _ _
    let : ∀ p : minimalPrimes A, Module.Finite A (integralClosure A (componentField p)) :=
      finiteComponent k
    exact finitePiClosure componentField

end GeoVolumeTwo.Normalization
