import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.NormalizationAffineComparison
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.NormalizationDominantFactorization
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.RingTheory.LocalProperties.IntegrallyClosed

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

namespace SchemeFoundations.NormalizationDominantFactorization

open IntegralSchemeNormalization

universe u

/-- On a nonempty affine open of a normal integral scheme the section ring is normal. -/
theorem isIntegrallyClosed_sections {Y : Scheme.{u}} [IsIntegral Y] (hY : Y.IsNormal)
    (U : Y.Opens) [Nonempty U] (hU : IsAffineOpen U) : IsIntegrallyClosed Γ(Y, U) := by
  apply IsIntegrallyClosed.of_localization_maximal
  intro p _ hp
  let q : PrimeSpectrum Γ(Y, U) := ⟨p, hp.isPrime⟩
  have hy : hU.fromSpec q ∈ U := by
    have hq : hU.fromSpec q ∈ hU.fromSpec.opensRange := Set.mem_range_self q
    rwa [hU.opensRange_fromSpec] at hq
  let := Y.presheaf.algebra_section_stalk (⟨hU.fromSpec q, hy⟩ : U)
  have : IsLocalization.AtPrime (Y.presheaf.stalk (hU.fromSpec q)) p :=
    hU.isLocalization_stalk' q hy
  have : IsIntegrallyClosed (Y.presheaf.stalk (hU.fromSpec q)) := (hY _).2
  exact IsIntegrallyClosed.of_equiv
    (IsLocalization.algEquiv p.primeCompl (Y.presheaf.stalk (hU.fromSpec q))
      (Localization.AtPrime p)).toRingEquiv

/-- The normalization map of a normal integral scheme is an isomorphism. -/
theorem isIso_fromNormalization_of_isNormal {Y : Scheme.{u}} [IsIntegral Y]
    (hY : Y.IsNormal) : IsIso (fromNormalization Y) := by
  let U (y : Y) := (Y.affineCover.f (Y.affineCover.idx y)).opensRange
  have hcover : iSup U = ⊤ := by
    ext y
    exact ⟨fun _ ↦ trivial, fun _ ↦ TopologicalSpace.Opens.mem_iSup.mpr
      ⟨y, Y.affineCover.covers y⟩⟩
  refine (IsZariskiLocalAtTarget.iff_of_iSup_eq_top
    (P := MorphismProperty.isomorphisms Scheme) U hcover).mpr ?_
  intro y
  have : Nonempty (U y) := ⟨⟨y, Y.affineCover.covers y⟩⟩
  have hU : IsAffineOpen (U y) := isAffineOpen_opensRange (Y.affineCover.f (Y.affineCover.idx y))
  have := isIntegrallyClosed_sections hY (U y) hU
  have := functionField_isFractionRing_of_isAffineOpen Y (U y) hU
  obtain ⟨e, he⟩ := NormalizationAffineComparison.affineRestriction Y (U y) hU
  have hIso : IsIso (Spec.map (CommRingCat.ofHom
      (algebraMap Γ(Y, U y) (integralClosure Γ(Y, U y) Y.functionField)))) := by
    apply isIso_SpecMap_iff.mpr
    constructor
    · intro a b hab
      exact IsFractionRing.injective Γ(Y, U y) Y.functionField (congrArg Subtype.val hab)
    · intro b
      obtain ⟨a, ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral b.property
      exact ⟨a, Subtype.ext ha⟩
  change IsIso (fromNormalization Y ∣_ U y)
  have : IsIso ((fromNormalization Y ∣_ U y) ≫ hU.isoSpec.hom) := he ▸ inferInstance
  exact IsIso.of_isIso_comp_right _ hU.isoSpec.hom

private theorem genericPointMorphism_dominant (Y : Scheme.{u}) [IsIntegral Y] :
    IsDominant (genericPointMorphism Y) := by
  constructor
  refine (dense_iff_closure_eq.mpr (genericPoint_spec Y)).mono ?_
  rw [Set.singleton_subset_iff]
  exact ⟨IsLocalRing.closedPoint Y.functionField, Y.fromSpecStalk_closedPoint⟩

private theorem genericPoint_image {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : Y ⟶ X) [IsDominant f] : f (genericPoint Y) = genericPoint X := by
  apply IsGenericPoint.eq _ (genericPoint_spec X)
  have h := (genericPoint_spec Y).image f.continuous
  rwa [Set.image_univ, f.denseRange.closure_range] at h

private theorem exists_genericPointMap {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : Y ⟶ X) [IsDominant f] :
    ∃ a : Spec Y.functionField ⟶ Spec X.functionField,
      a ≫ genericPointMorphism X = genericPointMorphism Y ≫ f := by
  have h : f (genericPoint Y) ⤳ genericPoint X := by
    rw [genericPoint_image f]
  refine ⟨Spec.map (f.stalkMap (genericPoint Y)) ≫ Spec.map (X.presheaf.stalkSpecializes h), ?_⟩
  rw [Category.assoc, X.SpecMap_stalkSpecializes_fromSpecStalk,
    Scheme.SpecMap_stalkMap_fromSpecStalk]

set_option backward.isDefEq.respectTransparency false in
/-- A dominant morphism from a normal integral scheme lifts uniquely to the
function-field normalization of an integral scheme. -/
theorem existsUnique_factorization_of_isIntegral {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (hY : Y.IsNormal) (f : Y ⟶ X) [IsDominant f] :
    ∃! g : Y ⟶ normalization X, g ≫ fromNormalization X = f := by
  let p := genericPointMorphism X
  let q := genericPointMorphism Y
  let ν := fromNormalization X
  have := isIso_fromNormalization_of_isNormal hY
  have := genericPointMorphism_dominant Y
  obtain ⟨a, ha⟩ := exists_genericPointMap f
  have hGeneric : (a ≫ p.toNormalization) ≫ ν = q ≫ f := by
    simpa [p, q, ν, Category.assoc] using ha
  let T := pullback ν f
  let π : T ⟶ Y := pullback.snd ν f
  have : IsIntegralHom π := inferInstanceAs (IsIntegralHom (pullback.snd ν f))
  let w : Spec Y.functionField ⟶ T := pullback.lift (a ≫ p.toNormalization) q hGeneric
  have hw : q = w ≫ π := (pullback.lift_snd _ _ _).symm
  let δ := q.normalizationDesc w π hw
  let g := inv (fromNormalization Y) ≫ δ ≫ pullback.fst ν f
  have hδ : δ ≫ π = fromNormalization Y := q.normalizationDesc_comp w π hw
  have hg : g ≫ ν = f := by
    have hcomp : pullback.fst ν f ≫ ν = π ≫ f := pullback.condition
    dsimp only [g]
    rw [Category.assoc, Category.assoc, hcomp, ← Category.assoc δ, hδ, IsIso.inv_hom_id_assoc]
  refine ⟨g, hg, fun g' hg' ↦ ?_⟩
  have generic_eq (b : Y ⟶ normalization X) (hb : b ≫ ν = f) :
      q ≫ b = a ≫ p.toNormalization := by
    have h := NormalizationAffineComparison.genericPullback X
    have hc : (q ≫ b) ≫ ν = a ≫ p := by rw [Category.assoc, hb, ha]
    have hl : h.lift (q ≫ b) a hc = a := by simpa using h.lift_snd (q ≫ b) a hc
    simpa only [hl] using (h.lift_fst (q ≫ b) a hc).symm
  exact ext_of_isDominant_of_isSeparated ν (hg'.trans hg.symm) q
    ((generic_eq g' hg').trans (generic_eq g hg).symm)

theorem existsUnique_factorization (k : Type u) [Field k] (X : Scheme.{u}) [IsIntegral X]
    (s : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType s] [QuasiCompact s]
    (Y : Scheme.{u}) [IsIntegral Y] (hY : Y.IsNormal) (f : Y ⟶ X) [IsDominant f] :
    ∃! g : Y ⟶ normalization X, g ≫ fromNormalization X = f :=
  existsUnique_factorization_of_isIntegral hY f

end SchemeFoundations.NormalizationDominantFactorization
