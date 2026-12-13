import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierRestrictionStalks
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PointBlowupColengthDescent
import MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.CoefficientRings.CompleteRegularPowerSeries
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.NormalizationOnNormalLocus
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FactoringThroughTargetPointBlowup
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.RegularModelHOne
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Leray
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ExceptionalSet
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PrincipalizingRegularSurfaceIdeals

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Specs.SchemeFoundations.NormalSchemes (isNormal)
open SchemeFoundations.LineBundles (unit)
open Specs.SchemeFoundations.AcyclicPushforwardCohomology
universe u
noncomputable section
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
namespace GeoVolumeTwo.RegularModelHOne
variable {X Y : Scheme.{u}}

abbrev Vanishes (X : Scheme.{u}) := Subsingleton ((cohomology (X := X) ⊤ 1).obj (unit X))

open private allApp from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ExceptionalSet
variable [IsIntegral Y] [IsIntegral X]
theorem structureIso (f : Y ⟶ X) [IsProper f] [IsDominant f] [IsIso (f.stalkMap (genericPoint Y))]
    (hn : isNormal X) : IsIso (Leray.structureMap f) := by
  have e : Leray.structureMap f =
      (show unit X ⟶ (Scheme.Modules.pushforward f).obj (unit Y) from
        SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) :=
    (Adjunction.homEquiv_unit (Scheme.Modules.pullbackPushforwardAdjunction f)
      (unit X) (unit Y) (SchemeFoundations.LineBundles.pullbackUnitIso f).hom).symm.trans
      (SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
        (F := TopologicalSpace.Opens.map f.base) f.toRingCatSheafHom)
  rw [e]
  apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
  intro U
  have := allApp f hn U
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  exact ConcreteCategory.bijective_of_isIso (f.app U)

theorem descend (f : Y ⟶ X) [IsProper f] [IsDominant f] [IsIso (f.stalkMap (genericPoint Y))]
    (hn : isNormal X) (h : Vanishes Y) : Vanishes X := by
  have := structureIso f hn
  obtain ⟨L, E, _⟩ := SchemeFoundations.AcyclicPushforwardCohomology.leray f ⊤
  obtain ⟨d, hd⟩ := Leray.pullback f ⊤ L E
  have hs : Subsingleton ((cohomology (f ⁻¹ᵁ ⊤) 1).obj (unit Y)) := by
    rw [Scheme.Hom.preimage_top]
    exact h
  exact ⟨fun x y => (ModuleCat.mono_iff_injective _).mp hd.mono (hs.elim _ _)⟩

open Specs.SchemeFoundations.RegularSurfaceBirationalIsomorphismLocus (regularSurface)
open Specs.SchemeFoundations.PrincipalizingRegularSurfaceIdeals
open Specs.SchemeFoundations.BlowupOfIdeal
open Specs.SchemeFoundations.IntegralSchemeNormalization
open private blowup_isProper pointBlowup_birational blowupSequence_properties
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FactoringThroughTargetPointBlowup
open private map_genericPoint from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RegularSurfaceBirationalIsomorphismLocus
open private isIso_stalkMap_of_restrict from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RegularSurfacePointBlowupGlobalization
open private exists_basicOpen_isIso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.NormalizationOnNormalLocus

theorem normal (hr : regularSurface X) : isNormal X := by
  intro x
  have := hr.2 x
  exact ⟨inferInstance, (AdvCommAlg.Normality.isNormal_iff_isIntegrallyClosed _).mp
    (AdvCommAlg.Normality.isNormal_of_regular_at_every_prime _
      (fun p => AdvCommAlg.CohenMacaulay.regularLocal_localization_atPrime _ p.asIdeal))⟩

/-- A lift through a proper map which is an isomorphism around the generic point
is again proper, dominant and an isomorphism on generic stalks. -/
theorem liftProperties {Z : Scheme.{u}} [IsIntegral Z] (f : Y ⟶ X)
    [IsProper f] [IsDominant f] [IsIso (f.stalkMap (genericPoint Y))]
    (g : Y ⟶ Z) (b : Z ⟶ X) [IsProper b] (he : g ≫ b = f)
    (U : X.Opens) (hu : genericPoint X ∈ U) [IsIso (b ∣_ U)] :
    IsProper g ∧ IsDominant g ∧ IsIso (g.stalkMap (genericPoint Y)) := by
  subst f
  have hb : IsDominant b := IsDominant.of_comp g b
  have hg : b (g (genericPoint Y)) = genericPoint X := map_genericPoint (g ≫ b)
  have hz := map_genericPoint b
  let v : b ⁻¹ᵁ U := ⟨g (genericPoint Y), show b (g (genericPoint Y)) ∈ U by rwa [hg]⟩
  let w : b ⁻¹ᵁ U := ⟨genericPoint Z, show b (genericPoint Z) ∈ U by rwa [hz]⟩
  have h : (b ∣_ U) v = (b ∣_ U) w := by
    apply Subtype.ext
    simpa only [morphismRestrict_base_coe] using hg.trans hz.symm
  have hη : g (genericPoint Y) = genericPoint Z :=
    congrArg Subtype.val ((b ∣_ U).injective h)
  refine ⟨IsProper.of_comp g b, ⟨?_⟩, ?_⟩
  · rw [DenseRange, dense_iff_closure_eq]
    apply Set.eq_univ_of_univ_subset
    rw [← (genericPoint_spec Z).def]
    exact closure_mono (Set.singleton_subset_iff.mpr ⟨_, hη⟩)
  · have := isIso_stalkMap_of_restrict b U (g (genericPoint Y)) (hg.symm ▸ hu)
    have hc : IsIso ((g ≫ b).stalkMap (genericPoint Y)) := inferInstance
    rw [Scheme.Hom.stalkMap_comp] at hc
    exact (isIso_comp_left_iff _ _).mp hc
open scoped TensorProduct

open Specs.SchemeFoundations.BlowingUpRegularSurfacePoints
open private structureQC from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PointBlowupColengthDescent
open private fromSpecStalk_flat pointIdeal_fromSpecStalk pointIdeal_support
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RegularSurfacePointBlowupGlobalization
open private heightOne_or_heightTwo_of_closedPoint
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FactoringThroughTargetPointBlowup

set_option maxHeartbeats 800000

omit [IsIntegral X] [IsIntegral Y] in
/-- Flat base change detects vanishing at the image point because a flat local
homomorphism is faithfully flat. -/
theorem zeroStalkOfSquare {W T : Scheme.{u}} {a : W ⟶ Y} {b : W ⟶ T}
    {f : Y ⟶ X} {g : T ⟶ X} (sq : IsPullback a b f g) [IsProper f] [Flat g]
    (hz : IsZero ((higherDirectImage b 1).obj (unit W))) (t : T) :
    Subsingleton (((higherDirectImage f 1).obj (unit Y)).presheaf.stalk (g t)) := by
  let M := (higherDirectImage f 1).obj (unit Y)
  have : M.IsQuasicoherent :=
    SchemeFoundations.FlatHigherImageBaseChange.quasiCoherent f _ (structureQC Y) 1
  have := Leray.flatImages sq (unit Y) (structureQC Y) 1
  let e : (Scheme.Modules.pullback g).obj M ≅ (higherDirectImage b 1).obj (unit W) :=
    asIso (Specs.SchemeFoundations.HigherImageBaseChangeMap.comparisonValueOnSquare sq 1 (unit Y)) ≪≫
      (higherDirectImage b 1).mapIso (SchemeFoundations.LineBundles.pullbackUnitIso a)
  let A := X.presheaf.stalk (g t)
  let B := T.presheaf.stalk t
  let : Algebra A B := (g.stalkMap t).hom.toAlgebra
  have : Module.Flat A B := Flat.stalkMap g t
  have : IsLocalHom (algebraMap A B) := g.toLRSHom.prop t
  have : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  obtain ⟨i⟩ := SchemeFoundations.CartierRestrictionStalks.pullbackStalkTensor g M t
  have : Subsingleton (((Scheme.Modules.pullback g).obj M).presheaf.stalk t) :=
    AddCommGrpCat.isZero_iff_subsingleton.mp
      ((Scheme.Modules.toPresheaf T ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} t).map_isZero
        (hz.of_iso e))
  have : Subsingleton (B ⊗[A] (M.presheaf.stalk (g t))) := i.symm.injective.subsingleton
  exact Module.FaithfullyFlat.lTensor_reflects_triviality A B (M.presheaf.stalk (g t))

private theorem tildeZero {R : CommRingCat.{u}} {N : ModuleCat.{u} R} (h : IsZero N) : IsZero (tilde N) :=
  (tilde.functor R).map_isZero h

/-- The two-chart calculation of Volume I, transported to the derived image. -/
theorem localImage (A : Type u) [CommRing A] [IsRegularLocalRing A]
    (hd : ringKrullDim A = 2) : IsZero ((higherDirectImage (π A) 1).obj (unit (Z A))) := by
  have : IsProper (π A) := blowup_isProper (base A) (center A)
  have : IsNoetherian (Z A) := (SchemeFoundations.BlowingUpRegularSurfacePoints.localSurface A hd).2.1
  obtain ⟨e⟩ := ZCoh.localization.2.1 (π A) _ (structureQC _) 1
  exact (tildeZero
    (SchemeFoundations.PointBlowupColengthDescent.structureHOne A hd)).of_iso e.symm

theorem pointImage [IsNoetherian X] (hr : regularSurface X) (p : X)
    (hp : IsClosed ({p} : Set X)) :
    IsZero ((higherDirectImage (pointBlowup X p).hom 1).obj (unit (pointBlowup X p).left)) := by
  let I := pointIdeal X p
  let f := (pointBlowup X p).hom
  have : IsProper f := blowup_isProper X I
  rcases heightOne_or_heightTwo_of_closedPoint hr hp with hd | hd
  · have : IsIso f := ((SchemeFoundations.BlowingUpRegularSurfacePoints.globalSurface
      X hr.2 hr.1 p hp).2 hd).2
    have : (unit (pointBlowup X p).left).IsQuasicoherent := structureQC _
    exact ZCoh.acyclicity.2 f _ 1 (by decide)
  let M := (higherDirectImage f 1).obj (unit (pointBlowup X p).left)
  let F := SheafOfModules.toSheaf X.ringCatSheaf
  suffices IsZero (F.obj M) by
    apply (IsZero.iff_id_eq_zero M).mpr
    apply F.map_injective
    exact this.eq_of_src _ _
  apply (TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero _).2
  intro x
  apply AddCommGrpCat.isZero_iff_subsingleton.mpr
  change Subsingleton (M.presheaf.stalk x)
  by_cases hx : x = p
  · subst x
    let A := X.presheaf.stalk p
    have : IsRegularLocalRing A := hr.2 p
    let g := X.fromSpecStalk p
    have : Flat g := fromSpecStalk_flat X p
    have hs : ∃ a : Z A ⟶ (pointBlowup X p).left, IsPullback a (π A) f g := by
      have h : ∃ a : (blowup (Spec A) (imageIdeal I g)).left ⟶ (pointBlowup X p).left,
          IsPullback a (blowup (Spec A) (imageIdeal I g)).hom f g := by
        obtain ⟨_, _, _, _, _, _, _, a, ha, _⟩ :=
          SchemeFoundations.BlowupUniversalProperty.flatBaseChange I g
        exact ⟨a, ha.2⟩
      rwa [pointIdeal_fromSpecStalk hp] at h
    obtain ⟨a, ha⟩ := hs
    have hz : Subsingleton (M.presheaf.stalk (X.fromSpecStalk p (IsLocalRing.closedPoint A))) :=
      zeroStalkOfSquare ha (localImage A hd) _
    rwa [Scheme.fromSpecStalk_closedPoint] at hz
  · let U := I.support.compl
    have hu : x ∈ U := by
      change x ∉ ((pointIdeal X p).support : Set X)
      rw [pointIdeal_support hp]
      exact hx
    have : IsIso (f ∣_ U) := SchemeFoundations.BlowupUniversalProperty.offCenter X I
    have : (unit (f ⁻¹ᵁ U).toScheme).IsQuasicoherent := structureQC _
    exact zeroStalkOfSquare (isPullback_morphismRestrict f U).flip
      (ZCoh.acyclicity.2 _ _ 1 (by decide)) ⟨x, hu⟩

theorem ascend (f : Y ⟶ X) [IsProper f] [IsDominant f] [IsIso (f.stalkMap (genericPoint Y))]
    (hn : isNormal X) (h : Vanishes X)
    (hz : IsZero ((higherDirectImage f 1).obj (unit Y))) : Vanishes Y := by
  have := structureIso f hn
  obtain ⟨L, E, _⟩ := SchemeFoundations.AcyclicPushforwardCohomology.leray f ⊤
  obtain ⟨d, hd⟩ := Leray.pullback f ⊤ L E
  have h₁ : IsZero ((cohomology (X := X) ⊤ 1).obj (unit X)) :=
    ModuleCat.isZero_iff_subsingleton.mpr h
  have h₂ := (SchemeFoundations.DerivedSchemeSections.sections ⊤).map_isZero hz
  have hs := ModuleCat.isZero_iff_subsingleton.mp (hd.exact_f_g.isZero_of_both_isZero h₁ h₂)
  change Subsingleton ((cohomology (f ⁻¹ᵁ ⊤) 1).obj (unit Y)) at hs
  rwa [Scheme.Hom.preimage_top] at hs

omit [IsIntegral Y] in
theorem sequenceVanishes [IsNoetherian X] (hr : regularSurface X) (hv : Vanishes X)
    {S : Set X} {f : Y ⟶ X} {n : ℕ} (s : PointBlowupSequence X S Y f n) : Vanishes Y := by
  induction s with
  | nil => exact hv
  | @snoc W q n prev p hp _ hint _ _ _ ih =>
    obtain ⟨hi, hn, hw, _⟩ := blowupSequence_properties hr prev
    have := blowup_isProper W (pointIdeal W p)
    obtain ⟨hd, he⟩ := pointBlowup_birational hw hp
    exact ascend (pointBlowup W p).hom (normal hw) ih (pointImage hw p hp)

open SchemeFoundations.PrincipalizingRegularSurfaceIdeals
open SchemeFoundations.NormalizationAffineComparison
open SchemeFoundations.NormalizationDominantFactorization

/-- Principalize the ideal, then lift first to the blowup and then to its
normalization. Both lifts preserve the generic stalk isomorphism. -/
theorem normalizedBlowup [IsNoetherian X] (hr : regularSurface X) (hv : Vanishes X)
    (I : X.IdealSheafData) (hi : I ≠ ⊥) [IsIntegral (blowup X I).left]
    [IsFinite (fromNormalization (blowup X I).left)] :
    Vanishes (normalization (blowup X I).left) := by
  have hc : IsCoherentIdeal I := by
    apply (coherentIdeal_iff_finite_affine_generators X I).mpr
    intro U
    have := IsLocallyNoetherian.component_noetherian U
    obtain ⟨s, hs⟩ := IsNoetherian.noetherian (I.ideal U)
    exact ⟨s, hs.symm⟩
  obtain ⟨W, f, n, seq, cart⟩ := principalize X hr.2 hr.1 I hi hc
  obtain ⟨hw, hn, reg, proper, dom, iso⟩ := blowupSequence_properties hr seq
  obtain ⟨g, hg, _⟩ := SchemeFoundations.BlowupUniversalProperty.universalProperty I f cart
  have hu : genericPoint X ∈ I.support.compl := by
    change genericPoint X ∉ (I.support : Set X)
    intro h
    apply hi
    apply Scheme.IdealSheafData.support_eq_top_iff.mp
    apply SetLike.ext'
    apply Set.eq_univ_of_univ_subset
    rw [← (genericPoint_spec X).def]
    exact closure_minimal (Set.singleton_subset_iff.mpr h) I.support.isClosed
  have := blowup_isProper X I
  have := SchemeFoundations.BlowupUniversalProperty.offCenter X I
  obtain ⟨pg, dg, ig⟩ := liftProperties f g (blowup X I).hom hg _ hu
  let B := (blowup X I).left
  have := integral_normalization B
  obtain ⟨j, hj, _⟩ := existsUnique_factorization_of_isIntegral (normal reg) g
  obtain ⟨U, hU, hη, _⟩ := exists_isAffineOpen_mem_and_subset (X := B)
    (show genericPoint B ∈ (⊤ : B.Opens) from trivial)
  obtain ⟨a, ha, ea⟩ := exists_basicOpen_isIso hU hη
    (SchemeFoundations.NormalizationOnNormalLocus.genericPoint_mem_normalLocus B)
  obtain ⟨pj, dj, ij⟩ := liftProperties g j (fromNormalization B) hj _ ha
  exact descend j (normal_normalization B) (sequenceVanishes hr hv seq)

theorem vanishing : Specs.GeoVolumeTwo.RegularModelHOne.vanishing.{u} := by
  intro k _ _ I hi B hB hfin
  let A := MvPowerSeries (Fin 2) k
  obtain ⟨hdom, hreg, _, _, hdim, _⟩ :=
    CommutativeAlgebraNotes.CompleteRegularPowerSeries.overField k 2
  have hr : regularSurface (Spec (surfaceSeriesBase k)) := by
    constructor
    · change topologicalKrullDim (PrimeSpectrum A) = 2
      rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
      exact hdim
    · intro x
      let p : PrimeSpectrum A := x
      have := AdvCommAlg.CohenMacaulay.regularLocal_localization_atPrime A p.asIdeal
      exact IsRegularLocalRing.of_ringEquiv (Spec.stalkIso (CommRingCat.of A) p).symm.commRingCatIsoToRingEquiv
  have hv : Vanishes (Spec (surfaceSeriesBase k)) := by
    have : (unit (Spec (surfaceSeriesBase k))).IsQuasicoherent := structureQC _
    exact ModuleCat.isZero_iff_subsingleton.mp
      (ZCoh.acyclicity.1 (Spec (surfaceSeriesBase k)) (unit _) 1 (by decide))
  exact normalizedBlowup hr hv I hi

end GeoVolumeTwo.RegularModelHOne
