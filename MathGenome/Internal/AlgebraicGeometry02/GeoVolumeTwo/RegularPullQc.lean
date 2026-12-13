import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.QuasiCoherentAffineTest
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RegularEmbeddingDualizingSheaf
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.RegularPullQc
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ClosedDerivedPullback
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.AffineQuotientCohomology
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.RegularChartQuotients
import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import Mathlib.Algebra.Homology.GrothendieckAbelian

/-!
# Derived pullback along a regular closed immersion

Compute pullback on a cellular resolution. Each term has projective stalks,
so on a regular chart the pushed pullback is a succession of quotients by
nonzerodivisors. The homology sequence of each quotient preserves
quasi-coherence. Finally, reflect quasi-coherence on the preimages of the
charts using the localization criterion.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomologicalComplex
open Specs.SchemeFoundations.RegularEmbeddingDualizingSheaf (RegularChart)
universe u
noncomputable section
namespace GeoVolumeTwo.RegularPullQc
open ClosedDerivedPullback
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section
variable {C D : Type (u+1)} [Category.{u} C] [Category.{u} D] [Abelian C] [Abelian D]
  [IsGrothendieckAbelian.{u} C] (L : C ⥤ D) [L.IsLeftAdjoint] [L.Additive]
  (G : C) [Projective (L.obj G)]
set_option synthInstance.maxHeartbeats 60000
open ZeroObject MorphismProperty

omit [Abelian D] in
lemma liftZero {A B U V : D} (j : A ⟶ B) (p : U ⟶ V) [Epi p]
    (h : IsZero A) [Projective B] : HasLiftingProperty j p where
  sq_hasLift {_f g} _ := ⟨⟨{
    l := Projective.factorThru g p
    fac_left := h.eq_of_src _ _
    fac_right := Projective.factorThru_comp _ _ }⟩⟩

omit [IsGrothendieckAbelian.{u} C] [L.IsLeftAdjoint] in
lemma diskProjective (j n : ℤ) : Projective (L.obj ((disk G j).X n)) := by
  by_cases h : n = j
  · subst n
    exact Projective.of_iso (L.mapIso (doubleXIso₀ (𝟙 G)
      (show (ComplexShape.up ℤ).Rel j (j+1) from rfl))).symm inferInstance
  by_cases k : n = j+1
  · subst n
    exact Projective.of_iso (L.mapIso (doubleXIso₁ (𝟙 G)
      (show (ComplexShape.up ℤ).Rel j (j+1) from rfl) (by omega))).symm inferInstance
  exact (L.map_isZero (isZero_double_X _ _ _ h k)).projective

/-- The cells become split inclusions with projective complement after
evaluation followed by L. Transfer their lifting property by adjunction. -/
theorem termProjective (K : Ch C) (n : ℤ) :
    Projective (L.obj (((resolution G).obj K).X n)) where
  factors {U V} g p hp := by
    let F := eval C (.up ℤ) n ⋙ L
    have : LocallySmall.{u} (Ch C) := locallySmall_self _
    have : LocallySmall.{u} (Ch C)ᵒᵖ := locallySmall_self _
    have : LocallySmall.{u} D := locallySmall_self _
    have : PreservesColimitsOfSize.{u,u} F := by
      constructor
      intro J hJ
      have : PreservesColimitsOfShape J (eval C (.up ℤ) n) := by infer_instance
      have : PreservesColimitsOfShape J L := by infer_instance
      unfold F
      infer_instance
    have : F.IsLeftAdjoint := isLeftAdjoint_of_preservesColimits_of_isSeparating.{u}
      (P := .singleton (separator (Ch C))) (isSeparator_separator _) F
    let a := Adjunction.ofIsLeftAdjoint F
    have hr : (cells G).rlp (F.rightAdjoint.map p) := by
      intro A B j hj
      apply (a.hasLiftingProperty_iff j p).mp
      change ofHoms (fun k : ℤ => boundary G k) j ∨
        ofHoms (fun k : ℤ => (0 : (0 : Ch C) ⟶ disk G k)) j at hj
      rcases hj with h | h <;> obtain ⟨k⟩ := h
      · by_cases e : n = k+1
        · subst n
          change HasLiftingProperty (L.map ((boundary G k).f (k+1))) p
          rw [boundary, mkHomFromSingle_f]
          infer_instance
        · have : Projective (F.obj (disk G k)) := diskProjective L G k n
          exact liftZero _ p (L.map_isZero (isZero_single_obj_X (.up ℤ) (k+1) G n e))
      · have : Projective (F.obj (disk G k)) := diskProjective L G k n
        exact liftZero _ p (F.map_isZero (isZero_zero _))
    have hl := (a.hasLiftingProperty_iff _ p).mpr (resolution_llp G K _ hr)
    let sq : CommSq 0 (F.map (0 : 0 ⟶ (resolution G).obj K)) p g :=
      ⟨(F.map_isZero (isZero_zero _)).eq_of_src _ _⟩
    exact ⟨sq.lift, sq.fac_right⟩
end

variable {Z X : Scheme.{u}} (i : Z ⟶ X)
open LinearAlgebraicGroups.FlatCohomology
open private moduleStalkAdjunction from MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.FlatPullback

theorem projectiveStalk (K : Ch X.Modules) (n : ℤ) (x : X) :
    Projective ((stalk x).obj (((resolution (generator X)).obj K).X n)) := by
  have : (stalk x).IsLeftAdjoint := (moduleStalkAdjunction x).isLeftAdjoint
  have : (stalk x).Additive := by
    let := preservesBinaryBiproducts_of_preservesBinaryCoproducts (stalk x)
    exact Functor.additive_of_preservesBinaryBiproducts _
  have : Projective ((stalk x).obj (generator X)) := generator_projective x
  exact termProjective (stalk x) (generator X) K n

/-- Reduction to an ordinary, termwise pullback on a complex whose terms
have projective stalks. No condition on the terms of the input representative
is required. -/
theorem mapsQc_of_termwise
    (step : ∀ L : Ch X.Modules, (∀ (n : ℤ) (x : X), Projective ((stalk x).obj (L.X n))) →
      (∀ n, (L.homology n).IsQuasicoherent) →
      ∀ n, (((pullComplex i).obj L).homology n).IsQuasicoherent)
    [PreservesFiniteColimits (Scheme.Modules.pushforward i)]
    (P : DerivedCategory X.Modules ⥤ DerivedCategory Z.Modules)
    (a : P ⊣ (Scheme.Modules.pushforward i).mapDerivedCategory)
    (K : DerivedCategory X.Modules)
    (h : ∀ n : ℤ, ((DerivedCategory.homologyFunctor X.Modules n).obj K).IsQuasicoherent)
    (n : ℤ) :
    ((DerivedCategory.homologyFunctor Z.Modules n).obj (P.obj K)).IsQuasicoherent := by
  let Q : Ch X.Modules ⥤ DerivedCategory X.Modules := DerivedCategory.Q
  let A := Q.objPreimage K
  let e : Q.obj A ≅ K := Q.objObjPreimageIso K
  let L := (resolution (generator X)).obj A
  have hL (m : ℤ) : (L.homology m).IsQuasicoherent := by
    have := augmentation_quasiIso (generator_separates X) A
    let b : L.homology m ≅ (DerivedCategory.homologyFunctor X.Modules m).obj K :=
      isoOfQuasiIsoAt ((augmentation (generator X)).app A) m ≪≫
      ((DerivedCategory.homologyFunctorFactors X.Modules m).app A).symm ≪≫
      (DerivedCategory.homologyFunctor X.Modules m).mapIso e
    exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso b.symm (h m)
  let b : (DerivedCategory.homologyFunctor Z.Modules n).obj (P.obj K) ≅
      ((pullComplex i).obj L).homology n :=
    (DerivedCategory.homologyFunctor Z.Modules n).mapIso
      (P.mapIso e.symm ≪≫ (resolutionComparison i a).app A) ≪≫
      (DerivedCategory.homologyFunctorFactors Z.Modules n).app ((pullComplex i).obj L)
  exact (SheafOfModules.isQuasicoherent Z.ringCatSheaf).prop_of_iso b.symm
    (step L (projectiveStalk A) hL n)

open Specs.SchemeFoundations.RegularEmbeddingDualizingSheaf (chartRing chartScheme chartRestriction)

def HasQc {Y : Scheme.{u}} (A : Ch Y.Modules) : Prop :=
  ∀ n : ℤ, (A.homology n).IsQuasicoherent

variable (c : ℕ)

abbrev pushThenRestrict (B : RegularChart i c) :=
  Scheme.Modules.pushforward i ⋙ chartRestriction B

open scoped ModuleCat.Algebra
open TopologicalSpace

lemma reflectPowers {R S : CommRingCat.{u}} (φ : R ⟶ S)
    {M N : ModuleCat.{u} S} (f : M ⟶ N) (r : R)
    (h : IsLocalizedModule (.powers r) ((ModuleCat.restrictScalars φ.hom).map f).hom) :
    IsLocalizedModule (.powers (φ r)) f.hom := by
  algebraize [φ.hom]
  change IsLocalizedModule (.powers (algebraMap R S r)) f.hom
  rw [← Algebra.algebraMapSubmonoid_powers, IsLocalizedModule.restrictScalars_iff]
  exact h

theorem affineReflect {R S : CommRingCat.{u}} (φ : R ⟶ S)
    (hs : Function.Surjective φ) (M : (Spec S).Modules)
    (h : ((Scheme.Modules.pushforward (Spec.map φ)).obj M).IsQuasicoherent) :
    M.IsQuasicoherent := by
  rw [isQuasicoherent_iff_isIso_fromTildeΓ, isIso_fromTildeΓ_iff_isLocalizing] at h ⊢
  rw [← Functor.comp_obj,
    isLocalizing_iff_of_iso ((pushforwardCompModulesSpecToSheafIso φ).app M)] at h
  intro s
  obtain ⟨r, rfl⟩ := hs s
  exact reflectPowers φ _ r (h r)

open SchemeFoundations.QuasiCoherentAffineTest
open private moduleQC_of_cover from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.QuasiCoherentAffineTest

theorem reflectCharts [IsClosedImmersion i]
    (cover : ∀ z : Z, ∃ B : RegularChart i c, i z ∈ B.U.1)
    (M : Z.Modules)
    (h : ∀ B : RegularChart i c, ((pushThenRestrict i c B).obj M).IsQuasicoherent) :
    M.IsQuasicoherent := by
  choose B hB using cover
  let U : Z → Z.Opens := fun z => i ⁻¹ᵁ (B z).U.1
  have hc : IsOpenCover U := by
    apply top_unique
    intro z _
    exact Opens.mem_iSup.mpr ⟨z, hB z⟩
  refine moduleQC_of_cover M U hc (fun z => (B z).U.2.preimage i) ?_
  intro z
  let W := (B z).U
  obtain ⟨_, _, p, _⟩ := SchemeFoundations.AffineModuleOperations.affine_chart_comparison i W.2
  apply affineReflect (i.app W.1) (i.app_surjective W.1 W.2)
  exact (SheafOfModules.isQuasicoherent (Spec (chartRing (B z))).ringCatSheaf).prop_of_iso
    (p.app M) (h (B z))

/-- Any left adjoint to derived pushforward along a regular closed immersion
preserves quasi-coherent cohomology in every degree. -/
theorem mapsQc {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] (c : ℕ)
    (cover : ∀ z : Z, ∃ B : RegularChart i c, i z ∈ B.U.1)
    [PreservesFiniteColimits (Scheme.Modules.pushforward i)]
    (P : DerivedCategory X.Modules ⥤ DerivedCategory Z.Modules)
    (a : P ⊣ (Scheme.Modules.pushforward i).mapDerivedCategory)
    (K : DerivedCategory X.Modules)
    (h : ∀ n : ℤ, ((DerivedCategory.homologyFunctor X.Modules n).obj K).IsQuasicoherent)
    (n : ℤ) :
    ((DerivedCategory.homologyFunctor Z.Modules n).obj (P.obj K)).IsQuasicoherent := by
  refine mapsQc_of_termwise i ?_ P a K h n
  intro L hproj hL m
  apply reflectCharts i c cover
  intro B
  have : PreservesFiniteLimits (chartRestriction B) :=
    SchemeFoundations.RegularEmbeddingDualizingSheaf.ChartModels.chartRestrictionLimits B
  have : PreservesFiniteColimits (chartRestriction B) :=
    SchemeFoundations.RegularEmbeddingDualizingSheaf.ChartModels.chartRestrictionColimits B
  have : PreservesFiniteLimits (pushThenRestrict i c B) := by unfold pushThenRestrict; infer_instance
  have : PreservesFiniteColimits (pushThenRestrict i c B) := by unfold pushThenRestrict; infer_instance
  obtain ⟨D, path, ⟨e⟩⟩ := RegularChartQuotients.tower i c L hproj B
  have hD : HasQc D := by
    clear e
    induction path with
    | refl =>
      intro j
      have : (L.sc j).homology.IsQuasicoherent := hL j
      exact (SheafOfModules.isQuasicoherent (chartScheme B).ringCatSheaf).prop_of_iso
        ((L.sc j).mapHomologyIso (chartRestriction B)).symm
        (Scheme.Modules.isQuasicoherent_restrictFunctor _ _)
    | tail _ s ih => exact AffineQuotientCohomology.propagate (chartRing B) _ _ s ih
  exact (SheafOfModules.isQuasicoherent (chartScheme B).ringCatSheaf).prop_of_iso
    ((HomologicalComplex.homologyFunctor _ _ m).mapIso e ≪≫
      (((pullComplex i).obj L).sc m).mapHomologyIso (pushThenRestrict i c B)) (hD m)

end GeoVolumeTwo.RegularPullQc
