import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.FactoringThroughTargetPointBlowup
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SteinFactorization
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PrincipalizingRegularSurfaceIdeals
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RegularSurfaceBirationalIsomorphismLocus
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperProjectiveSpace
import Batteries.Tactic.OpenPrivate
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Tactic.Ring

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open IsLocalRing
open scoped AlgebraicGeometry

universe u

namespace SchemeFoundations.FactoringThroughTargetPointBlowup

open Specs.SchemeFoundations.FactoringThroughTargetPointBlowup
open Specs.SchemeFoundations.BlowingUpRegularSurfacePoints (pointIdeal)
open Specs.SchemeFoundations.BlowupOfIdeal (blowup imageIdeal)
open Specs.SchemeFoundations.RegularSurfaceBirationalIsomorphismLocus
  (isomorphismLocusValue regularSurface)
open Specs.SchemeFoundations.PrincipalizingRegularSurfaceIdeals
  (PointBlowupSequence noninvertibilityLocus)
open Specs.SchemeFoundations.ClosedSubschemes (idealStalk)
open SchemeFoundations.RegularSurfaceBirationalIsomorphismLocus
  (finiteFiber_iff_mem_isomorphismLocus exceptionalSet_finite)

open private projStructureMapIsProper from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperProjectiveSpace
open private pointIdeal_support isIso_stalkMap_of_restrict
  topologicalKrullDim_eq_iSup_stalk from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RegularSurfacePointBlowupGlobalization
open private map_genericPoint affine_integrallyClosed functionFieldIso
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RegularSurfaceBirationalIsomorphismLocus
open private mem_support_iff_stalk from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PrincipalizingRegularSurfaceIdeals

open Specs.SchemeFoundations.BlowingUpRegularSurfacePoints
open SchemeFoundations.BlowingUpRegularSurfacePoints
open private spec_chart_stalk parameters_exist span_parameters chart_equation_ne_zero
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.BlowingUpRegularSurfacePoints
open private exception_maps_to_closed from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PointBlowupColengthDescent
open private pointBlowup_localization isIso_stalkMap_localBlowup
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PrincipalizingRegularSurfaceIdeals
open private isClosed_singleton_of_coheight_two
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RegularSurfaceBirationalIsomorphismLocus
open private affineIdeal_support from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.BlowingUpRegularSurfacePoints

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem blowup_isProper (Y : Scheme.{u}) [IsLocallyNoetherian Y]
    (I : Y.IdealSheafData) : IsProper (blowup Y I).hom := by
  obtain ⟨M, hM⟩ := SchemeFoundations.BlowupOfIdeal.blowupModel Y I
  obtain ⟨G⟩ := hM ▸ SchemeFoundations.RelativeProj.gluing Y M.algebra
  let cover := Y.openCoverOfIsOpenCover (fun U : Y.affineOpens => U.1)
    (iSup_affineOpens_eq_top Y)
  refine (IsZariskiLocalAtTarget.iff_of_openCover (P := @IsProper) cover).mpr fun U => ?_
  have : IsNoetherianRing Γ(Y, U.1) := IsLocallyNoetherian.component_noetherian U
  obtain ⟨e, _⟩ := SchemeFoundations.BlowupOfIdeal.affineRees M U
  have : Algebra.FiniteType Γ(Y, U.1) (M.algebra.ring U.1) :=
    (inferInstance : Algebra.FiniteType Γ(Y, U.1)
      (reesAlgebra (I.ideal U))).equiv e.symm
  have hproper : IsProper (M.algebra.chartBase U) := by
    have := projStructureMapIsProper (M.algebra.grading U.1) (M.algebra.zero_bijective U.1)
    change IsProper (Specs.SchemeFoundations.ProjAffineBaseChange.structureMap
      (M.algebra.grading U.1) ≫ U.2.isoSpec.inv)
    infer_instance
  let h := (G.isPullback U).flip
  change IsProper (pullback.snd (blowup Y I).hom U.1.ι)
  apply (MorphismProperty.cancel_left_of_respectsIso (P := @IsProper) h.isoPullback.hom _).mp
  rw [h.isoPullback_hom_snd]
  exact hproper

private theorem closedPoint_ne_generic {Y : Scheme.{u}} [IsIntegral Y]
    (hY : regularSurface Y) {y : Y} (hy : IsClosed ({y} : Set Y)) :
    genericPoint Y ≠ y := by
  intro h
  have hs : ({y} : Set Y) = Set.univ := by
    rw [← hy.closure_eq, ← h, (genericPoint_spec Y).def]
  have hdim : topologicalKrullDim Y = 0 := by
    have : Subsingleton Y := ⟨fun a b =>
      (Set.mem_singleton_iff.mp (hs.symm ▸ Set.mem_univ a)).trans
        (Set.mem_singleton_iff.mp (hs.symm ▸ Set.mem_univ b)).symm⟩
    rw [topologicalKrullDim_eq_iSup_stalk]
    have h0 (x : Y) : ringKrullDim (Y.presheaf.stalk x) = 0 := by
      rw [ringKrullDim_stalk_eq_coheight, show x = (⊤ : Y) from Subsingleton.elim ..,
        Order.coheight_top]
      rfl
    simp [h0]
  rw [hY.1] at hdim
  norm_num at hdim

private theorem pointBlowup_range_offCenter {Y : Scheme.{u}} (p y : Y)
    (hp : IsClosed ({p} : Set Y)) (hy : y ≠ p) :
    ∃ x, (blowup Y (pointIdeal Y p)).hom x = y := by
  let I := pointIdeal Y p
  let b := (blowup Y I).hom
  let U := I.support.compl
  have hU : y ∈ U := by
    change y ∉ (I.support : Set Y)
    rw [pointIdeal_support hp]
    exact hy
  have : IsIso (b ∣_ U) := SchemeFoundations.BlowupUniversalProperty.offCenter Y I
  let z : b ⁻¹ᵁ U := inv (b ∣_ U) ⟨y, hU⟩
  refine ⟨z.val, ?_⟩
  have hz : (b ∣_ U) z = (⟨y, hU⟩ : U) := by
    change (inv (b ∣_ U) ≫ b ∣_ U) ⟨y, hU⟩ = _
    simp
  have he := congrArg Subtype.val hz
  rwa [morphismRestrict_base_coe] at he

private theorem pointBlowup_birational {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (hY : regularSurface Y) {p : Y} (hp : IsClosed ({p} : Set Y))
    [IsIntegral (blowup Y (pointIdeal Y p)).left] :
    let b := (blowup Y (pointIdeal Y p)).hom
    IsDominant b ∧ IsIso (b.stalkMap (genericPoint (blowup Y (pointIdeal Y p)).left)) := by
  intro b
  have hne := closedPoint_ne_generic hY hp
  obtain ⟨z, hz⟩ := pointBlowup_range_offCenter p (genericPoint Y) hp hne
  have : IsDominant b := by
    refine ⟨?_⟩
    rw [DenseRange, dense_iff_closure_eq]
    apply Set.eq_univ_of_univ_subset
    rw [← (genericPoint_spec Y).def]
    exact closure_mono (Set.singleton_subset_iff.mpr ⟨z, hz⟩)
  refine ⟨inferInstance, ?_⟩
  let I := pointIdeal Y p
  have : IsIso (b ∣_ I.support.compl) := SchemeFoundations.BlowupUniversalProperty.offCenter Y I
  apply isIso_stalkMap_of_restrict b I.support.compl
  change b (genericPoint _) ∉ (I.support : Set Y)
  rwa [map_genericPoint b, pointIdeal_support hp]

private theorem surjective_of_proper_dominant {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsProper f] [IsDominant f] : Function.Surjective f := by
  intro y
  have h := f.isClosedMap _ isClosed_univ
  rw [Set.image_univ] at h
  have he := f.denseRange.closure_eq
  rw [h.closure_eq] at he
  exact show y ∈ Set.range f by rw [he]; trivial

private theorem pointCenter_of_noninvertible {X Y : Scheme.{u}} (f : X ⟶ Y) {y : Y}
    (hy : IsClosed ({y} : Set Y)) {x : X}
    (hx : x ∈ noninvertibilityLocus (imageIdeal (pointIdeal Y y) f)) : f x = y := by
  by_contra hxy
  have htop : idealStalk (imageIdeal (pointIdeal Y y) f) x = ⊤ := by
    by_contra h'
    have hs := (mem_support_iff_stalk (imageIdeal (pointIdeal Y y) f) x).mpr h'
    change x ∈ ((pointIdeal Y y).comap f).support at hs
    rw [Scheme.IdealSheafData.support_comap] at hs
    change f x ∈ ((pointIdeal Y y).support : Set Y) at hs
    rw [pointIdeal_support hy] at hs
    exact hxy hs
  exact hx ⟨1, one_mem _, htop.trans Ideal.span_singleton_one.symm⟩

private theorem exists_lift_after_pointBlowups {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] [IsNoetherian X] [IsNoetherian Y]
    (f : X ⟶ Y) [IsDominant f] (hX : regularSurface X) (hY : regularSurface Y)
    (y : Y) (hy : IsClosed ({y} : Set Y)) :
    ∃ (n : ℕ) (T : Scheme.{u}) (a : T ⟶ X)
      (g : T ⟶ (blowup Y (pointIdeal Y y)).left),
      PointBlowupSequence X (noninvertibilityLocus (imageIdeal (pointIdeal Y y) f)) T a n ∧
        g ≫ (blowup Y (pointIdeal Y y)).hom = a ≫ f := by
  let I := imageIdeal (pointIdeal Y y) f
  have hne : I ≠ ⊥ := by
    intro he
    have hs : genericPoint X ∈ I.support := by rw [he, Scheme.IdealSheafData.support_bot]; trivial
    change genericPoint X ∈ ((pointIdeal Y y).comap f).support at hs
    rw [Scheme.IdealSheafData.support_comap] at hs
    change f (genericPoint X) ∈ ((pointIdeal Y y).support : Set Y) at hs
    rw [map_genericPoint f, pointIdeal_support hy] at hs
    exact closedPoint_ne_generic hY hy hs
  have hc := (SchemeFoundations.PrincipalizingRegularSurfaceIdeals.coherentIdeal_iff_finite_affine_generators
    X I).mpr
      (fun U => by
        have := IsLocallyNoetherian.component_noetherian U
        obtain ⟨s, hs⟩ := IsNoetherian.noetherian (I.ideal U)
        exact ⟨s, hs.symm⟩)
  obtain ⟨T, a, n, hs, hC⟩ :=
    SchemeFoundations.PrincipalizingRegularSurfaceIdeals.principalize X hX.2 hX.1 I hne hc
  have hcomap : imageIdeal I a = imageIdeal (pointIdeal Y y) (a ≫ f) :=
    (Scheme.IdealSheafData.comap_comp (pointIdeal Y y) a f).symm
  obtain ⟨g, hg, _⟩ := SchemeFoundations.BlowupUniversalProperty.universalProperty
    (pointIdeal Y y) (a ≫ f) (hcomap ▸ hC)
  exact ⟨n, T, a, g, hs, hg⟩


private theorem isIso_stalkMap_comp {X Y Z : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] [IsIntegral Z]
    (f : X ⟶ Y) (g : Y ⟶ Z) [IsDominant f]
    [IsIso (f.stalkMap (genericPoint X))] [IsIso (g.stalkMap (genericPoint Y))] :
    IsIso ((f ≫ g).stalkMap (genericPoint X)) := by
  rw [Scheme.Hom.stalkMap_comp]
  have : IsIso (g.stalkMap (f (genericPoint X))) := by
    generalize h : f (genericPoint X) = x
    rw [← h, map_genericPoint f]
    infer_instance
  infer_instance

private theorem isDominant_of_comp_pointBlowup {T Y : Scheme.{u}}
    [IsIntegral Y] [IsIntegral T] {p : Y}
    (hp : IsClosed ({p} : Set Y)) (hne : genericPoint Y ≠ p)
    (g : T ⟶ (blowup Y (pointIdeal Y p)).left)
    [IsIntegral (blowup Y (pointIdeal Y p)).left]
    [IsDominant (blowup Y (pointIdeal Y p)).hom]
    [IsDominant (g ≫ (blowup Y (pointIdeal Y p)).hom)] :
    IsDominant g := by
  let I := pointIdeal Y p
  let b := (blowup Y I).hom
  let U := I.support.compl
  have : IsIso (b ∣_ U) := SchemeFoundations.BlowupUniversalProperty.offCenter Y I
  have hg : b (g (genericPoint T)) = genericPoint Y := map_genericPoint (g ≫ b)
  have hb : b (genericPoint (blowup Y I).left) = genericPoint Y := map_genericPoint b
  have hU : genericPoint Y ∈ U := by
    change genericPoint Y ∉ (I.support : Set Y)
    rw [pointIdeal_support hp]
    exact hne
  let z₁ : b ⁻¹ᵁ U := ⟨g (genericPoint T), show b (g (genericPoint T)) ∈ U by rwa [hg]⟩
  let z₂ : b ⁻¹ᵁ U := ⟨genericPoint (blowup Y I).left,
    show b (genericPoint (blowup Y I).left) ∈ U by rwa [hb]⟩
  have he : (b ∣_ U) z₁ = (b ∣_ U) z₂ := by
    apply Subtype.ext
    simpa only [morphismRestrict_base_coe] using hg.trans hb.symm
  have hη : g (genericPoint T) = genericPoint (blowup Y I).left :=
    congrArg Subtype.val ((b ∣_ U).injective he)
  refine ⟨?_⟩
  rw [DenseRange, dense_iff_closure_eq]
  apply Set.eq_univ_of_univ_subset
  rw [← (genericPoint_spec (blowup Y I).left).def]
  exact closure_mono (Set.singleton_subset_iff.mpr ⟨_, hη⟩)

private theorem isIso_app_of_proper_birational {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian Y] [IsProper f] [IsDominant f]
    [IsIso (f.stalkMap (genericPoint X))]
    (hreg : ∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y)) (U : Y.affineOpens)
    [hU : Nonempty U.1] : IsIso (f.app U.1) := by
  have hη : f (genericPoint X) ∈ U.1 := by
    rw [map_genericPoint f]
    exact (genericPoint_spec Y).mem_open_set_iff U.1.isOpen |>.mpr
      (by simpa using hU)
  have : Nonempty (f ⁻¹ᵁ U.1 : X.Opens) := ⟨⟨genericPoint X, hη⟩⟩
  have : IsIntegrallyClosed Γ(Y, U.1) := affine_integrallyClosed hreg U.2
  have hIntTop : ((f ∣_ U.1).appTop).hom.IsIntegral :=
    isIntegral_appTop_of_universallyClosed (f ∣_ U.1)
  have eU : Arrow.mk ((f ∣_ U.1).appTop) ≅ Arrow.mk (f.app U.1) := by
    simpa only [Scheme.Hom.resLE_eq_morphismRestrict, Scheme.Hom.appLE_eq_app] using
      arrowResLEAppIso f U.1 (f ⁻¹ᵁ U.1) le_rfl
  have hInt : (f.app U.1).hom.IsIntegral :=
    (RingHom.isIntegral_respectsIso.arrow_mk_iso_iff eU).mp hIntTop
  let A := Γ(Y, U.1)
  let B := Γ(X, f ⁻¹ᵁ U.1)
  let K := X.functionField
  let e := functionFieldIso f
  have he : Y.germToFunctionField U.1 ≫ e.hom =
      f.app U.1 ≫ X.germToFunctionField (f ⁻¹ᵁ U.1) := by
    simp only [e, functionFieldIso, Iso.trans_hom, TopCat.Presheaf.stalkCongr_hom, asIso_hom,
      Scheme.germToFunctionField]
    rw [← Category.assoc, TopCat.Presheaf.germ_stalkSpecializes, f.germ_stalkMap]
  let : Algebra A B := (f.app U.1).hom.toAlgebra
  let : Algebra A K := (Y.germToFunctionField U.1 ≫ e.hom).hom.toAlgebra
  let : IsFractionRing A Y.functionField :=
    functionField_isFractionRing_of_isAffineOpen Y U.1 U.2
  let eA : Y.functionField ≃ₐ[A] K :=
    { e.commRingCatIsoToRingEquiv with commutes' := fun _ => rfl }
  let : IsFractionRing A K := IsFractionRing.of_algEquiv eA
  have hcomm (a : A) :
      algebraMap A K a = X.germToFunctionField (f ⁻¹ᵁ U.1) (f.app U.1 a) :=
    congrArg (fun g : A ⟶ K => g a) he
  let j : B →ₐ[A] K :=
    { (X.germToFunctionField (f ⁻¹ᵁ U.1)).hom with
      commutes' := fun a => (hcomm a).symm }
  have hj : Function.Injective j := X.germToFunctionField_injective _
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  refine ⟨fun a b hab => IsFractionRing.injective A K ((hcomm a).trans ?_), ?_⟩
  · rw [hab, hcomm]
  · intro b
    have hb : IsIntegral A b := hInt b
    obtain ⟨a, ha⟩ := (isIntegrallyClosed_iff (R := A) K).mp
      (inferInstance : IsIntegrallyClosed A) (hb.map j)
    exact ⟨a, hj ((hcomm a).symm.trans ha)⟩

private theorem connected_of_proper_birational
    (stein : Specs.SchemeFoundations.SteinFactorization.steinFactorizationType.{u})
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian Y]
    (g : X ⟶ Y) [IsProper g] [IsDominant g] [IsIso (g.stalkMap (genericPoint X))]
    (hreg : ∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y)) :
    GeometricallyConnected g := by
  obtain ⟨P, p, ⟨h, e, G, _⟩, _, _, hc, _, _⟩ := stein g
  let B := Specs.SchemeFoundations.SteinFactorization.directImageAlgebra g
  let Q := Specs.SchemeFoundations.RelativeSpectrum.relativeSpectrum Y ⟨B, h⟩
  have hQ : IsIso Q.hom := by
    apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
      (P := MorphismProperty.isomorphisms Scheme) fun y => ?_
    obtain ⟨V, hV, hy, _⟩ := Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
      (show y ∈ (⊤ : Y.Opens) from trivial)
    let U : Y.affineOpens := ⟨V, hV⟩
    have : Nonempty U.1 := ⟨⟨y, hy⟩⟩
    refine ⟨V, hy, ?_⟩
    let hpb := G.isPullback U
    let eV := hpb.isoPullback ≪≫ (isPullback_morphismRestrict Q.hom V).isoPullback.symm
    have w : eV.hom ≫ (Q.hom ∣_ V) = (Specs.SchemeFoundations.RelativeSpectrum.chartBase B).app U := by
      simp only [eV, Iso.trans_hom, Iso.symm_hom, Category.assoc, IsPullback.isoPullback_inv_fst]
      exact hpb.isoPullback_hom_fst
    apply (MorphismProperty.cancel_left_of_respectsIso
      (P := MorphismProperty.isomorphisms Scheme) eV.hom _).mp
    change IsIso (eV.hom ≫ _)
    rw [w]
    change IsIso (Spec.map (g.app U.1) ≫ U.2.isoSpec.inv)
    have := isIso_app_of_proper_birational g hreg U
    infer_instance
  have hP : IsIso P.hom := by
    have h : IsIso (e.inv.left ≫ Q.hom) := by
      have : IsIso e.inv.left := (Over.forget _).map_isIso e.inv
      infer_instance
    rwa [Over.w e.inv] at h
  have : GeometricallyConnected p.left := hc
  rw [← show p.left ≫ P.hom = g from Over.w p]
  exact (MorphismProperty.cancel_right_of_respectsIso (P := @GeometricallyConnected)
    p.left P.hom).mpr hc

private theorem fiber_subsingleton_of_quasiFiniteAt {X Y : Scheme.{u}}
    {g : X ⟶ Y} [LocallyOfFiniteType g] [GeometricallyConnected g] {x : X}
    (hx : g.QuasiFiniteAt x) : Subsingleton (g.fiber (g x)) := by
  have ho : IsOpen {g.asFiber x} := Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mp hx
  have hc := isClosed_singleton_of_isLocallyClosed_singleton ho.isLocallyClosed
  have he := (isClopen_iff.mp ⟨hc, ho⟩).resolve_left (Set.singleton_nonempty _).ne_empty
  exact ⟨fun a b =>
    (Set.mem_singleton_iff.mp (he.symm ▸ Set.mem_univ a)).trans
      (Set.mem_singleton_iff.mp (he.symm ▸ Set.mem_univ b)).symm⟩

private theorem toImage_schemeTheoreticallyDominant {X Y : Scheme.{u}}
    (f : X ⟶ Y) [QuasiCompact f] : IsSchemeTheoreticallyDominant f.toImage := by
  constructor
  let U (V : Y.affineOpens) : f.image.affineOpens := ⟨_, V.2.preimage f.imageι⟩
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top U
  · apply eq_top_iff.mpr
    intro x _
    obtain ⟨V, hV, hx, _⟩ := Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
      (show f.imageι x ∈ (⊤ : Y.Opens) from trivial)
    exact Opens.mem_iSup.mpr ⟨⟨V, hV⟩, hx⟩
  · intro V
    rw [Scheme.Hom.ker_apply, Scheme.IdealSheafData.ideal_bot, Pi.bot_apply]
    exact (RingHom.injective_iff_ker_eq_bot _).mp (f.toImage_app_injective V)

private theorem finite_factor_isIso {X T Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian Y]
    (d : X ⟶ T) [QuasiCompact d] [IsSchemeTheoreticallyDominant d]
    (g : T ⟶ Y) [IsFinite g] [IsProper (d ≫ g)] [IsDominant (d ≫ g)]
    [IsIso ((d ≫ g).stalkMap (genericPoint X))]
    (hreg : ∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y)) :
    IsIso g := by
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
    (P := MorphismProperty.isomorphisms Scheme) fun y => ?_
  obtain ⟨V, hV, hy, _⟩ := Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
    (show y ∈ (⊤ : Y.Opens) from trivial)
  let U : Y.affineOpens := ⟨V, hV⟩
  have : Nonempty U.1 := ⟨⟨y, hy⟩⟩
  have hcomp := isIso_app_of_proper_birational (d ≫ g) hreg U
  rw [Scheme.Hom.comp_app] at hcomp
  have hApp : IsIso (g.app U.1) := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    have hbij := (ConcreteCategory.isIso_iff_bijective _).mp hcomp
    refine ⟨fun a b he => hbij.injective (congrArg (d.app (g ⁻¹ᵁ U.1)) he), ?_⟩
    intro r
    obtain ⟨s, hs⟩ := hbij.surjective (d.app (g ⁻¹ᵁ U.1) r)
    exact ⟨s, d.app_injective _ hs⟩
  refine ⟨V, hy, ?_⟩
  have e : Arrow.mk ((g ∣_ V).appTop) ≅ Arrow.mk (g.app V) := by
    simpa only [Scheme.Hom.resLE_eq_morphismRestrict, Scheme.Hom.appLE_eq_app] using
      arrowResLEAppIso g V (g ⁻¹ᵁ V) le_rfl
  have : IsAffine V := hV
  have : IsAffine (g ⁻¹ᵁ V) := isAffine_of_isAffineHom (g ∣_ V)
  have hh : IsIso ((g ∣_ V).appTop) :=
    (MorphismProperty.arrow_mk_iso_iff (MorphismProperty.isomorphisms _) e).mpr hApp
  exact (HasAffineProperty.iff_of_isAffine (P := .isomorphisms Scheme) (f := g ∣_ V)).mpr
    ⟨inferInstance, hh⟩

private theorem descend_of_finite_image_on_fibers {Z Z₀ W Y : Scheme.{u}}
    [IsIntegral Z] [IsIntegral Z₀] [IsLocallyNoetherian Z₀]
    (b : Z ⟶ Z₀) [IsProper b] [IsDominant b] [IsIso (b.stalkMap (genericPoint Z))]
    (q : Z₀ ⟶ Y) (p : W ⟶ Y) [IsProper p] (g : Z ⟶ W)
    (hg : b ≫ q = g ≫ p) (hreg : ∀ x : Z₀, IsRegularLocalRing (Z₀.presheaf.stalk x))
    (hfin : ∀ x : Z₀, ((pullback.lift b g hg) '' (b ⁻¹' {x})).Finite) :
    ∃ g₀ : Z₀ ⟶ W, g₀ ≫ p = q ∧ b ≫ g₀ = g := by
  let P := pullback q p
  let j : Z ⟶ P := pullback.lift b g hg
  let a : P ⟶ Z₀ := pullback.fst q p
  let c : P ⟶ W := pullback.snd q p
  have hb : j ≫ a = b := pullback.lift_fst _ _ _
  have hc : j ≫ c = g := pullback.lift_snd _ _ _
  have : IsProper a := inferInstanceAs (IsProper (pullback.fst q p))
  have : IsProper (j ≫ a) := hb.symm ▸ inferInstance
  have : IsProper j := IsProper.of_comp j a
  let v : j.image ⟶ Z₀ := j.imageι ≫ a
  have hv : j.toImage ≫ v = b := by
    rw [← Category.assoc, Scheme.Hom.toImage_imageι, hb]
  have : UniversallyClosed (j.toImage ≫ v) := hv.symm ▸ inferInstance
  have : UniversallyClosed v := UniversallyClosed.of_comp_surjective j.toImage v
  have : IsProper v := ⟨⟩
  have hfv (x : Z₀) : (v ⁻¹' {x}).Finite := by
    apply Set.Finite.of_finite_image (f := j.imageι)
    · apply (hfin x).subset
      rintro w ⟨z, hz, rfl⟩
      obtain ⟨t, rfl⟩ := j.toImage.surjective z
      refine ⟨t, ?_, ?_⟩
      · change b t = x
        rw [← hv]
        exact hz
      · exact congrArg (fun k : Z ⟶ P => k t) j.toImage_imageι
          |>.symm
    · exact j.imageι.injective.injOn
  have : LocallyQuasiFinite v := LocallyQuasiFinite.of_finite_preimage_singleton v hfv
  have : IsFinite v := IsFinite.of_isProper_of_locallyQuasiFinite v
  have : IsSchemeTheoreticallyDominant j.toImage := toImage_schemeTheoreticallyDominant j
  have : IsProper (j.toImage ≫ v) := hv.symm ▸ inferInstance
  have : IsDominant (j.toImage ≫ v) := hv.symm ▸ inferInstance
  have : IsIso ((j.toImage ≫ v).stalkMap (genericPoint Z)) := hv.symm ▸ inferInstance
  have : IsIso v := finite_factor_isIso j.toImage v hreg
  refine ⟨inv v ≫ j.imageι ≫ c, ?_, ?_⟩
  · have hpull : c ≫ p = a ≫ q := pullback.condition.symm
    rw [Category.assoc, Category.assoc, hpull, ← Category.assoc, ← Category.assoc]
    change (inv v ≫ v) ≫ q = q
    simp
  · rw [← hv, Category.assoc, IsIso.hom_inv_id_assoc, ← Category.assoc,
      Scheme.Hom.toImage_imageι, hc]


private theorem pointBlowup_finiteFiber_offCenter {Y : Scheme.{u}} (p x : Y)
    (hp : IsClosed ({p} : Set Y)) (hx : x ≠ p) :
    (((blowup Y (pointIdeal Y p)).hom) ⁻¹' {x}).Finite := by
  let I := pointIdeal Y p
  let b := (blowup Y I).hom
  let U := I.support.compl
  have hU : x ∈ U := by
    change x ∉ (I.support : Set Y)
    rw [pointIdeal_support hp]
    exact hx
  have : IsIso (b ∣_ U) := SchemeFoundations.BlowupUniversalProperty.offCenter Y I
  apply Set.Subsingleton.finite
  intro a ha c hc
  have ha' : b a = x := Set.mem_singleton_iff.mp ha
  have hc' : b c = x := Set.mem_singleton_iff.mp hc
  let a' : b ⁻¹ᵁ U := ⟨a, show b a ∈ U by rwa [ha']⟩
  let c' : b ⁻¹ᵁ U := ⟨c, show b c ∈ U by rwa [hc']⟩
  have hh : (b ∣_ U) a' = (b ∣_ U) c' := by
    apply Subtype.ext
    simpa only [morphismRestrict_base_coe] using ha'.trans hc'.symm
  exact congrArg Subtype.val ((b ∣_ U).injective hh)

private theorem finite_graph_image_over_closedPoint {Z Z₀ W Y : Scheme.{u}}
    (q : Z₀ ⟶ Y) [IsProper q] (p : W ⟶ Y)
    (b : Z ⟶ Z₀) (g : Z ⟶ W) (hg : b ≫ q = g ≫ p)
    (x : Z₀) (hx : IsClosed ({x} : Set Z₀)) (hfin : (g '' (b ⁻¹' {x})).Finite) :
    ((pullback.lift b g hg) '' (b ⁻¹' {x})).Finite := by
  let a : pullback q p ⟶ Z₀ := pullback.fst q p
  let c : pullback q p ⟶ W := pullback.snd q p
  let v : Spec (Z₀.residueField x) ⟶ Z₀ := Z₀.fromSpecResidueField x
  let j : Z ⟶ pullback q p := pullback.lift b g hg
  have : IsClosedImmersion v := isClosed_singleton_iff_isClosedImmersion.mp hx
  have : LocallyQuasiFinite (v ≫ q) := LocallyQuasiFinite.of_finite_preimage_singleton _
    fun _ => Set.Subsingleton.finite Set.subsingleton_of_subsingleton
  have : IsFinite (v ≫ q) := IsFinite.of_isProper_of_locallyQuasiFinite _
  have hPB : IsPullback (a.fiberι x ≫ c) (a.fiberToSpecResidueField x) p (v ≫ q) :=
    (IsPullback.of_hasPullback a v).paste_horiz (IsPullback.of_hasPullback q p).flip
  have : IsFinite (a.fiberι x ≫ c) :=
    MorphismProperty.of_isPullback hPB.flip inferInstance
  have hpre : ((a.fiberι x ≫ c) ⁻¹' (g '' (b ⁻¹' {x}))).Finite :=
    hfin.preimage' fun w _ => (a.fiberι x ≫ c).finite_preimage_singleton w
  apply (hpre.image (a.fiberι x)).subset
  rintro z ⟨t, ht, rfl⟩
  have hmem : j t ∈ Set.range (a.fiberι x) := by
    rw [a.range_fiberι]
    change (j ≫ a) t ∈ ({x} : Set Z₀)
    simpa [j, a] using ht
  obtain ⟨w, hw⟩ := hmem
  refine ⟨w, ?_, hw⟩
  change c ((a.fiberι x) w) ∈ g '' (b ⁻¹' {x})
  rw [hw, ← Scheme.Hom.comp_apply, show j ≫ c = g from pullback.lift_snd ..]
  exact ⟨t, ht, rfl⟩

private theorem descend_pointBlowup_of_finite_image {Z₀ W Y : Scheme.{u}}
    [IsIntegral Z₀] [IsNoetherian Z₀]
    (hZ : regularSurface Z₀) {x : Z₀} (hx : IsClosed ({x} : Set Z₀))
    [IsIntegral (blowup Z₀ (pointIdeal Z₀ x)).left]
    (q : Z₀ ⟶ Y) [IsProper q] (p : W ⟶ Y) [IsProper p]
    (g : (blowup Z₀ (pointIdeal Z₀ x)).left ⟶ W)
    (hg : g ≫ p = (blowup Z₀ (pointIdeal Z₀ x)).hom ≫ q)
    (hfin : (g '' ((blowup Z₀ (pointIdeal Z₀ x)).hom ⁻¹' {x})).Finite) :
    ∃ g₀ : Z₀ ⟶ W, g₀ ≫ p = q := by
  let b := (blowup Z₀ (pointIdeal Z₀ x)).hom
  have : IsProper b := blowup_isProper Z₀ _
  obtain ⟨hdom, hiso⟩ := pointBlowup_birational hZ hx
  letI : IsDominant b := hdom
  letI : IsIso (b.stalkMap (genericPoint _)) := hiso
  obtain ⟨g₀, h₀, _⟩ := descend_of_finite_image_on_fibers b q p g hg.symm hZ.2
    (fun t => by
      by_cases ht : t = x
      · subst t
        exact finite_graph_image_over_closedPoint q p b g hg.symm x hx hfin
      · exact (pointBlowup_finiteFiber_offCenter x t hx ht).image _)
  exact ⟨g₀, h₀⟩

private structure BlowupSequenceProperties {T X : Scheme.{u}} (a : T ⟶ X) : Prop where
  integral : IsIntegral T
  noetherian : IsNoetherian T
  regular : regularSurface T
  proper : IsProper a
  dominant : IsDominant a
  genericIso : letI := integral; IsIso (a.stalkMap (genericPoint T))

private theorem blowupSequence_properties {T X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
    (hX : regularSurface X) {S : Set X} {a : T ⟶ X} {n : ℕ}
    (ha : PointBlowupSequence X S T a n) : BlowupSequenceProperties a := by
  induction ha with
  | nil =>
      exact ⟨inferInstance, inferInstance, hX, inferInstance, inferInstance, inferInstance⟩
  | @snoc Z q n prev z hclosed _ hint hnoeth hreg hdim ih =>
      letI : IsIntegral Z := ih.integral
      letI : IsNoetherian Z := ih.noetherian
      letI : IsIntegral (blowup Z (pointIdeal Z z)).left := hint
      letI : IsProper q := ih.proper
      letI : IsDominant q := ih.dominant
      letI : IsIso (q.stalkMap (genericPoint Z)) := ih.genericIso
      let b := (blowup Z (pointIdeal Z z)).hom
      letI : IsProper b := blowup_isProper Z _
      obtain ⟨hdom, hiso⟩ := pointBlowup_birational ih.regular hclosed
      letI : IsDominant b := hdom
      letI : IsIso (b.stalkMap (genericPoint _)) := hiso
      exact ⟨hint, hnoeth, ⟨hdim, hreg⟩, inferInstanceAs (IsProper (b ≫ q)),
        inferInstanceAs (IsDominant (b ≫ q)), isIso_stalkMap_comp b q⟩

private theorem heightOne_or_heightTwo_of_closedPoint {Y : Scheme.{u}} [IsIntegral Y]
    (hY : regularSurface Y) {y : Y} (hy : IsClosed ({y} : Set Y)) :
    ringKrullDim (Y.presheaf.stalk y) = 1 ∨ ringKrullDim (Y.presheaf.stalk y) = 2 := by
  have hne : Order.coheight y ≠ 0 := by
    intro h
    have hle : (⊤ : Y) ≤ y := (Order.coheight_eq_zero.mp h) le_top
    exact closedPoint_ne_generic hY hy
      ((Scheme.le_iff_specializes.mp hle).antisymm (genericPoint_specializes y)).eq.symm
  have hle : (Order.coheight y : WithBot ℕ∞) ≤ 2 := by
    rw [← ringKrullDim_stalk_eq_coheight, ← hY.1, topologicalKrullDim_eq_iSup_stalk]
    exact le_iSup (fun x : Y => ringKrullDim (Y.presheaf.stalk x)) y
  rw [ringKrullDim_stalk_eq_coheight]
  obtain ⟨n, hn, hle⟩ := ENat.le_natCast_iff.mp
    (WithBot.coe_le_coe.mp hle : Order.coheight y ≤ (2 : ℕ))
  obtain rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  · exact (hne hn).elim
  · exact Or.inl (congrArg (fun t : ℕ∞ => (t : WithBot ℕ∞)) hn)
  · exact Or.inr (congrArg (fun t : ℕ∞ => (t : WithBot ℕ∞)) hn)

private theorem span_pair_of_isUnit_det {A : Type*} [CommRing A] (a b r s t u : A)
    (hdet : IsUnit (r * u - s * t)) :
    Ideal.span {r * a + s * b, t * a + u * b} = Ideal.span {a, b} := by
  let x := r * a + s * b
  let y := t * a + u * b
  let J : Ideal A := Ideal.span {x, y}
  let K : Ideal A := Ideal.span {a, b}
  have hx : x ∈ J := Ideal.subset_span (by simp)
  have hy : y ∈ J := Ideal.subset_span (by simp)
  have ha : a ∈ K := Ideal.subset_span (by simp)
  have hb : b ∈ K := Ideal.subset_span (by simp)
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact K.add_mem (K.mul_mem_left _ ha) (K.mul_mem_left _ hb)
    · rw [Set.mem_singleton_iff.mp hz]
      exact K.add_mem (K.mul_mem_left _ ha) (K.mul_mem_left _ hb)
  · have ha' : (r * u - s * t) * a ∈ J := by
      convert J.sub_mem (J.mul_mem_left u hx) (J.mul_mem_left s hy) using 1
      dsimp [x, y]
      ring
    have hb' : (r * u - s * t) * b ∈ J := by
      convert J.sub_mem (J.mul_mem_left r hy) (J.mul_mem_left t hx) using 1
      dsimp [x, y]
      ring
    apply Ideal.span_le.mpr
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact (J.unit_mul_mem_iff_mem hdet).mp ha'
    · rw [Set.mem_singleton_iff.mp hz]
      exact (J.unit_mul_mem_iff_mem hdet).mp hb'

private theorem det_ne_zero_of_transcendental_ratio {k K L : Type*}
    [Field k] [Field K] [Field L] [Algebra k K] [Algebra K L] [Algebra k L]
    [IsScalarTower k K L] [Algebra.IsAlgebraic k K] (r s t u : K) (w v : L)
    (hw : Transcendental k w)
    (hnz : algebraMap K L r + algebraMap K L s * v ≠ 0)
    (heq : w * (algebraMap K L r + algebraMap K L s * v) =
      algebraMap K L t + algebraMap K L u * v) :
    r * u - s * t ≠ 0 := by
  intro hd
  have hdet : r * u = s * t := sub_eq_zero.mp hd
  suffices h : ∃ a : K, t = a * r ∧ u = a * s by
    obtain ⟨a, ht, hu⟩ := h
    have hwa : w = algebraMap K L a := by
      apply mul_right_cancel₀ hnz
      rw [heq, ht, hu, map_mul, map_mul]
      ring
    exact hw (hwa ▸ (isAlgebraic_algebraMap_iff (algebraMap K L).injective).mpr
      (Algebra.IsAlgebraic.isAlgebraic (R := k) a))
  by_cases hr : r = 0
  · have hs : s ≠ 0 := by
      intro hs
      exact hnz (by simp [hr, hs])
    have ht : t = 0 := by
      simp only [hr, zero_mul] at hdet
      exact (mul_eq_zero.mp hdet.symm).resolve_left hs
    refine ⟨u / s, ?_, div_mul_cancel₀ _ hs |>.symm⟩
    simp [hr, ht]
  · refine ⟨t / r, (div_mul_cancel₀ _ hr).symm, ?_⟩
    rw [div_mul_eq_mul_div]
    exact (eq_div_iff hr).mpr (by simpa [mul_comm] using hdet)


private theorem residueFieldMap_finite_of_closedPoint {X Y : Scheme.{u}}
    (q : X ⟶ Y) [IsProper q] (x : X) (hx : IsClosed ({x} : Set X)) :
    (q.residueFieldMap x).hom.Finite := by
  let v := X.fromSpecResidueField x
  let w := Y.fromSpecResidueField (q x)
  have : IsClosedImmersion v := isClosed_singleton_iff_isClosedImmersion.mp hx
  have : LocallyQuasiFinite (v ≫ q) := LocallyQuasiFinite.of_finite_preimage_singleton _
    fun _ => Set.Subsingleton.finite Set.subsingleton_of_subsingleton
  have : IsFinite (v ≫ q) := IsFinite.of_isProper_of_locallyQuasiFinite _
  have : IsFinite (Spec.map (q.residueFieldMap x) ≫ w) :=
    (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField q x).symm ▸ inferInstance
  exact (IsFinite.SpecMap_iff _).mp (IsFinite.of_comp _ w)

private theorem pointBlowup_lift_proper_birational {T Y : Scheme.{u}}
    [IsIntegral T] [IsIntegral Y] [IsLocallyNoetherian Y]
    (hY : regularSurface Y) {p : Y} (hp : IsClosed ({p} : Set Y))
    [IsIntegral (blowup Y (pointIdeal Y p)).left]
    (g : T ⟶ (blowup Y (pointIdeal Y p)).left)
    [IsProper (g ≫ (blowup Y (pointIdeal Y p)).hom)]
    [IsDominant (g ≫ (blowup Y (pointIdeal Y p)).hom)]
    [IsIso ((g ≫ (blowup Y (pointIdeal Y p)).hom).stalkMap (genericPoint T))] :
    IsProper g ∧ IsDominant g ∧ IsIso (g.stalkMap (genericPoint T)) := by
  let b := (blowup Y (pointIdeal Y p)).hom
  have : IsProper b := blowup_isProper Y _
  obtain ⟨hdom, hiso⟩ := pointBlowup_birational hY hp
  have : IsDominant b := hdom
  have : IsDominant g := isDominant_of_comp_pointBlowup hp (closedPoint_ne_generic hY hp) g
  refine ⟨IsProper.of_comp g b, inferInstance, ?_⟩
  have he : IsIso (b.stalkMap (g (genericPoint T))) := by
    generalize hh : g (genericPoint T) = t
    rw [← hh, map_genericPoint g]
    exact hiso
  have hc : IsIso ((g ≫ b).stalkMap (genericPoint T)) := inferInstance
  rw [Scheme.Hom.stalkMap_comp] at hc
  exact (isIso_comp_left_iff _ _).mp hc

private theorem mem_isomorphismLocus_of_singleton_fiber_after_blowups
    {X T Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsNoetherian X] [IsNoetherian Y]
    (f : X ⟶ Y) [IsProper f] [IsDominant f] [IsIso (f.stalkMap (genericPoint X))]
    (hX : regularSurface X) (hY : regularSurface Y)
    (a : T ⟶ X) [IsProper a] [IsDominant a] (y : Y)
    (hs : Subsingleton ((a ≫ f).fiber y)) : y ∈ isomorphismLocusValue f := by
  apply (finiteFiber_iff_mem_isomorphismLocus f hX hY y).mp
  let q := a ≫ f
  have hs' : (q ⁻¹' {y}).Finite :=
    Set.finite_coe_iff.mp ((q.fiberHomeo y).toEquiv.finite_iff.mp inferInstance)
  have he : (f ⁻¹' {y}) = a '' (q ⁻¹' {y}) := by
    ext t
    constructor
    · intro ht
      obtain ⟨z, rfl⟩ := surjective_of_proper_dominant a t
      exact ⟨z, ht, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact hz
  exact (f.fiberHomeo y).toEquiv.finite_iff.mpr (Set.finite_coe_iff.mpr (he.symm ▸ hs'.image a))


private theorem isOpen_singleton_of_no_other_generalization {T : Type*} [TopologicalSpace T]
    [NoetherianSpace T] [QuasiSober T] {x : T} (hclosed : IsClosed ({x} : Set T))
    (hx : ∀ z : T, z ⤳ x → z = x) :
    IsOpen ({x} : Set T) := by
  obtain ⟨S, hS, hc, hi, he⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible (isClosed_univ : IsClosed (Set.univ : Set T))
  have hsub (C : Set T) (hC : C ∈ S) (hxC : x ∈ C) : C ⊆ {x} := by
    let z := (hi C hC).genericPoint
    have hz : IsGenericPoint z C := (hi C hC).isGenericPoint_genericPoint (hc C hC)
    have hz' : z ⤳ x := specializes_iff_mem_closure.mpr (hz.def.symm ▸ hxC)
    rw [hx z hz'] at hz
    exact hz.def ▸ (hclosed.closure_eq.le)
  have hcompl : ({x}ᶜ : Set T) = ⋃₀ {C ∈ S | x ∉ C} := by
    ext t
    constructor
    · intro ht
      obtain ⟨C, hC, htC⟩ : t ∈ ⋃₀ S := he ▸ Set.mem_univ t
      refine Set.mem_sUnion.mpr ⟨C, ⟨hC, ?_⟩, htC⟩
      exact fun hxC => ht (hsub C hC hxC htC)
    · rintro ⟨C, ⟨_, hxC⟩, htC⟩ ht
      exact hxC ((Set.mem_singleton_iff.mp ht) ▸ htC)
  have hc' : IsClosed (({x} : Set T)ᶜ) := by
    rw [hcompl]
    exact (hS.subset (fun _ h => h.1)).isClosed_sUnion (fun C hC => hc C hC.1)
  simpa only [compl_compl] using hc'.isOpen_compl

private theorem fiber_subsingleton_of_maximalIdeal_map {X Y : Scheme.{u}}
    [IsNoetherian X] (f : X ⟶ Y) [GeometricallyConnected f] (x : X)
    (hclosed : IsClosed ({x} : Set X))
    (hm : (maximalIdeal (Y.presheaf.stalk (f x))).map (f.stalkMap x).hom =
      maximalIdeal (X.presheaf.stalk x)) :
    Subsingleton (f.fiber (f x)) := by
  let j := f.fiberι (f x)
  let x' := f.asFiber x
  have hjx : j x' = x := f.fiberι_asFiber x
  have hc : IsClosed ({x'} : Set (f.fiber (f x))) := by
    convert hclosed.preimage j.continuous using 1
    ext z
    exact Set.mem_singleton_iff.trans ⟨fun h => h ▸ hjx, fun h => j.injective (h.trans hjx.symm)⟩
  have : NoetherianSpace (f.fiber (f x)) := j.isEmbedding.isInducing.noetherianSpace
  have hopen : IsOpen ({x'} : Set (f.fiber (f x))) := by
    apply isOpen_singleton_of_no_other_generalization hc
    intro z hz
    have hz' : j z ⤳ x := by
      exact (hz.map j.continuous).trans (specializes_of_eq hjx)
    have hmem : j z ∈ Set.range (X.fromSpecStalk x) := by
      rw [Scheme.range_fromSpecStalk]
      exact hz'
    obtain ⟨w, hw⟩ := hmem
    have hjz : f (j z) = f x := by
      have : j z ∈ Set.range j := ⟨z, rfl⟩
      change j z ∈ f ⁻¹' {f x}
      rwa [← f.range_fiberι (f x)]
    have he : Spec.map (f.stalkMap x) w = closedPoint (Y.presheaf.stalk (f x)) := by
      apply (Y.fromSpecStalk (f x)).injective
      rw [← Scheme.Hom.comp_apply, Scheme.SpecMap_stalkMap_fromSpecStalk,
        Scheme.Hom.comp_apply, hw, hjz, Scheme.fromSpecStalk_closedPoint]
    have hw' : w = closedPoint (X.presheaf.stalk x) := by
      apply PrimeSpectrum.ext
      apply le_antisymm (le_maximalIdeal w.isPrime.ne_top)
      rw [← hm, Ideal.map_le_iff_le_comap]
      exact (congrArg PrimeSpectrum.asIdeal he).ge
    apply j.injective
    rw [← hw, hw', Scheme.fromSpecStalk_closedPoint, hjx]
  have he := (isClopen_iff.mp ⟨hc, hopen⟩).resolve_left (Set.singleton_nonempty _).ne_empty
  exact ⟨fun a b =>
    (Set.mem_singleton_iff.mp (he.symm ▸ Set.mem_univ a)).trans
      (Set.mem_singleton_iff.mp (he.symm ▸ Set.mem_univ b)).symm⟩

private def exceptionalChartPrime {A : Type u} [CommRing A] [IsRegularLocalRing A]
    (hA : ringKrullDim A = 2) {a : Bool → A} (ha : IsParameterPair A a) (b : Bool) :
    Spec (CommRingCat.of (B A a b)) := by
  let J : Ideal (B A a b) := Ideal.span {equation A a b}
  let e := (chartReduction hA ha b).choose
  let f : B A a b →+* Polynomial (k A) := e.toRingHom.comp (Ideal.Quotient.mk J)
  have he : RingHom.ker f = J :=
    (RingHom.ker_comp_of_injective _ e.injective).trans Ideal.mk_ker
  exact ⟨J, he ▸ RingHom.ker_isPrime f⟩

private theorem mem_exceptional_iff {A : Type u} [CommRing A] [IsLocalRing A] (z : Z A) :
    z ∈ (exceptionalIdeal A).support ↔ π A z = closedPoint A := by
  refine ⟨exception_maps_to_closed z, fun h => ?_⟩
  change z ∈ ((center A).comap (π A)).support
  rw [Scheme.IdealSheafData.support_comap]
  change π A z ∈ ((center A).support : Set (base A))
  rw [h, center, affineIdeal_support]
  exact (PrimeSpectrum.mem_zeroLocus _ _).mpr le_rfl

private theorem exceptional_chart_coheight {A : Type u} [CommRing A] [IsRegularLocalRing A]
    (hA : ringKrullDim A = 2) {a : Bool → A} (ha : IsParameterPair A a)
    (C : PointCharts A a) (b : Bool) (w : Spec (CommRingCat.of (B A a b)))
    (hw : equation A a b ∈ w.asIdeal) :
    Order.coheight (C.immersion b w) =
      @ite ℕ∞ (w = exceptionalChartPrime hA ha b) (Classical.propDecidable _) 1 2 := by
  classical
  have he : w.asIdeal = Ideal.span {equation A a b} ↔ w = exceptionalChartPrime hA ha b := by
    change w.asIdeal = (exceptionalChartPrime hA ha b).asIdeal ↔ _
    exact ⟨PrimeSpectrum.ext, congrArg PrimeSpectrum.asIdeal⟩
  have hd := (exceptional_chart_prime hA ha b w.asIdeal hw).2
  have H := ringKrullDim_eq_of_ringEquiv (spec_chart_stalk (C.immersion b) w)
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height w.asIdeal (Localization.AtPrime w.asIdeal),
    ringKrullDim_stalk_eq_coheight] at H
  rw [← WithBot.coe_inj, ← H, hd]
  by_cases hw' : w = exceptionalChartPrime hA ha b
  · rw [if_pos (he.mpr hw'), if_pos hw']
  · simp [hw', he.not.mpr hw']

private theorem finite_image_of_generic_exceptional_points_closed {A : Type u}
    [CommRing A] [IsRegularLocalRing A] (hA : ringKrullDim A = 2)
    {a : Bool → A} (ha : IsParameterPair A a) (C : PointCharts A a)
    {W : Scheme.{u}} (g : Z A ⟶ W)
    (h : ∀ b, IsClosed ({g (C.immersion b (exceptionalChartPrime hA ha b))} : Set W)) :
    (g '' (π A ⁻¹' {closedPoint A})).Finite := by
  refine (Set.finite_range (fun b => g (C.immersion b (exceptionalChartPrime hA ha b)))).subset ?_
  rintro w ⟨z, hz, rfl⟩
  obtain ⟨b, w, rfl⟩ := C.cover z
  exact ⟨b, Set.mem_singleton_iff.mp (show g (C.immersion b w) ∈
    {g (C.immersion b (exceptionalChartPrime hA ha b))} from by
    have hm := (mem_exceptional_chart_iff C b w).mp
      ((mem_exceptional_iff _).mpr (Set.mem_singleton_iff.mp hz))
    have hs : exceptionalChartPrime hA ha b ⤳ w :=
      (PrimeSpectrum.le_iff_specializes _ _).mp (show Ideal.span {equation A a b} ≤ w.asIdeal from
        (Ideal.span_singleton_le_iff_mem _).mpr hm)
    exact ((hs.map (C.immersion b).continuous).map g.continuous).mem_closed
      (h b) (Set.mem_singleton _) ) |>.symm⟩

private theorem localize_pointBlowup_lift {X Y : Scheme.{u}}
    (q : X ⟶ Y) (x : X)
    (g : (blowup X (pointIdeal X x)).left ⟶ (blowup Y (pointIdeal Y (q x))).left)
    (hg : g ≫ (blowup Y (pointIdeal Y (q x))).hom =
      (blowup X (pointIdeal X x)).hom ≫ q)
    (s : Z (X.presheaf.stalk x) ⟶ (blowup X (pointIdeal X x)).left)
    (t : Z (Y.presheaf.stalk (q x)) ⟶ (blowup Y (pointIdeal Y (q x))).left)
    (hs : IsPullback s (π (X.presheaf.stalk x)) (blowup X (pointIdeal X x)).hom
      (X.fromSpecStalk x))
    (ht : IsPullback t (π (Y.presheaf.stalk (q x))) (blowup Y (pointIdeal Y (q x))).hom
      (Y.fromSpecStalk (q x))) :
    ∃ v : Z (X.presheaf.stalk x) ⟶ Z (Y.presheaf.stalk (q x)),
      v ≫ t = s ≫ g ∧ v ≫ π (Y.presheaf.stalk (q x)) =
        π (X.presheaf.stalk x) ≫ Spec.map (q.stalkMap x) := by
  have he :
      (s ≫ g) ≫ (blowup Y (pointIdeal Y (q x))).hom =
        (π (X.presheaf.stalk x) ≫ Spec.map (q.stalkMap x)) ≫ Y.fromSpecStalk (q x) := by
    rw [Category.assoc, hg, ← Category.assoc, hs.w, Category.assoc, Category.assoc,
      Scheme.SpecMap_stalkMap_fromSpecStalk]
  exact ⟨ht.lift _ _ he, ht.lift_fst _ _ _, ht.lift_snd _ _ _⟩

private theorem nonfinite_image_meets_generic_point {X Y : Scheme.{u}} [IsIntegral Y]
    [IsNoetherian Y]
    (q : X ⟶ Y) (x : X) (hx : IsClosed ({x} : Set X))
    (hy : IsClosed ({q x} : Set Y))
    [IsRegularLocalRing (X.presheaf.stalk x)]
    [IsRegularLocalRing (Y.presheaf.stalk (q x))]
    (hA : ringKrullDim (X.presheaf.stalk x) = 2)
    (hR : ringKrullDim (Y.presheaf.stalk (q x)) = 2)
    {a : Bool → X.presheaf.stalk x} (ha : IsParameterPair _ a)
    {r : Bool → Y.presheaf.stalk (q x)} (hr : IsParameterPair _ r)
    (C : PointCharts (X.presheaf.stalk x) a) (D : PointCharts (Y.presheaf.stalk (q x)) r)
    (hW : regularSurface (blowup Y (pointIdeal Y (q x))).left)
    (g : (blowup X (pointIdeal X x)).left ⟶ (blowup Y (pointIdeal Y (q x))).left)
    (hg : g ≫ (blowup Y (pointIdeal Y (q x))).hom =
      (blowup X (pointIdeal X x)).hom ≫ q)
    (s : Z (X.presheaf.stalk x) ⟶ (blowup X (pointIdeal X x)).left)
    (t : Z (Y.presheaf.stalk (q x)) ⟶ (blowup Y (pointIdeal Y (q x))).left)
    (hs : IsPullback s (π (X.presheaf.stalk x)) (blowup X (pointIdeal X x)).hom
      (X.fromSpecStalk x))
    (ht : IsPullback t (π (Y.presheaf.stalk (q x))) (blowup Y (pointIdeal Y (q x))).hom
      (Y.fromSpecStalk (q x)))
    (v : Z (X.presheaf.stalk x) ⟶ Z (Y.presheaf.stalk (q x)))
    (hv : v ≫ t = s ≫ g)
    (hv' : v ≫ π (Y.presheaf.stalk (q x)) = π (X.presheaf.stalk x) ≫ Spec.map (q.stalkMap x))
    (hfin : ¬ (g '' ((blowup X (pointIdeal X x)).hom ⁻¹' {x})).Finite) :
    ∃ b d, v (C.immersion b (exceptionalChartPrime hA ha b)) =
      D.immersion d (exceptionalChartPrime hR hr d) := by
  classical
  let A := X.presheaf.stalk x
  let R := Y.presheaf.stalk (q x)
  let Fb : Set (Z A) := π A ⁻¹' {closedPoint A}
  let F : Set (blowup X (pointIdeal X x)).left := (blowup X (pointIdeal X x)).hom ⁻¹' {x}
  have hF : s '' Fb = F := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      change (s ≫ (blowup X (pointIdeal X x)).hom) w ∈ ({x} : Set X)
      rw [hs.w, Scheme.Hom.comp_apply, Set.mem_singleton_iff.mp hw]
      exact Set.mem_singleton_iff.mpr (Scheme.fromSpecStalk_closedPoint (X := X) (x := x))
    · intro hz
      obtain ⟨w, hw, hπ⟩ := Scheme.exists_preimage_of_isPullback hs z (closedPoint A)
        ((Set.mem_singleton_iff.mp hz).trans Scheme.fromSpecStalk_closedPoint.symm)
      exact ⟨w, hπ, hw⟩
  have hinfinite : ¬ ((s ≫ g) '' Fb).Finite := by
    change ¬ ((g ∘ s) '' Fb).Finite
    rwa [Set.image_comp, hF]
  have hn : ∃ b, ¬ IsClosed ({(s ≫ g) (C.immersion b (exceptionalChartPrime hA ha b))} :
      Set (blowup Y (pointIdeal Y (q x))).left) := by
    by_contra! nh
    exact hinfinite (finite_image_of_generic_exceptional_points_closed hA ha C (s ≫ g) nh)
  obtain ⟨b, hb⟩ := hn
  let w₀ := C.immersion b (exceptionalChartPrime hA ha b)
  have hw₀ : π A w₀ = closedPoint A := by
    apply (mem_exceptional_iff _).mp
    exact (mem_exceptional_chart_iff C b _).mpr (Ideal.mem_span_singleton_self _)
  have hw₁ : π R (v w₀) = closedPoint R := by
    change (v ≫ π R) w₀ = _
    rw [hv', Scheme.Hom.comp_apply, hw₀]
    apply PrimeSpectrum.ext
    have : IsLocalHom (q.stalkMap x).hom := q.toLRSHom.prop x
    exact IsLocalRing.maximalIdeal_comap _
  obtain ⟨d, w, hw⟩ := D.cover (v w₀)
  refine ⟨b, d, ?_⟩
  by_contra he
  have he' : w ≠ exceptionalChartPrime hR hr d := fun h => he (hw.symm.trans (congrArg _ h))
  have hwE : equation R r d ∈ w.asIdeal := (mem_exceptional_chart_iff D d w).mp (by
    apply (mem_exceptional_iff _).mpr
    rwa [hw])
  have hc := exceptional_chart_coheight hR hr D d w hwE
  rw [if_neg he', hw] at hc
  have hIso := (isIso_stalkMap_localBlowup ht).2 (v w₀)
  have hdim := ringKrullDim_eq_of_ringEquiv (asIso (t.stalkMap (v w₀))).commRingCatIsoToRingEquiv
  rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight, hc] at hdim
  apply hb
  have hclosed := isClosed_singleton_of_coheight_two (t (v w₀)) hW.1 (WithBot.coe_injective hdim)
  rwa [← Scheme.Hom.comp_apply, hv] at hclosed

private abbrev chartAtExceptionalPrime {A : Type u} [CommRing A] [IsRegularLocalRing A]
    (hA : ringKrullDim A = 2) {a : Bool → A} (ha : IsParameterPair A a) (b : Bool) :=
  Localization.AtPrime (exceptionalChartPrime hA ha b).asIdeal

private theorem chartAtExceptionalPrime_maximal {A : Type u} [CommRing A] [IsRegularLocalRing A]
    (hA : ringKrullDim A = 2) {a : Bool → A} (ha : IsParameterPair A a) (b : Bool) :
    maximalIdeal (chartAtExceptionalPrime hA ha b) =
      Ideal.span {algebraMap (B A a b) (chartAtExceptionalPrime hA ha b) (equation A a b)} := by
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (exceptionalChartPrime hA ha b).asIdeal]
  change (Ideal.span {equation A a b}).map _ = _
  rw [Ideal.map_span, Set.image_singleton]

private theorem chartAtExceptionalPrime_residue_embedding
    {A : Type u} [CommRing A] [IsRegularLocalRing A]
    (hA : ringKrullDim A = 2) {a : Bool → A} (ha : IsParameterPair A a) (b : Bool) :
    let T := chartAtExceptionalPrime hA ha b
    let j := (algebraMap (B A a b) T).comp (algebraMap A (B A a b))
    ∃ e : Polynomial (k A) →+* ResidueField T, Function.Injective e ∧
      (∀ r, e (Polynomial.C (residue A r)) = residue T (j r)) ∧
      e Polynomial.X = residue T (algebraMap (B A a b) T (chartVariable ha b)) := by
  intro T j
  let P := (exceptionalChartPrime hA ha b).asIdeal
  obtain ⟨e, hconst, hratio⟩ := chartReduction hA ha b
  let F : Polynomial (k A) →+* ResidueField T :=
    (algebraMap (B A a b ⧸ P) P.ResidueField).comp e.symm.toRingHom
  refine ⟨F, P.injective_algebraMap_quotient_residueField.comp e.symm.injective, ?_, ?_⟩
  · intro r
    change algebraMap (B A a b ⧸ P) P.ResidueField (e.symm (Polynomial.C (residue A r))) =
      residue T (j r)
    rw [← hconst, e.symm_apply_apply]
    rfl
  · change algebraMap (B A a b ⧸ P) P.ResidueField (e.symm Polynomial.X) =
      residue T (algebraMap (B A a b) T (chartVariable ha b))
    rw [← hratio, e.symm_apply_apply]
    rfl

private def exceptionalChartStalkIso {A : Type u} [CommRing A] [IsRegularLocalRing A]
    (hA : ringKrullDim A = 2) {a : Bool → A} (ha : IsParameterPair A a)
    (C : PointCharts A a) (b : Bool) :
    (Z A).presheaf.stalk (C.immersion b (exceptionalChartPrime hA ha b)) ≅
      CommRingCat.of (chartAtExceptionalPrime hA ha b) :=
  asIso ((C.immersion b).stalkMap (exceptionalChartPrime hA ha b)) ≪≫
    Spec.stalkIso _ _

private theorem SpecMap_exceptionalChartStalkIso_over {A : Type u}
    [CommRing A] [IsRegularLocalRing A]
    (hA : ringKrullDim A = 2) {a : Bool → A} (ha : IsParameterPair A a)
    (C : PointCharts A a) (b : Bool) :
    let z := C.immersion b (exceptionalChartPrime hA ha b)
    let T := chartAtExceptionalPrime hA ha b
    Spec.map (exceptionalChartStalkIso hA ha C b).hom ≫ (Z A).fromSpecStalk z ≫ π A =
      Spec.map (CommRingCat.ofHom ((algebraMap (B A a b) T).comp (algebraMap A (B A a b)))) := by
  intro z T
  simp only [exceptionalChartStalkIso, Iso.trans_hom, asIso_hom, Spec.map_comp, Category.assoc]
  rw [Scheme.SpecMap_stalkMap_fromSpecStalk_assoc, C.over]
  rw [Spec.fromSpecStalk_eq, ← Spec.map_comp_assoc, Category.assoc,
    ← Spec.algebraMap_stalkIso_inv_assoc, Iso.inv_hom_id, Category.comp_id, ← Spec.map_comp]
  rfl

private theorem exists_comparison_of_chart_localRings {A R : Type u}
    [CommRing A] [CommRing R] [IsRegularLocalRing A] [IsRegularLocalRing R]
    (hA : ringKrullDim A = 2) {a : Bool → A} (ha : IsParameterPair A a)
    (C : PointCharts A a) (b : Bool)
    (hR : ringKrullDim R = 2) {r : Bool → R} (hr : IsParameterPair R r)
    (D : PointCharts R r) (d : Bool)
    (φ : CommRingCat.of R ⟶ CommRingCat.of A) (v : Z A ⟶ Z R)
    (hv : v ≫ π R = π A ≫ Spec.map φ)
    (hpt : v (C.immersion b (exceptionalChartPrime hA ha b)) =
      D.immersion d (exceptionalChartPrime hR hr d))
    [IsIso (v.stalkMap (C.immersion b (exceptionalChartPrime hA ha b)))] :
    let S := chartAtExceptionalPrime hA ha b
    let T := chartAtExceptionalPrime hR hr d
    ∃ F : T ≃+* S, ∀ y : R,
      F (algebraMap (B R r d) T (algebraMap R (B R r d) y)) =
        algebraMap (B A a b) S (algebraMap A (B A a b) (φ y)) := by
  intro S T
  let x := C.immersion b (exceptionalChartPrime hA ha b)
  let y := D.immersion d (exceptionalChartPrime hR hr d)
  let eS := exceptionalChartStalkIso hA ha C b
  let eT := exceptionalChartStalkIso hR hr D d
  let e := (Z R).presheaf.stalkCongr (Inseparable.of_eq hpt.symm)
  let F := eT.symm ≪≫ e ≪≫ asIso (v.stalkMap x) ≪≫ eS
  let f := F.hom
  let jS : CommRingCat.of A ⟶ CommRingCat.of S := CommRingCat.ofHom ((algebraMap (B A a b) S).comp (algebraMap A (B A a b)))
  let jT : CommRingCat.of R ⟶ CommRingCat.of T := CommRingCat.ofHom ((algebraMap (B R r d) T).comp (algebraMap R (B R r d)))
  have eComm : Spec.map e.hom ≫ (Z R).fromSpecStalk y = (Z R).fromSpecStalk (v x) := by
    exact Scheme.SpecMap_stalkSpecializes_fromSpecStalk (Inseparable.of_eq hpt.symm).ge
  have H : Spec.map (jT ≫ f) = Spec.map (φ ≫ jS) := by
    simp only [Spec.map_comp, f, F, Iso.trans_hom, Iso.symm_hom, asIso_hom, Category.assoc]
    rw [← SpecMap_exceptionalChartStalkIso_over hR hr D d, ← Category.assoc (Spec.map eT.inv),
      ← Spec.map_comp, Iso.hom_inv_id, Spec.map_id, Category.id_comp]
    rw [reassoc_of% eComm, Scheme.SpecMap_stalkMap_fromSpecStalk_assoc, hv]
    rw [← SpecMap_exceptionalChartStalkIso_over hA ha C b]
    rfl
  refine ⟨F.commRingCatIsoToRingEquiv, fun y => ?_⟩
  exact congrArg (fun k : CommRingCat.of R ⟶ CommRingCat.of S => k y) (Spec.map_injective H)

private theorem parameter_span_of_transcendental_rees_coordinate {k A D : Type*}
    [Field k] [CommRing A] [IsLocalRing A] [CommRing D] [IsLocalRing D] [IsDomain D]
    (j : A →+* D) [IsLocalHom j]
    [Algebra k (ResidueField A)] [Algebra k (ResidueField D)]
    [Algebra (ResidueField A) (ResidueField D)]
    [IsScalarTower k (ResidueField A) (ResidueField D)]
    [Algebra.IsAlgebraic k (ResidueField A)]
    (hcompat : ∀ x, algebraMap (ResidueField A) (ResidueField D) (residue A x) = residue D (j x))
    (a b r s t u : A) (v w : D)
    (hne : j a ≠ 0) (ha : j a ∈ maximalIdeal D) (hb : j b = j a * v)
    (hgen : maximalIdeal D = Ideal.span {j (r * a + s * b)})
    (hrel : w * j (r * a + s * b) = j (t * a + u * b))
    (htr : Transcendental k (residue D w)) :
    Ideal.span {r * a + s * b, t * a + u * b} = Ideal.span {a, b} := by
  have H₁ : j (r * a + s * b) = j a * (j r + j s * v) := by
    rw [map_add, map_mul, map_mul, hb]
    ring
  have H₂ : j (t * a + u * b) = j a * (j t + j u * v) := by
    rw [map_add, map_mul, map_mul, hb]
    ring
  have hu : IsUnit (j r + j s * v) := by
    rw [hgen, Ideal.mem_span_singleton'] at ha
    obtain ⟨c, hc⟩ := ha
    have H : c * (j r + j s * v) = 1 := by
      apply mul_left_cancel₀ hne
      rw [mul_one, ← mul_left_comm, ← H₁, hc]
    exact IsUnit.of_mul_eq_one_right c H
  have hw : w * (j r + j s * v) = j t + j u * v := by
    apply mul_left_cancel₀ hne
    rw [mul_left_comm, ← H₁, ← H₂, hrel]
  have hdet := det_ne_zero_of_transcendental_ratio (residue A r) (residue A s)
    (residue A t) (residue A u) (residue D w) (residue D v) htr
    (by simpa only [hcompat, map_add, map_mul] using (hu.map (residue D)).ne_zero)
    (by simpa only [hcompat, map_add, map_mul] using congrArg (residue D) hw)
  apply span_pair_of_isUnit_det
  apply notMem_maximalIdeal.mp
  intro h
  have hz := (residue_eq_zero_iff (r * u - s * t)).mpr h
  apply hdet
  simpa only [map_sub, map_mul] using hz

private theorem map_maximalIdeal_of_transcendental_ratio {R A D : Type*}
    [CommRing R] [CommRing A] [CommRing D] [IsLocalRing R] [IsLocalRing A]
    [IsLocalRing D] [IsDomain D] (φ : R →+* A) [IsLocalHom φ]
    (hfin : (ResidueField.map φ).Finite) (j : A →+* D) [IsLocalHom j]
    (r₀ r₁ : R) (a₀ a₁ : A)
    (hr : Ideal.span {r₀, r₁} = maximalIdeal R)
    (ha : Ideal.span {a₀, a₁} = maximalIdeal A)
    (v w : D) (hne : j a₀ ≠ 0) (hmem : j a₀ ∈ maximalIdeal D)
    (hjb : j a₁ = j a₀ * v) (hgen : maximalIdeal D = Ideal.span {j (φ r₀)})
    (hir : j (φ r₁) = w * j (φ r₀))
    (htr : letI : Algebra (ResidueField R) (ResidueField D) :=
      ((ResidueField.map j).comp (ResidueField.map φ)).toAlgebra
      Transcendental (ResidueField R) (residue D w)) :
    (maximalIdeal R).map φ = maximalIdeal A := by
  let jRes : ResidueField A →+* ResidueField D := ResidueField.map j
  let : Algebra (ResidueField R) (ResidueField A) := (ResidueField.map φ).toAlgebra
  let : Algebra (ResidueField A) (ResidueField D) := jRes.toAlgebra
  let : Algebra (ResidueField R) (ResidueField D) := (jRes.comp (ResidueField.map φ)).toAlgebra
  have : IsScalarTower (ResidueField R) (ResidueField A) (ResidueField D) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have : Module.Finite (ResidueField R) (ResidueField A) := hfin
  have : Algebra.IsAlgebraic (ResidueField R) (ResidueField A) := inferInstance
  have hm (r : R) (h : r ∈ maximalIdeal R) : φ r ∈ Ideal.span {a₀, a₁} := by
    rw [ha]
    exact map_nonunit φ r h
  have hr₀ : r₀ ∈ maximalIdeal R := hr ▸ Ideal.subset_span (Set.mem_insert _ _)
  have hr₁ : r₁ ∈ maximalIdeal R :=
    hr ▸ Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  obtain ⟨c₀, c₁, hc₀⟩ := Ideal.mem_span_pair.mp (hm r₀ hr₀)
  obtain ⟨e₀, e₁, he₀⟩ := Ideal.mem_span_pair.mp (hm r₁ hr₁)
  have hgen' : maximalIdeal D = Ideal.span {j (c₀ * a₀ + c₁ * a₁)} := by
    rw [hc₀]
    exact hgen
  have hir' : w * j (c₀ * a₀ + c₁ * a₁) = j (e₀ * a₀ + e₁ * a₁) := by
    rw [hc₀, he₀]
    exact hir.symm
  have hspan := parameter_span_of_transcendental_rees_coordinate (k := ResidueField R) j
    (fun y => ResidueField.map_residue j y) a₀ a₁ c₀ c₁ e₀ e₁ v w
    hne hmem hjb hgen' hir' htr
  calc
    (maximalIdeal R).map φ = (Ideal.span {r₀, r₁}).map φ :=
      congrArg (Ideal.map φ) hr.symm
    _ = Ideal.span {φ r₀, φ r₁} := by rw [Ideal.map_span, Set.image_pair]
    _ = Ideal.span {c₀ * a₀ + c₁ * a₁, e₀ * a₀ + e₁ * a₁} :=
      congrArg₂ (fun i l : A => Ideal.span {i, l}) hc₀.symm he₀.symm
    _ = Ideal.span {a₀, a₁} := hspan
    _ = maximalIdeal A := ha

private theorem transcendental_of_residue_polynomial_embedding {R A S T : Type*}
    [CommRing R] [CommRing A] [CommRing S] [CommRing T]
    [IsLocalRing R] [IsLocalRing A] [IsLocalRing S] [IsLocalRing T]
    (φ : R →+* A) [IsLocalHom φ] (j : A →+* S) [IsLocalHom j]
    (j' : R →+* T) (F : T ≃+* S) (hFj : ∀ y, F (j' y) = j (φ y))
    (e' : Polynomial (ResidueField R) →+* ResidueField T) (he' : Function.Injective e')
    (hc' : ∀ y, e' (Polynomial.C (residue R y)) = residue T (j' y))
    (t : T) (hcoord' : e' Polynomial.X = residue T t) :
    letI : Algebra (ResidueField R) (ResidueField S) :=
      ((ResidueField.map j).comp (ResidueField.map φ)).toAlgebra
    Transcendental (ResidueField R) (residue S (F t)) := by
  let jRes := ResidueField.map j
  let : Algebra (ResidueField R) (ResidueField S) := (jRes.comp (ResidueField.map φ)).toAlgebra
  let w := F t
  let f : T →+* S := F.toRingHom
  let : IsLocalHom F := isLocalHom_equiv F
  let : IsLocalHom f := isLocalHom_toRingHom F
  let fRes : ResidueField T →+* ResidueField S := ResidueField.map f
  let H : Polynomial (ResidueField R) →+* ResidueField S := fRes.comp e'
  have hH :
      H = (Polynomial.aeval (residue S w) :
        Polynomial (ResidueField R) →ₐ[ResidueField R] _).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro c
      obtain ⟨y, rfl⟩ := residue_surjective c
      change H _ = Polynomial.aeval (residue S w) (Polynomial.C (residue R y))
      rw [Polynomial.aeval_C]
      change fRes (e' (Polynomial.C (residue R y))) =
        jRes (ResidueField.map φ (residue R y))
      rw [hc']
      simp only [fRes, jRes, ResidueField.map_residue]
      exact congrArg (residue S) (hFj y)
    · change H _ = Polynomial.aeval (residue S w) Polynomial.X
      rw [Polynomial.aeval_X]
      change fRes (e' Polynomial.X) = residue S w
      rw [hcoord']
      rfl
  intro ⟨p, hp, hz⟩
  apply hp
  apply fRes.injective.comp he'
  change H p = H 0
  rw [hH, map_zero]
  exact hz

set_option maxHeartbeats 900000 in
private theorem maximalIdeal_map_of_chart_comparison {R A : Type u}
    [CommRing R] [CommRing A] [IsRegularLocalRing R] [IsRegularLocalRing A]
    (hR : ringKrullDim R = 2) {r : Bool → R} (hr : IsParameterPair R r) (d : Bool)
    (hA : ringKrullDim A = 2) {a : Bool → A} (ha : IsParameterPair A a) (b : Bool)
    (φ : R →+* A) [IsLocalHom φ] (hfin : (ResidueField.map φ).Finite)
    (F : chartAtExceptionalPrime hR hr d ≃+* chartAtExceptionalPrime hA ha b)
    (hF : ∀ y : R,
      F (algebraMap (B R r d) _ (algebraMap R (B R r d) y)) =
        algebraMap (B A a b) _ (algebraMap A (B A a b) (φ y))) :
    (maximalIdeal R).map φ = maximalIdeal A := by
  let S := chartAtExceptionalPrime hA ha b
  let T := chartAtExceptionalPrime hR hr d
  let j : A →+* S := (algebraMap (B A a b) S).comp (algebraMap A (B A a b))
  let j' : R →+* T := (algebraMap (B R r d) T).comp (algebraMap R (B R r d))
  have hFj (y : R) : F (j' y) = j (φ y) := hF y
  obtain ⟨e, _, hc, _⟩ := chartAtExceptionalPrime_residue_embedding hA ha b
  have hj : IsLocalHom j := by
    apply ((local_hom_TFAE j).out 1 2).mpr
    rintro _ ⟨z, hz, rfl⟩
    apply (residue_eq_zero_iff (R := S) (j z)).mp
    rw [← hc, (residue_eq_zero_iff _).mpr hz, map_zero, map_zero]

  let v := algebraMap (B A a b) S (chartVariable ha b)
  let t := algebraMap (B R r d) T (chartVariable hr d)
  let w := F t
  obtain ⟨e', he', hc', hcoord'⟩ := chartAtExceptionalPrime_residue_embedding hR hr d
  have htr := transcendental_of_residue_polynomial_embedding (S := S) (T := T)
    φ j j' F hFj e' he' hc' t hcoord'
  have hjb : j (a (!b)) = j (a b) * v := by
    change algebraMap (B A a b) S (algebraMap A (B A a b) (a (!b))) =
      algebraMap (B A a b) S (equation A a b) * v
    rw [← map_mul]
    exact congrArg (algebraMap (B A a b) S) (chart_equation_mul_variable ha b).symm
  have hir : j (φ (r (!d))) = w * j (φ (r d)) := by
    rw [← hFj, ← hFj]
    change F (algebraMap (B R r d) T (algebraMap R (B R r d) (r (!d)))) =
      w * F (algebraMap (B R r d) T (equation R r d))
    rw [mul_comm, ← map_mul, ← map_mul]
    exact congrArg (fun z => F (algebraMap (B R r d) T z)) (chart_equation_mul_variable hr d).symm
  have hgen : maximalIdeal S = Ideal.span {j (φ (r d))} := by
    rw [← map_ringEquiv_maximalIdeal (R := T) (S := S) F, chartAtExceptionalPrime_maximal hR hr d,
      Ideal.map_span, Set.image_singleton]
    exact congrArg (fun y : S => Ideal.span {y}) (hFj (r d))
  have hS : IsDomain (B A a b) := chart_domain hA ha b
  have hD : IsDomain S := inferInstanceAs
    (IsDomain (Localization.AtPrime (exceptionalChartPrime hA ha b).asIdeal))
  have hne : j (a b) ≠ 0 := by
    have hinj : Function.Injective (algebraMap (B A a b) S) :=
      IsLocalization.injective S (exceptionalChartPrime hA ha b).asIdeal.primeCompl_le_nonZeroDivisors
    intro hz
    apply chart_equation_ne_zero hA ha b
    apply hinj
    rw [map_zero]
    exact hz
  have hmem : j (a b) ∈ maximalIdeal S := by
    rw [chartAtExceptionalPrime_maximal hA ha b]
    exact Ideal.mem_span_singleton_self _
  exact map_maximalIdeal_of_transcendental_ratio (D := S) φ hfin j (r d) (r (!d)) (a b) (a (!b))
    (span_parameters hr d) (span_parameters ha b) v w hne hmem hjb hgen hir htr

private theorem maximalIdeal_map_of_nonfinite_exceptional_image
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsNoetherian X] [IsNoetherian Y]
    (q : X ⟶ Y) [IsProper q] [IsDominant q] [IsIso (q.stalkMap (genericPoint X))]
    (hX : regularSurface X) (hY : regularSurface Y) (x : X)
    (hx : IsClosed ({x} : Set X)) (hy : IsClosed ({q x} : Set Y))
    (hdx : ringKrullDim (X.presheaf.stalk x) = 2)
    (hdy : ringKrullDim (Y.presheaf.stalk (q x)) = 2)
    [IsIntegral (blowup X (pointIdeal X x)).left]
    [IsNoetherian (blowup X (pointIdeal X x)).left]
    (hZ : regularSurface (blowup X (pointIdeal X x)).left)
    (g : (blowup X (pointIdeal X x)).left ⟶ (blowup Y (pointIdeal Y (q x))).left)
    (hg : g ≫ (blowup Y (pointIdeal Y (q x))).hom =
      (blowup X (pointIdeal X x)).hom ≫ q)
    (hfin : ¬ (g '' ((blowup X (pointIdeal X x)).hom ⁻¹' {x})).Finite) :
    (maximalIdeal (Y.presheaf.stalk (q x))).map (q.stalkMap x).hom =
      maximalIdeal (X.presheaf.stalk x) := by
  let A : Type u := X.presheaf.stalk x
  let R : Type u := Y.presheaf.stalk (q x)
  let φ := q.stalkMap x
  have : IsLocalHom φ.hom := q.toLRSHom.prop x
  have : IsRegularLocalRing A := hX.2 x
  have : IsRegularLocalRing R := hY.2 (q x)
  let b := (blowup X (pointIdeal X x)).hom
  let p := (blowup Y (pointIdeal Y (q x))).hom
  obtain ⟨hint, hn, hreg, hdim⟩ :=
    (SchemeFoundations.BlowingUpRegularSurfacePoints.globalSurface Y hY.2 hY.1 (q x) hy).1 hdy
  have hW : regularSurface (blowup Y (pointIdeal Y (q x))).left := ⟨hdim, hreg⟩
  have : IsIntegral (blowup Y (pointIdeal Y (q x))).left := hint
  have : IsNoetherian (blowup Y (pointIdeal Y (q x))).left := hn
  have : IsProper b := blowup_isProper X _
  obtain ⟨hbD, hbI⟩ := pointBlowup_birational hX hx
  have : IsDominant b := hbD
  have : IsIso (b.stalkMap (genericPoint _)) := hbI
  have : IsProper (g ≫ p) := hg.symm ▸ inferInstance
  have : IsDominant (g ≫ p) := hg.symm ▸ inferInstance
  have : IsIso ((g ≫ p).stalkMap (genericPoint _)) := hg.symm ▸ isIso_stalkMap_comp b q
  obtain ⟨hgP, hgD, hgI⟩ := pointBlowup_lift_proper_birational hY hy g
  have : IsProper g := hgP
  have : IsDominant g := hgD
  have : IsIso (g.stalkMap (genericPoint _)) := hgI
  obtain ⟨s, hs⟩ := pointBlowup_localization hx
  obtain ⟨t, ht⟩ := pointBlowup_localization hy
  obtain ⟨v, hv, hv'⟩ := localize_pointBlowup_lift q x g hg s t hs ht
  obtain ⟨a, ha⟩ := parameters_exist (R := A) hdx
  obtain ⟨r, hr⟩ := parameters_exist (R := R) hdy
  obtain ⟨C⟩ := actualPointCharts ha
  obtain ⟨D⟩ := actualPointCharts hr
  obtain ⟨i, j, hpt⟩ := nonfinite_image_meets_generic_point q x hx hy hdx hdy ha hr C D hW
    g hg s t hs ht v hv hv' hfin
  let w₀ := C.immersion i (exceptionalChartPrime hdx ha i)
  let w₁ := D.immersion j (exceptionalChartPrime hdy hr j)
  have ht' := (isIso_stalkMap_localBlowup ht).2
  have hs' := (isIso_stalkMap_localBlowup hs).2
  have hco : Order.coheight w₁ = 1 := by
    have H := exceptional_chart_coheight hdy hr D j (exceptionalChartPrime hdy hr j)
      (Ideal.mem_span_singleton_self _)
    simpa using H
  have hiz : IsIso (t.stalkMap w₁) := ht' w₁
  have hco' : Order.coheight (t w₁) = 1 := by
    apply WithBot.coe_injective
    rw [← ringKrullDim_stalk_eq_coheight, ← hco, ← ringKrullDim_stalk_eq_coheight]
    exact ringKrullDim_eq_of_ringEquiv (asIso (t.stalkMap w₁)).commRingCatIsoToRingEquiv
  have he : t w₁ = g (s w₀) := calc
    t w₁ = t (v w₀) := congrArg t hpt.symm
    _ = g (s w₀) := congrArg (fun k : Z A ⟶ (blowup Y (pointIdeal Y (q x))).left => k w₀) hv
  have hg' : IsIso (g.stalkMap (s w₀)) := by
    obtain ⟨U, hU, hIso⟩ := SchemeFoundations.RegularSurfaceBirationalIsomorphismLocus.codimensionOne_mem_isomorphismLocus g hZ hW (t w₁) hco'
    have : IsIso (g ∣_ U) := hIso
    apply isIso_stalkMap_of_restrict g U (s w₀)
    rwa [← he]
  have hv'Iso : IsIso ((v ≫ t).stalkMap w₀) := by
    rw [hv, Scheme.Hom.stalkMap_comp]
    have := hs' w₀
    infer_instance
  rw [Scheme.Hom.stalkMap_comp] at hv'Iso
  have := ht' (v w₀)
  have : IsIso (v.stalkMap w₀) := (isIso_comp_left_iff _ _).mp hv'Iso
  obtain ⟨F, hF⟩ := exists_comparison_of_chart_localRings hdx ha C i hdy hr D j φ v hv' hpt
  exact maximalIdeal_map_of_chart_comparison hdy hr j hdx ha i φ.hom
    (residueFieldMap_finite_of_closedPoint q x hx) F hF

/-- The factorization through the target point blowup, conditional on Stein factorization. -/
theorem factorsThroughPointBlowup_conditional :
    Specs.SchemeFoundations.SteinFactorization.steinFactorizationType.{u} →
      FactorsThroughPointBlowup.{u} := by
  classical
  intro stein X Y _ _ _ _ f _ _ _ hX hY y hy
  obtain ⟨hyClosed, hyCodim⟩ := (exceptionalSet_finite f hX hY).2 y hy
  have hyDim : ringKrullDim (Y.presheaf.stalk y) = 2 := by
    rw [ringKrullDim_stalk_eq_coheight, hyCodim]
    rfl
  let I := imageIdeal (pointIdeal Y y) f
  let p := (blowup Y (pointIdeal Y y)).hom
  let lifts (n : ℕ) :=
    ∃ (T : Scheme.{u}) (a : T ⟶ X) (g : T ⟶ (blowup Y (pointIdeal Y y)).left),
      PointBlowupSequence X (noninvertibilityLocus I) T a n ∧ g ≫ p = a ≫ f
  have hlifts : ∃ n, lifts n := exists_lift_after_pointBlowups f hX hY y hyClosed
  obtain ⟨T, a, g, hs, hg⟩ := Nat.find_spec hlifts
  generalize hfind : Nat.find hlifts = m at hs
  cases hs with
  | nil => exact ⟨g, by simpa using hg⟩
  | @snoc T₀ a₀ n prev x hx hal hint hn hreg hdim =>
      have props := blowupSequence_properties hX prev
      letI : IsIntegral T₀ := props.integral
      letI : IsNoetherian T₀ := props.noetherian
      letI : IsIntegral (blowup T₀ (pointIdeal T₀ x)).left := hint
      letI : IsNoetherian (blowup T₀ (pointIdeal T₀ x)).left := hn
      letI : IsProper a₀ := props.proper
      letI : IsDominant a₀ := props.dominant
      letI : IsIso (a₀.stalkMap (genericPoint T₀)) := props.genericIso
      let q := a₀ ≫ f
      let b := (blowup T₀ (pointIdeal T₀ x)).hom
      have hg' : g ≫ p = b ≫ q := hg.trans (Category.assoc _ _ _)
      have he : q x = y := pointCenter_of_noninvertible f hyClosed hal
      have hfin : (g '' (b ⁻¹' {x})).Finite := by
        rcases heightOne_or_heightTwo_of_closedPoint props.regular hx with h₁ | h₂
        · have : IsIso b :=
            (SchemeFoundations.RegularSurfacePointBlowupGlobalization.heightOnePoint
              props.regular.2 x hx h₁).2
          exact (b.finite_preimage_singleton x).image g
        · by_contra hinfinite
          subst y
          have : IsDominant q := inferInstanceAs (IsDominant (a₀ ≫ f))
          have : IsProper q := inferInstanceAs (IsProper (a₀ ≫ f))
          have : IsIso (q.stalkMap (genericPoint T₀)) := isIso_stalkMap_comp a₀ f
          have hmax := maximalIdeal_map_of_nonfinite_exceptional_image q props.regular hY
            x hx hyClosed h₂ hyDim ⟨hdim, hreg⟩ g hg' hinfinite
          have : GeometricallyConnected q := connected_of_proper_birational stein q hY.2
          have hsingle := fiber_subsingleton_of_maximalIdeal_map q x hx hmax
          exact hy (mem_isomorphismLocus_of_singleton_fiber_after_blowups f hX hY a₀ (q x) hsingle)
      have : IsProper q := inferInstanceAs (IsProper (a₀ ≫ f))
      have : IsProper p := blowup_isProper Y _
      obtain ⟨g₀, hg₀⟩ := descend_pointBlowup_of_finite_image props.regular hx q p g hg' hfin
      have hshort : lifts n := ⟨T₀, a₀, g₀, prev, hg₀⟩
      have hle := Nat.find_min' hlifts hshort
      omega

/-- A proper birational morphism factors through the blowup of every target point
outside its isomorphism locus. -/
theorem factorsThroughPointBlowup : FactorsThroughPointBlowup.{u} :=
  factorsThroughPointBlowup_conditional SchemeFoundations.SteinFactorization.steinFactorization

end

end SchemeFoundations.FactoringThroughTargetPointBlowup
