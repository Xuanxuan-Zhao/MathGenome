import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProperRankOneTest
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SerreVanishingFiniteness
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowModification
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveTwistSheaves
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteTwistPresentations
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SeparatedCohomologyLocalization
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AcyclicPushforwardCohomology
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SerreVanishingFiniteness
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped AlgebraicGeometry

attribute [local instance] HasDerivedCategory.standard

universe u

noncomputable section

namespace SchemeFoundations.ProperRankOneTest

open Specs.SchemeFoundations.ProperRankOneTest
open Specs.SchemeFoundations.RelativeProjectiveSpace
open Specs.SchemeFoundations.ProjectiveTwistSheaves
open Specs.SchemeFoundations.DerivedSchemeSections
open SchemeFoundations.DerivedSchemeSections (baseScalars sections inverseImageScalars)
open SchemeFoundations.LineBundleSpecs
open Scheme.Modules

open private polynomialGenerated from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveTwistSheaves
open private isClosedImmersion_pair from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowModification
open private pushforwardRestrictComparison from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineModuleOperations

open private restrictionValueIso from
  MathGenome.Internal.AdvancedHomologicalAlgebra.AdvancedHomologicalAlgebra.SheafCohomology
open private coherent_isQuasicoherent restrictFiniteLimits restrictAdditive from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules
open private isIso_of_locally_app from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open AdvancedHomologicalAlgebra.CechToCohomology (natRightDerivedIso)

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

private def pullbackAlongEquality {X Y : Scheme.{u}} (h : X = Y) (M : Y.Modules) :
    (Scheme.Modules.pullback (eqToHom h)).obj M ≅ cast (congrArg Scheme.Modules h.symm) M := by
  subst X
  exact (pullbackId Y).app M

private def twistModelIso (A : CommRingCat.{u}) (n : ℕ) (p : Pieces A n) (d : ℤ) :
    (Scheme.Modules.pullback (eqToHom (congrArg Over.left (model_eq A n p)))).obj (modelTwist p d) ≅
      twist A n d := by
  unfold twist
  rw [dite_eq_left p]
  exact pullbackAlongEquality _ _

private def pullbackCast {X Y : Scheme.{u}} (h : X = Y) (M : Y.Modules) :
    (Scheme.Modules.pullback (eqToHom h.symm)).obj
      (cast (congrArg Scheme.Modules h.symm) M) ≅ M := by
  subst X
  exact (pullbackId Y).app M

private def twistToModelIso (A : CommRingCat.{u}) (n : ℕ) (p : Pieces A n) (d : ℤ) :
    (Scheme.Modules.pullback (eqToHom (congrArg Over.left (model_eq A n p).symm))).obj
      (twist A n d) ≅ modelTwist p d := by
  unfold twist
  rw [dite_eq_left p]
  exact pullbackCast (congrArg Over.left (model_eq A n p)) (modelTwist p d)

private def pullbackTensorPower {X Y : Scheme.{u}} (f : X ⟶ Y)
    {M : Y.Modules} {N : X.Modules} (e : (Scheme.Modules.pullback f).obj M ≅ N)
    (hM : IsLineBundle M) (k : ℕ) :
    (Scheme.Modules.pullback f).obj (tensorPower M k) ≅ tensorPower N k := by
  induction k with
  | zero => exact LineBundles.pullbackUnitIso f
  | succ k ih =>
    have hpow : IsLineBundle (tensorPower M k) :=
      LineBundles.powerIsLineBundle Y M hM (Int.ofNat k)
    letI := LineBundles.isIso_pullbackTensorHom f hpow hM
    exact asIso (LineBundles.pullbackTensorHom f _ _) ≪≫ LineBundles.tensorIso ih e

private theorem twist_isLineBundle (A : CommRingCat.{u}) (n : ℕ) (d : ℤ) :
    IsLineBundle (twist A n d) := by
  obtain ⟨C⟩ := RelativeProjectiveSpace.standardCharts (Spec A) n
  let p : Pieces A n := C.pieces
  have h := (ProjectiveTwistSheaves.twistCoordinates A n p).1 d
  have e := LineBundles.pullbackIsLineBundle
    (eqToHom (congrArg Over.left (model_eq A n p))) _ h
  intro x
  obtain ⟨U, hx, ⟨E⟩⟩ := e x
  exact ⟨U, hx, ⟨(restrictFunctor U.ι).mapIso (twistModelIso A n p d).symm ≪≫ E⟩⟩

private theorem projectiveEqualityOver {S : Scheme.{u}} {P Q : Over S} (h : P = Q) :
    eqToHom (congrArg Over.left h) ≫ Q.hom = P.hom := by
  subst Q
  simp

private theorem projectiveAffinePullback {A B : CommRingCat.{u}}
    (g : Spec B ⟶ Spec A) (n : ℕ) :
    ∃ k : (projectiveSpace (Spec B) n).left ⟶ (projectiveSpace (Spec A) n).left,
      IsPullback k (projectiveSpace (Spec B) n).hom (projectiveSpace (Spec A) n).hom g ∧
        ∀ m : ℕ, Nonempty ((Scheme.Modules.pullback k).obj (twist A n (Int.ofNat m)) ≅
          twist B n (Int.ofNat m)) := by
  obtain ⟨C⟩ := RelativeProjectiveSpace.standardCharts (Spec A) n
  obtain ⟨D⟩ := RelativeProjectiveSpace.standardCharts (Spec B) n
  let p : Pieces A n := C.pieces
  let q : Pieces B n := D.pieces
  obtain ⟨a, _, _, hd, ha, _⟩ := RelativeProjectiveSpace.baseChange g n C D
  obtain ⟨_, G, H, hG, hH, k, hk, _, he⟩ :=
    ProjTwistingLine.baseChange g _ _ a hd ha (polynomialGenerated p)
  obtain ⟨hL, G', hG', ⟨s⟩⟩ :=
    ProjTwistingLine.construction (Spec A) (polynomialAlgebra p) (polynomialGenerated p)
  obtain ⟨_, H', hH', ⟨t⟩⟩ :=
    ProjTwistingLine.construction (Spec B) (polynomialAlgebra q) (polynomialGenerated q)
  have hGG : G' = G := Option.some.inj (hG'.symm.trans hG)
  have hHH : H' = H := Option.some.inj (hH'.symm.trans hH)
  subst G'
  subst H'
  obtain ⟨e, -, -⟩ := he s t
  let EA : (projectiveSpace (Spec A) n).left ≅ (Model p).left :=
    eqToIso (congrArg Over.left (model_eq A n p))
  let EB : (projectiveSpace (Spec B) n).left ≅ (Model q).left :=
    eqToIso (congrArg Over.left (model_eq B n q))
  have hEA : EA.hom ≫ (Model p).hom = (projectiveSpace (Spec A) n).hom :=
    projectiveEqualityOver (model_eq A n p)
  have hEB : EB.hom ≫ (Model q).hom = (projectiveSpace (Spec B) n).hom :=
    projectiveEqualityOver (model_eq B n q)
  refine ⟨EB.hom ≫ k ≫ EA.inv, ?_, fun m => ?_⟩
  · exact hk.of_iso EB.symm EA.symm (Iso.refl _) (Iso.refl _)
      (by simp)
      (by change (Model q).hom = EB.inv ≫ _; rw [← hEB]; simp)
      (by change (Model p).hom = EA.inv ≫ _; rw [← hEA]; simp)
      (by simp)
  · refine ⟨(pullbackComp EB.hom (k ≫ EA.inv)).symm.app _ ≪≫
      (Scheme.Modules.pullback EB.hom).mapIso ((pullbackComp k EA.inv).symm.app _ ≪≫
        (Scheme.Modules.pullback k).mapIso (twistToModelIso A n p _) ≪≫
        pullbackTensorPower k e hL m) ≪≫ ?_⟩
    exact twistModelIso B n q (Int.ofNat m)

private theorem lerayBase {A : CommRingCat.{u}} {X Y : Scheme.{u}}
    (π : X ⟶ Y) (f : Y ⟶ Spec A) (M : X.Modules)
    (hM : ∀ q : ℕ, 0 < q → IsZero ((higherDirectImageValue π q).obj M)) (q : ℕ) :
    Nonempty ((baseCohomologyValue f ⊤ q).obj ((pushforward π).obj M) ≅
      (baseCohomologyValue (π ≫ f) ⊤ q).obj M) := by
  obtain ⟨L, _, h, -⟩ := AcyclicPushforwardCohomology.leray π ⊤
  letI := h M hM q
  let e := asIso ((Specs.SchemeFoundations.AcyclicPushforwardCohomology.rowEdgeValue π ⊤ L q).app M)
  let T := baseScalars f ⊤
  have hr (p : Y ⟶ Spec A) :
      p.appLE ⊤ ⊤ le_top = p.appTop := p.app_eq_appLE.symm
  change Nonempty (T.obj ((cohomologyValue ⊤ q).obj ((pushforward π).obj M)) ≅
    (baseScalars (π ≫ f) ⊤).obj ((cohomologyValue ⊤ q).obj M))
  refine ⟨T.mapIso e ≪≫ ?_⟩
  refine (ModuleCat.restrictScalarsComp' _ _ _ ?_).symm.app _
  change ((Scheme.ΓSpecIso A).inv ≫ (π ≫ f).appLE ⊤ ⊤ le_top).hom =
    (((Scheme.ΓSpecIso A).inv ≫ f.appLE ⊤ ⊤ le_top) ≫ π.appTop).hom
  have hπf : (π ≫ f).appLE ⊤ ⊤ le_top = (π ≫ f).appTop := (π ≫ f).app_eq_appLE.symm
  rw [hπf, hr, Scheme.Hom.comp_appTop, Category.assoc]

/-- The projective presentation on a chart uses the closed graph over the base. -/
private theorem projectiveChart {A B : CommRingCat.{u}} {X Y V : Scheme.{u}}
    (f : Y ⟶ Spec A) [IsSeparated f] (π : X ⟶ Y) (j : Spec B ⟶ Y)
    (r : V ⟶ Spec B) (v : V ⟶ X) (h : IsPullback r v j π)
    (n : ℕ) (i : X ⟶ (projectiveSpace (Spec A) n).left) [IsClosedImmersion i]
    (hi : i ≫ (projectiveSpace (Spec A) n).hom = π ≫ f) :
    ∃ l : V ⟶ (projectiveSpace (Spec B) n).left,
      IsClosedImmersion l ∧ l ≫ (projectiveSpace (Spec B) n).hom = r ∧
      ∀ m : ℕ, Nonempty ((Scheme.Modules.pullback v).obj ((Scheme.Modules.pullback i).obj (twist A n (Int.ofNat m))) ≅
        (Scheme.Modules.pullback l).obj (twist B n (Int.ofNat m))) := by
  let pA := (projectiveSpace (Spec A) n).hom
  let pB := (projectiveSpace (Spec B) n).hom
  obtain ⟨k, hk, ht⟩ := projectiveAffinePullback (j ≫ f) n
  let b : X ⟶ pullback pA f := pullback.lift i π hi
  letI : IsClosedImmersion b := isClosedImmersion_pair i π hi
  let c : (projectiveSpace (Spec B) n).left ⟶ pullback pA f :=
    pullback.lift k (pB ≫ j) (by rw [hk.w, Category.assoc])
  have hc : IsPullback pB c j (pullback.snd pA f) := by
    refine IsPullback.of_bot ?_ ?_ (IsPullback.of_hasPullback pA f).flip
    · simpa [c] using hk.flip
    · simp [c]
  obtain ⟨l, hlk, hlr⟩ := hk.exists_lift (v ≫ i) r
    (by rw [Category.assoc, hi, ← Category.assoc, ← h.w, Category.assoc])
  have hlc : l ≫ c = v ≫ b := by
    apply pullback.hom_ext
    · simp [b, c, hlk]
    · have hr : l ≫ pB = r := hlr
      simpa only [Category.assoc, c, b, pullback.lift_snd, reassoc_of% hr] using h.w
  have hl : IsPullback l v c b := by
    apply IsPullback.of_right (h₁₂ := pB) (v₁₂ := c) (h₂₂ := pullback.snd pA f)
    · have hr : l ≫ pB = r := hlr
      simpa only [hr, b, pullback.lift_snd] using h
    · exact hlc
    · exact hc
  refine ⟨l, MorphismProperty.of_isPullback (P := @IsClosedImmersion) hl.flip inferInstance,
    hlr, fun m => ?_⟩
  obtain ⟨e⟩ := ht m
  exact ⟨(pullbackComp v i).app _ ≪≫
    (pullbackCongr hlk.symm).app _ ≪≫ (pullbackComp l k).symm.app _ ≪≫
    (Scheme.Modules.pullback l).mapIso e⟩

private def chartMap {X Y : Scheme.{u}} (π : X ⟶ Y) {U : Y.Opens}
    (hU : IsAffineOpen U) : (π ⁻¹ᵁ U).toScheme ⟶ Spec Γ(Y, U) :=
  (π ∣_ U) ≫ hU.isoSpec.hom

private theorem chartSquare {X Y : Scheme.{u}} (π : X ⟶ Y) {U : Y.Opens}
    (hU : IsAffineOpen U) : IsPullback (chartMap π hU) (π ⁻¹ᵁ U).ι hU.fromSpec π :=
  (isPullback_morphismRestrict π U).of_iso (Iso.refl _) hU.isoSpec (Iso.refl _) (Iso.refl _)
    (by simp [chartMap]) (by simp) (by simp) (by simp)

/-- Higher direct image commutes with restriction to an affine open.
The source restriction is exact and sends injectives to injectives. -/
private def higherOnChart {X Y : Scheme.{u}} (π : X ⟶ Y) {U : Y.Opens}
    (hU : IsAffineOpen U) (q : ℕ) :
    higherDirectImageValue π q ⋙ restrictFunctor hU.fromSpec ≅
      restrictFunctor (π ⁻¹ᵁ U).ι ⋙ higherDirectImageValue (chartMap π hU) q := by
  let J := restrictFunctor (π ⁻¹ᵁ U).ι
  let R := restrictFunctor hU.fromSpec
  letI : PreservesFiniteLimits J := restrictFiniteLimits _
  letI : J.Additive := restrictAdditive _
  letI : PreservesFiniteLimits R := restrictFiniteLimits _
  letI : R.Additive := restrictAdditive _
  let F := pushforward (chartMap π hU)
  let G := pushforward π ⋙ R
  exact (rightDerivedPostcompose (pushforward π) R q).symm ≪≫
    (natRightDerivedIso G q).symm ≪≫
    restrictionValueIso J F G (pushforwardRestrictComparison (chartSquare π hU)).symm
      (DerivedSchemeSections.openRestrictionInjective _) q ≪≫
    Functor.isoWhiskerLeft J (natRightDerivedIso F q)

private theorem isZero_of_chartRestrictions {Y : Scheme.{u}} (M : Y.Modules)
    {I : Type u} (U : I → Y.Opens) (hU : ∀ t, IsAffineOpen (U t))
    (hC : IsOpenCover U) (hM : ∀ t, IsZero (M.restrict (hU t).fromSpec)) : IsZero M := by
  have h : IsIso (0 : M ⟶ M) := by
    apply isIso_of_locally_app
    intro x
    obtain ⟨t, ht⟩ := hC.exists_mem x
    refine ⟨U t, ht, fun W hW => ?_⟩
    let j := (hU t).fromSpec
    have eW : j ''ᵁ (j ⁻¹ᵁ W) = W := by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, (hU t).opensRange_fromSpec,
        inf_eq_right.mpr hW]
    let e := M.restrictAppIso j (j ⁻¹ᵁ W)
    have hZ : IsZero (Γ(M, W)) := by
      rw [← eW]
      have hz : IsZero Γ(M.restrict j, j ⁻¹ᵁ W) := by
        rw [IsZero.iff_id_eq_zero]
        simpa only [Hom.id_app, Hom.zero_app] using
          congrArg (fun g : M.restrict j ⟶ M.restrict j => g.app (j ⁻¹ᵁ W))
            ((IsZero.iff_id_eq_zero _).mp (hM t))
      exact hz.of_iso e.symm
    exact hZ.isIso hZ _
  rw [IsZero.iff_id_eq_zero]
  calc
    𝟙 M = inv (0 : M ⟶ M) ≫ 0 := (IsIso.inv_hom_id _).symm
    _ = 0 := comp_zero

private theorem rankOne_of_isoOverOpen {X Y : Scheme.{u}} [IsIntegral Y]
    (π : X ⟶ Y) (U : Y.Opens) (hU : Dense (U : Set Y)) [IsIso (π ∣_ U)]
    (M : X.Modules) (hM : IsLineBundle M) :
    HasGenericRankOne ((pushforward π).obj M) := by
  let G := (pushforward π).obj M
  let r := π ∣_ U
  let V := π ⁻¹ᵁ U
  let e := (pushforwardRestrictComparison (isPullback_morphismRestrict π U)).app M
  let E : pushforward r ≅ Scheme.Modules.pullback (inv r) := by
    have sq : IsPullback (𝟙 U.toScheme) (inv r) (𝟙 U.toScheme) r :=
      IsPullback.of_horiz_isIso ⟨by simp [r]⟩
    exact (pushforward r).rightUnitor.symm ≪≫
      Functor.isoWhiskerLeft _ restrictFunctorId.symm ≪≫
      pushforwardRestrictComparison sq ≪≫ Functor.isoWhiskerLeft _ (pushforwardId _) ≪≫
      (restrictFunctor (inv r)).rightUnitor ≪≫ restrictFunctorIsoPullback _
  let e' := e ≪≫ E.app (M.restrict V.ι) ≪≫
    (Scheme.Modules.pullback (inv r)).mapIso ((restrictFunctorIsoPullback V.ι).app M) ≪≫
    (pullbackComp (inv r) V.ι).app M
  have hL := LineBundles.pullbackIsLineBundle (inv r ≫ V.ι) M hM
  have hη : genericPoint Y ∈ U := by
    apply ((genericPoint_spec Y).mem_open_set_iff U.isOpen).mpr
    have : (U : Set Y).Nonempty := hU.nonempty
    simpa using this
  obtain ⟨W, hW, ⟨a⟩⟩ := hL ⟨genericPoint Y, hη⟩
  let b := U.ι.isoImage W
  refine ⟨U.ι ''ᵁ W, (U.mem_ι_image_iff).mpr hW, ⟨?_⟩⟩
  calc
    G.restrict (U.ι ''ᵁ W).ι ≅ G.restrict (b.inv ≫ W.ι ≫ U.ι) :=
      (restrictFunctorCongr (U.ι.isoImage_inv_ι W)).symm.app G
    _ ≅ ((G.restrict U.ι).restrict W.ι).restrict b.inv :=
      (restrictFunctorComp b.inv (W.ι ≫ U.ι)).app _ ≪≫
        (restrictFunctor b.inv).mapIso ((restrictFunctorComp W.ι U.ι).app _)
    _ ≅ unit (U.ι ''ᵁ W).toScheme :=
      (restrictFunctor b.inv).mapIso ((restrictFunctor W.ι).mapIso e' ≪≫ a) ≪≫
        restrictUnitIso b.inv

/-- Serre vanishing on the finitely many affine charts of the Chow
modification supplies a single tensor power for the rank-one test sheaf. -/
theorem exists_rankOneTest_conditional
    (vanishing : Specs.SchemeFoundations.SerreVanishingFiniteness.VanishingAndGenerationStatement.{u})
    (finiteness : Specs.SchemeFoundations.SerreVanishingFiniteness.FinitenessStatement.{u}) :
    Statement.{u} := by
  classical
  intro A _ Z _ f _
  letI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian f
  letI : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨X, π, U, n, i, hπ, _, hU, hIso, _, hi, hClosed⟩ :=
    ChowModification.exists_modification A f
  letI : IsProper π := hπ
  letI : IsIso (π ∣_ U) := hIso
  letI : IsClosedImmersion i := hClosed inferInstance
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian π
  let M (m : ℕ) : X.Modules := (Scheme.Modules.pullback i).obj (twist A n (Int.ofNat m))
  have hLine (m : ℕ) : IsLineBundle (M m) :=
    LineBundles.pullbackIsLineBundle i _ (twist_isLineBundle A n _)
  obtain ⟨s, hs⟩ := Z.isBasis_affineOpens.isOpenCover.exists_finite_of_compactSpace
  let W (t : s) : Z.Opens := t.1.1
  let hW (t : s) : IsAffineOpen (W t) := t.1.2
  let B (t : s) := Γ(Z, W t)
  let r (t : s) := chartMap π (hW t)
  let V (t : s) := π ⁻¹ᵁ W t
  let M' (t : s) (m : ℕ) := (M m).restrict (V t).ι
  letI (t : s) : IsNoetherianRing (B t) :=
    IsLocallyNoetherian.component_noetherian ⟨W t, hW t⟩
  letI (t : s) : IsProper (r t) :=
    MorphismProperty.of_isPullback (P := @IsProper) (chartSquare π (hW t)).flip inferInstance
  letI (t : s) : IsLocallyNoetherian (V t).toScheme :=
    LocallyOfFiniteType.isLocallyNoetherian (r t)
  have hPresent (t : s) :=
    projectiveChart f π (hW t).fromSpec (r t) (V t).ι (chartSquare π (hW t)) n i hi
  choose l hCl hl hTw using hPresent
  letI (t : s) : IsClosedImmersion (l t) := hCl t
  have isTwist (t : s) (m : ℕ) : Nonempty
      (M' t m ≅ embeddedTwist (l t) (unit (V t).toScheme) (Int.ofNat m)) := by
    obtain ⟨e⟩ := hTw t m
    exact ⟨(restrictFunctorIsoPullback (V t).ι).app (M m) ≪≫ e ≪≫
      (LineBundles.tensorUnitLeft _).symm⟩
  have hBound (t : s) : ∃ b : ℤ, ∀ m : ℕ, b ≤ (m : ℤ) →
      ∀ q : ℕ, 0 < q → IsZero ((baseCohomologyValue (r t) ⊤ q).obj (M' t m)) := by
    obtain ⟨b, hb⟩ := vanishing (B t) n (l t) (unit (V t).toScheme)
      (CoherentModules.coherent_structure_sheaf _)
    refine ⟨b, fun m hm q hq => ?_⟩
    obtain ⟨e⟩ := isTwist t m
    rw [← hl t]
    exact ((hb m hm).2 q hq).of_iso ((baseCohomologyValue _ ⊤ q).mapIso e)
  choose b hb using hBound
  obtain ⟨d, hd⟩ := (Set.finite_range b).bddAbove
  let m := (max 1 d).toNat
  have hm (t : s) : b t ≤ (m : ℤ) := by
    rw [Int.toNat_of_nonneg (le_trans (by decide : (0 : ℤ) ≤ 1) (le_max_left _ _))]
    exact (hd (Set.mem_range_self t)).trans (le_max_right _ _)
  have hM' (t : s) : Specs.SchemeFoundations.CoherentModules.IsCoherent (M' t m) := by
    apply FiniteTwistPresentations.lineBundle_coherent
    have h := LineBundles.pullbackIsLineBundle (V t).ι _ (hLine m)
    intro x
    obtain ⟨D, hx, ⟨e⟩⟩ := h x
    exact ⟨D, hx, ⟨(restrictFunctor D.ι).mapIso
      ((restrictFunctorIsoPullback (V t).ι).app (M m)) ≪≫ e⟩⟩
  have localImage (t : s) (q : ℕ) : Nonempty
      (((higherDirectImageValue π q).obj (M m)).restrict (hW t).fromSpec ≅
        tilde ((baseCohomologyValue (r t) ⊤ q).obj (M' t m))) := by
    letI : CompactSpace (V t).toScheme := QuasiCompact.compactSpace_of_compactSpace (r t)
    obtain ⟨e⟩ := SeparatedCohomologyLocalization.associatedHigherDirectImage
      (r t) (M' t m) (coherent_isQuasicoherent (hM' t)) q
    exact ⟨(higherOnChart π (hW t) q).app (M m) ≪≫ e.symm⟩
  have hAcyclic (q : ℕ) (hq : 0 < q) : IsZero ((higherDirectImageValue π q).obj (M m)) := by
    apply isZero_of_chartRestrictions _ W hW hs
    intro t
    obtain ⟨e⟩ := localImage t q
    exact ((tilde.functor (B t)).map_isZero (hb t m (hm t) q hq)).of_iso e
  let G := (pushforward π).obj (M m)
  have hG : Specs.SchemeFoundations.CoherentModules.IsCoherent G := by
    apply (CoherentModules.coherent_iff_finite_affine_cover Z G).mpr
    refine ⟨s, W, hs, hW, fun t => ?_⟩
    obtain ⟨e⟩ := localImage t 0
    have hFin : Module.Finite (B t) ((baseCohomologyValue (r t) ⊤ 0).obj (M' t m)) := by
      rw [← hl t]
      exact finiteness (B t) n (l t) (M' t m) (hM' t) 0
    exact ⟨_, hFin, ⟨e.symm ≪≫ (restrictFunctor (hW t).fromSpec).mapIso
      ((pushforward π).rightDerivedZeroIsoSelf.app (M m))⟩⟩
  refine ⟨G, hG, rankOne_of_isoOverOpen π U hU _ (hLine m), fun q => ?_⟩
  obtain ⟨e⟩ := lerayBase π f (M m) hAcyclic q
  haveI : Module.Finite A ((baseCohomologyValue (π ≫ f) ⊤ q).obj (M m)) := by
    rw [← hi]
    exact finiteness A n i (M m) (FiniteTwistPresentations.lineBundle_coherent _ (hLine m)) q
  exact Module.Finite.of_surjective e.inv.hom e.symm.toLinearEquiv.surjective

end SchemeFoundations.ProperRankOneTest

universe v8_closure_3d3bdd02524de313_u0
theorem _root_.«SchemeFoundations».«ProperRankOneTest».«exists_rankOneTest» : _root_.«Specs».«SchemeFoundations».«ProperRankOneTest».«Statement».{v8_closure_3d3bdd02524de313_u0} :=
  @_root_.«SchemeFoundations».«ProperRankOneTest».«exists_rankOneTest_conditional».{v8_closure_3d3bdd02524de313_u0} (@_root_.«SchemeFoundations».«SerreVanishingFiniteness».«eventuallyGeneratedAndAcyclic».{v8_closure_3d3bdd02524de313_u0}) (@_root_.«SchemeFoundations».«SerreVanishingFiniteness».«finiteCohomology».{v8_closure_3d3bdd02524de313_u0})
