import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineDimensionHeight
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProjectiveSpace
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteLocallyFreeDualTensor
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteTwistPresentations
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RegularEmbeddingDualizingSheaf
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PolynomialTensorSheafCoproduct
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierRestrictionStalks
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSheafHomCochains
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.RingTheory.LocalProperties.Exactness
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.CohenMacaulay.TypeMultiplication
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatPullbackPrincipalDescent
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Coinduce
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothProjectiveDuality
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.TwistTrace
import MathGenome.Internal.RepresentationTheoryDeepening.RepTheorySurvey.Geometric.DerivedLocalSheaves
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ClosedPushforwardTraceSections
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ClosedImmersionAnnihilatorAdjunction
import MathGenome.Internal.AdvancedHomologicalAlgebra.AdvancedHomologicalAlgebra.RightDerivedComposition
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.RationalBlowup
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ProjectiveSheafExt
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ClosedProjectiveExt
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveMorphismCalculus
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveTwistCohomology
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ExceptionalDual
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.SurfaceModels
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.CanonicalCM
import MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.CoefficientRings.CompleteRegularPowerSeries
import MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.RegularAuxiliaryRings
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.Normality.NormalLocalDepth
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.Depth.DimensionBounds
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.Depth.ExtCharacterization
import Batteries.Tactic.OpenPrivate

noncomputable section
open AlgebraicGeometry CategoryTheory IsLocalRing AdvCommAlg
open CommutativeAlgebraNotes
open private dimNat from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.CanonicalCM
universe u
namespace GeoVolumeTwo.ExceptionalDual
set_option backward.isDefEq.respectTransparency false

lemma surfaceCM (R : Type u) [CommRing R] [IsLocalRing R] [IsDomain R]
    [IsNoetherianRing R] [IsIntegrallyClosed R] (hd : ringKrullDim R ≤ 2) :
    CohenMacaulay.Specs.LocalCohenMacaulayValue R R := by
  right
  change (IsLocalRing.depth (ModuleCat.of R R) : WithBot ℕ∞) = Module.supportDim R R
  rw [← Depth.depth_eq_libraryDepth]
  apply le_antisymm (Depth.depth_le_supportDim R)
  rw [Module.supportDim_self_eq_ringKrullDim, ← min_eq_right hd]
  exact Normality.normal_local_depth_lower_bound R

lemma regularBase (R : CommRingCat.{u}) (h : IsSurfaceBase R) : IsRegularLocalRing R := by
  cases h with
  | field k => exact inferInstanceAs (IsRegularLocalRing k)
  | series k => exact (CompleteRegularPowerSeries.overField k 2).2.1

/-- Lift the quotient onto the finite type subalgebra, with every denominator
that survives at the closed point inverted. -/
lemma regularCover (R T A : Type u) [CommRing R] [IsRegularLocalRing R]
    [CommRing T] [Algebra R T] [Algebra.EssFiniteType R T]
    [CommRing A] [IsLocalRing A] (e : T ≃+* A) :
    ∃ (S : CommRingCat.{u}) (_ : IsRegularLocalRing S) (_ : Algebra S A),
      Function.Surjective (algebraMap S A) := by
  obtain ⟨C, M, hC, hM⟩ := (Algebra.essFiniteType_iff_exists_subalgebra R T).mp inferInstance
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp hC
  let P := MvPolynomial (Fin n) R
  let g : P →+* A := e.toRingHom.comp ((algebraMap C T).comp f.toRingHom)
  let p := (maximalIdeal A).comap g
  have hu (y : p.primeCompl) : IsUnit (g y) := by
    by_contra h
    exact y.property (show g y ∈ maximalIdeal A from h)
  let S := Localization.AtPrime p
  have hS : IsRegularLocalRing S :=
    Excellence.regularRing_mvPolynomial R (Fin n)
      (CohenMacaulay.regularLocal_localization_atPrime R) p
  let a : S →+* A := IsLocalization.lift hu
  refine ⟨.of S, hS, a.toAlgebra, ?_⟩
  change Function.Surjective a
  apply (IsLocalization.lift_surjective_iff hu).mpr
  intro v
  obtain ⟨⟨x,y⟩, hxy⟩ := IsLocalization.surj M (e.symm v)
  obtain ⟨b,hb⟩ := hf x
  obtain ⟨c,hc⟩ := hf y.val
  have hy : g c = e (algebraMap C T y.val) := congrArg (fun z : C => e (algebraMap C T z)) hc
  have hx : g b = e (algebraMap C T x) := congrArg (fun z : C => e (algebraMap C T z)) hb
  have hc' : c ∈ p.primeCompl := by
    change ¬ g c ∈ maximalIdeal A
    rw [hy, mem_maximalIdeal, mem_nonunits_iff, not_not]
    exact (IsLocalization.map_units T y).map e
  refine ⟨⟨b, ⟨c,hc'⟩⟩, ?_⟩
  change v * g c = g b
  rw [hy,hx]
  simpa using congrArg e hxy

theorem presentation (A : CommRingCat.{u}) [IsLocalRing A]
    (h : SurfacePresentation (Spec A)) :
    ∃ (S : CommRingCat.{u}) (_ : IsRegularLocalRing S) (_ : Algebra S A),
      Function.Surjective (algebraMap S A) ∧ ∃ d : ℕ, ringKrullDim S = (d : WithBot ℕ∞) := by
  obtain ⟨_,R,hR,a,ha⟩ := SurfaceModels.chart h (isAffineOpen_top _)
  let := regularBase R hR
  obtain ⟨S,hS,b,hb⟩ := regularCover R _ A (Scheme.ΓSpecIso A).commRingCatIsoToRingEquiv
  exact ⟨S,hS,b,hb,dimNat S⟩


open Specs.SchemeFoundations.ProjectiveTwistSheaves (P Model model_eq)
open Specs.SchemeFoundations.ProjectiveTwistCohomology (ProjectiveComparison)
open Specs.SchemeFoundations.AmbientProjectiveTraceDuality (structuralMap)
open private projectiveSpace_pullback from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveMorphismCalculus

lemma closedFibre (A : CommRingCat.{u}) [IsLocalRing A] : IsClosedImmersion (inc A) := by
  have h : IsClosedImmersion (point A) :=
    IsClosedImmersion.spec_of_surjective _ residue_surjective
  exact MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (IsPullback.of_hasPullback (B A).hom (point A)).flip h

/-- Use the projective coordinates of the Rees embedding also over S.
The map on projective spaces is a closed immersion by base change. -/
lemma embedding (A S : CommRingCat.{u}) [IsLocalRing A] [IsNoetherianRing A]
    [Algebra S A] (hs : Function.Surjective (algebraMap S A)) :
    ∃ N : ℕ, ∀ M : ProjectiveComparison S N,
      ∃ i : (B A).left ⟶ P M.p, IsClosedImmersion i ∧
        i ≫ structuralMap M = (B A).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap S A)) := by
  let g : Spec A ⟶ Spec S := Spec.map (CommRingCat.ofHom (algebraMap S A))
  have hg : IsClosedImmersion g := IsClosedImmersion.spec_of_surjective _ hs
  obtain ⟨n,j,hj,eq⟩ := RationalSections.projectiveBlowup (RationalSections.center A)
  obtain ⟨k,hk⟩ := projectiveSpace_pullback g n
  have hc : IsClosedImmersion k :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) hk.flip hg
  have h : ∃ i : (B A).left ⟶ (Specs.SchemeFoundations.RelativeProjectiveSpace.projectiveSpace
      (Spec S) n).left, IsClosedImmersion i ∧
      i ≫ (Specs.SchemeFoundations.RelativeProjectiveSpace.projectiveSpace (Spec S) n).hom =
      (B A).hom ≫ g := by
    refine ⟨j ≫ k, inferInstance, ?_⟩
    rw [Category.assoc, hk.w, ← Category.assoc, eq]
  refine ⟨n, fun M => ?_⟩
  rw [model_eq S n M.p] at h
  exact h

open SchemeFoundations.LineBundleSpecs (IsLineBundle StalkRing)
open Specs.SchemeFoundations.BlowupOfIdeal (imageIdeal)
open Specs.SchemeFoundations.SmoothCenterBlowupCharts (idealModule)
open RationalSections (center)
open Gorenstein.CanonicalQuotient (omega)

lemma exceptionalLine (A : CommRingCat.{u}) [IsLocalRing A] :
    IsLineBundle (idealModule (imageIdeal (center A) (B A).hom)) := by
  obtain ⟨M,hM,⟨e⟩⟩ := Blowup.exceptional.2.2 (Spec A) (center A)
  unfold B
  rw [hM]
  have ht := (SchemeFoundations.ProjTwistingLine.construction _ M.algebra
    (SchemeFoundations.SmoothCenterExceptionalDivisor.reesGeneratedInDegreeOne M)).1
  intro x
  obtain ⟨U,hx,⟨a⟩⟩ := ht x
  exact ⟨U,hx,⟨(Scheme.Modules.restrictFunctor U.ι).mapIso e.symm ≪≫ a⟩⟩

/-- The positive twist on the closed fibre is the restriction of the
invertible ideal itself. -/
lemma line (A : CommRingCat.{u}) [IsLocalRing A] : IsLineBundle (L A) := by
  apply SchemeFoundations.LineBundles.pullbackIsLineBundle
  exact exceptionalLine A

lemma blowupCM (A : CommRingCat.{u}) [IsNoetherianRing A] [IsLocalRing A] [IsDomain A]
    [IsIntegrallyClosed A] [IsAlgClosed (ResidueField A)]
    (hd : ringDimension A = 2) (hs : SurfacePresentation (Spec A))
    (hr : NormalModificationVanishing (Spec A)) (x : (B A).left) :
    ∃ _ : IsNoetherianRing (StalkRing x),
      ringKrullDim (StalkRing x) ≤ 2 ∧
      CohenMacaulay.Specs.LocalCohenMacaulayValue (StalkRing x) (StalkRing x) := by
  obtain ⟨_,_,_,_,hm,_⟩ := RationalBlowup.result A hd hs hr
  have hb := SurfaceModels.transfer (B A).hom hm.1 hs
  have := SurfaceModels.noetherian hb
  obtain ⟨hdom,hic⟩ := hm.2 x
  have hdim : ringKrullDim (StalkRing x) ≤ 2 := by
    rw [ringKrullDim_stalk_eq_coheight]
    apply le_trans (Order.coheight_le_krullDim x)
    exact (Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints
      (α := (B A).left))).symm.le.trans hb.1
  exact ⟨inferInstance, hdim, surfaceCM _ hdim⟩

theorem ambient (A : CommRingCat.{u}) [IsNoetherianRing A] [IsLocalRing A] [IsDomain A]
    [IsIntegrallyClosed A] (hd : ringDimension A = 2) (hs : SurfacePresentation (Spec A)) :
    ∃ (S : CommRingCat.{u}) (_ : IsRegularLocalRing S) (_ : Algebra S A),
      Function.Surjective (algebraMap S A) ∧
      ∃ (d N : ℕ) (M : ProjectiveComparison S N) (i : (B A).left ⟶ P M.p),
        ringKrullDim S = (d : WithBot ℕ∞) ∧ 2 ≤ d ∧
        i ≫ structuralMap M = (B A).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap S A)) ∧
        IsClosedImmersion i ∧ IsClosedImmersion (inc A ≫ i) ∧
        ∃ _ : Module.Finite A (omega S A d 2),
          Gorenstein.Specs.IsCanonicalModuleValue A (omega S A d 2) := by
  obtain ⟨S,hS,a,ha,d,hsd⟩ := presentation A hs
  obtain ⟨n,h⟩ := embedding A S ha
  obtain ⟨M,_⟩ := SchemeFoundations.ProjectiveTwistCohomology.projectiveTwistCohomology S n
  obtain ⟨i,hi,he⟩ := h M
  have := closedFibre A
  obtain ⟨hle,_,⟨hf,hc,_⟩,_⟩ := CanonicalCM.properties S A ha
    (surfaceCM A hd.le) d 2 hsd (by simpa using hd)
  exact ⟨S,hS,a,ha,d,n,M,i,hsd,hle,he,hi,inferInstance,hf,hc⟩


open CategoryTheory.Limits
open AdvancedHomologicalAlgebra.CechToCohomology (natRightDerivedIso)
open AdvancedHomologicalAlgebra.AcyclicTermComparison (rightDerived_isGE rightAcyclic_of_injective)
open AdvancedHomologicalAlgebra.RightDerivedComposition (comparisonIsoIff)
open Specs.AdvancedHomologicalAlgebra.RightDerivedComposition (comparisonValue)
open Specs.SchemeFoundations.ClosedImmersionAnnihilatorAdjunction (ClosedAdjunction)
open private derivedIso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSchemeSections
attribute [local instance] HasDerivedCategory.standard
variable {X Y Z : Scheme.{u}}

abbrev single (X : Scheme.{u}) := DerivedCategory.Plus.singleFunctor X.Modules

lemma derivedSingle {C : Type (u+1)} [Category.{u} C] [Abelian C] (F : X.Modules ⥤ C) [F.Additive] (V : X.Modules)
    (W : C) (c : ℕ) :
    (Nonempty ((F.rightDerived c).obj V ≅ W) ∧
      ∀ q : ℕ, q ≠ c → IsZero ((F.rightDerived q).obj V)) ↔
    Nonempty (F.rightDerivedFunctorPlus.obj ((single X 0).obj V) ≅ (DerivedCategory.Plus.singleFunctor C c).obj W) := by
  let T := F.rightDerivedFunctorPlus.obj ((single X 0).obj V)
  let j := DerivedCategory.Plus.ι (C := C)
  let H := DerivedCategory.homologyFunctor C
  let e (n : ℕ) : (H n).obj (j.obj T) ≅ (F.rightDerived n).obj V :=
    (natRightDerivedIso F n).app V
  let a (U : C) : (H c).obj (j.obj ((DerivedCategory.Plus.singleFunctor C c).obj U)) ≅ U :=
    (DerivedCategory.singleFunctorCompHomologyFunctorIso C c).app U
  constructor
  · rintro ⟨⟨b⟩,hz⟩
    have h0 : T.IsGE 0 := by
      let K : CochainComplex.Plus X.Modules :=
        ⟨(CochainComplex.singleFunctor X.Modules 0).obj V, 0, by infer_instance⟩
      exact rightDerived_isGE F K 0
    have hv (n : ℤ) (hn : n ≠ c) : IsZero ((H n).obj (j.obj T)) := by
      by_cases h : n < 0
      · exact DerivedCategory.Plus.isZero_homology_of_isGE T 0 n h
      lift n to ℕ using le_of_not_gt h
      exact (hz n (by omega)).of_iso (e n)
    have : (j.obj T).IsGE c := (DerivedCategory.isGE_iff _ _).mpr fun n h => hv n h.ne
    have : (j.obj T).IsLE c := (DerivedCategory.isLE_iff _ _).mpr fun n h => hv n h.ne'
    obtain ⟨U,⟨u⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE (j.obj T) c
    let w := (a U).symm ≪≫ (H c).mapIso u.symm ≪≫ e c ≪≫ b
    exact ⟨j.preimageIso (X := T) (Y := (DerivedCategory.Plus.singleFunctor C c).obj W)
      (u ≪≫ (DerivedCategory.singleFunctor C c).mapIso w)⟩
  · rintro ⟨t⟩
    refine ⟨⟨(e c).symm ≪≫ (H c).mapIso (j.mapIso t) ≪≫ a W⟩, ?_⟩
    intro q hq
    let r := (e q).symm ≪≫ (H q).mapIso (j.mapIso t)
    rcases lt_or_gt_of_ne hq with h|h
    · exact (DerivedCategory.Plus.isZero_homology_of_isGE ((DerivedCategory.Plus.singleFunctor C c).obj W) c q
        (by omega)).of_iso r
    · exact (DerivedCategory.Plus.isZero_homology_of_isLE ((DerivedCategory.Plus.singleFunctor C c).obj W) c q
        (by omega)).of_iso r

lemma extIn_iff {i : X ⟶ Y} (D : ClosedAdjunction i) (V : Y.Modules)
    (W : X.Modules) (c : ℕ) :
    letI := D.additiveRight
    ExtIn i V c W ↔
    Nonempty (D.right.rightDerivedFunctorPlus.obj ((single Y 0).obj V) ≅
      (single X c).obj W) := by
  let := D.additiveRight
  constructor
  · rintro ⟨D',h⟩
    let := D'.additiveRight
    obtain ⟨e⟩ := (derivedSingle D'.right V W c).mp h
    exact ⟨(derivedIso (D.adj.rightAdjointUniq D'.adj)).app _ ≪≫ e⟩
  · intro h
    exact ⟨D,(derivedSingle D.right V W c).mpr h⟩

/-- Composition of the derived closed right adjoints. Exactness of closed
pushforward ensures that the inner right adjoint preserves injectives. -/
def closedComposition {i : X ⟶ Y} {j : Y ⟶ Z} (D : ClosedAdjunction i)
    (E : ClosedAdjunction j) (C : ClosedAdjunction (i ≫ j)) :
    letI := D.additiveRight
    letI := E.additiveRight
    letI := C.additiveRight
    C.right.rightDerivedFunctorPlus ≅
      E.right.rightDerivedFunctorPlus ⋙ D.right.rightDerivedFunctorPlus := by
  letI := D.additiveRight
  letI := E.additiveRight
  letI := C.additiveRight
  letI := D.adj.isRightAdjoint
  letI := E.adj.isRightAdjoint
  let a := (D.adj.comp E.adj).ofNatIsoLeft (Scheme.Modules.pushforwardComp i j)
  let e := C.adj.rightAdjointUniq a
  letI := (comparisonIsoIff Z.Modules Y.Modules X.Modules E.right D.right).mpr
    fun I h => by
      have := E.adj.map_injective I h
      exact rightAcyclic_of_injective D.right _
  letI : IsIso (comparisonValue E.right D.right) := NatIso.isIso_of_isIso_app _
  exact derivedIso e ≪≫ asIso (comparisonValue E.right D.right)

/-- Change of rings for concentrated duals. No regular embedding assumption
is needed on the outer immersion, which may have singular source. -/
theorem changeOfRings (i : X ⟶ Y) (j : Y ⟶ Z) [IsClosedImmersion i]
    [IsClosedImmersion j] (V : Z.Modules) (W : Y.Modules) (U : X.Modules)
    (c r : ℕ) (h : ExtIn j V c W) :
    ExtIn (i ≫ j) V (c + r) U ↔ ExtIn i W r U := by
  obtain ⟨D⟩ := SchemeFoundations.ClosedImmersionAnnihilatorAdjunction.closedAdjunction i
  obtain ⟨E⟩ := SchemeFoundations.ClosedImmersionAnnihilatorAdjunction.closedAdjunction j
  obtain ⟨C⟩ := SchemeFoundations.ClosedImmersionAnnihilatorAdjunction.closedAdjunction (i ≫ j)
  let := D.additiveRight
  let := E.additiveRight
  let := C.additiveRight
  obtain ⟨t⟩ := (extIn_iff E V W c).mp h
  let G := D.right.rightDerivedFunctorPlus
  let s := ((DerivedCategory.Plus.singleFunctors Y.Modules).shiftIso
    (-(c : ℤ)) c 0 (neg_add_cancel _)).app W
  let b := ((DerivedCategory.Plus.singleFunctors X.Modules).shiftIso
    (-(c : ℤ)) ((c+r : ℕ) : ℤ) r (by omega)).app U
  let a := (closedComposition D E C).app ((single Z 0).obj V) ≪≫
    G.mapIso (t ≪≫ s.symm) ≪≫ (G.commShiftIso (-(c : ℤ))).app _
  let T := shiftFunctor (DerivedCategory.Plus X.Modules) (-(c : ℤ))
  rw [extIn_iff C, extIn_iff D]
  constructor
  · rintro ⟨f⟩
    exact ⟨T.preimageIso (X := G.obj ((single Y 0).obj W)) (Y := (single X r).obj U)
      (a.symm ≪≫ f ≪≫ b.symm)⟩
  · rintro ⟨f⟩
    exact ⟨a ≪≫ T.mapIso f ≪≫ b⟩

open SchemeFoundations.DerivedSchemeSections (baseCohomologyModelIso)
open Specs.SchemeFoundations.ClosedPushforwardTraceSections
open SchemeFoundations.ClosedPushforwardTraceSections (sectionsPushIso)
open SchemeFoundations.LineBundleSpecs (unit)

lemma sectionsOver {A S : CommRingCat.{u}} [Algebra S A] (p : X ⟶ Spec A)
    [IsIso p.appTop] :
    Nonempty ((globalSections (p ≫ Spec.map (CommRingCat.ofHom (algebraMap S A)))).obj
      (unit X) ≅ ModuleCat.of S A) := by
  let f : S ⟶ A := CommRingCat.ofHom (algebraMap S A)
  let q := p ≫ Spec.map f
  let g := (Scheme.ΓSpecIso A).inv ≫ p.appTop
  have h : (Scheme.ΓSpecIso S).inv ≫ q.appLE ⊤ ⊤ le_top = f ≫ g := by
    have hq : q.appLE ⊤ ⊤ le_top = q.appTop := q.appLE_eq_app
    rw [hq]
    change (Scheme.ΓSpecIso S).inv ≫ (p ≫ Spec.map f).appTop = _
    rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality,
      Category.assoc]
  let l : A →ₗ[S] (globalSections q).obj (unit X) :=
    { toFun := fun a => g a
      map_add' := fun a b => map_add g.hom a b
      map_smul' := fun s a => by
        rw [Algebra.smul_def]
        change g (algebraMap S A s * a) =
          ((Scheme.ΓSpecIso S).inv ≫ q.appLE ⊤ ⊤ le_top) s * g a
        rw [h]
        exact map_mul g.hom _ _ }
  have hb : Function.Bijective l := ConcreteCategory.bijective_of_isIso g
  exact ⟨(LinearEquiv.toModuleIso (LinearEquiv.ofBijective l hb)).symm⟩

lemma rationalSections (A S : CommRingCat.{u}) [IsNoetherianRing A] [IsLocalRing A]
    [IsDomain A] [IsIntegrallyClosed A] [IsAlgClosed (ResidueField A)] [Algebra S A]
    (hd : ringDimension A = 2) (hs : SurfacePresentation (Spec A))
    (hr : NormalModificationVanishing (Spec A)) :
    let q := (B A).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap S A))
    Nonempty ((derivedGlobalSections q).obj ((single (B A).left 0).obj (unit (B A).left)) ≅
      (DerivedCategory.Plus.singleFunctor (ModuleCat.{u} S) 0).obj (ModuleCat.of S A)) := by
  obtain ⟨_,_,_,_,_,hsec,hv,_⟩ := RationalBlowup.result A hd hs hr
  have hi : IsIso (B A).hom.appTop := hsec.1
  let q : (B A).left ⟶ Spec S := (B A).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap S A))
  let F := globalSections q
  let V := unit (B A).left
  apply (derivedSingle F V (ModuleCat.of S A) 0).mp
  constructor
  · obtain ⟨e⟩ := sectionsOver (S := S) (B A).hom
    exact ⟨F.rightDerivedZeroIsoSelf.app V ≪≫ e⟩
  · intro n hn
    let e := ((natRightDerivedIso F n).app V).symm ≪≫ (baseCohomologyModelIso q ⊤ n).app V
    apply IsZero.of_iso _ e
    exact ModuleCat.isZero_iff_subsingleton.mpr (hv n (Nat.pos_of_ne_zero hn))


lemma ambientSections (A S : CommRingCat.{u}) [IsNoetherianRing A] [IsLocalRing A]
    [IsDomain A] [IsIntegrallyClosed A] [IsAlgClosed (ResidueField A)] [Algebra S A]
    (hd : ringDimension A = 2) (hs : SurfacePresentation (Spec A))
    (hr : NormalModificationVanishing (Spec A))
    (i : (B A).left ⟶ Y) [IsClosedImmersion i] (p : Y ⟶ Spec S)
    (he : i ≫ p = (B A).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap S A))) :
    Nonempty ((derivedGlobalSections p).obj ((single Y 0).obj
      ((Scheme.Modules.pushforward i).obj (unit (B A).left))) ≅
      (DerivedCategory.Plus.singleFunctor (ModuleCat.{u} S) 0).obj (ModuleCat.of S A)) := by
  obtain ⟨D⟩ := SchemeFoundations.ClosedImmersionAnnihilatorAdjunction.closedAdjunction i
  let := D.exactPush
  let e := sectionsStalkIso i p (sectionsPushIso i p) (unit (B A).left)
  refine ⟨e ≪≫ ?_⟩
  rw [he]
  exact Classical.choice (rationalSections A S hd hs hr)

open private exactRightDerivedAdjunction from
  MathGenome.Internal.RepresentationTheoryDeepening.RepTheorySurvey.Geometric.DerivedLocalSheaves

lemma singleBijective (F W : X.Modules) :
    Function.Bijective (fun f : F ⟶ W => (single X 0).map f) := by
  let j := DerivedCategory.Plus.ι (C := X.Modules)
  have h := (Functor.FullyFaithful.ofFullyFaithful j).map_bijective
    ((single X 0).obj F) ((single X 0).obj W)
  exact (Function.Bijective.of_comp_iff' h _).mp
    ((Functor.FullyFaithful.ofFullyFaithful (DerivedCategory.singleFunctor X.Modules 0)).map_bijective F W)

set_option maxHeartbeats 800000 in
lemma derivedEvaluation (i : X ⟶ Y) (D : ClosedAdjunction i) (V : Y.Modules)
    (W : X.Modules) (c : ℕ) (h : ExtIn i V c W) :
    letI := D.exactPush
    let P := single X 0 ⋙ exactPush i
    let T := ((single Y 0).obj V)⟦(c : ℤ)⟧
    ∃ a : P.obj W ⟶ T, ∀ F : X.Modules,
      Function.Bijective (fun f : F ⟶ W => P.map f ≫ a) := by
  let := D.exactPush
  let := D.additiveRight
  let G := D.right.rightDerivedFunctorPlus
  let adj : exactPush i ⊣ G := exactRightDerivedAdjunction D.adj
  obtain ⟨e⟩ := (extIn_iff D V W c).mp h
  let T := ((single Y 0).obj V)⟦(c : ℤ)⟧
  let b : G.obj T ≅ (single X 0).obj W :=
    (G.commShiftIso (c : ℤ)).app _ ≪≫ (shiftFunctor _ (c : ℤ)).mapIso e ≪≫
      ((DerivedCategory.Plus.singleFunctors X.Modules).shiftIso (c : ℤ) 0 c (add_zero _)).app W
  refine ⟨(adj.homEquiv _ T).symm b.inv, fun F => ?_⟩
  have ht := (adj.homEquiv ((single X 0).obj F) T).symm.bijective.comp
    ((b.symm.homToEquiv (Z := (single X 0).obj F)).bijective.comp (singleBijective F W))
  convert ht using 1
  funext f
  exact (adj.homEquiv_naturality_left_symm ((single X 0).map f) b.inv).symm

/-- Transport a represented pairing through an isomorphism on its source. -/
lemma transportPairing {C D : Type*} [Category* C] [Category* D] {A B : C ⥤ D}
    (e : A ≅ B) {W F : C} {T : D} (a : B.obj W ⟶ T)
    (h : Function.Bijective (fun f : F ⟶ W => B.map f ≫ a)) :
    Function.Bijective (fun f : F ⟶ W => A.map f ≫ e.hom.app W ≫ a) := by
  convert (e.symm.app F).homFromEquiv.bijective.comp h using 1
  funext f
  exact e.hom.naturality_assoc f a

open Specs.SchemeFoundations.AmbientProjectiveTraceDuality (CanonicalTwist RGamma scalarStalk sheafStalk)
open Specs.GeoVolumeTwo.TwistTrace (W shiftedTrace)
open private change_target from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.TwistTrace

variable {S : CommRingCat.{u}} {N : ℕ} (M : ProjectiveComparison S N)

set_option maxHeartbeats 800000 in
lemma ambientPerfect [IsRegularLocalRing S] (c : ℕ)
    (F : (P M.p).Modules) (h : IsCoherent F) :
    Function.Bijective (fun f : sheafStalk F ⟶ (sheafStalk (CanonicalTwist M))⟦(c : ℤ)⟧ =>
      (RGamma M).map f) := by
  obtain ⟨t,_,ht⟩ := TwistTrace.traceExists M
  let r := (c : ℤ) - N - 0
  let T := sheafStalk (CanonicalTwist M)
  let e : T⟦(c : ℤ)⟧ ≅ (W M 0)⟦r⟧ :=
    (shiftFunctorAdd' _ ((N : ℤ) + (0 : ℕ)) r (c : ℤ) (by dsimp [r]; omega)).app T ≪≫
      (shiftFunctor _ r).mapIso ((shiftFunctorAdd _ (N : ℤ) ((0 : ℕ) : ℤ)).app T)
  have : IsIso (shiftedTrace M 0 t) := by unfold shiftedTrace; infer_instance
  let g := ((RGamma M).commShiftIso r).app (W M 0) ≪≫
    (shiftFunctor _ r).mapIso (asIso (shiftedTrace M 0 t))
  apply change_target (RGamma M) _ e.symm
  apply (Function.Bijective.of_comp_iff'
    (g.homToEquiv (Z := (RGamma M).obj (sheafStalk F))).bijective _).mp
  exact TwistTrace.perfect_coherent M 0 t F h r


lemma changeSource {C D : Type*} [Category* C] [Category* D] (G : C ⥤ D)
    {A B : C} (e : A ≅ B) (T : C)
    (h : Function.Bijective (fun f : B ⟶ T => G.map f)) :
    Function.Bijective (fun f : A ⟶ T => G.map f) := by
  apply (Function.Bijective.of_comp_iff _ (e.symm.homFromEquiv (Z := T)).bijective).mp
  convert ((G.mapIso e.symm).homFromEquiv (Z := G.obj T)).bijective.comp h using 1
  funext f
  exact G.map_comp e.hom f

abbrev total (p : X ⟶ Spec S) :=
  single X 0 ⋙ derivedGlobalSections p ⋙ DerivedCategory.Plus.ι

set_option maxHeartbeats 1400000 in
/-- The trace represents Hom into the closed dual on all coherent modules,
with values in the derived dual of their sections over the regular base. -/
theorem closedTrace [IsRegularLocalRing S] (i : X ⟶ P M.p) [IsClosedImmersion i]
    (D : X.Modules) (c : ℕ) (h : ExtIn i (CanonicalTwist M) c D) :
    let G := total (i ≫ structuralMap M)
    ∃ t : G.obj D ⟶ (scalarStalk S)⟦(c : ℤ) - N⟧, ∀ F : X.Modules, IsCoherent F →
      Function.Bijective (fun f : F ⟶ D => G.map f ≫ t) := by
  have hp : IsProper (structuralMap M) := by
    have h' := SchemeFoundations.ProperProjectiveSpace.isProper (Spec S) N
    rw [model_eq S N M.p] at h'
    exact h'
  have := LocallyOfFiniteType.isLocallyNoetherian (structuralMap M)
  obtain ⟨C⟩ := SchemeFoundations.ClosedImmersionAnnihilatorAdjunction.closedAdjunction i
  let := C.exactPush
  obtain ⟨a, ha⟩ := derivedEvaluation i C (CanonicalTwist M) D c h
  let H := single X 0 ⋙ exactPush i
  let R := RGamma M
  let V := sheafStalk (CanonicalTwist M)
  let r := (c : ℤ) - N
  let e : total (i ≫ structuralMap M) ≅ H ⋙ R :=
    Functor.isoWhiskerLeft (single X 0)
      (Functor.isoWhiskerRight (sectionsPushIso i (structuralMap M)).symm DerivedCategory.Plus.ι)
  obtain ⟨t,_,ht⟩ := TwistTrace.traceExists M
  let b : R.obj (V⟦(c : ℤ)⟧) ≅ (scalarStalk S)⟦r⟧ :=
    R.mapIso ((shiftFunctorAdd' _ (N : ℤ) r (c : ℤ) (by dsimp [r]; omega)).app V) ≪≫
    (R.commShiftIso r).app (V⟦(N : ℤ)⟧) ≪≫ (shiftFunctor _ r).mapIso (asIso t)
  refine ⟨e.hom.app D ≫ R.map a ≫ b.hom, ?_⟩
  intro F hf
  apply transportPairing e (R.map a ≫ b.hom)
  have hb := SchemeFoundations.CoherentModules.closed_pushforward_coherent i F hf
  have hR := changeSource R ((exactPushStalkValue i).app F) _
    (ambientPerfect M c _ hb)
  convert (b.homToEquiv (Z := R.obj (H.obj F))).bijective.comp (hR.comp (ha F)) using 1
  funext f
  change R.map (H.map f) ≫ R.map a ≫ b.hom = R.map (H.map f ≫ a) ≫ b.hom
  rw [Functor.map_comp, Category.assoc]


open SchemeFoundations.DerivedSheafHom.Comparison (sectionsLinear sectionsLinear_action)
open SchemeFoundations.AmbientProjectiveTraceDuality (rightDerivedPlus_map_scalar)
open private sectionMap_scalar constants from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AmbientProjectiveTraceDuality
open private unitSectionMap unitSectionMap_app from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private unitHom_ext_top from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules

lemma evalOne (D : X.Modules) (s : Γ(D,⊤)) :
    (unitSectionMap D s).app ⊤ (1 : Γ(X,⊤)) = s := by
  rw [unitSectionMap_app, SchemeFoundations.LineBundles.restrictSection_self, one_smul]

lemma sectionsBijective (D : X.Modules) : Function.Bijective (unitSectionMap D) := by
  constructor
  · intro x y he
    rw [← evalOne D x, he, evalOne]
  · intro f
    refine ⟨f.app ⊤ (1 : Γ(X,⊤)), unitHom_ext_top ?_⟩
    exact evalOne D _

lemma sectionAdd (D : X.Modules) (s t : Γ(D,⊤)) :
    unitSectionMap D (s+t) = unitSectionMap D s + unitSectionMap D t := by
  apply unitHom_ext_top
  change (unitSectionMap D (s+t)).app ⊤ (1 : Γ(X,⊤)) =
    (unitSectionMap D s).app ⊤ (1 : Γ(X,⊤)) + (unitSectionMap D t).app ⊤ (1 : Γ(X,⊤))
  rw [evalOne,evalOne,evalOne]

lemma sectionScalar (p : X ⟶ Spec S) (D : X.Modules) (s : Γ(D,⊤)) (r : S) :
    (total p).map (unitSectionMap D (constants p r • s)) =
      r • (total p).map (unitSectionMap D s) := by
  let := sectionsLinear X
  have h : unitSectionMap D (constants p r • s) = constants p r • unitSectionMap D s := by
    apply unitHom_ext_top
    change (unitSectionMap D _).app ⊤ (1 : Γ(X,⊤)) =
      (constants p r • unitSectionMap D s).app ⊤ (1 : Γ(X,⊤))
    rw [evalOne, sectionsLinear_action X, evalOne]
    have hid : (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)).op = 𝟙 _ := Subsingleton.elim _ _
    rw [hid, X.presheaf.map_id]
    rfl
  rw [h]
  let F := globalSections p
  change DerivedCategory.Plus.ι.map (F.rightDerivedFunctorPlus.map
    ((single X 0).map (constants p r • unitSectionMap D s))) = _
  have hm : (single X 0).map (constants p r • unitSectionMap D s) =
      constants p r • (single X 0).map (unitSectionMap D s) := by
    apply DerivedCategory.Plus.ι.map_injective
    exact (DerivedCategory.singleFunctor X.Modules 0).map_smul _ _
  rw [hm, rightDerivedPlus_map_scalar F _ r (sectionMap_scalar
    (sectionsLinear_action X) p r)]
  rfl

open CategoryTheory.Abelian
open Gorenstein.ConcentratedChangeOfRings
variable {A : CommRingCat.{u}} [Algebra S A]

lemma constants_comp (p : X ⟶ Spec A) (s : S) :
    constants (p ≫ Spec.map (CommRingCat.ofHom (algebraMap S A))) s =
      constants p (algebraMap S A s) := by
  let g : S ⟶ A := CommRingCat.ofHom (algebraMap S A)
  have eq (T : CommRingCat.{u}) (q : X ⟶ Spec T) :
      q.appLE ⊤ ⊤ le_top = q.appTop := q.appLE_eq_app
  change ((Scheme.ΓSpecIso S).inv ≫ (p ≫ Spec.map g).appLE ⊤ ⊤ le_top) s =
    ((Scheme.ΓSpecIso A).inv ≫ p.appLE ⊤ ⊤ le_top) (g s)
  rw [eq,eq,Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality,
    Category.assoc]
  rfl

set_option maxHeartbeats 1200000 in
lemma traceGamma (p : X ⟶ Spec A) (hs : Function.Surjective (algebraMap S A))
    (D : X.Modules) (d : ℕ) :
    let q := p ≫ Spec.map (CommRingCat.ofHom (algebraMap S A))
    let U := (ModuleCat.restrictScalars (algebraMap S A)).obj (ModuleCat.of A A)
    let J := DerivedCategory.singleFunctor (ModuleCat.{u} S) 0
    ∀ (_e : J.obj U ≅ (total q).obj (unit X))
      (t : (total q).obj D ⟶ (scalarStalk S)⟦((d-2 : ℕ) : ℤ)⟧),
    Function.Bijective (fun f : unit X ⟶ D => (total q).map f ≫ t) →
    Nonempty ((globalSections p).obj D ≅ omega S A d 2) := by
  intro q U J e t ht
  let G := total q
  have : G.Additive := by
    unfold G total derivedGlobalSections Specs.SchemeFoundations.DerivedSchemeSections.derivedBaseSectionsValue
    infer_instance
  let z := firstExtAddEquiv (algebraMap S A) (ModuleCat.of A A) (ModuleCat.of S S) (d-2)
  let w := z.trans Ext.homAddEquiv
  let l : (globalSections p).obj D →ₗ[A] omega S A d 2 :=
    { toFun := fun x => w.symm (e.hom ≫ G.map (unitSectionMap D x) ≫ t)
      map_add' := by
        intro x y
        change w.symm (e.hom ≫ G.map (unitSectionMap D (x+y)) ≫ t) = _
        rw [sectionAdd, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add, map_add]
      map_smul' := by
        intro a x
        obtain ⟨s,rfl⟩ := hs a
        apply w.injective
        rw [AddEquiv.apply_symm_apply]
        change e.hom ≫ G.map (unitSectionMap D (constants p (algebraMap S A s) • (show Γ(D,⊤) from x))) ≫ t =
          Ext.homAddEquiv (z (algebraMap S A s • w.symm _))
        rw [← constants_comp, sectionScalar, Linear.smul_comp, Linear.comp_smul]
        unfold z
        rw [firstExt_smul_of_base, Ext.homAddEquiv_apply, Ext.smul_hom]
        exact congrArg (s • ·) (w.apply_symm_apply _).symm }
  have hb : Function.Bijective l :=
    w.symm.bijective.comp ((e.symm.homFromEquiv.bijective).comp (ht.comp (sectionsBijective D)))
  exact ⟨(LinearEquiv.ofBijective l hb).toModuleIso⟩

open private local_counit_isIso from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules

lemma counitOnOpen (p : X ⟶ Y) (V : Y.Opens) [IsIso (p ∣_ V)] (D : X.Modules)
    (U : X.Opens) (hU : U ≤ p ⁻¹ᵁ V) :
    IsIso (((Scheme.Modules.pullbackPushforwardAdjunction p).counit.app D).app U) := by
  let j := (p ⁻¹ᵁ V).ι
  let f := (Scheme.Modules.pullbackPushforwardAdjunction p).counit.app D
  have h : IsIso ((Scheme.Modules.pullback j).map f) :=
    local_counit_isIso (isPullback_morphismRestrict p V) D (by infer_instance)
  have h' := (NatIso.isIso_map_iff (Scheme.Modules.restrictFunctorIsoPullback j) f).mpr h
  have a := (Scheme.Modules.Hom.isIso_iff_isIso_app.mp h') (j ⁻¹ᵁ U)
  have he : j ''ᵁ (j ⁻¹ᵁ U) = U := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf]
    simpa [j] using inf_eq_right.mpr hU
  change IsIso (f.app (j ''ᵁ (j ⁻¹ᵁ U))) at a
  rwa [he] at a

lemma comparisonOfPush [IsLocalRing A] (V : (Spec A).Modules) (D : (B A).left.Modules)
    (e : V ≅ (Scheme.Modules.pushforward (B A).hom).obj D) : Comparison A V D := by
  refine ⟨e, ?_⟩
  intro f U hU
  let p := (B A).hom
  let O := (center A).support.compl
  have hi : IsIso (p ∣_ O) := Blowup.universal.2.1 _ (center A)
  have hu : U ≤ p ⁻¹ᵁ O := by
    intro x hx
    change p x ∉ ((center A).support : Set (Spec A))
    rw [RationalSections.centerSupport]
    intro h
    apply Set.disjoint_left.mp hU hx
    change x ∈ Set.range (pullback.fst p (point A))
    rw [Scheme.Pullback.range_fst]
    exact ⟨closedPoint (ResidueField A), (PrimeSpectrum.comap_residue A _).trans
      (show p x = closedPoint A from h).symm⟩
  have h₁ := counitOnOpen p O D U hu
  have he : IsIso ((Scheme.Modules.pullback p).map e.hom) := inferInstance
  have h₂ := Scheme.Modules.Hom.isIso_iff_isIso_app.mp he U
  change IsIso (((Scheme.Modules.pullback p).map e.hom).app U ≫
    ((Scheme.Modules.pullbackPushforwardAdjunction p).counit.app D).app U)
  infer_instance

set_option maxHeartbeats 1200000 in
theorem canonicalComparison [IsRegularLocalRing S] [IsNoetherianRing A] [IsLocalRing A]
    [IsDomain A] [IsIntegrallyClosed A] [IsAlgClosed (ResidueField A)]
    (hd : ringDimension A = 2) (hs : SurfacePresentation (Spec A))
    (hr : NormalModificationVanishing (Spec A)) (ha : Function.Surjective (algebraMap S A))
    (d : ℕ) (hle : 2 ≤ d) (i : (B A).left ⟶ P M.p)
    (he : i ≫ structuralMap M = (B A).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap S A)))
    (D : (B A).left.Modules) (hc : CanonicalIn i (CanonicalTwist M) (N+d-2) D) :
    Comparison A ((associatedSheaf A).obj (omega S A d 2)) D := by
  obtain ⟨hi,hD,hExt,_⟩ := hc
  obtain ⟨_,_,_,_,hm,_⟩ := RationalBlowup.result A hd hs hr
  have hp : IsProper (B A).hom := hm.1.2.2.1
  have := LocallyOfFiniteType.isLocallyNoetherian (B A).hom
  have hu : IsCoherent (unit (B A).left) :=
    SchemeFoundations.CoherentModules.coherent_structure_sheaf _
  have h := closedTrace M i D (N+d-2) hExt
  rw [he, show (((N+d-2 : ℕ) : ℤ) - N) = ((d-2 : ℕ) : ℤ) by omega] at h
  obtain ⟨t,ht⟩ := h
  obtain ⟨e⟩ := rationalSections A S hd hs hr
  let a₀ : (ModuleCat.restrictScalars (algebraMap S A)).obj (ModuleCat.of A A) ≃ₗ[S] A :=
    { AddEquiv.refl A with map_smul' := fun s x => (Algebra.smul_def s (show A from x)).symm }
  let a : (ModuleCat.restrictScalars (algebraMap S A)).obj (ModuleCat.of A A) ≅ ModuleCat.of S A :=
    a₀.toModuleIso
  let b₀ := (DerivedCategory.singleFunctor (ModuleCat.{u} S) 0).mapIso a
  obtain ⟨w⟩ := traceGamma (B A).hom ha D d (b₀ ≪≫ DerivedCategory.Plus.ι.mapIso e.symm)
    t (ht _ hu)
  obtain ⟨b⟩ := (ProperCoh.affineFiniteness (B A).hom D hD 0).2
  obtain ⟨z,_⟩ := ZCoh.degreeZero.2 (B A).hom ⊤
  obtain ⟨y,_⟩ := SchemeFoundations.DerivedSchemeSections.degreeZero.2 (B A).hom
  exact comparisonOfPush _ D ((associatedSheaf A).mapIso (w.symm ≪≫ (z.app D).symm) ≪≫
    b ≪≫ y.app D)


open Specs.DerivedFormalization.DerivedRestriction (derivedRestrictScalarsValue)
open Specs.DerivedFormalization.DerivedCoinduction (Coinduction)
open Specs.CommutativeAlgebraNotes.RegularCoverDualizingModel
  (shiftedRing dualizingComplex)
open private singleOfConcentrated from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.CanonicalCM
open private exactPostcomposePlus from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSchemeSections
open AdvancedHomologicalAlgebra.DerivedSectionsComposition (exactDerivedIdentification)

variable {k : Type u} [Field k]

set_option maxHeartbeats 800000 in
lemma fieldDual [IsRegularLocalRing S] [Algebra S k] (d : ℕ)
    (hd : ringKrullDim S = (d : WithBot ℕ∞)) (hs : Function.Surjective (algebraMap S k))
    (G : Coinduction.{u} (algebraMap S k)) :
    Nonempty (G.functor.obj ((scalarStalk S)⟦(d : ℤ)⟧) ≅ scalarStalk (.of k)) := by
  have hk : ringKrullDim k = (↑(0 : ℕ) : WithBot ℕ∞) := by
    simp [ringKrullDim_eq_zero_of_field]
  have cm := surfaceCM k (by rw [ringKrullDim_eq_zero_of_field]; norm_num)
  obtain ⟨⟨J,_,_⟩,hJ⟩ := CanonicalCM.dualizing S k hs cm d 0 hd hk
  obtain ⟨_,_,_,_,_,hz,⟨b⟩,_⟩ := hJ J
  obtain ⟨_,_,_,_,hg,_⟩ := CanonicalCM.properties S k hs cm d 0 hd hk
  obtain ⟨w⟩ := hg.mp (Gorenstein.regularLocal_gorenstein k)
  have := J.quasiIso
  have := J.injective
  have := J.isStrictlyGE
  have hI := CochainComplex.isKInjective_of_injective J.complex J.lower
  let e : (scalarStalk S)⟦(d : ℤ)⟧ ≅ DerivedCategory.Q.obj J.complex :=
    ((DerivedCategory.Q.commShiftIso (d : ℤ)).app _).symm ≪≫
      asIso (DerivedCategory.Q.map J.ι)
  obtain ⟨a⟩ := singleOfConcentrated (dualizingComplex (algebraMap S k) J.complex) 0
    (omega S k d 0) (by simpa using hz) (by simpa using b)
  exact ⟨G.modelIso _ J.complex e hI ≪≫ a ≪≫
    (DerivedCategory.singleFunctor (ModuleCat.{u} k) 0).mapIso w.toModuleIso⟩

set_option maxHeartbeats 800000 in
def totalRestrict (p : X ⟶ Spec (.of k)) (f : S →+* k) :
    total (p ≫ Spec.map (CommRingCat.ofHom f)) ≅ total p ⋙ derivedRestrictScalarsValue f := by
  let q : X ⟶ Spec S := p ≫ Spec.map (CommRingCat.ofHom f)
  let T := ModuleCat.restrictScalars.{u} f
  letI := f.toAlgebra
  have h : constants q = (constants p).comp f := RingHom.ext (constants_comp p)
  let e : globalSections q ≅ globalSections p ⋙ T :=
    Functor.isoWhiskerLeft _ (ModuleCat.restrictScalarsComp' f (constants p) _ h) ≪≫
      (Functor.associator _ _ _).symm
  have : PreservesFiniteLimits (SchemeFoundations.DerivedSchemeSections.baseScalars p ⊤) := by
    unfold SchemeFoundations.DerivedSchemeSections.baseScalars
    infer_instance
  have : PreservesFiniteLimits (globalSections p) := comp_preservesFiniteLimits
    (SchemeFoundations.DerivedSchemeSections.sections (⊤ : X.Opens))
    (SchemeFoundations.DerivedSchemeSections.baseScalars p ⊤)
  let a := derivedIso e ≪≫ exactPostcomposePlus (globalSections p) T ≪≫
    Functor.isoWhiskerLeft _ (exactDerivedIdentification T)
  exact Functor.isoWhiskerLeft (single X 0) (Functor.isoWhiskerRight a DerivedCategory.Plus.ι)


lemma adjointPairing {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (P : C ⥤ D) {L : D ⥤ E} {R : E ⥤ D} (a : L ⊣ R)
    {W F : C} {T : E} {U : D} (e : R.obj T ≅ U) (t : L.obj (P.obj W) ⟶ T)
    (h : Function.Bijective (fun f : F ⟶ W => L.map (P.map f) ≫ t)) :
    Function.Bijective (fun f : F ⟶ W => P.map f ≫ (a.homEquiv _ _ t) ≫ e.hom) := by
  convert (e.homToEquiv (Z := P.obj F)).bijective.comp
    ((a.homEquiv _ _).bijective.comp h) using 1
  funext f
  rw [← Category.assoc, ← a.homEquiv_naturality_left]
  rfl

lemma shiftPairing {C D : Type*} [Category* C] [Category* D] [HasShift D ℤ]
    (P : C ⥤ D) {W F : C} {T U : D} (e : T⟦(1 : ℤ)⟧ ≅ U) (t : P.obj W ⟶ T)
    (h : Function.Bijective (fun f : F ⟶ W => P.map f ≫ t)) :
    Function.Bijective (fun f : F ⟶ W =>
      (P ⋙ shiftFunctor D (1 : ℤ)).map f ≫ (shiftFunctor D (1 : ℤ)).map t ≫ e.hom) := by
  let J := shiftFunctor D (1 : ℤ)
  have b := (Functor.FullyFaithful.ofFullyFaithful J).map_bijective (P.obj F) T
  convert (e.homToEquiv (Z := J.obj (P.obj F))).bijective.comp (b.comp h) using 1
  all_goals try rfl
  funext f
  change J.map (P.map f) ≫ J.map t ≫ e.hom = J.map (P.map f ≫ t) ≫ e.hom
  rw [Functor.map_comp, Category.assoc]

set_option maxHeartbeats 1200000 in
lemma fieldTrace [IsRegularLocalRing S] [Algebra S k] (d : ℕ)
    (hd : ringKrullDim S = (d : WithBot ℕ∞)) (hs : Function.Surjective (algebraMap S k))
    (p : X ⟶ Spec (.of k)) (D : X.Modules)
    (i : X ⟶ P M.p) [IsClosedImmersion i]
    (he : i ≫ structuralMap M = p ≫ Spec.map (CommRingCat.ofHom (algebraMap S k)))
    (h : ExtIn i (CanonicalTwist M) (N+d-1) D) (hle : 1 ≤ d) :
    ∃ t : (total p).obj D ⟶ (scalarStalk (.of k))⟦-(1 : ℤ)⟧,
      ∀ F : X.Modules, IsCoherent F →
        Function.Bijective (fun f : F ⟶ D => (total p).map f ≫ t) := by
  let g := algebraMap S k
  let q := p ≫ Spec.map (CommRingCat.ofHom g)
  have h' := closedTrace M i D _ h
  rw [he, show (((N+d-1 : ℕ) : ℤ) - N) = (d : ℤ)-1 by omega] at h'
  obtain ⟨t,ht⟩ := h'
  obtain ⟨G,_⟩ := coinduction.{u,u,u} g
  obtain ⟨w⟩ := fieldDual d hd hs G
  let J := shiftFunctor (DerivedCategory (ModuleCat.{u} S)) (1 : ℤ)
  let L := derivedRestrictScalarsValue g
  let e := ((shiftFunctorAdd' _ ((d : ℤ)-1) 1 d (by omega)).app (scalarStalk S)).symm
  let a := (totalRestrict p g).symm
  let b := (Functor.isoWhiskerLeft (total p) (L.commShiftIso (1 : ℤ)))
  let z := a.hom.app D ≫ t
  let y := b.hom.app D ≫ J.map z ≫ e.hom
  let τ := G.adjunction.homEquiv _ _ y ≫ w.hom
  let adj := (shiftEquiv (DerivedCategory (ModuleCat.{u} k)) (1 : ℤ)).toAdjunction
  refine ⟨adj.homEquiv _ _ τ, ?_⟩
  intro F hf
  have h₁ := transportPairing a t (ht F hf)
  have h₂ := shiftPairing (total p ⋙ L) e z (F := F) h₁
  have h₃ := transportPairing b (J.map z ≫ e.hom) (F := F) h₂
  have h₄ := adjointPairing (total p ⋙ shiftFunctor _ (1 : ℤ)) G.adjunction w y (F := F) h₃
  have h₅ := adjointPairing (total p) adj (Iso.refl _) τ (F := F) h₄
  simpa only [Iso.refl_hom, Category.comp_id] using h₅


open SchemeFoundations.SmoothProjectiveDuality (scalarHomDualEquiv scalarHomDualEquiv_apply)
open Specs.SchemeFoundations.SmoothProjectiveDuality (Hk scalarValue)

set_option maxHeartbeats 800000 in
lemma traceH1 (p : X ⟶ Spec (.of k)) (D : X.Modules)
    (t : (total p).obj D ⟶ (scalarStalk (.of k))⟦-(1 : ℤ)⟧)
    (ht : ∀ F : X.Modules, IsCoherent F →
      Function.Bijective (fun f : F ⟶ D => (total p).map f ≫ t)) :
    let H := baseCohomology p ⊤ 1
    ∃ tr : H.obj D →ₗ[k] k, ∀ F : X.Modules, IsCoherent F →
      Function.Bijective (fun f : F ⟶ D => tr.comp (H.map f).hom) := by
  intro H
  let C := Hk k 1
  let e : total p ⋙ C ≅ H := baseCohomologyModelIso p ⊤ 1
  let b (F : X.Modules) :=
    (scalarHomDualEquiv ((total p).obj F) 1).trans (e.symm.app F).toLinearEquiv.dualMap
  refine ⟨b D t, ?_⟩
  intro F hf
  convert (b F).bijective.comp (ht F hf) using 1
  funext f
  apply LinearMap.ext
  intro x
  have hn : e.inv.app D ((H.map f) x) =
      C.map ((total p).map f) (e.inv.app F x) :=
    ConcreteCategory.congr_hom (e.inv.naturality f) x
  change scalarHomDualEquiv _ 1 t (e.inv.app D (H.map f x)) =
    scalarHomDualEquiv _ 1 ((total p).map f ≫ t) (e.inv.app F x)
  rw [hn,scalarHomDualEquiv_apply,scalarHomDualEquiv_apply]
  unfold scalarValue
  rw [Functor.map_comp]
  rfl

lemma fibreTrace [IsRegularLocalRing S] [IsLocalRing A] (d : ℕ)
    (hd : ringKrullDim S = (d : WithBot ℕ∞)) (hle : 2 ≤ d)
    (ha : Function.Surjective (algebraMap S A)) (i : (B A).left ⟶ P M.p)
    [IsClosedImmersion i]
    (he : i ≫ structuralMap M = (B A).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap S A)))
    (D : (E A).left.Modules) (h : ExtIn (inc A ≫ i) (CanonicalTwist M) (N+d-2+1) D) :
    let H := baseCohomology (E A).hom ⊤ 1
    ∃ tr : H.obj D →ₗ[ResidueField A] ResidueField A, ∀ F : (E A).left.Modules,
      IsCoherent F → Function.Bijective (fun f : F ⟶ D => tr.comp (H.map f).hom) := by
  have := closedFibre A
  let g := (residue A).comp (algebraMap S A)
  let := g.toAlgebra
  have hf : Function.Surjective (algebraMap S (ResidueField A)) := residue_surjective.comp ha
  have hq : (inc A ≫ i) ≫ structuralMap M = (E A).hom ≫ Spec.map (CommRingCat.ofHom g) := by
    have eq : inc A ≫ (B A).hom = (E A).hom ≫ point A := pullback.condition
    rw [Category.assoc, he, ← Category.assoc, eq, Category.assoc, ← Spec.map_comp]
    rfl
  rw [show N+d-2+1 = N+d-1 by omega] at h
  obtain ⟨t,ht⟩ := fieldTrace M d hd hf (E A).hom D (inc A ≫ i) hq h (by omega)
  exact traceH1 _ _ t ht

lemma fibreIdeal (R : CommRingCat.{u}) [IsLocalRing R] :
    (inc R).ker = imageIdeal (center R) (B R).hom := by
  have : IsClosedImmersion (point R) :=
    IsClosedImmersion.spec_of_surjective _ residue_surjective
  have hp : (point R).ker = center R := by
    rw [Scheme.ker_of_isAffine]
    unfold center
    congr 1
    have hi := ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).inv
    ext a
    obtain ⟨x,rfl⟩ := hi.surjective a
    rw [Ideal.mem_map_iff_of_surjective _ hi.surjective, RingHom.mem_ker]
    change ((Scheme.ΓSpecIso R).inv ≫ (point R).appTop) x = 0 ↔ _
    rw [point, ← Scheme.ΓSpecIso_inv_naturality]
    have he := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso
      (CommRingCat.of (ResidueField R))).inv).injective
    change (Scheme.ΓSpecIso (CommRingCat.of (ResidueField R))).inv (residue R x) = 0 ↔ _
    rw [map_eq_zero_iff _ he]
    change residue R x = 0 ↔ ∃ y ∈ maximalIdeal R, (Scheme.ΓSpecIso R).inv y =
      (Scheme.ΓSpecIso R).inv x
    simp [← RingHom.mem_ker, ker_residue, hi.injective.eq_iff]
  exact (Scheme.IdealSheafData.ker_fst_of_isClosedImmersion (point R) (B R).hom).trans
    (congrArg (fun I => Scheme.IdealSheafData.comap I (B R).hom) hp)

open private ker_stalkMap_eq_idealStalk from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatPullbackPrincipalDescent
open scoped nonZeroDivisors

lemma localEquation (R : CommRingCat.{u}) [IsLocalRing R] [IsIntegral (B R).left]
    (x : (E R).left) :
    ∃ a : StalkRing (inc R x), a ∈ (StalkRing (inc R x))⁰ ∧
      RingHom.ker ((inc R).stalkMap x).hom = Ideal.span {a} := by
  have := closedFibre R
  let Y := (B R).left
  let I := imageIdeal (center R) (B R).hom
  obtain ⟨U,hx,a,ha,he⟩ := Blowup.exceptional.1 _ (center R) (inc R x)
  let : Nonempty U.val := ⟨⟨_,hx⟩⟩
  refine ⟨Y.presheaf.germ U.val _ hx a, mem_nonZeroDivisors_iff_ne_zero.mpr
    ((map_ne_zero_iff _ (germ_injective_of_isIntegral Y _ hx)).mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp ha)), ?_⟩
  rw [ker_stalkMap_eq_idealStalk, fibreIdeal]
  exact (SchemeFoundations.CartierRestrictionStalks.idealStalk_eq_chart I U
    ⟨inc R x,hx⟩).trans (by
      change (I.ideal U).map _ = _
      rw [show I.ideal U = Ideal.span {a} from he, Ideal.map_span, Set.image_singleton])


open CohenMacaulay
lemma quotientCM (R T : Type u) [CommRing R] [CommRing T] [IsNoetherianRing R]
    [IsNoetherianRing T] [IsLocalRing R] [IsLocalRing T] [IsDomain R]
    (f : R →+* T) (hf : Function.Surjective f) (a : R) (ha : a ∈ R⁰)
    (he : RingHom.ker f = Ideal.span {a}) (hcm : LocalCohenMacaulay R R) :
    ringKrullDim T + 1 = ringKrullDim R ∧ LocalCohenMacaulay T T := by
  let := f.toAlgebra
  have hma : a ∈ maximalIdeal R :=
    le_maximalIdeal (RingHom.ker_ne_top f) (he.symm ▸ Ideal.subset_span (Set.mem_singleton a))
  have hreg : Function.Injective (fun m : R => a • m) :=
    mul_right_injective₀ (mem_nonZeroDivisors_iff_ne_zero.mp ha)
  have hsurj : Function.Surjective (Algebra.ofId R T) := hf
  let e := Ideal.quotientKerAlgEquivOfSurjective hsurj
  have ek : RingHom.ker (Algebra.ofId R T) = Ideal.span {a} := he
  constructor
  · rw [← ringKrullDim_eq_of_ringEquiv e.toRingEquiv, ek]
    exact ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors ha hma
  have : Module.Finite R T := finite_restrictScalars_of_surjective T
    (show Function.Surjective (algebraMap R T) from hf)
  have e' : QuotSMulTop a R ≃ₗ[R] T := by
    refine (show QuotSMulTop a R ≃ₗ[R] (R ⧸ RingHom.ker (Algebra.ofId R T)) from ?_).trans e.toLinearEquiv
    apply Submodule.quotEquivOfEq
    rw [← Submodule.ideal_span_singleton_smul]
    change Ideal.span {a} * ⊤ = _
    rw [Ideal.mul_top, ek]
  exact (localCohenMacaulay_of_surjective_iff (R := R) T hf).mp
    ((localCohenMacaulay_iff_of_linearEquiv e').mp
      ((localCohenMacaulay_quotient_regular R R a hma hreg).mp hcm))

lemma exceptionalCM (R : CommRingCat.{u}) [IsNoetherianRing R] [IsLocalRing R] [IsDomain R]
    [IsIntegrallyClosed R] [IsAlgClosed (ResidueField R)] (hd : ringDimension R = 2)
    (hs : SurfacePresentation (Spec R)) (hr : NormalModificationVanishing (Spec R))
    (x : (E R).left) :
    ∃ _ : IsNoetherianRing (StalkRing x),
      ringKrullDim (StalkRing x) + 1 = ringKrullDim (StalkRing (inc R x)) ∧
      LocalCohenMacaulay (StalkRing x) (StalkRing x) := by
  obtain ⟨hB,_,_,_,hm,_⟩ := RationalBlowup.result R hd hs hr
  have := closedFibre R
  have := SurfaceModels.noetherian (SurfaceModels.transfer _ hm.1 hs)
  have := LocallyOfFiniteType.isLocallyNoetherian (inc R)
  obtain ⟨a,ha,he⟩ := localEquation R x
  obtain ⟨_,_,hc⟩ := blowupCM R hd hs hr (inc R x)
  exact ⟨inferInstance, quotientCM _ _ _ ((inc R).stalkMap_surjective x) a ha he hc⟩


open SchemeFoundations.LineBundleSpecs (ModuleStalk)

lemma canonicalTransport {R U V : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [AddCommGroup U] [Module R U] [Module.Finite R U] [AddCommGroup V] [Module R V]
    [Module.Finite R V] (e : U ≃ₗ[R] V) (h : Gorenstein.Specs.IsCanonicalModuleValue R V) :
    Gorenstein.Specs.IsCanonicalModuleValue R U := by
  obtain ⟨hc,hv,hm,ht,hi⟩ := h
  have hu : Nontrivial U := e.surjective.nontrivial
  refine ⟨hc,hu,Or.inr ?_, (TypeMultiplication.moduleType_eq_of_linearEquiv e).trans ht, ?_⟩
  · rw [IsLocalRing.depth_eq_of_linearEquiv e]
    exact hm.resolve_left (not_subsingleton V)
  · change injectiveDimension (ModuleCat.of R U) ≠ ⊤
    rw [injectiveDimension_eq_of_iso e.toModuleIso]
    exact hi

/-- The affine calculation needed to pass from stalkwise commutative algebra to
the derived closed-immersion functor, including its quotient scalar action. -/
def StalkCalculation (i : X ⟶ Y) (V : Y.Modules) : Prop :=
  ∃ J : ClosedAdjunction i, letI := J.additiveRight
    ∀ q : ℕ, IsCoherent ((J.right.rightDerived q).obj V) ∧ ∀ x : X,
      Nonempty (ModuleStalk ((J.right.rightDerived q).obj V) x ≃ₗ[StalkRing x]
        coefficient (i.stalkMap x).hom (ModuleCat.of (StalkRing (i x)) (StalkRing (i x))) q)

def RegularAmbient (i : X ⟶ Y) (c : ℕ) : Prop :=
  ∀ x : X, IsRegularLocalRing (StalkRing (i x)) ∧
    ringKrullDim (StalkRing (i x)) = ringKrullDim (StalkRing x) + c

lemma stalkCoefficient {R T : Type u} [CommRing R] [CommRing T] [IsRegularLocalRing R]
    [IsNoetherianRing T] [IsLocalRing T] (f : R →+* T) (hf : Function.Surjective f)
    (hcm : LocalCohenMacaulay T T) (c : ℕ) (hd : ringKrullDim R = ringKrullDim T + c) :
    Concentrated f (ModuleCat.of R R) c ∧
    ∃ _ : Module.Finite T (coefficient f (ModuleCat.of R R) c),
      Gorenstein.Specs.IsCanonicalModuleValue T (coefficient f (ModuleCat.of R R) c) := by
  let := f.toAlgebra
  obtain ⟨d,hd'⟩ := dimNat T
  have he : ringKrullDim R = (↑(d+c) : WithBot ℕ∞) := by rw [hd,hd',Nat.cast_add]
  obtain ⟨_,h,⟨hfin,hcan,_⟩,_⟩ := CanonicalCM.properties R T hf hcm (d+c) d he hd'
  rw [← Nat.add_sub_cancel_left d c]
  exact ⟨h,hfin,hcan⟩

theorem canonicalOfStalkCalculation (i : X ⟶ Y) [IsClosedImmersion i] (V : Y.Modules)
    (c : ℕ) (hr : RegularAmbient i c)
    (hm : ∀ x : X, ∃ _ : IsNoetherianRing (StalkRing x),
      LocalCohenMacaulay (StalkRing x) (StalkRing x))
    (h : StalkCalculation i V) : ∃ W : X.Modules, CanonicalIn i V c W := by
  obtain ⟨J,hJ⟩ := h
  let := J.additiveRight
  refine ⟨_,inferInstance,(hJ c).1,⟨J,⟨Iso.refl _⟩,?_⟩,?_⟩
  · intro q hq
    let F := SheafOfModules.toSheaf X.ringCatSheaf
    let U := (J.right.rightDerived q).obj V
    have hz : IsZero (F.obj U) := by
      apply (TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero _).2
      intro x
      obtain ⟨hn,hcm⟩ := hm x
      obtain ⟨hs,hd⟩ := hr x
      obtain ⟨e⟩ := (hJ q).2 x
      have ht := (stalkCoefficient _ (i.stalkMap_surjective x) hcm c hd).1 q hq
      have : Subsingleton (ModuleStalk U x) := by
        have : Subsingleton (coefficient (i.stalkMap x).hom (ModuleCat.of (StalkRing (i x)) (StalkRing (i x))) q) := ht
        exact e.injective.subsingleton
      change IsZero (U.presheaf.stalk x)
      exact AddCommGrpCat.isZero_iff_subsingleton.mpr this
    apply (IsZero.iff_id_eq_zero U).mpr
    apply F.map_injective
    exact hz.eq_of_src _ _
  · intro x
    obtain ⟨hn,hcm⟩ := hm x
    obtain ⟨hs,hd⟩ := hr x
    obtain ⟨e⟩ := (hJ c).2 x
    obtain ⟨hf,hcan⟩ := (stalkCoefficient _ (i.stalkMap_surjective x) hcm c hd).2
    have hfin := Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
    exact ⟨hs,hd,hn,hfin,canonicalTransport e hcan⟩


theorem dualityFromStalks [IsRegularLocalRing S] [IsNoetherianRing A] [IsLocalRing A]
    [IsDomain A] [IsIntegrallyClosed A] [IsAlgClosed (ResidueField A)]
    (hd : ringDimension A = 2) (hs : SurfacePresentation (Spec A))
    (hr : NormalModificationVanishing (Spec A)) (ha : Function.Surjective (algebraMap S A))
    (d : ℕ) (hdS : ringKrullDim S = (d : WithBot ℕ∞)) (hle : 2 ≤ d)
    (i : (B A).left ⟶ P M.p) [IsClosedImmersion i]
    (he : i ≫ structuralMap M = (B A).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap S A)))
    (hreg : RegularAmbient i (N+d-2))
    (hb : StalkCalculation i (CanonicalTwist M))
    (hf : StalkCalculation (inc A ≫ i) (CanonicalTwist M)) :
    ∃ (W : (B A).left.Modules) (D : (E A).left.Modules),
      CanonicalIn i (CanonicalTwist M) (N+d-2) W ∧
      CanonicalIn (inc A ≫ i) (CanonicalTwist M) (N+d-2+1) D ∧
      Comparison A ((associatedSheaf A).obj (omega S A d 2)) W ∧
      ExtIn (inc A) W 1 D ∧
      let H := baseCohomology (E A).hom ⊤ 1
      ∃ tr : H.obj D →ₗ[ResidueField A] ResidueField A, ∀ F : (E A).left.Modules,
        IsCoherent F → Function.Bijective (fun f : F ⟶ D => tr.comp (H.map f).hom) := by
  have := closedFibre A
  obtain ⟨W,hW⟩ := canonicalOfStalkCalculation i _ _ hreg (fun x => by
    obtain ⟨hn,_,hm⟩ := blowupCM A hd hs hr x
    exact ⟨hn,hm⟩) hb
  have hreg' : RegularAmbient (inc A ≫ i) (N+d-2+1) := by
    intro x
    obtain ⟨_,hx,_⟩ := exceptionalCM A hd hs hr x
    obtain ⟨h,h'⟩ := hreg (inc A x)
    refine ⟨h,h'.trans ?_⟩
    rw [← hx,Nat.cast_add,Nat.cast_one,add_assoc,add_comm (1 : WithBot ℕ∞)]
  obtain ⟨D,hD⟩ := canonicalOfStalkCalculation _ _ _ hreg' (fun x => by
    obtain ⟨hn,_,hm⟩ := exceptionalCM A hd hs hr x
    exact ⟨hn,hm⟩) hf
  exact ⟨W,D,hW,hD,canonicalComparison M hd hs hr ha d hle i he W hW,
    (changeOfRings (inc A) i _ W D _ 1 hW.2.2.1).mp hD.2.2.1,
    fibreTrace M d hdS hle ha i he D hD.2.2.1⟩


lemma CanonicalIn.stalkEnd {i : X ⟶ Y} {V : Y.Modules} {c : ℕ} {U : X.Modules}
    (h : CanonicalIn i V c U) (x : X) :
    ∃ e : StalkRing x ≃ₐ[StalkRing x] Module.End (StalkRing x) (ModuleStalk U x),
      ∀ r w, e r w = r • w := by
  obtain ⟨_,_,hn,hf,hc⟩ := h.2.2.2 x
  exact Gorenstein.canonical_scalar_isomorphism _ _ hc

lemma CanonicalIn.regular {i : X ⟶ Y} {V : Y.Modules} {c : ℕ} {U : X.Modules}
    (h : CanonicalIn i V c U) (x : X) [IsDomain (StalkRing x)]
    (r : StalkRing x) (hr : r ∈ (StalkRing x)⁰) :
    IsSMulRegular (ModuleStalk U x) r := by
  obtain ⟨hi,_,_,hh⟩ := h
  obtain ⟨hs,_,hn,hf,hc⟩ := hh x
  let S := StalkRing (i x)
  let R := StalkRing x
  let := (i.stalkMap x).hom.toAlgebra
  have he : Function.Surjective (algebraMap S R) := i.stalkMap_surjective x
  obtain ⟨n,hn'⟩ := dimNat S
  obtain ⟨d,hd⟩ := dimNat R
  obtain ⟨_,_,⟨hf',hc',_⟩,_⟩ := CanonicalCM.properties S R he hc.1 n d hn' hd
  obtain ⟨e⟩ := Gorenstein.canonical_unique R _ _ hc hc'
  have ht := (CanonicalCM.domain S R he hc.1 n d hn' hd).1 r
    (mem_nonZeroDivisors_iff_ne_zero.mp hr)
  intro a b hab
  apply e.injective
  apply sub_eq_zero.mp
  apply ht
  change r • a = r • b at hab
  rw [smul_sub, ← map_smul, ← map_smul, hab, sub_self]

lemma fibreRegular (R : CommRingCat.{u}) [IsLocalRing R] [IsIntegral (B R).left]
    {i : (B R).left ⟶ Y} {V : Y.Modules} {c : ℕ} {U : (B R).left.Modules}
    (h : CanonicalIn i V c U) (x : (E R).left) :
    ∃ a : StalkRing (inc R x), a ∈ (StalkRing (inc R x))⁰ ∧
      RingHom.ker ((inc R).stalkMap x).hom = Ideal.span {a} ∧
      IsSMulRegular (ModuleStalk U (inc R x)) a := by
  obtain ⟨a,ha,he⟩ := localEquation R x
  exact ⟨a,ha,he,h.regular _ a ha⟩

end GeoVolumeTwo.ExceptionalDual
namespace GeoVolumeTwo.ExceptionalDual
variable {X : Scheme.{u}}
set_option backward.isDefEq.respectTransparency false
open SchemeFoundations.LineBundleSpecs
open SchemeFoundations.CartierRestrictionStalkSpecs (affineStalkGerm)
open SchemeFoundations.CartierRestrictionStalks (affineStalkModule)

lemma localizedScalar {R M T N : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.FinitePresentation R M] (p : Ideal R) [p.IsPrime]
    [CommRing T] [Algebra R T] [IsLocalization.AtPrime T p]
    [AddCommGroup N] [Module R N] [Module T N] [IsScalarTower R T N]
    (f : M →ₗ[R] N) [IsLocalizedModule p.primeCompl f]
    (e : T ≃ₐ[T] Module.End T N) (he : ∀ r w, e r w = r • w) :
    Function.Bijective (LocalizedModule.map p.primeCompl (Algebra.linearMap R (Module.End R M))) := by
  let S := p.primeCompl
  let g := IsLocalizedModule.mapExtendScalars S f f T
  let a := Algebra.linearMap R T
  let b := Algebra.linearMap R (Module.End R M)
  have h : IsLocalizedModule.map S a g b = e.toLinearEquiv.toLinearMap.restrictScalars R := by
    apply IsLocalizedModule.ext S a (IsLocalizedModule.map_units g)
    apply LinearMap.ext
    intro r
    rw [LinearMap.comp_apply, IsLocalizedModule.map_apply, LinearMap.comp_apply]
    apply LinearMap.restrictScalars_injective R
    apply IsLocalizedModule.linearMap_ext S f f
    apply LinearMap.ext
    intro x
    change g (b r) (f x) = e (algebraMap R T r) (f x)
    rw [he, IsLocalizedModule.mapExtendScalars_apply_apply, IsLocalizedModule.map_apply]
    change f (r • x) = _
    rw [map_smul,algebraMap_smul]
  have eq := IsLocalizedModule.map_iso_commute S a g b
  rw [h] at eq
  apply (Function.Bijective.of_comp_iff' (IsLocalizedModule.iso S g).bijective _).mp
  change Function.Bijective ((IsLocalizedModule.iso S g).toLinearMap ∘ₗ
    IsLocalizedModule.map S (LocalizedModule.mkLinearMap S R)
      (LocalizedModule.mkLinearMap S (Module.End R M)) b)
  rw [← eq]
  exact e.bijective.comp (IsLocalizedModule.iso S a).bijective

def ScalarStalks (W : X.Modules) : Prop :=
  ∀ x : X, ∃ e : StalkRing x ≃ₐ[StalkRing x] Module.End (StalkRing x) (ModuleStalk W x),
    ∀ r w, e r w = r • w

open SchemeFoundations.CoherentModules
open private coherent_isQuasicoherent from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules
lemma affineScalar [IsLocallyNoetherian X] (W : X.Modules) (hw : IsCoherent W)
    (hs : ScalarStalks W) (U : X.affineOpens) :
    Function.Bijective (Algebra.linearMap Γ(X,U.val) (Module.End Γ(X,U.val) Γ(W,U.val))) := by
  have := coherent_isQuasicoherent hw
  have : Module.Finite Γ(X,U.val) Γ(W,U.val) := ((coherent_iff_finite_affine_sections X W).mp hw _ U.2).2
  have : IsNoetherianRing Γ(X,U.val) := IsLocallyNoetherian.component_noetherian U
  have := Module.finitePresentation_of_finite Γ(X,U.val) Γ(W,U.val)
  apply bijective_of_localized_maximal
  intro p hp
  let x : U.val := U.2.isoSpec.inv (⟨p,inferInstance⟩ : PrimeSpectrum Γ(X,U.val))
  have he : (U.2.primeIdealOf x).asIdeal = p := by
    unfold IsAffineOpen.primeIdealOf x
    rw [← Scheme.Hom.comp_apply,Iso.inv_hom_id]
    rfl
  let := X.presheaf.algebra_section_stalk x
  let := Module.compHom (ModuleStalk W x.val) (algebraMap Γ(X,U.val) (StalkRing x.val))
  have : IsScalarTower Γ(X,U.val) (StalkRing x.val) (ModuleStalk W x.val) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have := U.2.isLocalization_stalk x
  have := affineStalkModule W U x
  obtain ⟨e,h⟩ := hs x.val
  have he' : (U.2.primeIdealOf x).asIdeal.primeCompl = p.primeCompl := by ext; simp [he]
  rw [← he']
  exact localizedScalar _ (affineStalkGerm W U.val x) e h

open private globalHomEquiv from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ClosedImmersionAnnihilatorAdjunction
open private restrictHomOn restrictHomOn_bijective homOn_ext homPresheafIso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

lemma chartExt {M N : X.Modules} [M.IsQuasicoherent] (U : X.Opens)
    (f : Spec Γ(X,U) ⟶ X) [IsOpenImmersion f] 
    (V : X.Opens) (hv : f ''ᵁ ⊤ = V) (a b : HomOn M N V)
    (h : ∀ s, a.val.apply (Over.mk (𝟙 V)) s = b.val.apply (Over.mk (𝟙 V)) s) : a = b := by
  subst V
  apply (restrictHomOn_bijective f M N ⊤).injective
  apply (globalHomEquiv _ _).symm.injective
  let A := M.restrict f
  let B := N.restrict f
  let g := (globalHomEquiv A B).symm (restrictHomOn f ⊤ a)
  let j := (globalHomEquiv A B).symm (restrictHomOn f ⊤ b)
  change g = j
  let G := moduleSpecΓFunctor (R := Γ(X,U))
  have he : G.map g = G.map j := by
    ext s
    exact h s
  apply (cancel_epi A.fromTildeΓ).mp
  let η := (tilde.adjunction (R := Γ(X,U))).counit
  have eg := η.naturality g
  have ej := η.naturality j
  unfold G at he
  simp only [Functor.comp_map,Functor.id_map,he] at eg ej
  exact eg.symm.trans ej

def scalarOnOpen (W : X.Modules) (U : X.Opens) : Γ(X,U) →ₗ[Γ(X,U)] HomOn W W U :=
  LinearMap.smulRight LinearMap.id
    (HomOn.restrict (homOfLE le_top) (globalHomEquiv W W (𝟙 W)))

lemma scalarOnOpen_apply (W : X.Modules) (U : X.Opens) (r : Γ(X,U)) (V : Over U)
    (s : Γ(W,V.left)) :
    (scalarOnOpen W U r).val.apply V s = X.presheaf.map V.hom.op r • s := rfl

lemma scalarOnOpen_top (W : X.Modules) (U : X.Opens) (r : Γ(X,U)) (s : Γ(W,U)) :
    (scalarOnOpen W U r).val.apply (Over.mk (𝟙 U)) s = r • s := by
  rw [scalarOnOpen_apply]
  simp

lemma scalarAffineBijective [IsLocallyNoetherian X] (W : X.Modules) (hw : IsCoherent W)
    (hs : ScalarStalks W) (U : X.affineOpens) :
    Function.Bijective (scalarOnOpen W U.val) := by
  have := coherent_isQuasicoherent hw
  have h := affineScalar W hw hs U
  constructor
  · intro r t he
    apply h.injective
    ext s
    change r • s = t • s
    rw [← scalarOnOpen_top, ← scalarOnOpen_top W _ t, he]
  intro a
  let v := Over.mk (𝟙 U.val)
  let f : Module.End Γ(X,U.val) Γ(W,U.val) :=
    { toFun := a.val.apply v
      map_add' := map_add (a.val.app (.op v)).hom
      map_smul' := a.map_smul v }
  obtain ⟨r,hr⟩ := h.surjective f
  refine ⟨r,chartExt U.val U.2.fromSpec U.val (by rw [Scheme.Hom.image_top_eq_opensRange,
    U.2.opensRange_fromSpec]) _ _ ?_⟩
  intro s
  rw [scalarOnOpen_top]
  exact LinearMap.congr_fun hr s

open private isIso_of_affineSections from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PolynomialTensorSheafCoproduct
def packHom (M N : X.Modules) (U : X.Opens) : HomOn M N U ≃ₗ[Γ(X,U)] Γ(internalHom M N,U) where
  toFun := (homPresheafIso M N).hom.app (.op U)
  invFun := (homPresheafIso M N).inv.app (.op U)
  left_inv a := congr($((homPresheafIso M N).hom_inv_id).app (.op U) a)
  right_inv a := congr($((homPresheafIso M N).inv_hom_id).app (.op U) a)
  map_add' := map_add ((homPresheafIso M N).hom.app (.op U)).hom
  map_smul' := map_smul ((homPresheafIso M N).hom.app (.op U)).hom


def homothetyPresheaf (W : X.Modules) : (unit X).val ⟶ homPresheaf W W where
  app U := ModuleCat.ofHom (X := (unit X).val.obj U) (Y := (homPresheaf W W).obj U) (scalarOnOpen W U.unop)
  naturality {U V} i := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    apply homOn_ext
    intro T s
    change X.presheaf.map T.hom.op (X.presheaf.map i r) • s =
      X.presheaf.map (T.hom ≫ i.unop).op r • s
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl

def homothety (W : X.Modules) : unit X ⟶ internalHom W W :=
  ⟨homothetyPresheaf W ≫ (homPresheafIso W W).hom⟩

lemma homothetyIso [IsLocallyNoetherian X] (W : X.Modules) (hw : IsCoherent W)
    (hs : ScalarStalks W) : IsIso (homothety W) := by
  apply isIso_of_affineSections
  intro U hU
  apply (ConcreteCategory.isIso_iff_bijective _).2
  exact (packHom W W U).bijective.comp
    (scalarAffineBijective W hw hs ⟨U,hU⟩)

lemma scalarBijective (W : X.Modules) [IsIso (homothety W)] (U : X.Opens) :
    Function.Bijective (scalarOnOpen W U) := by
  apply (Function.Bijective.of_comp_iff'
    (packHom W W U).bijective _).mp
  exact ConcreteCategory.bijective_of_isIso ((homothety W).app U)

lemma pack_res {M N : X.Modules} {U V : X.Opens} (j : V ⟶ U) (a : HomOn M N U) :
    restrictSection j (packHom M N U a) = packHom M N V (a.restrict j) :=
  (PresheafOfModules.naturality_apply (homPresheafIso M N).hom j.op a).symm

lemma unpack_res {M N : X.Modules} {U V : X.Opens} (j : V ⟶ U) (a : Γ(internalHom M N,U)) :
    (packHom M N V).symm (restrictSection j a) = ((packHom M N U).symm a).restrict j :=
  PresheafOfModules.naturality_apply (homPresheafIso M N).inv j.op a

def evaluateSection (M N : X.Modules) (U : X.Opens) (s : Γ(M,U)) :
    Γ(internalHom M N,U) →ₗ[Γ(X,U)] Γ(N,U) where
  toFun a := ((packHom M N U).symm a).val.apply (Over.mk (𝟙 U)) s
  map_add' a b := by rw [map_add]; rfl
  map_smul' r a := by
    rw [map_smul]
    let t : Γ(N,U) := ((packHom M N U).symm a).val.apply (Over.mk (𝟙 U)) s
    change X.presheaf.map (𝟙 U).op r • t = r • t
    simp

lemma evalPack {M N : X.Modules} {U : X.Opens} (s : Γ(M,U)) (a : HomOn M N U) :
    evaluateSection M N U s (packHom M N U a) = a.val.apply (Over.mk (𝟙 U)) s := by
  change ((packHom M N U).symm (packHom M N U a)).val.apply (Over.mk (𝟙 U)) s = _
  rw [LinearEquiv.symm_apply_apply]

lemma evalRes {M N : X.Modules} {U V : X.Opens} (j : V ⟶ U) (s : Γ(M,U))
    (a : Γ(internalHom M N,U)) :
    restrictSection j (evaluateSection M N U s a) =
      evaluateSection M N V (restrictSection j s) (restrictSection j a) := by
  obtain ⟨a,rfl⟩ := (packHom M N U).surjective a
  rw [pack_res,evalPack,evalPack]
  let w : Over.mk j ⟶ Over.mk (𝟙 U) := Over.homMk j
  exact (congr($(a.val.naturality w.op) s)).symm

lemma resComp {M : X.Modules} {U V T : X.Opens} (i : V ⟶ U) (j : T ⟶ V) (s : Γ(M,U)) :
    restrictSection j (restrictSection i s) = restrictSection (j ≫ i) s := by
  unfold restrictSection
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

def bidualLocal (M N : X.Modules) (U : X.Opens) (s : Γ(M,U)) :
    HomOn (internalHom M N) N U :=
  ⟨{ app := fun V => AddCommGrpCat.ofHom
        (evaluateSection M N V.unop.left (restrictSection V.unop.hom s)).toAddMonoidHom
     naturality := by
       intro V T j
       apply AddCommGrpCat.ext
       intro a
       change evaluateSection M N T.unop.left (restrictSection T.unop.hom s)
         (restrictSection j.unop.left a) =
         restrictSection j.unop.left (evaluateSection M N V.unop.left (restrictSection V.unop.hom s) a)
       rw [evalRes,resComp,Over.w] },
    fun V r a => map_smul (evaluateSection M N V.left (restrictSection V.hom s)) r a⟩

def bidualPre (M N : X.Modules) : M.val ⟶ homPresheaf (internalHom M N) N where
  app U := ModuleCat.ofHom (X := M.val.obj U) (Y := (homPresheaf (internalHom M N) N).obj U)
    { toFun := bidualLocal M N U.unop
      map_add' := fun s t => homOn_ext fun V a => by
        let b := (packHom M N V.left).symm a
        change b.val.apply (Over.mk (𝟙 V.left)) (M.presheaf.map V.hom.op (s + t)) = _
        rw [map_add]
        exact map_add (b.val.app (.op (Over.mk (𝟙 V.left)))).hom _ _
      map_smul' := fun r s => homOn_ext fun V a => by
        let b := (packHom M N V.left).symm a
        change b.val.apply (Over.mk (𝟙 V.left)) (M.presheaf.map V.hom.op (r • s)) = _
        rw [M.map_smul,b.map_smul]
        rfl }
  naturality {U V} i := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    apply homOn_ext
    intro T a
    change evaluateSection M N T.left (restrictSection T.hom (restrictSection i.unop s)) a =
      evaluateSection M N T.left (restrictSection (T.hom ≫ i.unop) s) a
    rw [resComp]

def bidualMap (M N : X.Modules) : M ⟶ internalHom (internalHom M N) N :=
  ⟨bidualPre M N ≫ (homPresheafIso _ _).hom⟩

open private homOnFromSection homOnUnit_apply isIso_of_locally_app from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private exists_homOn_of_restrictIso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RegularEmbeddingDualizingSheaf

def FrameOn (M : X.Modules) (U : X.Opens) (s : Γ(M,U)) (a : HomOn M (unit X) U) : Prop :=
  ∀ V : Over U, a.val.apply V (restrictSection V.hom s) = (1 : Γ(X,V.left)) ∧
    ∀ t : Γ(M,V.left), (show Γ(X,V.left) from a.val.apply V t) • restrictSection V.hom s = t

lemma existsFrame {M : X.Modules} (h : IsLineBundle M) (x : X) :
    ∃ U : X.Opens, x ∈ U ∧ ∃ (s : Γ(M,U)) (a : HomOn M (unit X) U), FrameOn M U s a := by
  obtain ⟨U,hx,⟨e⟩⟩ := h x
  obtain ⟨a,b,hab,hba,_⟩ := exists_homOn_of_restrictIso U.ι
    (e ≪≫ (Scheme.Modules.restrictUnitIso U.ι).symm) U (by simp)
  let s := b.val.apply (Over.mk (𝟙 U)) (1 : Γ(X,U))
  refine ⟨U,hx,s,a,fun V => ⟨?_,fun t => ?_⟩⟩
  · have ht := hba V (1 : Γ(X,V.left))
    rw [homOnUnit_apply,one_smul] at ht
    exact ht
  · exact (homOnUnit_apply M U b V (a.val.apply V t)).symm.trans (hab V t)

lemma restrictFrame {M : X.Modules} {U V : X.Opens} {s : Γ(M,U)} {a : HomOn M (unit X) U}
    (h : FrameOn M U s a) (j : V ⟶ U) :
    FrameOn M V (restrictSection j s) (a.restrict j) := by
  intro T
  rw [resComp]
  exact h ((Over.map j).obj T)

lemma homResApply {M N : X.Modules} {U : X.Opens} (a : HomOn M N U) (V : Over U) (s : Γ(M,U)) :
    a.val.apply V (restrictSection V.hom s) =
      restrictSection V.hom (a.val.apply (Over.mk (𝟙 U)) s) := by
  let j : V ⟶ Over.mk (𝟙 U) := Over.homMk V.hom
  exact congr($(a.val.naturality j.op) s)

lemma resId {M : X.Modules} {U : X.Opens} (s : Γ(M,U)) : restrictSection (𝟙 U) s = s := by
  simp [restrictSection]

def frameHom {M N : X.Modules} {U : X.Opens} (a : HomOn M (unit X) U) (t : Γ(N,U)) :
    HomOn M N U :=
  ⟨a.val ≫ (homOnFromSection N U t).val,fun V r m => by
    change (homOnFromSection N U t).val.apply V (a.val.apply V (r • m)) = _
    rw [a.map_smul,HomOn.map_smul]
    rfl⟩

lemma frameEvaluation {M N : X.Modules} {U : X.Opens} {s : Γ(M,U)} {a : HomOn M (unit X) U}
    (h : FrameOn M U s a) : Function.Bijective (evaluateSection M N U s) := by
  constructor
  · intro v w
    obtain ⟨v,rfl⟩ := (packHom M N U).surjective v
    obtain ⟨w,rfl⟩ := (packHom M N U).surjective w
    rw [evalPack,evalPack]
    intro he
    apply congrArg
    apply homOn_ext
    intro V t
    rw [← (h V).2 t, v.map_smul,w.map_smul,homResApply,homResApply,he]
  · intro t
    refine ⟨packHom M N U (frameHom a t),?_⟩
    rw [evalPack]
    have he := (h (Over.mk (𝟙 U))).1
    change a.val.apply (Over.mk (𝟙 U)) (restrictSection (𝟙 U) s) = _ at he
    rw [resId] at he
    change (show Γ(X,U) from a.val.apply (Over.mk (𝟙 U)) s) • restrictSection (𝟙 U) t = _
    rw [he,resId,one_smul]

lemma localFactor {P W : X.Modules} {U : X.Opens} [IsIso (homothety W)]
    (a : HomOn P W U) (ha : ∀ V : Over U, Function.Bijective (a.val.apply V)) :
    Function.Bijective (fun r : Γ(X,U) => r • a) := by
  have hi : IsIso a.val := by
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ a.val ?_
    intro V
    exact (ConcreteCategory.isIso_iff_bijective _).mpr (ha V.unop)
  let b : AdditiveHomOn W P U := inv a.val
  have ab (V : Over U) (s : Γ(P,V.left)) : b.apply V (a.val.apply V s) = s :=
    congr($(IsIso.hom_inv_id a.val).app (.op V) s)
  have ba (V : Over U) (s : Γ(W,V.left)) : a.val.apply V (b.apply V s) = s :=
    congr($(IsIso.inv_hom_id a.val).app (.op V) s)
  have hlin (V : Over U) (r : Γ(X,V.left)) (s : Γ(W,V.left)) :
      b.apply V (r • s) = r • b.apply V s := by
    apply (ha V).injective
    rw [ba,a.map_smul,ba]
  constructor
  · intro r t he
    apply (scalarBijective W U).injective
    apply homOn_ext
    intro V s
    obtain ⟨s,rfl⟩ := (ha V).surjective s
    exact congrArg (fun z : HomOn P W U => z.val.apply V s) he
  · intro f
    let g : HomOn W W U := ⟨b ≫ f.val, fun V r s => by
      change f.val.apply V (b.apply V (r • s)) = _
      rw [hlin,f.map_smul]
      rfl⟩
    obtain ⟨r,hr⟩ := (scalarBijective W U).surjective g
    refine ⟨r,homOn_ext fun V s => ?_⟩
    have ht := congrArg (fun z : HomOn W W U => z.val.apply V (a.val.apply V s)) hr
    change _ = f.val.apply V (b.apply V (a.val.apply V s)) at ht
    rw [ab] at ht
    exact ht

lemma bidualFrame {M N : X.Modules} [IsIso (homothety N)] {U : X.Opens}
    {s : Γ(M,U)} {a : HomOn M (unit X) U} (h : FrameOn M U s a) :
    IsIso ((bidualMap M N).app U) := by
  have hb := localFactor (bidualLocal M N U s) (fun V => frameEvaluation (restrictFrame h V.hom))
  let f : Γ(X,U) → Γ(M,U) := fun r => r • s
  have hf : Function.Bijective f := by
    obtain ⟨h1,h2⟩ := h (Over.mk (𝟙 U))
    change a.val.apply (Over.mk (𝟙 U)) (restrictSection (𝟙 U) s) = _ at h1
    rw [resId] at h1
    constructor
    · intro r t he
      have he' := congrArg (a.val.apply (Over.mk (𝟙 U))) he
      unfold f at he'
      rw [a.map_smul,a.map_smul,h1] at he'
      change r * 1 = t * 1 at he'
      simpa using he'
    · intro t
      refine ⟨a.val.apply (Over.mk (𝟙 U)) t,?_⟩
      unfold f
      exact (congrArg (fun v : Γ(M,U) => (show Γ(X,U) from a.val.apply (Over.mk (𝟙 U)) t) • v)
        (resId s).symm).trans (h2 t)
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  apply (Function.Bijective.of_comp_iff _ hf).mp
  have he : ((bidualMap M N).app U) ∘ f =
      packHom (internalHom M N) N U ∘ (fun r : Γ(X,U) => r • bidualLocal M N U s) := by
    funext r
    change (bidualMap M N).app U (r • s) = packHom _ _ U (r • bidualLocal M N U s)
    rw [(bidualMap M N).app_smul,map_smul]
    rfl
  rw [he]
  exact (packHom _ _ U).bijective.comp hb

lemma lineBiduality [IsLocallyNoetherian X] (W : X.Modules) (hw : IsCoherent W)
    (hs : ScalarStalks W) : LineBiduality W := by
  have := homothetyIso W hw hs
  intro M hM
  have hi : IsIso (bidualMap M W) := by
    apply isIso_of_locally_app
    intro x
    obtain ⟨U,hx,s,a,h⟩ := existsFrame hM x
    exact ⟨U,hx,fun _ hj => bidualFrame (restrictFrame h (homOfLE hj))⟩
  refine ⟨asIso (bidualMap M W),fun U s a => ⟨bidualLocal M W U s,rfl,?_⟩⟩
  change evaluateSection M W U (restrictSection (𝟙 U) s) (packHom M W U a) = _
  rw [resId,evalPack]

open private sheafifyAdj presheafCurryEquiv curryPresheaf curryPresheaf_precompose from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open SchemeFoundations.LineBundles (tensorAssociator tensorSymmetry tensorMap tensorMap_section
  tensor_hom_ext internalHomIso)
open SchemeFoundations.FiniteTwistPresentations (tensorAssociator_section)

def currySheaf (A M N : X.Modules) : (tensor A M ⟶ N) ≃ (A ⟶ internalHom M N) :=
  ((sheafifyAdj X).homEquiv (tensorPresheaf A M) N).trans
    ((presheafCurryEquiv A.val M N).trans
      ((Iso.homCongr (Iso.refl _) (homPresheafIso M N)).trans
        ((SheafOfModules.fullyFaithfulForget X.ringCatSheaf).homEquiv (X := A) (Y := internalHom M N)).symm))

lemma curryNatural {A B M N : X.Modules} (f : A ⟶ B) (g : tensor B M ⟶ N) :
    currySheaf A M N (tensorMap f (𝟙 M) ≫ g) = f ≫ currySheaf B M N g := by
  apply (SheafOfModules.fullyFaithfulForget X.ringCatSheaf).map_injective
  change 𝟙 _ ≫ curryPresheaf ((sheafifyAdj X).homEquiv _ _ (tensorMap f (𝟙 M) ≫ g)) ≫
    (homPresheafIso M N).hom = f.val ≫ 𝟙 _ ≫
    curryPresheaf ((sheafifyAdj X).homEquiv _ _ g) ≫ (homPresheafIso M N).hom
  unfold tensorMap
  rw [Adjunction.homEquiv_naturality_left]
  erw [curryPresheaf_precompose (B := M) (C := N) f.val]
  simp

lemma curryApp {A M N : X.Modules} (g : tensor A M ⟶ N) (U : X.Opens)
    (s : Γ(A,U)) (V : Over U) (t : Γ(M,V.left)) :
    ((packHom M N U).symm ((currySheaf A M N g).app U s)).val.apply V t =
      g.app V.left (tensorSection A M V.left (restrictSection V.hom s) t) := by
  let a := (sheafifyAdj X).homEquiv (tensorPresheaf A M) N g
  change ((packHom M N U).symm (packHom M N U ((curryPresheaf a).app (.op U) s))).val.apply V t = _
  rw [LinearEquiv.symm_apply_apply]
  have he : a = tensorToSheaf A M ≫ g.val := by
    unfold a tensorToSheaf
    rw [Adjunction.homEquiv_id,Adjunction.homEquiv_unit]
    rfl
  rw [he]
  rfl

lemma tripleExt {A M N T : X.Modules} {f g : tensor (tensor A M) N ⟶ T}
    (h : ∀ (U : X.Opens) (a : Γ(A,U)) (m : Γ(M,U)) (n : Γ(N,U)),
      f.app U (tensorSection _ _ U (tensorSection A M U a m) n) =
      g.app U (tensorSection _ _ U (tensorSection A M U a m) n)) : f = g := by
  apply (currySheaf _ _ _).injective
  apply tensor_hom_ext
  intro U a m
  apply (packHom N T U).symm.injective
  apply homOn_ext
  intro V n
  rw [curryApp,curryApp]
  have he : restrictSection V.hom (tensorSection A M U a m) =
      tensorSection A M V.left (restrictSection V.hom a) (restrictSection V.hom m) :=
    (PresheafOfModules.naturality_apply (tensorToSheaf A M) V.hom.op
      (TensorProduct.tmul Γ(X,U) a m)).symm
  rw [he,h]

lemma assocNatural {A B M N : X.Modules} (f : A ⟶ B) :
    (tensorAssociator A M N).hom ≫ tensorMap f (𝟙 (tensor M N)) =
      tensorMap (tensorMap f (𝟙 M)) (𝟙 N) ≫ (tensorAssociator B M N).hom := by
  apply tripleExt
  intro U a m n
  simp only [Scheme.Modules.Hom.comp_app,ConcreteCategory.comp_apply,tensorAssociator_section,
    tensorMap_section]
  rfl

def doubleCurry (A M N T : X.Modules) :
    (A ⟶ internalHom (tensor M N) T) ≃ (A ⟶ internalHom M (internalHom N T)) :=
  (currySheaf A (tensor M N) T).symm.trans
    ((Iso.homCongr (tensorAssociator A M N).symm (Iso.refl T)).trans
      ((currySheaf (tensor A M) N T).trans (currySheaf A M (internalHom N T))))

lemma doubleCurryNatural {A B M N T : X.Modules} (f : A ⟶ B)
    (g : B ⟶ internalHom (tensor M N) T) :
    doubleCurry A M N T (f ≫ g) = f ≫ doubleCurry B M N T g := by
  obtain ⟨h,rfl⟩ := (currySheaf B (tensor M N) T).surjective g
  rw [← curryNatural]
  simp only [doubleCurry, Equiv.trans_apply,Equiv.symm_apply_apply,Iso.homCongr,
    Iso.symm_inv,Iso.refl_hom,Category.comp_id]
  change currySheaf A M (internalHom N T) (currySheaf (tensor A M) N T ((tensorAssociator A M N).hom ≫ tensorMap f (𝟙 (tensor M N)) ≫ h)) = f ≫ currySheaf B M (internalHom N T) (currySheaf (tensor B M) N T ((tensorAssociator B M N).hom ≫ h))
  rw [← Category.assoc,assocNatural,Category.assoc,curryNatural,curryNatural]

def curryIso (M N T : X.Modules) :
    internalHom (tensor M N) T ≅ internalHom M (internalHom N T) := by
  let B := internalHom (tensor M N) T
  let f := doubleCurry B M N T (𝟙 B)
  have : IsIso f := by
    rw [isIso_iff_yoneda_map_bijective]
    intro A
    have he : (fun g : A ⟶ B => g ≫ f) = doubleCurry A M N T := by
      funext g
      unfold f
      rw [← doubleCurryNatural,Category.comp_id]
    rw [he]
    exact (doubleCurry A M N T).bijective
  exact asIso f

def twistedEndIso (W M : X.Modules) [IsIso (homothety W)] :
    internalHom (tensor W M) W ≅ dual M :=
  internalHomIso (tensorSymmetry W M) (Iso.refl _) ≪≫ curryIso M W W ≪≫
    internalHomIso (Iso.refl _) (asIso (homothety W)).symm

open CategoryTheory.Limits IsLocalRing
open SchemeFoundations.DerivedSchemeSections (sections)
open private closedRestriction closedRestriction_epi sections_epi_of_kernel_vanishing from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.VanishingIdealAffineNeighborhoods
open private structureMap_kernel from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ClosedSubschemes
open Specs.SchemeFoundations.ExceptionalPointConormal (idealPresheaf)
open Specs.SchemeFoundations.ClosedSubschemes (idealSections)
open Specs.SchemeFoundations.SmoothCenterBlowupCharts (idealModule)
open GeoVolumeTwo.RationalSections (modI isoI)
open private isIso_of_affineSections from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PolynomialTensorSheafCoproduct

lemma idealKernel {Y : Scheme.{u}} [IsLocallyNoetherian X] (i : Y ⟶ X) [IsClosedImmersion i] :
    Nonempty (idealModule i.ker ≅ kernel (closedRestriction i)) := by
  obtain ⟨e⟩ := isoI i.ker
  let f : modI i.ker ⟶ SchemeFoundations.LineBundleSpecs.unit X :=
    ⟨(idealPresheaf i.ker).ι⟩
  have hz : f ≫ closedRestriction i = 0 := by
    apply Scheme.Modules.hom_ext
    intro U
    apply AddCommGrpCat.ext
    intro s
    exact (structureMap_kernel i U).ge (show (show idealSections i.ker U from s).val ∈
      idealSections i.ker U from (show idealSections i.ker U from s).property)
  let g := kernel.lift (closedRestriction i) f hz
  have hg : g ≫ kernel.ι (closedRestriction i) = f := kernel.lift_ι _ _ _
  have : IsIso g := by
    apply isIso_of_affineSections
    intro U _
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    have h (s : Γ(modI i.ker,U)) :
        (kernel.ι (closedRestriction i)).app U (g.app U s) =
          (show idealSections i.ker U from s).val :=
      congrArg (fun k => Scheme.Modules.Hom.app k U s) hg
    constructor
    · intro a b hab
      apply Subtype.ext
      exact (h a).symm.trans ((congrArg _ hab).trans (h b))
    · intro t
      let r : Γ(X,U) := (kernel.ι (closedRestriction i)).app U t
      have hr : r ∈ idealSections i.ker U := by
        rw [← structureMap_kernel, RingHom.mem_ker]
        exact congrArg (fun k => Scheme.Modules.Hom.app k U t) (kernel.condition (closedRestriction i))
      refine ⟨(show idealSections i.ker U from ⟨r,hr⟩),?_⟩
      apply (ModuleCat.mono_iff_injective ((sections U).map (kernel.ι (closedRestriction i)))).mp
        (by infer_instance)
      exact h _
  exact ⟨e ≪≫ asIso g⟩

lemma closedSurj {Y : Scheme.{u}} [IsLocallyNoetherian X] (i : Y ⟶ X) [IsClosedImmersion i]
    (h : Subsingleton ((cohomology (X := X) ⊤ 1).obj (idealModule i.ker))) :
    Function.Surjective i.appTop := by
  have := closedRestriction_epi i
  obtain ⟨e⟩ := idealKernel i
  exact (ModuleCat.epi_iff_surjective _).mp (sections_epi_of_kernel_vanishing (closedRestriction i)
    ((ModuleCat.isZero_iff_subsingleton.mpr h).of_iso ((cohomology ⊤ 1).mapIso e.symm)))

open Specs.SchemeFoundations.BlowupOfIdeal (imageIdeal powerSections)
open RationalSections (center)
lemma residueConstants (R : CommRingCat.{u}) [IsNoetherianRing R] [IsLocalRing R] [IsDomain R]
    [IsIntegrallyClosed R] [IsAlgClosed (ResidueField R)] (hd : ringDimension R = 2)
    (hs : SurfacePresentation (Spec R)) (hr : NormalModificationVanishing (Spec R)) :
    Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of (ResidueField R))).inv ≫
      (E R).hom.appTop) := by
  obtain ⟨_,_,_,_,hm,⟨hp,hsec⟩,_⟩ := RationalBlowup.result R hd hs hr
  have := closedFibre R
  have := SurfaceModels.noetherian (SurfaceModels.transfer _ hm.1 hs)
  obtain ⟨hk,hv⟩ := hsec 1
  rw [pow_one] at hk
  erw [← fibreIdeal] at hk
  rw [pow_one] at hv
  erw [← fibreIdeal] at hv
  have hu := closedSurj (inc R) hv
  let f := (Scheme.ΓSpecIso R).inv ≫ (B R).hom.appTop
  let g := (Scheme.ΓSpecIso (CommRingCat.of (ResidueField R))).inv ≫ (E R).hom.appTop
  have hf : Function.Bijective f := ConcreteCategory.bijective_of_isIso f
  have eq : f ≫ (inc R).appTop = CommRingCat.ofHom (residue R) ≫ g := by
    have hc : inc R ≫ (B R).hom = (E R).hom ≫ point R := pullback.condition
    unfold point at hc
    unfold f g
    rw [Category.assoc,← Scheme.Hom.comp_appTop,hc,Scheme.Hom.comp_appTop,
      ← Category.assoc,← Scheme.ΓSpecIso_inv_naturality,Category.assoc]
  have he (x : R) : (inc R).appTop (f x) = g (residue R x) :=
    congrArg (fun k : R ⟶ Γ((E R).left,⊤) => k x) eq
  constructor
  · change Function.Injective g.hom
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨x,rfl⟩ := residue_surjective y
    have hx : f x ∈ RingHom.ker ((inc R).app ⊤).hom := (he x).trans hy
    rw [structureMap_kernel,← show ((inc R).ker ^ 1) = (inc R).ker from pow_one _] at hx
    change f x ∈ powerSections (inc R).ker ⊤ 1 at hx
    rw [hk,Ideal.mem_map_iff_of_surjective _ hf.surjective] at hx
    obtain ⟨z,hz,hzx⟩ := hx
    have : z = x := hf.injective hzx
    subst z
    exact (show x ∈ RingHom.ker (residue R) by rw [ker_residue]; exact hz)
  · intro y
    obtain ⟨s,rfl⟩ := hu y
    obtain ⟨x,rfl⟩ := hf.surjective s
    exact ⟨residue R x,(he x).symm⟩

open LinearAlgebraicGroups.Specs.ArithmeticCohomologyBaseChange (multiply)
open private globalHomEquiv from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ClosedImmersionAnnihilatorAdjunction

lemma globalScalars {k : Type u} [Field k] (p : X ⟶ Spec (.of k))
    (hp : Function.Bijective ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop))
    (W : X.Modules) [IsIso (homothety W)] :
    Function.Bijective (fun a : k => multiply (Over.mk p) a W) := by
  apply (Function.Bijective.of_comp_iff' (globalHomEquiv W W).bijective _).mp
  exact (scalarBijective W ⊤).comp hp

open Specs.SchemeFoundations.ProjectiveTwistCohomology (ProjectiveComparison)
open Specs.SchemeFoundations.ProjectiveTwistSheaves (P)
open Specs.SchemeFoundations.AmbientProjectiveTraceDuality (CanonicalTwist structuralMap)
open SchemeFoundations.LineBundleSpecs (IsLineBundle)

theorem fibreDuality {R S : CommRingCat.{u}} [IsRegularLocalRing S] [Algebra S R]
    [IsNoetherianRing R] [IsLocalRing R] [IsDomain R]
    [IsIntegrallyClosed R] [IsAlgClosed (ResidueField R)] (hd : ringDimension R = 2)
    (hs : SurfacePresentation (Spec R)) (hr : NormalModificationVanishing (Spec R))
    (ha : Function.Surjective (algebraMap S R)) {N d : ℕ} (M : ProjectiveComparison S N)
    (hdS : ringKrullDim S = (d : WithBot ℕ∞)) (hle : 2 ≤ d)
    (i : (B R).left ⟶ P M.p) [IsClosedImmersion i]
    (he : i ≫ structuralMap M = (B R).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap S R)))
    (D : (E R).left.Modules)
    (hc : CanonicalIn (inc R ≫ i) (CanonicalTwist M) (N+d-2+1) D) :
    CurveDuality (E R).hom D := by
  obtain ⟨_,_,_,_,hm,_⟩ := RationalBlowup.result R hd hs hr
  have := closedFibre R
  have := SurfaceModels.noetherian (SurfaceModels.transfer _ hm.1 hs)
  have := LocallyOfFiniteType.isLocallyNoetherian (inc R)
  have h : ScalarStalks D := hc.stalkEnd
  have := homothetyIso D hc.2.1 h
  exact ⟨fibreTrace M d hdS hle ha i he D hc.2.2.1, lineBiduality D hc.2.1 h,
    fun L _ => ⟨twistedEndIso D L⟩, globalScalars _ (residueConstants R hd hs hr) D⟩
end GeoVolumeTwo.ExceptionalDual
namespace GeoVolumeTwo.ExceptionalDual
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{u}}

open CategoryTheory.Limits HomologicalComplex
section Resolution
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

def initialHomology {W : C} (I : InjectiveResolution W) (H : C ⥤ C) [H.Additive]
    [PreservesFiniteLimits H] :
    H.obj W ≅ ((H.mapHomologicalComplex _).obj I.cocomplex).homology 0 :=
  asIso (I.toRightDerivedZero' H) ≪≫ CochainComplex.isoHomologyπ₀ _

lemma initialNatural {W : C} (I : InjectiveResolution W) {G H : C ⥤ C}
    [G.Additive] [H.Additive] [PreservesFiniteLimits G] [PreservesFiniteLimits H] (b : G ⟶ H) :
    b.app W ≫ (initialHomology I H).hom = (initialHomology I G).hom ≫
      homologyMap ((NatTrans.mapHomologicalComplex b _).app I.cocomplex) 0 := by
  let g := (NatTrans.mapHomologicalComplex b _).app I.cocomplex
  have he : b.app W ≫ I.toRightDerivedZero' H =
      I.toRightDerivedZero' G ≫ cyclesMap g 0 := by
    rw [← cancel_mono (iCycles _ _),Category.assoc,Category.assoc,cyclesMap_i,
      InjectiveResolution.toRightDerivedZero'_comp_iCycles,
      InjectiveResolution.toRightDerivedZero'_comp_iCycles_assoc]
    exact (b.naturality _).symm
  simp only [initialHomology,Iso.trans_hom,asIso_hom,← Category.assoc,he]
  rw [Category.assoc,Category.assoc]
  exact congrArg (fun z => I.toRightDerivedZero' G ≫ z) (homologyπ_naturality g 0).symm

lemma firstDerivedCokernel [EnoughInjectives C] (F : C ⥤ D) [F.Additive]
    (P : D ⥤ C) [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    {H : C ⥤ C} [H.Additive] [PreservesFiniteLimits H]
    (a : F ⋙ P ⟶ 𝟭 C) (b : 𝟭 C ⟶ H)
    (h : ∀ J : C, Injective J → ∃ w : a.app J ≫ b.app J = 0,
      (ShortComplex.mk _ _ w).ShortExact) (W : C) :
    Nonempty (cokernel (b.app W) ≅ P.obj ((F.rightDerived 1).obj W)) := by
  let I := injectiveResolution W
  let f := (NatTrans.mapHomologicalComplex a _).app I.cocomplex
  let g := (NatTrans.mapHomologicalComplex b _).app I.cocomplex
  have hz : f ≫ g = 0 := by
    ext n
    exact (h (I.cocomplex.X n) (I.injective n)).choose
  let S := ShortComplex.mk f g hz
  have hs : S.ShortExact := by
    apply shortExact_of_degreewise_shortExact
    intro n
    exact (h (I.cocomplex.X n) (I.injective n)).choose_spec
  have he := hs.homology_exact₃ 0 1 rfl
  have ht := hs.homology_exact₁ 0 1 rfl
  have hzero : IsZero (S.X₂.homology 1) :=
    (exactAt_iff_isZero_homology _ _).mp (I.cocomplex_exactAt_succ 0)
  have hd : Epi (hs.δ 0 1 rfl) := ht.epi_f (hzero.eq_of_tgt _ _)
  let e : cokernel (homologyMap g 0) ≅ S.X₁.homology 1 :=
    (cokernelIsCokernel _).coconePointUniqueUpToIso he.gIsCokernel
  exact ⟨cokernel.mapIso _ _ (initialHomology I (𝟭 C)) (initialHomology I H) (initialNatural I b) ≪≫
    e ≪≫ (((F.mapHomologicalComplex _).obj I.cocomplex).sc 1).mapHomologyIso P ≪≫
      P.mapIso (I.isoRightDerivedObj F 1).symm⟩
end Resolution

open SchemeFoundations.LineBundleSpecs
open SchemeFoundations.FiniteLocallyFreeDualTensorSpecs
open SchemeFoundations.FiniteLocallyFreeDualTensor (mapInternalHom_section internalHom_exact)
open SchemeFoundations.DerivedSheafHom.Cochains (extendLocalMap localMapEquiv)
open private globalHomEquiv from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ClosedImmersionAnnihilatorAdjunction
open private homOn_ext homPresheafIso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open Specs.SchemeFoundations.ClosedImmersionAnnihilatorAdjunction (ClosedAdjunction Annihilated)
open Specs.SchemeFoundations.ExceptionalPointConormal (idealPresheaf)
open Specs.SchemeFoundations.ClosedSubschemes (idealSections)
open private structureMap_kernel from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ClosedSubschemes
open SchemeFoundations.DerivedSchemeSections (sections)
open RationalSections (modI)
variable {Y : Scheme.{u}}

def equationOn {I : X.Modules} (u : I ⟶ unit X) (U : X.Opens) : HomOn I (unit X) U :=
  HomOn.restrict U.leTop (globalHomEquiv I (unit X) u)

def multiplyPre {I : X.Modules} (u : I ⟶ unit X) (W : X.Modules) :
    W.val ⟶ homPresheaf I W where
  app U := ModuleCat.ofHom (X := W.val.obj U) (Y := (homPresheaf I W).obj U)
    { toFun := fun w => frameHom (equationOn u U.unop) w
      map_add' := fun s t => homOn_ext fun V a => by
        change (show Γ(X,V.left) from u.app V.left a) • W.presheaf.map V.hom.op (s + t) = _
        rw [map_add,smul_add]
        rfl
      map_smul' := fun r s => homOn_ext fun V a => by
        change (show Γ(X,V.left) from u.app V.left a) • W.presheaf.map V.hom.op (r • s) = _
        rw [W.map_smul,smul_comm]
        rfl }
  naturality {U V} j := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    apply homOn_ext
    intro T a
    let r : Γ(X,T.left) := u.app T.left a
    change r • restrictSection T.hom (restrictSection j.unop s) =
      r • restrictSection (T.hom ≫ j.unop) s
    rw [resComp]

def multiplyByIdeal {I : X.Modules} (u : I ⟶ unit X) : 𝟭 X.Modules ⟶ internalHomFunctor I where
  app W := ⟨multiplyPre u W ≫ (homPresheafIso I W).hom⟩
  naturality {W T} g := by
    apply Scheme.Modules.hom_ext
    intro U
    apply AddCommGrpCat.ext
    intro s
    change packHom I T U (frameHom (equationOn u U) (g.app U s)) =
      (mapInternalHom (𝟙 I) g).app U ((homToSheaf _ _).app _ (frameHom (equationOn u U) s))
    rw [mapInternalHom_section]
    apply congrArg (packHom I T U)
    apply homOn_ext
    intro V a
    let r : Γ(X,V.left) := u.app V.left a
    change r • restrictSection V.hom (g.app U s) = g.app V.left (r • restrictSection V.hom s)
    rw [g.app_smul]
    exact congrArg (fun x : Γ(T,V.left) => r • x)
      (PresheafOfModules.naturality_apply g.val V.hom.op s).symm

lemma multiplyEpi {I W : X.Modules} (u : I ⟶ unit X) [Mono u] [Injective W] :
    Epi ((multiplyByIdeal u).app W) := by
  apply (SheafOfModules.forget _).epi_of_epi_map
  apply PresheafOfModules.epi_of_surjective
  intro U a
  obtain ⟨v,rfl⟩ := (packHom I W U.unop).surjective a
  obtain ⟨g,hg⟩ := extendLocalMap I W U.unop (localMapEquiv _ _ _ v)
  obtain ⟨l,hl⟩ := Injective.factors g u
  refine ⟨l.app U.unop (1 : Γ(X,U.unop)),?_⟩
  change packHom I W U.unop (frameHom _ _) = packHom I W U.unop v
  apply congrArg
  apply homOn_ext
  intro V t
  have hv : g.app V.left t = v.val.apply V t :=
    congrArg (fun f : I.over U.unop ⟶ W.over U.unop => f.val.app (.op V) t) hg
  rw [← hv,← hl,Scheme.Modules.Hom.comp_app,ConcreteCategory.comp_apply]
  let r : Γ(X,V.left) := u.app V.left t
  change r • W.presheaf.map V.hom.op (l.app U.unop (1 : Γ(X,U.unop))) = l.app V.left r
  have he : W.presheaf.map V.hom.op (l.app U.unop (1 : Γ(X,U.unop))) =
      l.app V.left (X.presheaf.map V.hom.op 1) :=
    (PresheafOfModules.naturality_apply l.val V.hom.op (1 : Γ(X,U.unop))).symm
  rw [he,map_one,← l.app_smul]
  change l.app V.left (show Γ(X,V.left) from r * 1) = _
  rw [mul_one]

variable [IsLocallyNoetherian X] (i : Y ⟶ X) [IsClosedImmersion i]

def idealEmbedding : modI i.ker ⟶ unit X := ⟨(idealPresheaf i.ker).ι⟩

instance : Mono (idealEmbedding i) := by
  apply (SheafOfModules.forget _).mono_of_mono_map
  exact inferInstanceAs (Mono (idealPresheaf i.ker).ι)

lemma zeroMultiply {W : X.Modules} {U : X.Opens} (s : Γ(W,U)) :
    ((multiplyByIdeal (idealEmbedding i)).app W).app U s = 0 ↔ Annihilated i s := by
  change packHom _ _ U (frameHom (equationOn (idealEmbedding i) U) s) = 0 ↔ _
  rw [map_eq_zero_iff _ (packHom _ _ U).injective]
  constructor
  · intro h V j a
    let t : idealSections i.ker V := ⟨a.val,(structureMap_kernel i V).le a.property⟩
    exact congrArg (fun f : HomOn (modI i.ker) W U => f.val.apply (Over.mk j) t) h
  · intro h
    apply homOn_ext
    intro V a
    let t : idealSections i.ker V.left := a
    exact h V.left V.hom ⟨t.val,(structureMap_kernel i V.left).ge t.property⟩

set_option maxHeartbeats 650000 in
lemma idealExact (J : ClosedAdjunction i) (W : X.Modules) [Injective W] :
    ∃ w : J.adj.counit.app W ≫ (multiplyByIdeal (idealEmbedding i)).app W = 0,
      (ShortComplex.mk _ _ w).ShortExact := by
  let f := J.adj.counit.app W
  let g := (multiplyByIdeal (idealEmbedding i)).app W
  have hz : f ≫ g = 0 := by
    apply Scheme.Modules.hom_ext
    intro U
    apply AddCommGrpCat.ext
    intro s
    exact (zeroMultiply i (W := W) (U := U) (f.app U s)).mpr ((J.counitImage W U (f.app U s)).mp ⟨s,rfl⟩)
  refine ⟨hz,ShortComplex.ShortExact.mk' ?_ ?_ (multiplyEpi (W := W) (idealEmbedding i))⟩
  · apply (ShortComplex.exact_iff_epi_kernel_lift _).mpr
    change Epi (kernel.lift g f hz)
    apply (SheafOfModules.forget _).epi_of_epi_map
    apply PresheafOfModules.epi_of_surjective
    intro U t
    have ht : g.app U.unop ((kernel.ι g).app U.unop t) = 0 :=
      congrArg (fun k => Scheme.Modules.Hom.app k U.unop t) (kernel.condition g)
    obtain ⟨s,hs⟩ := (J.counitImage W U.unop _).mpr ((zeroMultiply i (W := W) (U := U.unop) ((kernel.ι g).app U.unop t)).mp ht)
    refine ⟨s,?_⟩
    apply (ModuleCat.mono_iff_injective ((sections U.unop).map (kernel.ι g))).mp (by infer_instance)
    exact (congrArg (fun k => Scheme.Modules.Hom.app k U.unop s)
      (kernel.lift_ι g f hz)).trans hs
  · apply (SheafOfModules.forget _).mono_of_mono_map
    apply PresheafOfModules.mono_of_injective
    exact fun U => J.counitInjective W U.unop

open SchemeFoundations.RegularEmbeddingDualizingSheaf (isFiniteLocallyFree_of_isLineBundle)

theorem cartierCokernel (W : X.Modules) (D : Y.Modules)
    (hI : IsLineBundle (modI i.ker)) (h : ExtIn i W 1 D) :
    Nonempty (cokernel ((multiplyByIdeal (idealEmbedding i)).app W) ≅
      (Scheme.Modules.pushforward i).obj D) := by
  obtain ⟨J,⟨e⟩,_⟩ := h
  let := J.exactPush
  let := J.additiveRight
  obtain ⟨hadd,hlim,_⟩ := internalHom_exact _ (isFiniteLocallyFree_of_isLineBundle hI)
  obtain ⟨d⟩ := firstDerivedCokernel J.right (Scheme.Modules.pushforward i)
    J.adj.counit (multiplyByIdeal (idealEmbedding i)) (fun T hT => idealExact i J T) W
  exact ⟨d ≪≫ (Scheme.Modules.pushforward i).mapIso e⟩

open SchemeFoundations.LineBundles (pullbackTensorHom pullbackSection tensorMap tensorMap_section
  tensorUnitLeft tensorIso pullbackUnitIso pullbackTensorHom_section tensorSymmetry)
open private pullbackTensor_hom_ext pullbackSection_map pullbackUnitIso_section tensorUnitLeft_section
  pullbackTensorHom_naturality pullbackTensorHom_of_openImmersion pullbackTensorHom_comp
  isIso_app_of_restrictIso isIso_of_locally_app from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

section PullTensor
omit [IsLocallyNoetherian X]
lemma tensorPullUnit (p : Y ⟶ X) (W : X.Modules) :
    IsIso (pullbackTensorHom p (unit X) W) := by
  let Q := (Scheme.Modules.pullback p).obj W
  let e := tensorIso (pullbackUnitIso p) (Iso.refl Q) ≪≫ tensorUnitLeft Q
  rw [← isIso_comp_right_iff _ e.hom]
  have he : pullbackTensorHom p (unit X) W ≫ e.hom =
      (Scheme.Modules.pullback p).map (tensorUnitLeft W).hom := by
    apply pullbackTensor_hom_ext p
    intro U r w
    change (tensorUnitLeft Q).hom.app (p ⁻¹ᵁ U)
      ((tensorMap (pullbackUnitIso p).hom (𝟙 Q)).app (p ⁻¹ᵁ U)
        ((pullbackTensorHom p (unit X) W).app (p ⁻¹ᵁ U)
          (pullbackSection p (tensorSection (unit X) W U r w)))) = _
    rw [pullbackTensorHom_section, tensorMap_section, tensorUnitLeft_section,
      pullbackUnitIso_section, pullbackSection_map, tensorUnitLeft_section]
    exact (((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app W).app_smul
      (show Γ(X,U) from r) w).symm
  rw [he]
  infer_instance

lemma tensorPullFrame (p : Y ⟶ X) {M : X.Modules} (e : M ≅ unit X) (N : X.Modules) :
    IsIso (pullbackTensorHom p M N) := by
  have := tensorPullUnit p N
  let F := Scheme.Modules.pullback p
  let a := tensorIso e (Iso.refl N)
  let b := tensorIso (F.mapIso e) (F.mapIso (Iso.refl N))
  have he : F.map a.hom ≫ pullbackTensorHom p (unit X) N =
      pullbackTensorHom p M N ≫ b.hom := pullbackTensorHom_naturality p e.hom (𝟙 N)
  rw [← isIso_comp_right_iff _ b.hom,← he]
  infer_instance

lemma tensorPullComp {Z : Scheme.{u}} (p : Z ⟶ Y) (q : Y ⟶ X) (M N : X.Modules)
    [IsIso (pullbackTensorHom p ((Scheme.Modules.pullback q).obj M)
      ((Scheme.Modules.pullback q).obj N))] :
    IsIso (pullbackTensorHom (p ≫ q) M N) ↔
      IsIso ((Scheme.Modules.pullback p).map (pullbackTensorHom q M N)) := by
  let e := Scheme.Modules.pullbackComp p q
  have : IsIso (tensorMap (e.hom.app M) (e.hom.app N)) :=
    (tensorIso (e.app M) (e.app N)).isIso_hom
  rw [pullbackTensorHom_comp,isIso_comp_left_iff,← Category.assoc,
    isIso_comp_right_iff,isIso_comp_right_iff]

lemma tensorPullLine (p : Y ⟶ X) {M : X.Modules} (hM : IsLineBundle M) (N : X.Modules) :
    IsIso (pullbackTensorHom p M N) := by
  apply isIso_of_locally_app
  intro y
  obtain ⟨U,hy,⟨e⟩⟩ := hM (p y)
  let v := (p ⁻¹ᵁ U).ι
  let g := p ∣_ U
  have := pullbackTensorHom_of_openImmersion U.ι M N
  have := tensorPullFrame g ((Scheme.Modules.restrictFunctorIsoPullback U.ι).symm.app M ≪≫ e)
    ((Scheme.Modules.pullback U.ι).obj N)
  have h := (tensorPullComp g U.ι M N).mpr (by infer_instance)
  have hv := pullbackTensorHom_of_openImmersion v ((Scheme.Modules.pullback p).obj M)
    ((Scheme.Modules.pullback p).obj N)
  have ht := (tensorPullComp v p M N).mp (by unfold v; rw [← morphismRestrict_ι]; exact h)
  have hh : IsIso ((Scheme.Modules.restrictFunctor v).map (pullbackTensorHom p M N)) := by
    let α := (Scheme.Modules.restrictFunctorIsoPullback v).hom
    rw [← isIso_comp_right_iff _ (α.app _), α.naturality]
    infer_instance
  exact ⟨p ⁻¹ᵁ U,hy,fun _ hV => isIso_app_of_restrictIso _ hV hh⟩
end PullTensor

open private closed_pushforward_annihilated closed_counit_isIso coherent_isQuasicoherent
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules
open private pullbackDualLine from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothCenterExceptionalDivisor

omit [IsLocallyNoetherian X] in
lemma frameMultiply {I W : X.Modules} (u : I ⟶ unit X) {U : X.Opens}
    {s : Γ(I,U)} {a : HomOn I (unit X) U} (h : FrameOn I U s a) (w : Γ(W,U)) :
    ((multiplyByIdeal u).app W).app U w =
      (show Γ(X,U) from u.app U s) • packHom I W U (frameHom a w) := by
  change packHom I W U (frameHom (equationOn u U) w) = _
  rw [← map_smul]
  apply congrArg
  apply homOn_ext
  intro V t
  let r : Γ(X,V.left) := a.val.apply V t
  let b : Γ(X,V.left) := X.presheaf.map V.hom.op (u.app U s)
  have he : (show Γ(X,V.left) from u.app V.left t) = r * b := by
    rw [← (h V).2 t, u.app_smul]
    have hv : u.app V.left (restrictSection V.hom s) = b :=
      PresheafOfModules.naturality_apply u.val V.hom.op s
    rw [hv]
    rfl
  change (show Γ(X,V.left) from u.app V.left t) • restrictSection V.hom w =
    b • r • restrictSection V.hom w
  rw [he,mul_comm,mul_smul]

lemma pullMultiplyZero (hI : IsLineBundle (modI i.ker)) (W : X.Modules) :
    (Scheme.Modules.pullback i).map ((multiplyByIdeal (idealEmbedding i)).app W) = 0 := by
  let A := Scheme.Modules.pullbackPushforwardAdjunction i
  let T := internalHom (modI i.ker) W
  apply (A.homEquiv _ _).injective
  rw [A.homAddEquiv_zero,Adjunction.homEquiv_unit,A.unit_naturality]
  apply RationalSections.localExt
  intro U x hx
  obtain ⟨V,hv,s,a,h⟩ := existsFrame hI x
  obtain ⟨D,hD,hxD,hd⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp
    X.isBasis_affineOpens (show x ∈ U ⊓ V from ⟨hx,hv⟩)
  let j : D ⟶ V := homOfLE (hd.trans inf_le_right)
  refine ⟨⟨D,hD⟩,hd.trans inf_le_left,hxD,?_⟩
  intro z
  let b : idealSections i.ker D := restrictSection j s
  change (A.unit.app T).app D (((multiplyByIdeal (idealEmbedding i)).app W).app D z) = 0
  rw [frameMultiply (idealEmbedding i) (restrictFrame h j),Scheme.Modules.Hom.app_smul]
  exact closed_pushforward_annihilated i ((Scheme.Modules.pullback i).obj T) D b.val b.property _

open SchemeFoundations.FiniteLocallyFreeDualTensor (dualTensorIso)
open Specs.SchemeFoundations.SmoothCenterBlowupCharts (idealModule)
open SchemeFoundations.LineBundles (dualIsLineBundle internalHomIso)

theorem cartierFormula (W : X.Modules) (D : Y.Modules) (hD : IsCoherent D)
    (hI : IsLineBundle (idealModule i.ker)) (h : ExtIn i W 1 D) :
    Nonempty (D ≅ tensor ((Scheme.Modules.pullback i).obj W)
      (dual ((Scheme.Modules.pullback i).obj (idealModule i.ker)))) := by
  let I := modI i.ker
  obtain ⟨a⟩ := RationalSections.isoI i.ker
  have hL : IsLineBundle I := by
    intro x
    obtain ⟨U,hx,⟨d⟩⟩ := hI x
    exact ⟨U,hx,⟨(Scheme.Modules.restrictFunctor U.ι).mapIso a.symm ≪≫ d⟩⟩
  have := coherent_isQuasicoherent hD
  let A := Scheme.Modules.pullbackPushforwardAdjunction i
  have hc := closed_counit_isIso i D
  let F := Scheme.Modules.pullback i
  obtain ⟨e⟩ := cartierCokernel i W D hL h
  let b := (multiplyByIdeal (idealEmbedding i)).app W
  have hz := pullMultiplyZero i hL W
  let q : D ≅ F.obj (internalHom I W) :=
    (asIso (A.counit.app D)).symm ≪≫ F.mapIso e.symm ≪≫
      PreservesCokernel.iso F b ≪≫ cokernelIsoOfEq hz ≪≫ cokernelZeroIsoTarget
  let d := dualTensorIso I W (isFiniteLocallyFree_of_isLineBundle hL)
  have := tensorPullLine i (dualIsLineBundle X I hL) W
  obtain ⟨v⟩ := pullbackDualLine i I hL
  exact ⟨q ≪≫ F.mapIso d.symm ≪≫ asIso (pullbackTensorHom i (dual I) W) ≪≫
    tensorSymmetry _ _ ≪≫ tensorIso (Iso.refl _) (v ≪≫
      internalHomIso (F.mapIso a.symm) (Iso.refl _))⟩
open Specs.SchemeFoundations.ProjectiveTwistCohomology (ProjectiveComparison)
open Specs.SchemeFoundations.ProjectiveTwistSheaves (P)
open Specs.SchemeFoundations.AmbientProjectiveTraceDuality (CanonicalTwist structuralMap)
open AdvCommAlg.Gorenstein.CanonicalQuotient (omega)

theorem exceptionalDuality {A S : CommRingCat.{u}} [IsRegularLocalRing S] [Algebra S A]
    [IsNoetherianRing A] [IsLocalRing A] [IsDomain A]
    [IsIntegrallyClosed A] [IsAlgClosed (ResidueField A)] (hd : ringDimension A = 2)
    (hs : SurfacePresentation (Spec A)) (hr : NormalModificationVanishing (Spec A))
    (ha : Function.Surjective (algebraMap S A)) {N d : ℕ} (M : ProjectiveComparison S N)
    (hdS : ringKrullDim S = (d : WithBot ℕ∞)) (hle : 2 ≤ d)
    (i : (B A).left ⟶ P M.p) [IsClosedImmersion i]
    (he : i ≫ structuralMap M = (B A).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap S A)))
    (hreg : RegularAmbient i (N+d-2))
    (hb : StalkCalculation i (CanonicalTwist M))
    (hf : StalkCalculation (inc A ≫ i) (CanonicalTwist M)) :
    ∃ (W : (B A).left.Modules) (D : (E A).left.Modules),
      CanonicalIn i (CanonicalTwist M) (N+d-2) W ∧
      CanonicalIn (inc A ≫ i) (CanonicalTwist M) (N+d-2+1) D ∧
      Comparison A ((associatedSheaf A).obj (omega S A d 2)) W ∧
      IsClosedImmersion (inc A) ∧ ExtIn (inc A) W 1 D ∧ IsLineBundle (L A) ∧
      Nonempty (D ≅ tensor ((modulePullback (inc A)).obj W) (dual (L A))) ∧
      CurveDuality (E A).hom D := by
  obtain ⟨W,D,hW,hD,hc,hx,_⟩ := dualityFromStalks M hd hs hr ha d hdS hle i he hreg hb hf
  obtain ⟨_,_,_,_,hm,_⟩ := RationalBlowup.result A hd hs hr
  have := SurfaceModels.noetherian (SurfaceModels.transfer _ hm.1 hs)
  have := closedFibre A
  refine ⟨W,D,hW,hD,hc,this,hx,line A,?_,fibreDuality hd hs hr ha M hdS hle i he D hD⟩
  have hi := exceptionalLine A
  rw [← fibreIdeal] at hi
  have eq := cartierFormula (inc A) W D hD.2.1 hi hx
  rw [fibreIdeal] at eq
  exact eq

end GeoVolumeTwo.ExceptionalDual
namespace GeoVolumeTwo.ExceptionalDual
variable {X : Scheme.{u}}
set_option backward.isDefEq.respectTransparency false
open SchemeFoundations.LineBundleSpecs (StalkRing)
open private polynomial_height_step from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineDimensionHeight
open AdvCommAlg.CohenMacaulay
open IsLocalRing

section Heights
variable {R T K : Type u} [CommRing R] [CommRing T] [Field K]

def Fractions (f : R →+* K) : Prop := ∀ x : K, ∃ a b : R, f b ≠ 0 ∧ x * f b = f a

lemma Fractions.extend {f : R →+* K} (h : Fractions f) (g : T →+* K) (j : R →+* T)
    (e : ∀ a, g (j a) = f a) : Fractions g := by
  intro x
  obtain ⟨a,b,hb,he⟩ := h x
  exact ⟨j a,j b,by rw [e]; exact hb,by rw [e,e]; exact he⟩

lemma heightStep [IsNoetherianRing R] (g : Polynomial R →+* K)
    (h : Fractions (g.comp Polynomial.C)) :
    (RingHom.ker g).height = (RingHom.ker (g.comp Polynomial.C)).height + 1 := by
  let p := RingHom.ker (g.comp Polynomial.C)
  have : p.IsPrime := RingHom.ker_isPrime _
  have : (RingHom.ker g).IsPrime := RingHom.ker_isPrime _
  have : (RingHom.ker g).LiesOver p := ⟨rfl⟩
  rw [polynomial_height_step _ p, ite_eq_right]
  intro he
  obtain ⟨a,b,hb,hab⟩ := h (g Polynomial.X)
  let q := Polynomial.X * Polynomial.C b - Polynomial.C a
  have hq : q ∈ RingHom.ker g := by
    rw [RingHom.mem_ker]
    unfold q
    rw [map_sub,map_mul,sub_eq_zero]
    exact hab
  rw [he] at hq
  have ht := (Ideal.mem_map_C_iff.mp hq) 1
  simp [q,Polynomial.coeff_C] at ht
  exact hb ht

lemma polynomialHeight [IsNoetherianRing R] (n : ℕ) (g : MvPolynomial (Fin n) R →+* K)
    (h : Fractions (g.comp MvPolynomial.C)) :
    (RingHom.ker g).height = (RingHom.ker (g.comp MvPolynomial.C)).height + n := by
  induction n with
  | zero =>
    let e := (MvPolynomial.isEmptyAlgEquiv R (Fin 0)).symm
    rw [Nat.cast_zero,add_zero]
    have he : g.comp MvPolynomial.C = g.comp e.toRingEquiv.toRingHom := by
      ext x
      exact congrArg g (e.commutes x).symm
    rw [he]
    exact (e.toRingEquiv.height_comap (RingHom.ker g)).symm
  | succ n ih =>
    let e := (MvPolynomial.finSuccEquiv R n).symm
    let f := g.comp e.toRingEquiv.toRingHom
    have he : (f.comp Polynomial.C).comp MvPolynomial.C = g.comp MvPolynomial.C := by
      ext x
      exact congrArg g (e.commutes x)
    have ht : Fractions (f.comp Polynomial.C) :=
      h.extend _ MvPolynomial.C (fun x => DFunLike.congr_fun he x)
    have hp : (RingHom.ker g).height = (RingHom.ker f).height :=
      (e.toRingEquiv.height_comap (RingHom.ker g)).symm
    rw [hp,heightStep f ht,ih _ (he.symm ▸ h),he,Nat.cast_succ,add_assoc]

lemma surjDimension [IsRegularLocalRing R] [IsDomain T] (f : R →+* T)
    (hf : Function.Surjective f) :
    ringKrullDim R = ringKrullDim T + ((RingHom.ker f).height : WithBot ℕ∞) := by
  have h := prime_height_add_quotient_dimension
    (cohenMacaulayRing_of_localCohenMacaulay_self (regularLocal_cohenMacaulay R))
      ⟨RingHom.ker f,RingHom.ker_isPrime _⟩
  let e := RingHom.quotientKerEquivOfSurjective hf
  rw [← ringKrullDim_eq_of_ringEquiv e,add_comm]
  exact h.symm
end Heights

variable {Y : Scheme.{u}}
lemma chartKernel [IsIntegral X] (i : X ⟶ Y) (x : X) (U : Y.affineOpens) (hx : i x ∈ U.val) :
    (RingHom.ker (i.stalkMap x).hom).height = (RingHom.ker (i.app U.val).hom).height := by
  let z : U.val := ⟨i x,hx⟩
  let := Y.presheaf.algebra_section_stalk z
  have := U.property.isLocalization_stalk z
  rw [← IsLocalization.height_under (U.property.primeIdealOf z).asIdeal.primeCompl]
  congr 1
  ext t
  change (Y.presheaf.germ U.val (i x) hx ≫ i.stalkMap x) t = 0 ↔ i.app U.val t = 0
  rw [Scheme.Hom.germ_stalkMap,ConcreteCategory.comp_apply]
  have : Nonempty (i ⁻¹ᵁ U.val : X.Opens) := ⟨⟨x,hx⟩⟩
  exact map_eq_zero_iff _ (germ_injective_of_isIntegral X _ hx)

lemma genericDimension [IsIntegral X] (i : X ⟶ Y) [IsClosedImmersion i] (x : X)
    [IsRegularLocalRing (StalkRing (i x))] :
    ringKrullDim (StalkRing (i x)) = ringKrullDim (StalkRing x) +
      ringKrullDim (StalkRing (i (genericPoint X))) := by
  obtain ⟨U,hU,hx,_⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp
    Y.isBasis_affineOpens (show i x ∈ (⊤ : Y.Opens) from trivial)
  have : Nonempty (i ⁻¹ᵁ U : X.Opens) := ⟨⟨x,hx⟩⟩
  have hg : i (genericPoint X) ∈ U :=
    ((genericPoint_spec X).mem_open_set_iff (i ⁻¹ᵁ U).isOpen).mpr
      (by simpa using (inferInstance : Nonempty (i ⁻¹ᵁ U : X.Opens)))
  have ht := surjDimension (i.stalkMap x).hom (i.stalkMap_surjective x)
  have he := (chartKernel i x ⟨U,hU⟩ hx).trans (chartKernel i _ ⟨U,hU⟩ hg).symm
  rw [he] at ht
  have hk : RingHom.ker (i.stalkMap (genericPoint X)).hom =
      maximalIdeal (StalkRing (i (genericPoint X))) := by
    have hm := IsLocalRing.maximalIdeal_comap (i.stalkMap (genericPoint X)).hom
    rw [show maximalIdeal (StalkRing (genericPoint X)) = ⊥ from
      IsLocalRing.maximalIdeal_eq_bot (R := X.functionField)] at hm
    exact hm
  rw [hk,maximalIdeal_height_eq_ringKrullDim] at ht
  exact ht

open Specs.SchemeFoundations.ProjectiveTwistSheaves (P Model model_eq)
open Specs.SchemeFoundations.ProjectiveTwistCohomology (ProjectiveComparison)
open Specs.SchemeFoundations.AmbientProjectiveTraceDuality (structuralMap)
open Specs.SchemeFoundations.RelativeProjectiveSpace (projectiveSpace CoordinateIndices affineSpace)
open SchemeFoundations.RelativeProjectiveSpace (standardCharts affineSpecialization)

abbrev polynomialRing (S : CommRingCat.{u}) (n : ℕ) := CommRingCat.of (MvPolynomial (Fin n) S)
abbrev polynomialMap (S : CommRingCat.{u}) (n : ℕ) : S ⟶ polynomialRing S n :=
  CommRingCat.ofHom MvPolynomial.C

lemma polynomialOpen (S : CommRingCat.{u}) (n : ℕ) (x : (Specs.SchemeFoundations.RelativeProjectiveSpace.projectiveSpace (Spec S) n).left) :
    ∃ j : Spec (polynomialRing S n) ⟶ (Specs.SchemeFoundations.RelativeProjectiveSpace.projectiveSpace (Spec S) n).left,
      IsOpenImmersion j ∧ x ∈ Set.range j ∧
        j ≫ (Specs.SchemeFoundations.RelativeProjectiveSpace.projectiveSpace (Spec S) n).hom = Spec.map (polynomialMap S n) := by
  obtain ⟨C⟩ := standardCharts (Spec S) n
  obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (show x ∈ iSup C.opens from C.cover.symm ▸ (show x ∈ (⊤ : (Specs.SchemeFoundations.RelativeProjectiveSpace.projectiveSpace (Spec S) n).left.Opens) from trivial))
  let ι := ULift.{u} (CoordinateIndices i)
  obtain ⟨e⟩ := affineSpecialization S ι
  let g : (C.opens i).toScheme ≅ Spec (CommRingCat.of (MvPolynomial ι S)) :=
    C.affineIso i ≪≫ (Over.forget _).mapIso e
  have hg : g.hom ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.C : S →+* MvPolynomial ι S)) =
      (C.opens i).ι ≫ (Specs.SchemeFoundations.RelativeProjectiveSpace.projectiveSpace (Spec S) n).hom := by
    change ((C.affineIso i).hom ≫ e.hom.left) ≫ _ = _
    rw [Category.assoc]
    exact (congrArg ((C.affineIso i).hom ≫ ·) (Over.w e.hom)).trans (C.over i)
  let t : ι ≃ Fin n := Fintype.equivOfCardEq (by simp [ι,CoordinateIndices])
  let r := MvPolynomial.renameEquiv S t
  let k : CommRingCat.of (MvPolynomial ι S) ≅ polynomialRing S n :=
    r.toRingEquiv.toCommRingCatIso
  let b := asIso (Spec.map k.hom) ≪≫ g.symm
  refine ⟨b.hom ≫ (C.opens i).ι,inferInstance,?_,?_⟩
  · refine ⟨b.inv ⟨x,hi⟩,?_⟩
    rw [Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply b.inv b.hom,b.inv_hom_id]
    rfl
  · rw [Category.assoc,← hg]
    change (Spec.map k.hom ≫ g.inv) ≫ g.hom ≫ _ = _
    rw [Category.assoc,Iso.inv_hom_id_assoc,← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    exact r.commutes z

variable {S : CommRingCat.{u}} {n : ℕ}
lemma modelOpen (M : ProjectiveComparison S n) (x : P M.p) :
    ∃ j : Spec (polynomialRing S n) ⟶ P M.p, IsOpenImmersion j ∧ x ∈ Set.range j ∧
      j ≫ structuralMap M = Spec.map (polynomialMap S n) := by
  have h := polynomialOpen S n
  rw [model_eq S n M.p] at h
  exact h x

open AdvCommAlg CommutativeAlgebraNotes
lemma modelRegular [IsRegularLocalRing S] (M : ProjectiveComparison S n) (x : P M.p) :
    IsRegularLocalRing (StalkRing x) := by
  obtain ⟨j,hj,⟨p,rfl⟩,_⟩ := modelOpen M x
  have h : IsRegularLocalRing (Localization.AtPrime p.asIdeal) :=
    Excellence.regularRing_mvPolynomial S (Fin n) (regularLocal_localization_atPrime S) p.asIdeal
  exact IsRegularLocalRing.of_ringEquiv ((asIso (j.stalkMap p) ≪≫
    Spec.stalkIso (polynomialRing S n) p).symm.commRingCatIsoToRingEquiv)

open private genericIso from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ExceptionalSet
open private map_genericPoint from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RegularSurfaceBirationalIsomorphismLocus
open scoped nonZeroDivisors

abbrev baseGerm (A : CommRingCat.{u}) (y : Spec A) : A ⟶ (Spec A).presheaf.stalk y := StructureSheaf.toStalk A y

lemma affineGeneric (A : CommRingCat.{u}) [IsDomain A] (y : Spec A)
    (hy : y = genericPoint (Spec A)) :
    Function.Injective (baseGerm A y) ∧
    ∀ x : (Spec A).presheaf.stalk y, ∃ a b : A,
      baseGerm A y b ≠ 0 ∧
        x * baseGerm A y b = baseGerm A y a := by
  subst y
  refine ⟨IsFractionRing.injective A (Spec A).functionField,?_⟩
  intro x
  obtain ⟨⟨a,b⟩,he⟩ := IsLocalization.surj A⁰ (show (Spec A).functionField from x)
  exact ⟨a,b.val,(map_ne_zero_iff _ (IsFractionRing.injective A (Spec A).functionField)).mpr
    (mem_nonZeroDivisors_iff_ne_zero.mp b.property),he⟩

lemma genericBase {A : CommRingCat.{u}} [IsDomain A] [IsIntegral X] (p : X ⟶ Spec A)
    (hp : Scheme.BirationalOver p (𝟙 _)) :
    ∃ f : A ⟶ X.presheaf.stalk (genericPoint X), Function.Injective f ∧
      Fractions (show A →+* X.functionField from f.hom) ∧
      Spec.map f = X.fromSpecStalk (genericPoint X) ≫ p := by
  obtain ⟨hdom,hi⟩ := genericIso p hp
  let y := p (genericPoint X)
  let g := p.stalkMap (genericPoint X)
  have hg := ConcreteCategory.bijective_of_isIso g
  obtain ⟨hin,hfrac⟩ := affineGeneric A y (map_genericPoint p)
  refine ⟨baseGerm A y ≫ g,hg.injective.comp hin,?_,?_⟩
  · intro x
    obtain ⟨w,hw⟩ := hg.surjective x
    obtain ⟨a,b,hb,he⟩ := hfrac w
    refine ⟨a,b,(map_ne_zero_iff g.hom hg.injective).mpr hb,?_⟩
    change x * g (baseGerm A y b) = g (baseGerm A y a)
    rw [← hw,← map_mul,he]
  · rw [Spec.map_comp,← Spec.fromSpecStalk_eq']
    exact Scheme.SpecMap_stalkMap_fromSpecStalk p

lemma liftGeneric [IsIntegral X] (M : ProjectiveComparison S n) (i : X ⟶ P M.p) :
    ∃ (j : Spec (polynomialRing S n) ⟶ P M.p) (_ : IsOpenImmersion j)
      (g : polynomialRing S n ⟶ X.presheaf.stalk (genericPoint X)),
      Spec.map g ≫ j = X.fromSpecStalk (genericPoint X) ≫ i ∧
      j ≫ structuralMap M = Spec.map (polynomialMap S n) := by
  obtain ⟨j,hj,hx,he⟩ := modelOpen M (i (genericPoint X))
  let p := X.fromSpecStalk (genericPoint X) ≫ i
  have hs : Set.range p ⊆ Set.range j := by
    rintro _ ⟨z,rfl⟩
    have hz : z = closedPoint (X.presheaf.stalk (genericPoint X)) :=
      by
        apply PrimeSpectrum.ext
        exact (Ideal.eq_bot_of_prime (show Ideal X.functionField from z.asIdeal)).trans
          (maximalIdeal_eq_bot (R := X.functionField)).symm
    unfold p
    rw [hz,Scheme.Hom.comp_apply,Scheme.fromSpecStalk_closedPoint]
    exact hx
  obtain ⟨g,hg⟩ := Spec.map_surjective (IsOpenImmersion.lift j p hs)
  exact ⟨j,hj,g,by rw [hg]; exact IsOpenImmersion.lift_fac j p hs,he⟩

lemma genericHeight [IsIntegral X] {T : CommRingCat.{u}} (j : Spec T ⟶ Y)
    [IsOpenImmersion j] (i : X ⟶ Y) (g : T ⟶ X.presheaf.stalk (genericPoint X))
    (hg : Spec.map g ≫ j = X.fromSpecStalk (genericPoint X) ≫ i) :
    ringKrullDim (StalkRing (i (genericPoint X))) = ((RingHom.ker g.hom).height : WithBot ℕ∞) := by
  let z := closedPoint (X.presheaf.stalk (genericPoint X))
  let p := Spec.map g z
  have he : j p = i (genericPoint X) := by
    change (Spec.map g ≫ j) z = _
    rw [hg,Scheme.Hom.comp_apply]
    exact congrArg i Scheme.fromSpecStalk_closedPoint
  have hp : p.asIdeal = RingHom.ker g.hom := by
    change (maximalIdeal X.functionField).comap g.hom = _
    rw [maximalIdeal_eq_bot]
    rfl
  rw [← he,← hp, ← IsLocalization.AtPrime.ringKrullDim_eq_height p.asIdeal (Localization.AtPrime p.asIdeal)]
  exact ringKrullDim_eq_of_ringEquiv ((asIso (j.stalkMap p) ≪≫ Spec.stalkIso T p).commRingCatIsoToRingEquiv)

open private dimNat from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.CanonicalCM

lemma baseHeight {A : CommRingCat.{u}} [IsDomain A] [IsRegularLocalRing S]
    (φ : S →+* A) (hφ : Function.Surjective φ) {d : ℕ}
    (hd : ringKrullDim S = (d : WithBot ℕ∞)) (hdA : ringDimension A = 2) :
    (RingHom.ker φ).height = (↑(d-2) : ℕ∞) := by
  let p := RingHom.ker φ
  have : p.IsPrime := RingHom.ker_isPrime _
  obtain ⟨a,ha⟩ := dimNat (Localization.AtPrime p)
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height p (Localization.AtPrime p)] at ha
  have ht := surjDimension φ hφ
  unfold ringDimension at hdA
  rw [hd,hdA,ha] at ht
  have he : d = 2 + a := by exact_mod_cast ht
  rw [he,Nat.add_sub_cancel_left]
  exact_mod_cast ha

lemma ambientGeneric [IsIntegral X] [IsRegularLocalRing S] {A : CommRingCat.{u}} [IsDomain A]
    (φ : S →+* A) (hφ : Function.Surjective φ) {d : ℕ}
    (hd : ringKrullDim S = (d : WithBot ℕ∞)) (hdA : ringDimension A = 2) (hle : 2 ≤ d)
    (M : ProjectiveComparison S n) (p : X ⟶ Spec A) (hp : Scheme.BirationalOver p (𝟙 _))
    (i : X ⟶ P M.p) (he : i ≫ structuralMap M = p ≫ Spec.map (CommRingCat.ofHom φ)) :
    ringKrullDim (StalkRing (i (genericPoint X))) = ((n+d-2 : ℕ) : WithBot ℕ∞) := by
  obtain ⟨j,hj,g,hg,hj'⟩ := liftGeneric M i
  obtain ⟨f,hf,hq,hf'⟩ := genericBase p hp
  have eq : polynomialMap S n ≫ g = CommRingCat.ofHom φ ≫ f := by
    rw [← Spec.map_inj,Spec.map_comp,Spec.map_comp,← hj',← Category.assoc,hg,hf',
      Category.assoc,he,Category.assoc]
  let l : MvPolynomial (Fin n) S →+* X.functionField := g.hom
  let k : A →+* X.functionField := f.hom
  have eq' : l.comp MvPolynomial.C = k.comp φ := congrArg CommRingCat.Hom.hom eq
  have hfr : Fractions (l.comp MvPolynomial.C) := by
    rw [eq']
    intro x
    obtain ⟨a,b,hb,hab⟩ := hq x
    obtain ⟨s,rfl⟩ := hφ a
    obtain ⟨t,rfl⟩ := hφ b
    exact ⟨s,t,hb,hab⟩
  have hk : RingHom.ker (k.comp φ) = RingHom.ker φ := by
    ext z
    exact map_eq_zero_iff k hf
  have hh := polynomialHeight n l hfr
  rw [eq',hk,baseHeight φ hφ hd hdA] at hh
  rw [genericHeight j i g hg]
  change ((RingHom.ker l).height : WithBot ℕ∞) = _
  rw [hh,show n+d-2 = d-2+n by omega,Nat.cast_add]
  norm_cast

lemma projectiveCodimension [IsIntegral X] [IsRegularLocalRing S] {A : CommRingCat.{u}} [IsDomain A]
    (φ : S →+* A) (hφ : Function.Surjective φ) {d : ℕ}
    (hd : ringKrullDim S = (d : WithBot ℕ∞)) (hdA : ringDimension A = 2) (hle : 2 ≤ d)
    (M : ProjectiveComparison S n) (p : X ⟶ Spec A) (hp : Scheme.BirationalOver p (𝟙 _))
    (i : X ⟶ P M.p) [IsClosedImmersion i]
    (he : i ≫ structuralMap M = p ≫ Spec.map (CommRingCat.ofHom φ)) :
    RegularAmbient i (n+d-2) := by
  intro x
  have hr := modelRegular M (i x)
  exact ⟨hr,(genericDimension i x).trans (congrArg (ringKrullDim (StalkRing x) + ·)
    (ambientGeneric φ hφ hd hdA hle M p hp i he))⟩

/-- Relative canonical sheaves and trace duality on the scheme-theoretic closed fibre. -/
theorem result : Specs.GeoVolumeTwo.ExceptionalDual.result.{u} := by
  intro A _ _ _ _ _ hd hs hr
  obtain ⟨S,hS,alg,ha,d,N,M,i,hdS,hle,he,hi,hfi,_⟩ := ambient A hd hs
  obtain ⟨hB,_,_,_,hm,_⟩ := RationalBlowup.result A hd hs hr
  have hreg := projectiveCodimension (algebraMap S A) ha hdS hd hle M (B A).hom
    hm.1.2.2.2 i he
  obtain ⟨W,D,h⟩ := exceptionalDuality hd hs hr ha M hdS hle i he hreg
    (ClosedProjectiveExt.result S N M (B A).left i)
    (ClosedProjectiveExt.result S N M (E A).left (inc A ≫ i))
  exact ⟨S,hS,alg,ha,d,N,M,i,W,D,hdS,hle,he,h⟩

end GeoVolumeTwo.ExceptionalDual
