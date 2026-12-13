import Mathlib.RingTheory.Smooth.Quotient
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.CurveDegree
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DivFamilies
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ZMT
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RationalEquivalenceByFibres
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierRestrictionStalks
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.FibreEquation
import Mathlib.RingTheory.Localization.LocalizationLocalization
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothDimensionStrata
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MODA03
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.HilbFunctor
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSchemeSections
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperProjectiveSpace
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GeoVolumeTwo.Hilb GeoVolumeTwo.Divisor
open SchemeFoundations.LineBundleSpecs (unit)
open SchemeFoundations.DerivedSchemeSections
universe u
namespace GeoVolumeTwo.MODA03
set_option backward.isDefEq.respectTransparency false

theorem chartPresentation : Specs.GeoVolumeTwo.MODA03.chartPresentation.{u} := by
  intro Y U f
  exact Algebra.FinitePresentation.quotient (Submodule.fg_span_singleton f)

theorem pullbackRank : Specs.GeoVolumeTwo.MODA03.pullbackRank.{u} := by
  intro B X T U I p hf ht hp f
  rw [DivFamilies.inverse_eq_hilb]
  obtain ⟨a, sq⟩ := HilbFunctor.kerSquare I.subschemeι (change X f)
  have s := sq.paste_vert (HilbFunctor.changeSquare X f)
  exact ⟨MorphismProperty.of_isPullback (P := @IsFinite) s hf,
    MorphismProperty.of_isPullback (P := @Flat) s ht,
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) s hp,
    Scheme.Hom.finrank_of_isPullback _ _ _ _ s⟩

open private AlgebraicGeometry.Scheme.Hom.finrank_eq_of_isAffine
  AlgebraicGeometry.IsAffine.finrank from Mathlib.AlgebraicGeometry.Morphisms.FlatRank

lemma rankOverField {K : Type u} [Field K] {Y : Scheme.{u}} (p : Y ⟶ Spec (.of K))
    [IsFinite p] [Flat p] (x : Spec (.of K)) :
    cohomologyDimension (k := K) p (unit Y) 0 = p.finrank x := by
  have : IsAffine Y := isAffine_of_isAffineHom p
  obtain ⟨e, _⟩ := degreeZero.1 (⊤ : Y.Opens)
  let a := (baseScalars p ⊤).mapIso (e.app (unit Y))
  refine a.toLinearEquiv.finrank_eq.trans ?_
  let φ := (Scheme.ΓSpecIso (.of K)).inv ≫ p.appTop
  let := φ.hom.toAlgebra
  let l : ((baseScalars p ⊤).obj ((sections ⊤).obj (unit Y))) ≃ₗ[K] Γ(Y, ⊤) :=
    { Equiv.refl _ with
      map_add' := fun _ _ => rfl
      map_smul' := by
        intro c y
        change (p.appLE ⊤ ⊤ le_top) _ * _ = p.appTop _ * _
        rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
        rfl }
  refine l.finrank_eq.trans ?_
  rw [p.finrank_eq_of_isAffine]
  change _ = p.appTop.hom.finrank _
  refine Eq.trans ?_ (RingHom.finrank_comp_right_of_bijective
    (Scheme.ΓSpecIso (.of K)).inv.hom p.appTop.hom (ConcreteCategory.bijective_of_isIso _)
    p.finite_appTop p.flat_appTop x _ (Subsingleton.elim _ _))
  change _ = (algebraMap K Γ(Y, ⊤)).finrank _
  rw [RingHom.finrank_algebraMap, Module.rankAtStalk_eq_finrank_of_free]
  rfl

theorem fibreDegree : Specs.GeoVolumeTwo.MODA03.fibreDegree.{u} := by
  intro B X T I p hf ht hp K _ _ b f x J
  obtain ⟨hi, hj, _, h⟩ := pullbackRank X I hf ht hp f
  exact (rankOverField (K := K) (J.subschemeι ≫ proj X (Over.mk b)) x).trans (h x)

open SchemeFoundations.RelativeProjectiveSpace in
theorem projectiveLine : Specs.GeoVolumeTwo.MODA03.projectiveLine.{u} := by
  intro S
  refine ⟨SchemeFoundations.ProperProjectiveSpace.isProper S 1, ?_⟩
  obtain ⟨C⟩ := standardCharts S 1
  let c := (projectiveSpace S 1).left.openCoverOfIsOpenCover C.opens C.cover
  refine (IsZariskiLocalAtSource.iff_of_openCover (P := @SmoothOfRelativeDimension 1) c).mpr ?_
  intro i
  change SmoothOfRelativeDimension 1 ((C.opens i).ι ≫ (projectiveSpace S 1).hom)
  obtain ⟨e, he, _⟩ := C.affineCoordinates i
  rw [← C.over i, ← he, MorphismProperty.cancel_left_of_respectsIso
    (P := @SmoothOfRelativeDimension 1), MorphismProperty.cancel_left_of_respectsIso
    (P := @SmoothOfRelativeDimension 1)]
  apply AffineSpace.smoothOfRelativeDimension_of_card_eq
  rw [Nat.card_congr Equiv.ulift, ← Nat.card_congr (coordinateIndicesEquiv i)]
  simp

open TopologicalSpace SchemeFoundations.SmoothDimensionStrata
open SchemeFoundations.Specs.IntegralSchemeDimension
open private regularStalks_of_smooth from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothnessAndGeometricRegularityOverField
open private closedPointDimension smoothOfConstantRank componentOpen disjointComponents rankSpecializes
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothDimensionStrata

lemma dvrOverField {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 p] (x : X) (hx : IsClosed ({x} : Set X)) :
    ∃ _ : IsDomain (X.presheaf.stalk x), IsDiscreteValuationRing (X.presheaf.stalk x) := by
  have := SmoothOfRelativeDimension.smooth 1 p
  have := regularStalks_of_smooth p x
  apply AdvCommAlg.Normality.regularLocal_dimension_one_isDVR
  rw [closedPointDimension p x hx, dimensionRank, rankOfRelativeDimension p 1 x]
  simp

theorem closedPoints : Specs.GeoVolumeTwo.MODA03.closedPoints.{u} := by
  intro B X h T t F x hx
  have : SmoothOfRelativeDimension 1 ((proj X T).fiberToSpecResidueField t) := by
    unfold Scheme.Hom.fiberToSpecResidueField proj
    infer_instance
  exact dvrOverField (k := T.left.residueField t) ((proj X T).fiberToSpecResidueField t) x hx

lemma closedTrdeg {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] (x : X) (hx : IsClosed ({x} : Set X)) :
    letI := residueFieldAlgebra p x
    Algebra.trdeg k (X.residueField x) = 0 := by
  let := residueFieldAlgebra p x
  have := isClosed_singleton_iff_isClosedImmersion.mp hx
  let q := X.fromSpecResidueField x ≫ p
  have : IsFinite q := isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance
  have e : (Scheme.ΓSpecIso (.of k)).inv ≫ q.appTop ≫ (Scheme.ΓSpecIso (X.residueField x)).hom =
      (Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop ≫ X.Γevaluation x := by
    unfold q
    rw [Scheme.Hom.comp_appTop, Scheme.fromSpecResidueField, Scheme.Hom.comp_appTop,
      Scheme.fromSpecStalk_appTop]
    simp [Category.assoc, Scheme.ΓSpecIso_naturality]
    rfl
  have : Module.Finite k (X.residueField x) := by
    change ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop ≫ X.Γevaluation x).hom.Finite
    rw [← e]
    exact (RingHom.Finite.comp (RingHom.Finite.of_surjective (Scheme.ΓSpecIso (X.residueField x)).hom.hom
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (X.residueField x)).hom).2) q.finite_appTop).comp
      (RingHom.Finite.of_surjective _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv).2)
  exact trdeg_eq_zero

theorem fieldCurve : Specs.GeoVolumeTwo.MODA03.fieldCurve.{u} := by
  intro k _ X p hc hs hp
  apply smoothOfConstantRank
  intro x
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  have : IsNoetherian X := { __ := LocallyOfFiniteType.isLocallyNoetherian p }
  have dom (z : X) : IsDomain (X.presheaf.stalk z) := by
    have := regularStalks_of_smooth p z
    exact AdvCommAlg.Normality.regularLocal_isDomain _
  have : IsReduced X := isReduced_of_isReduced_stalk X
  let C := irreducibleComponent x
  have hC : C ∈ irreducibleComponents X := irreducibleComponent_mem_irreducibleComponents x
  let U : X.Opens := ⟨C, componentOpen (disjointComponents dom) hC⟩
  have : IrreducibleSpace U.toScheme := isIrreducible_iff_irreducibleSpace.mp hC.1
  have : IsIntegral U.toScheme := isIntegral_of_irreducibleSpace_of_isReduced _
  let g := U.ι ≫ p
  have : NoetherianSpace U.toScheme := inferInstanceAs (NoetherianSpace (U : Set X))
  have : QuasiCompact g := inferInstance
  have : JacobsonSpace U.toScheme := LocallyOfFiniteType.jacobsonSpace g
  obtain ⟨y, _, hy⟩ := nonempty_inter_closedPoints (Set.univ_nonempty (α := U.toScheme))
    isOpen_univ.isLocallyClosed
  obtain ⟨d, n, r, hd, hn, hr, he⟩ :=
    SchemeFoundations.IntegralSchemeDimension.stalk_dimension k U.toScheme g y
  rw [closedTrdeg g y hy] at hr
  have hr0 : r = 0 := by exact_mod_cast hr.symm
  have hd1 : d = 1 := by
    have h := hd.symm.trans (hc.2.2 C hC)
    exact_mod_cast h
  have hn' : n = dimensionRank g y := by
    exact_mod_cast hn.symm.trans (closedPointDimension g y hy)
  have hgen := hC.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents C hC)
  have hyC : U.ι y ∈ C := y.2
  rw [← rankSpecializes p (hgen.specializes (show x ∈ C from mem_irreducibleComponent)),
    rankSpecializes p (hgen.specializes hyC)]
  exact (rankOpenImmersion U.ι p y).symm.trans (hn'.symm.trans (by omega))

open IsLocalRing TensorProduct
open Specs.GeoVolumeTwo.FibreEquation (conclusion)
open private reg_iff finish from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.FibreEquation

lemma regTransport {A D E : Type u} [CommRing A] [CommRing D] [CommRing E]
    [Algebra A D] [Algebra A E] (e : D ≃ₐ[A] E) (I : Ideal A) (f : D) :
    IsSMulRegular (D ⧸ I.map (algebraMap A D)) f ↔
      IsSMulRegular (E ⧸ I.map (algebraMap A E)) (e f) := by
  have h (x : D) : e x ∈ I.map (algebraMap A E) ↔ x ∈ I.map (algebraMap A D) := by
    rw [← e.toAlgHom.comp_algebraMap, ← Ideal.map_map]
    exact (Ideal.mem_map_of_equiv e.toRingEquiv (e x)).trans (by simp)
  rw [reg_iff, reg_iff, e.surjective.forall]
  simp only [← map_mul, h]

lemma localEquation {k C R E : Type u} [CommRing k] [CommRing C] [CommRing R] [CommRing E]
    [Algebra k C] [Algebra k R] [IsNoetherianRing k] [Algebra.FiniteType k C]
    [Module.Flat k C] [IsLocalRing R] [IsLocalRing E] [Algebra R E]
    [Module.Flat R E] [IsLocalHom (algebraMap R E)]
    [Algebra (R ⊗[k] C) E] [IsScalarTower R (R ⊗[k] C) E]
    (q : Ideal (R ⊗[k] C)) [q.IsPrime] [IsLocalization.AtPrime E q]
    (f : E) (hf : IsSMulRegular (E ⧸ (maximalIdeal R).map (algebraMap R E)) f) :
    conclusion R f := by
  have hq : q.comap (algebraMap R _) = maximalIdeal R := by
    have h : (maximalIdeal E).comap (algebraMap (R ⊗[k] C) E) = q :=
      IsLocalization.AtPrime.under_maximalIdeal E q
    rw [← h, Ideal.comap_comap, ← IsScalarTower.algebraMap_eq, maximalIdeal_comap]
  let e := (IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q) E).restrictScalars R
  obtain ⟨x, rfl⟩ := e.surjective f
  have H := FibreEquation.fixedChart k C R q hq x ((regTransport e _ x).mpr hf)
  exact finish _ fun I => (regTransport e I x).mp (H.2.1 I)

lemma furtherLocalization {B D E : Type u} [CommRing B] [CommRing D] [CommRing E]
    [Algebra B D] [Algebra B E] [Algebra D E] [IsScalarTower B D E] [IsLocalRing E]
    (M : Submonoid B) [IsLocalization M D] (p : Ideal B) [p.IsPrime]
    [IsLocalization.AtPrime E p] :
    IsLocalization.AtPrime E ((maximalIdeal E).comap (algebraMap D E)) := by
  have hle : M ≤ p.primeCompl := by
    intro b hb
    apply (IsLocalization.AtPrime.isUnit_to_map_iff E p b).mp
    rw [IsScalarTower.algebraMap_apply B D E]
    exact (IsLocalization.map_units D (⟨b,hb⟩ : M)).map _
  have := IsLocalization.isLocalization_of_submonoid_le D E M p.primeCompl hle
  apply IsLocalization.of_le (p.primeCompl.map (algebraMap B D))
  · rintro _ ⟨b,hb,rfl⟩
    change algebraMap D E (algebraMap B D b) ∉ maximalIdeal E
    rw [← IsScalarTower.algebraMap_apply]
    exact notMem_maximalIdeal.mpr (IsLocalization.map_units E (⟨b,hb⟩ : p.primeCompl))
  · exact fun _ h => notMem_maximalIdeal.mp h

lemma pushoutLocalization {A B R D : CommRingCat.{u}} [Algebra A R] [Algebra R D]
    (b : A ⟶ B) (g : B ⟶ D) (M : Submonoid A) [IsLocalization M R]
    (s : IsPushout (CommRingCat.ofHom (algebraMap A R)) b (CommRingCat.ofHom (algebraMap R D)) g) :
    letI := g.hom.toAlgebra
    IsLocalization (M.map b.hom) D := by
  let := b.hom.toAlgebra
  let := g.hom.toAlgebra
  let := (b ≫ g).hom.toAlgebra
  have : IsScalarTower A B D := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower A R D := IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom s.w.symm)
  have : Algebra.IsPushout A R B D := CommRingCat.isPushout_iff_isPushout.mp s
  exact (Algebra.isLocalization_iff_isPushout M R (T := B) (B := D)).mpr this.symm

set_option maxHeartbeats 800000 in
lemma equationOnSquare {k C A B R E : CommRingCat.{u}} [IsNoetherianRing k]
    (a : k ⟶ A) (c : k ⟶ C) (b : A ⟶ B) (d : C ⟶ B) (sq : IsPushout a c b d)
    (hc : c.hom.FiniteType) (hflat : c.hom.Flat)
    [Algebra A R] [Algebra B E] [IsLocalRing R] [IsLocalRing E]
    (M : Submonoid A) [IsLocalization M R] (p : Ideal B) [p.IsPrime]
    [IsLocalization.AtPrime E p] (l : R ⟶ E) [IsLocalHom l.hom] (hl : l.hom.Flat)
    (w : CommRingCat.ofHom (algebraMap A R) ≫ l = b ≫ CommRingCat.ofHom (algebraMap B E)) :
    letI := l.hom.toAlgebra
    ∀ f : E, IsSMulRegular (E ⧸ (maximalIdeal R).map (algebraMap R E)) f → conclusion R f := by
  let := l.hom.toAlgebra
  let := c.hom.toAlgebra
  let := (a ≫ CommRingCat.ofHom (algebraMap A R)).hom.toAlgebra
  let D := CommRingCat.of (R ⊗[k] C)
  let i : R ⟶ D := CommRingCat.ofHom (algebraMap R (R ⊗[k] C))
  let j : C ⟶ D := CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom
  have big : IsPushout (a ≫ CommRingCat.ofHom (algebraMap A R)) c i j :=
    CommRingCat.isPushout_tensorProduct k R C
  let g := sq.desc (CommRingCat.ofHom (algebraMap A R) ≫ i) j (by rw [← Category.assoc, big.w])
  have s : IsPushout (CommRingCat.ofHom (algebraMap A R)) b i g := big.of_left' sq
  let t := s.desc l (CommRingCat.ofHom (algebraMap B E)) w
  let := g.hom.toAlgebra
  let := t.hom.toAlgebra
  have := pushoutLocalization (R := R) b g M s
  have : IsScalarTower B D E := IsScalarTower.of_algebraMap_eq'
    (congrArg CommRingCat.Hom.hom (s.inr_desc _ _ w).symm)
  have : IsScalarTower R D E := IsScalarTower.of_algebraMap_eq'
    (congrArg CommRingCat.Hom.hom (s.inl_desc _ _ w).symm)
  have := furtherLocalization (D := D) (E := E) (M.map b.hom) p
  have : Module.Flat R E := hl
  have : Module.Flat k C := hflat
  have : Algebra.FiniteType k C := hc
  exact localEquation (k := k) (C := C) ((maximalIdeal E).comap t.hom)

set_option maxHeartbeats 800000 in
lemma equationAt {S X T Y : Scheme.{u}} {a : T ⟶ S} {c : X ⟶ S} {b : Y ⟶ T} {d : Y ⟶ X}
    (sq : IsPullback b d a c) [IsAffine S] [IsNoetherianRing Γ(S, ⊤)] [Flat c]
    [LocallyOfFiniteType c] [Flat b] (x : Y) :
    letI := (b.stalkMap x).hom.toAlgebra
    ∀ f : Y.presheaf.stalk x, IsSMulRegular (Y.presheaf.stalk x ⧸
      (maximalIdeal (T.presheaf.stalk (b x))).map (b.stalkMap x).hom) f →
      conclusion (T.presheaf.stalk (b x)) f := by
  obtain ⟨U, hxU⟩ := Opens.mem_iSup.mp ((iSup_affineOpens_eq_top T).symm ▸
    (show b x ∈ (⊤ : T.Opens) from trivial) : b x ∈ ⨆ U : T.affineOpens, U.1)
  obtain ⟨V, hxV⟩ := Opens.mem_iSup.mp ((iSup_affineOpens_eq_top X).symm ▸
    (show d x ∈ (⊤ : X.Opens) from trivial) : d x ∈ ⨆ V : X.affineOpens, V.1)
  let W := b ⁻¹ᵁ U.1 ⊓ d ⁻¹ᵁ V.1
  have hx : x ∈ W := ⟨hxU, hxV⟩
  have ha : U.1 ≤ a ⁻¹ᵁ ⊤ := le_top
  have hc : V.1 ≤ c ⁻¹ᵁ ⊤ := le_top
  have hs : IsAffine (⊤ : S.Opens).toScheme := isAffineOpen_top S
  have hu : IsAffine U.1.toScheme := U.2
  have hv : IsAffine V.1.toScheme := V.2
  have hw : IsAffineOpen W :=
    .of_isIso (Scheme.Hom.isPullback_resLE sq hc ha rfl).isoPullback.hom
  have h := (isIso_pushoutSection_iff sq hc ha rfl).mp
    (isIso_pushoutSection_of_isAffineOpen sq hc ha rfl (isAffineOpen_top S) V.2 U.2)
  let := T.presheaf.algebra_section_stalk ⟨b x, hxU⟩
  let := Y.presheaf.algebra_section_stalk ⟨x, hx⟩
  have := U.2.isLocalization_stalk ⟨b x, hxU⟩
  have := hw.isLocalization_stalk ⟨x, hx⟩
  have := b.toLRSHom.prop x
  refine equationOnSquare _ _ _ _ h (c.finiteType_appLE (isAffineOpen_top S) V.2 hc)
    (c.flat_appLE (isAffineOpen_top S) V.2 hc)
    (U.2.primeIdealOf ⟨b x, hxU⟩).asIdeal.primeCompl (hw.primeIdealOf ⟨x,hx⟩).asIdeal
    (b.stalkMap x) (Flat.stalkMap b x) ?_
  change T.presheaf.germ U.1 (b x) hxU ≫ b.stalkMap x =
    b.appLE U.1 W inf_le_left ≫ Y.presheaf.germ W x hx
  rw [b.germ_stalkMap, Scheme.Hom.appLE, Category.assoc, Y.presheaf.germ_res]

theorem equation : Specs.GeoVolumeTwo.MODA03.equation.{u} := by
  intro k _ _ X h T x
  have : IsNoetherianRing Γ(Spec (.of k), ⊤) :=
    isNoetherianRing_of_ringEquiv k (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv
  have := SmoothOfRelativeDimension.smooth 1 X.hom
  exact equationAt (IsPullback.of_hasPullback X.hom T.hom).flip x


open SchemeFoundations.BlowupOfIdeal (imageIdealSections)
open SchemeFoundations.CartierRestrictionStalks (closedImmersionStalkKer)
open private fibre_stalk_ker from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RationalEquivalenceByFibres

variable {Y S : Scheme.{u}}

lemma immersionPresentation (I : Y.IdealSheafData) (hi : IsEffectiveCartier I) :
    LocallyOfFinitePresentation I.subschemeι := by
  apply (HasRingHomProperty.iff_exists_appLE (P := @LocallyOfFinitePresentation)
    (RingHom.finitePresentation_stableUnderComposition.stableUnderCompositionWithLocalizationAway
      RingHom.finitePresentation_holdsForLocalizationAway).left).mpr
  intro z
  obtain ⟨U, h, a, _, e⟩ := hi (I.subschemeι z)
  refine ⟨U, ⟨_, U.2.preimage I.subschemeι⟩, h, le_rfl, ?_⟩
  rw [Scheme.Hom.appLE_eq_app]
  apply RingHom.FinitePresentation.of_surjective _ (I.subschemeι_app_surjective U)
  rw [I.ker_subschemeι_app U, e]
  exact Submodule.fg_span_singleton _

lemma fibreKer (p : Y ⟶ S) (s : S) (z : p.fiber s) :
    RingHom.ker ((p.fiberι s).stalkMap z).hom =
      (maximalIdeal _).map (p.stalkMap (p.fiberι s z)).hom := by
  rw [fibre_stalk_ker]
  dsimp only
  rw [CommRingCat.hom_comp, ← Ideal.map_map,
    map_maximalIdeal_of_surjective _ (ConcreteCategory.bijective_of_isIso _).2]

lemma regularQuotient {R A : Type u} [CommRing R] [CommRing A]
    (g : R →+* A) (f : R) (h : g f ∈ nonZeroDivisors A) :
    IsSMulRegular (R ⧸ RingHom.ker g) f := by
  rw [reg_iff]
  intro x hx
  rw [RingHom.mem_ker, map_mul] at hx
  exact mem_nonZeroDivisors_iff_left.mp h _ hx

lemma comapGenerator (p : Y ⟶ S) (I : S.IdealSheafData)
    (U : S.affineOpens) (f : Γ(S, U.1)) (he : I.ideal U = Ideal.span {f})
    (V : Y.affineOpens) (h : V.1 ≤ p ⁻¹ᵁ U.1) :
    (I.comap p).ideal V = Ideal.span {p.appLE _ _ h f} := by
  exact (imageIdealSections I p U V h).trans (by rw [he, Ideal.map_span, Set.image_singleton])

lemma regularOnStalk (p : Y ⟶ S) (I : S.IdealSheafData)
    (hi : IsEffectiveCartier (I.comap p)) (U : S.affineOpens)
    (f : Γ(S, U.1)) (he : I.ideal U = Ideal.span {f}) (z : Y) (hz : p z ∈ U.1) :
    p.stalkMap z (S.presheaf.germ U.1 (p z) hz f) ∈ nonZeroDivisors (Y.presheaf.stalk z) := by
  obtain ⟨V, hv, hx, le⟩ := exists_isAffineOpen_mem_and_subset (show z ∈ p ⁻¹ᵁ U.1 from hz)
  have h := DivFamilies.regular_generator hi ⟨V,hv⟩ _ (comapGenerator p I U f he ⟨V,hv⟩ le)
  let := Y.presheaf.algebra_section_stalk ⟨z,hx⟩
  have := hv.isLocalization_stalk ⟨z,hx⟩
  have : Module.Flat Γ(Y, V) (Y.presheaf.stalk z) := IsLocalization.flat _ (hv.primeIdealOf ⟨z,hx⟩).asIdeal.primeCompl
  have e : p.stalkMap z (S.presheaf.germ U.1 (p z) hz f) =
      algebraMap Γ(Y, V) (Y.presheaf.stalk z) (p.appLE _ _ le f) := by
    change _ = Y.presheaf.germ V z hx _
    simp only [Scheme.Hom.germ_stalkMap_apply, Scheme.Hom.appLE, homOfLE_leOfHom,
      CommRingCat.comp_apply, Y.presheaf.germ_res_apply]
  rw [e, mem_nonZeroDivisors_iff_left]
  intro x hx'
  apply (Module.Flat.isSMulRegular_of_nonZeroDivisors (M := Y.presheaf.stalk z) h).right_eq_zero_of_smul
  rwa [Algebra.smul_def]

lemma effectiveFlat (I : S.IdealSheafData) (h : IsEffectiveCartier I) (p : Y ⟶ S)
    [Flat p] : IsEffectiveCartier (I.comap p) := by
  intro y
  obtain ⟨U, hu, f, hf, he⟩ := h (p y)
  obtain ⟨V, hv, hy, le⟩ := exists_isAffineOpen_mem_and_subset (show y ∈ p ⁻¹ᵁ U.1 from hu)
  let := (p.appLE _ _ le).hom.toAlgebra
  have : Module.Flat Γ(S,U.1) Γ(Y,V) := p.flat_appLE U.2 hv le
  refine ⟨⟨V,hv⟩, hy, _, ?_, comapGenerator p I U f he ⟨V,hv⟩ le⟩
  apply mem_nonZeroDivisors_iff_left.mpr
  intro x hx
  apply (Module.Flat.isSMulRegular_of_nonZeroDivisors (M := Γ(Y,V)) hf).right_eq_zero_of_smul
  rwa [Algebra.smul_def]

lemma effectiveFibre {B : Scheme.{u}} {X T : Over B} {I : (space X T).IdealSheafData}
    (h : Relative X I) (t : T.left) : IsEffectiveCartier (I.comap ((proj X T).fiberι t)) := by
  let u := T.left.fromSpecResidueField t
  let f : Over.mk (u ≫ T.hom) ⟶ T := Over.homMk u rfl
  have sq := HilbFunctor.changeSquare X f
  have hi : IsEffectiveCartier (I.comap (change X f)) := h f
  have H := effectiveFlat _ hi sq.isoPullback.inv
  rw [← Scheme.IdealSheafData.comap_comp, sq.isoPullback_inv_fst] at H
  exact H

lemma flatFromEquation {R A D : Type u} [CommRing R] [CommRing A] [CommRing D]
    (p : R →+* A) (i : A →+* D) (hi : Function.Surjective i) (f : A)
    (he : RingHom.ker i = Ideal.span {f}) (hf : letI := p.toAlgebra
      Module.Flat R (A ⧸ Ideal.span {f})) : (i.comp p).Flat := by
  let := p.toAlgebra
  rw [← he] at hf
  let e := i.quotientKerEquivOfSurjective hi
  have h : (algebraMap R (A ⧸ RingHom.ker i)).Flat := RingHom.flat_algebraMap_iff.mpr hf
  exact h.comp (RingHom.Flat.of_bijective e.bijective)

lemma fibreRegular {B : Scheme.{u}} {X T : Over B} {I : (space X T).IdealSheafData}
    (h : Relative X I) (U : (space X T).affineOpens) (f : Γ(space X T, U.1))
    (he : I.ideal U = Ideal.span {f}) (x : space X T) (hx : x ∈ U.1) :
    IsSMulRegular ((space X T).presheaf.stalk x ⧸
      (maximalIdeal _).map ((proj X T).stalkMap x).hom)
      ((space X T).presheaf.germ U.1 x hx f) := by
  obtain ⟨t, z, rfl⟩ : ∃ t, ∃ z, (proj X T).fiberι t z = x :=
    ⟨_, _, (proj X T).fiberι_asFiber x⟩
  rw [← fibreKer]
  exact regularQuotient _ _ (regularOnStalk _ _ (effectiveFibre h t) U f he z hx)

lemma relativeFlat {k : Type u} [CommRing k] [IsNoetherianRing k] (X : SchemeOverRing k)
    (hs : SmoothOfRelativeDimension 1 X.hom) {T : SchemeOverRing k}
    (I : (space X T).IdealSheafData) (h : Relative X I) :
    Flat (I.subschemeι ≫ proj X T) := by
  have hi := h (𝟙 T)
  rw [inverse_id] at hi
  apply Flat.of_stalkMap
  intro y
  obtain ⟨U, hu, f, _, he⟩ := hi (I.subschemeι y)
  rw [Scheme.Hom.stalkMap_comp, CommRingCat.hom_comp]
  refine flatFromEquation _ _ (I.subschemeι.stalkMap_surjective y)
    ((space X T).presheaf.germ U.1 (I.subschemeι y) hu f) ?_ ?_
  · rw [closedImmersionStalkKer I y U hu]
    unfold SchemeFoundations.CartierRestrictionStalkSpecs.chartIdealStalk
    rw [he, Ideal.map_span, Set.image_singleton]
  · apply (equation X hs T _ _ ?_).2.2
    exact fibreRegular h U f he _ hu


open private finiteComplement from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.CurveDegree
open private genericPoint_not_mem_effectiveCartier from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierRestrictionOfCycles

lemma finiteSupport {k : Type u} [Field k] [IsAlgClosed k] (p : Y ⟶ Spec (.of k))
    [IsProper p] [SmoothOfRelativeDimension 1 p] (I : Y.IdealSheafData)
    (h : IsEffectiveCartier I) : (I.support : Set Y).Finite := by
  have := SmoothOfRelativeDimension.smooth 1 p
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace p
  have : IsNoetherian Y := { __ := LocallyOfFiniteType.isLocallyNoetherian p }
  have hC (C : Set Y) (hc : C ∈ irreducibleComponents Y) : (C ∩ I.support).Finite := by
    obtain ⟨U, rfl, _, hu, hd⟩ := (integralComponents p).2 C hc
    have : NoetherianSpace U.toScheme := inferInstanceAs (NoetherianSpace (U : Set Y))
    have : IsLocallyNoetherian U.toScheme := LocallyOfFiniteType.isLocallyNoetherian U.ι
    obtain ⟨x,hx⟩ := hc.1.nonempty
    have hdim : topologicalKrullDim U.toScheme = 1 := by
      have e := hd x hx
      rw [rankOfRelativeDimension p 1 x] at e
      simpa using e
    let J := I.comap U.ι
    let V : U.toScheme.Opens := ⟨(J.support : Set U.toScheme)ᶜ, J.support.isClosed.isOpen_compl⟩
    have hJ : (J.support : Set U.toScheme).Finite := by
      simpa only [V, Opens.coe_mk, compl_compl] using finiteComplement hdim V
        (genericPoint_not_mem_effectiveCartier ⟨J,effectiveFlat I h U.ι⟩)
    unfold J at hJ
    rw [Scheme.IdealSheafData.support_comap] at hJ
    apply (hJ.image U.ι).subset
    exact fun x hx => ⟨⟨x,hx.1⟩,hx.2,rfl⟩
  apply (NoetherianSpace.finite_irreducibleComponents.biUnion hC).subset
  intro x hx
  exact Set.mem_iUnion₂.mpr ⟨_, irreducibleComponent_mem_irreducibleComponents x,
    mem_irreducibleComponent, hx⟩

lemma comapSquare (I : Y.IdealSheafData) (g : S ⟶ Y) :
    IsPullback ((I.comapIso g).hom ≫ pullback.snd _ _) (I.comap g).subschemeι I.subschemeι g := by
  apply IsPullback.flip
  apply IsPullback.of_iso_pullback _ (I.comapIso g)
  · exact I.comapIso_hom_fst _
  · rfl
  · constructor
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, I.comapIso_hom_fst]

lemma relativeFinite {B : Scheme.{u}} (X : Over B)
    (hs : SmoothOfRelativeDimension 1 X.hom) (hp : IsProper X.hom) {T : Over B}
    (I : (space X T).IdealSheafData) (h : Relative X I) :
    IsFinite (I.subschemeι ≫ proj X T) := by
  refine @ZMT.properQuasiFiniteIsFinite _ _ _ inferInstance ?_
  apply (ZMT.iffFiniteGeometricFibers _).mpr
  intro K _ _ g
  let f : Over.mk (g ≫ T.hom) ⟶ T := Over.homMk g rfl
  let J := inverse X f I
  have H := finiteSupport (k := K) (proj X (Over.mk (g ≫ T.hom))) J (h f)
  rw [← J.range_subschemeι] at H
  have : Finite J.subscheme := (Set.finite_range_iff J.subschemeι.isClosedEmbedding.injective).mp H
  have : Finite (I.comap (change X f)).subscheme := this
  exact Finite.of_surjective _ (Scheme.homeoOfIso
    ((comapSquare I (change X f)).paste_vert (HilbFunctor.changeSquare X f)).isoPullback).surjective

lemma finiteFibreSubscheme (p : Y ⟶ S) (I : Y.IdealSheafData)
    [IsFinite (I.subschemeι ≫ p)] (s : S) :
    IsFinite ((I.comap (p.fiberι s)).subschemeι ≫ p.fiberToSpecResidueField s) := by
  have sq : IsPullback (p.fiberι s) (p.fiberToSpecResidueField s) p (S.fromSpecResidueField s) :=
    .of_hasPullback _ _
  exact MorphismProperty.of_isPullback (P := @IsFinite)
    ((comapSquare I _).paste_vert sq) inferInstance

lemma finiteStalk {k : Type u} [Field k] (p : Y ⟶ Spec (.of k)) [IsFinite p] (y : Y) :
    IsClosed ({y} : Set Y) ∧ ringKrullDim (Y.presheaf.stalk y) = 0 := by
  have : DiscreteTopology Y := isDiscrete_univ_iff.mp (by
    simpa using p.isDiscrete_preimage (s := Set.univ) (isDiscrete_univ_iff.mpr inferInstance))
  refine ⟨isClosed_singleton, ?_⟩
  have h : IsMax y := by
    intro z hz
    exact le_of_eq (specializes_iff_eq.mp (Scheme.le_iff_specializes.mp hz))
  rw [ringKrullDim_stalk_eq_coheight, Order.coheight_eq_zero.mpr h]
  rfl

lemma mappedStalk (I : S.IdealSheafData) (p : Y ⟶ S) (U : S.affineOpens)
    (V : Y.affineOpens) (le : V.1 ≤ p ⁻¹ᵁ U.1) (z : Y) (hz : z ∈ V.1) :
    ((I.ideal U).map (S.presheaf.germ U.1 (p z) (le hz)).hom).map (p.stalkMap z).hom =
      ((I.comap p).ideal V).map (Y.presheaf.germ V.1 z hz).hom := by
  have e : (I.comap p).ideal V = (I.ideal U).map (p.appLE _ _ le).hom :=
    imageIdealSections I p U V le
  rw [e, Ideal.map_map, Ideal.map_map, ← CommRingCat.hom_comp, ← CommRingCat.hom_comp,
    p.germ_stalkMap, Scheme.Hom.appLE, Category.assoc, Y.presheaf.germ_res]

lemma stalkTop (I : Y.IdealSheafData) (U : Y.affineOpens) (x : Y) (hx : x ∈ U.1)
    (hn : x ∉ I.support) : (I.ideal U).map (Y.presheaf.germ U.1 x hx).hom = ⊤ := by
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem hx, Scheme.mem_zeroLocus_iff] at hn
  push Not at hn
  obtain ⟨f,hf,hu⟩ := hn
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hf) ((Y.mem_basicOpen f x hx).mp hu)

lemma finiteIdealOverField {k : Type u} [Field k] (p : Y ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 p] (I : Y.IdealSheafData) [IsFinite (I.subschemeι ≫ p)]
    (U : Y.affineOpens) (x : Y) (hx : x ∈ U.1) :
    let J := (I.ideal U).map (Y.presheaf.germ U.1 x hx).hom
    J.IsPrincipal ∧ ∀ f, J = Ideal.span {f} → f ∈ nonZeroDivisors (Y.presheaf.stalk x) := by
  by_cases hn : x ∈ I.support
  · change x ∈ (I.support : Set Y) at hn
    rw [← I.range_subschemeι] at hn
    obtain ⟨y,rfl⟩ := hn
    obtain ⟨hy,hd⟩ := finiteStalk (k := k) (I.subschemeι ≫ p) y
    have hx' := (I.subschemeι.isClosedEmbedding.isClosed_iff_image_isClosed.mp hy)
    rw [Set.image_singleton] at hx'
    obtain ⟨hdom,hdvr⟩ := dvrOverField p _ hx'
    refine ⟨inferInstance, fun f he => mem_nonZeroDivisors_iff_ne_zero.mpr ?_⟩
    intro hzero
    subst f
    rw [Ideal.span_singleton_eq_bot.mpr rfl] at he
    have hker : RingHom.ker (I.subschemeι.stalkMap y).hom = ⊥ :=
      (closedImmersionStalkKer I y U hx).trans he
    let e := RingEquiv.ofBijective (I.subschemeι.stalkMap y).hom
      ⟨(RingHom.injective_iff_ker_eq_bot _).mpr hker, I.subschemeι.stalkMap_surjective y⟩
    have := SmoothOfRelativeDimension.smooth 1 p
    rw [← ringKrullDim_eq_of_ringEquiv e, closedPointDimension p _ hx', dimensionRank,
      rankOfRelativeDimension p 1] at hd
    simp at hd
  · dsimp only
    rw [stalkTop I U x hx hn]
    refine ⟨inferInstance, fun f he => ?_⟩
    exact (Ideal.span_singleton_eq_top.mp he.symm).mem_nonZeroDivisors


lemma chartFG (p : Y ⟶ S) [LocallyOfFinitePresentation p] (I : Y.IdealSheafData)
    [LocallyOfFinitePresentation (I.subschemeι ≫ p)] (V : S.affineOpens) (U : Y.affineOpens)
    (le : U.1 ≤ p ⁻¹ᵁ V.1) : (I.ideal U).FG := by
  let a := p.appLE _ _ le
  let b := I.subschemeι.app U.1
  have h : (a ≫ b).hom.FinitePresentation := by
    unfold a b
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
    exact (I.subschemeι ≫ p).finitePresentation_appLE V.2 (U.2.preimage I.subschemeι) _
  let := a.hom.toAlgebra
  let := (a ≫ b).hom.toAlgebra
  have : Algebra.FinitePresentation Γ(S,V.1) Γ(Y,U.1) := p.finitePresentation_appLE V.2 U.2 le
  have : Algebra.FinitePresentation Γ(S,V.1) Γ(I.subscheme,I.subschemeι ⁻¹ᵁ U.1) := h
  let g : Γ(Y,U.1) →ₐ[Γ(S,V.1)] Γ(I.subscheme,I.subschemeι ⁻¹ᵁ U.1) :=
    ⟨b.hom, fun _ => rfl⟩
  rw [← I.ker_subschemeι_app U]
  exact Algebra.FinitePresentation.ker_fG_of_surjective g (I.subschemeι_app_surjective U)

lemma liftPrincipal {R A D F : Type u} [CommRing R] [CommRing A] [CommRing D] [CommRing F]
    [IsLocalRing R] [IsLocalRing A] (p : R →+* A) [IsLocalHom p]
    (i : A →+* D) (hi : Function.Surjective i) (hf : (i.comp p).Flat)
    (j : A →+* F) (hj : Function.Surjective j)
    (hk : RingHom.ker j = (maximalIdeal R).map p)
    (fg : (RingHom.ker i).FG) (pr : ((RingHom.ker i).map j).IsPrincipal) :
    (RingHom.ker i).IsPrincipal := by
  let := p.toAlgebra
  let := i.toAlgebra
  let := (i.comp p).toAlgebra
  have : IsScalarTower R A D := IsScalarTower.of_algebraMap_eq' rfl
  have : Module.Flat R D := hf
  let J := RingHom.ker i
  let m := maximalIdeal R
  have inf : J ⊓ RingHom.ker j = RingHom.ker j • J := by
    rw [hk]
    apply le_antisymm _ ((Ideal.smul_eq_mul _ _).le.trans (Ideal.mul_le_inf.trans (inf_comm _ _).le))
    intro x hx
    have h : x ∈ m • (J.restrictScalars R) := by
      change x ∈ m • (IsScalarTower.toAlgHom R A D).toLinearMap.ker
      rw [← LinearMap.ker_inf_smul_top_eq_smul_of_flat m _ hi, Ideal.smul_top_eq_map]
      exact hx
    rw [← Ideal.smul_restrictScalars] at h
    exact h
  obtain ⟨f,he⟩ := pr.principal
  have hm : f ∈ J.map j := by rw [show J.map j = _ from he]; exact Ideal.mem_span_singleton_self _
  obtain ⟨a,ha,rfl⟩ := (Ideal.mem_map_iff_of_surjective j hj).mp hm
  refine ⟨a, le_antisymm ?_ (J.span_singleton_le_iff_mem.mpr ha)⟩
  apply Submodule.le_of_le_smul_of_le_jacobson_bot (I := RingHom.ker j) fg
  · rw [hk, jacobson_eq_maximalIdeal _ bot_ne_top]
    exact map_maximalIdeal_le p
  intro x hx
  have hm : j x ∈ J.map j := Ideal.mem_map_of_mem j hx
  rw [show J.map j = _ from he] at hm
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp hm
  obtain ⟨c,rfl⟩ := hj b
  have hx' : x - a*c ∈ J ⊓ RingHom.ker j := by
    refine ⟨J.sub_mem hx (J.mul_mem_right _ ha), ?_⟩
    change j (x - a*c) = 0
    rw [map_sub, map_mul, hb, sub_self]
  rw [inf] at hx'
  exact Submodule.mem_sup.mpr ⟨a*c, Ideal.mem_span_singleton.mpr (dvd_mul_right _ _),
    _, hx', add_sub_cancel _ _⟩


lemma clearGenerators {A D : Type u} [CommRing A] [CommRing D] [Algebra A D]
    (M : Submonoid A) [IsLocalization M D] (I : Ideal A) (fg : I.FG)
    (hp : (I.map (algebraMap A D)).IsPrincipal) :
    ∃ a ∈ I, ∃ s : M, ∀ x ∈ I, s.val * x ∈ Ideal.span {a} := by
  classical
  obtain ⟨f,he⟩ := hp.principal
  have hf : f ∈ I.map (algebraMap A D) := he.symm ▸ Ideal.mem_span_singleton_self _
  obtain ⟨⟨a,t⟩,ha⟩ := (IsLocalization.mem_map_algebraMap_iff M D).mp hf
  let J := Ideal.span ({a.val} : Set A)
  have h : I.map (algebraMap A D) ≤ J.map (algebraMap A D) := by
    rw [he, Ideal.span_singleton_le_iff_mem]
    apply (Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units D t)).mp
    rw [mul_comm, ha]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _)
  have H (x : I) : ∃ s : M, s.val * x.val ∈ J := by
    obtain ⟨s,hs,hx⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff M D J x.val).mp
      (h (Ideal.mem_map_of_mem _ x.property))
    exact ⟨⟨s,hs⟩,hx⟩
  choose s hs using H
  obtain ⟨F,hF⟩ := fg
  let i : F → I := fun x => ⟨x, hF ▸ Submodule.subset_span x.property⟩
  let t := ∏ x : F, s (i x)
  refine ⟨a,a.property,t,?_⟩
  intro x hx
  rw [← hF] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c,hc⟩ := Finset.dvd_prod_of_mem (fun z : F => s (i z))
      (Finset.mem_univ (⟨x,hx⟩ : F))
    unfold t
    rw [hc, Submonoid.coe_mul, mul_comm _ c.val, mul_assoc]
    exact J.mul_mem_left _ (hs (i ⟨x,hx⟩))
  | zero => simp
  | add x y _ _ h1 h2 => rw [mul_add]; exact J.add_mem h1 h2
  | smul r y _ ih => rw [smul_eq_mul, mul_left_comm]; exact J.mul_mem_left _ ih

lemma spread (I : Y.IdealSheafData) (U : Y.affineOpens) (x : Y) (hx : x ∈ U.1)
    (fg : (I.ideal U).FG)
    (hp : ((I.ideal U).map (Y.presheaf.germ U.1 x hx).hom).IsPrincipal) :
    ∃ V : Y.affineOpens, x ∈ V.1 ∧ (I.ideal V).IsPrincipal := by
  let := Y.presheaf.algebra_section_stalk ⟨x,hx⟩
  let M := (U.2.primeIdealOf ⟨x,hx⟩).asIdeal.primeCompl
  have := U.2.isLocalization_stalk ⟨x,hx⟩
  obtain ⟨a,ha,s,hs⟩ := clearGenerators (D := Y.presheaf.stalk x) M _ fg hp
  refine ⟨Y.affineBasicOpen s.val, (Y.mem_basicOpen _ x hx).mpr (IsLocalization.map_units _ s), ?_⟩
  rw [← I.map_ideal_basicOpen U s.val]
  have := U.2.isLocalization_basicOpen s.val
  let g := (Y.presheaf.map (homOfLE (Y.basicOpen_le s.val)).op).hom
  refine ⟨g a, le_antisymm (Ideal.map_le_iff_le_comap.mpr ?_)
    ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem g ha))⟩
  intro b hb
  change g b ∈ Ideal.span {g a}
  have hu : IsUnit (g s) := IsLocalization.Away.algebraMap_isUnit _
  apply (Ideal.unit_mul_mem_iff_mem _ hu).mp
  rw [← map_mul]
  have H := Ideal.mem_map_of_mem g (hs b hb)
  rwa [Ideal.map_span, Set.image_singleton] at H


lemma fibrePrincipal (p : Y ⟶ S) [SmoothOfRelativeDimension 1 p] (I : Y.IdealSheafData)
    [IsFinite (I.subschemeι ≫ p)] (U : Y.affineOpens) (x : Y) (hx : x ∈ U.1) :
    let J := (I.ideal U).map (Y.presheaf.germ U.1 x hx).hom
    ∃ (F : CommRingCat.{u}) (j : Y.presheaf.stalk x →+* F),
      Function.Surjective j ∧ RingHom.ker j = (maximalIdeal _).map (p.stalkMap x).hom ∧
      (J.map j).IsPrincipal ∧ ∀ a, J.map j = Ideal.span {a} → a ∈ nonZeroDivisors F := by
  obtain ⟨s,z,rfl⟩ : ∃ s, ∃ z, p.fiberι s z = x := ⟨_,_,p.fiberι_asFiber x⟩
  refine ⟨_, ((p.fiberι s).stalkMap z).hom, (p.fiberι s).stalkMap_surjective z, fibreKer p s z, ?_⟩
  obtain ⟨V,hv,hz,le⟩ := exists_isAffineOpen_mem_and_subset
    (show z ∈ (p.fiberι s) ⁻¹ᵁ U.1 from hx)
  have := finiteFibreSubscheme p I s
  have : SmoothOfRelativeDimension 1 (p.fiberToSpecResidueField s) := by
    unfold Scheme.Hom.fiberToSpecResidueField
    infer_instance
  rw [mappedStalk I (p.fiberι s) U ⟨V,hv⟩ le z hz]
  exact finiteIdealOverField (k := S.residueField s) (p.fiberToSpecResidueField s) _ ⟨V,hv⟩ z hz

lemma principalStalk (p : Y ⟶ S) [SmoothOfRelativeDimension 1 p] (I : Y.IdealSheafData)
    [IsFinite (I.subschemeι ≫ p)] [Flat (I.subschemeι ≫ p)]
    (U : Y.affineOpens) (fg : (I.ideal U).FG) (x : Y) (hx : x ∈ U.1) :
    ((I.ideal U).map (Y.presheaf.germ U.1 x hx).hom).IsPrincipal := by
  by_cases h : x ∈ (I.support : Set Y)
  · rw [← I.range_subschemeι] at h
    obtain ⟨y,rfl⟩ := h
    obtain ⟨F,j,hj,hk,pr,_⟩ := fibrePrincipal p I U _ hx
    have hf := Flat.stalkMap (I.subschemeι ≫ p) y
    rw [Scheme.Hom.stalkMap_comp, CommRingCat.hom_comp] at hf
    have he : RingHom.ker (I.subschemeι.stalkMap y).hom =
        (I.ideal U).map (Y.presheaf.germ U.1 _ hx).hom := closedImmersionStalkKer I y U hx
    rw [← he] at pr ⊢
    have := p.toLRSHom.prop (I.subschemeι y)
    apply liftPrincipal _ _ (I.subschemeι.stalkMap_surjective y) hf j hj hk _ pr
    rw [he]
    exact Ideal.FG.map fg _
  · rw [stalkTop I U x hx h]
    infer_instance

lemma finiteGeneratorRegular {k : Type u} [CommRing k] [IsNoetherianRing k]
    (X : SchemeOverRing k) (hs : SmoothOfRelativeDimension 1 X.hom)
    (T : SchemeOverRing k) (I : (space X T).IdealSheafData)
    [IsFinite (I.subschemeι ≫ proj X T)] (U : (space X T).affineOpens)
    (a : Γ(space X T, U.1)) (ha : I.ideal U = Ideal.span {a}) :
    a ∈ nonZeroDivisors Γ(space X T, U.1) := by
  apply mem_nonZeroDivisors_iff_left.mpr
  intro b hb
  apply TopCat.Presheaf.section_ext (space X T).sheaf U.1 b 0
  intro x hx
  let g := (space X T).presheaf.germ U.1 x hx
  change g b = g 0
  rw [map_zero]
  obtain ⟨F,j,_,hk,_,hr⟩ := fibrePrincipal (proj X T) I U x hx
  have hu : j (g a) ∈ nonZeroDivisors F := by
    apply hr
    rw [ha, Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton]
  have he := regularQuotient j (g a) hu
  rw [hk] at he
  apply (equation X hs T x (g a) he).1.right_eq_zero_of_smul
  change g a * g b = 0
  rw [← map_mul, hb, map_zero]

lemma finiteEffective {k : Type u} [CommRing k] [IsNoetherianRing k] (X : SchemeOverRing k)
    (hs : SmoothOfRelativeDimension 1 X.hom) (T : SchemeOverRing k)
    (I : (space X T).IdealSheafData) [IsFinite (I.subschemeι ≫ proj X T)]
    [Flat (I.subschemeι ≫ proj X T)] [LocallyOfFinitePresentation (I.subschemeι ≫ proj X T)] :
    IsEffectiveCartier I := by
  have := SmoothOfRelativeDimension.smooth 1 X.hom
  intro x
  obtain ⟨V,hv,hy,_⟩ := exists_isAffineOpen_mem_and_subset
    (show proj X T x ∈ (⊤ : T.left.Opens) from trivial)
  obtain ⟨U,hu,hx,le⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ proj X T ⁻¹ᵁ V from hy)
  have fg := chartFG (proj X T) I ⟨V,hv⟩ ⟨U,hu⟩ le
  obtain ⟨W,hw,pr⟩ := spread I ⟨U,hu⟩ x hx fg (principalStalk (proj X T) I ⟨U,hu⟩ fg x hx)
  obtain ⟨a,ha⟩ := pr.principal
  exact ⟨W,hw,a,finiteGeneratorRegular X hs T I W a ha,ha⟩

theorem finiteFreeIff : Specs.GeoVolumeTwo.MODA03.finiteFreeIff.{u} := by
  intro k _ _ X hs hp T I p
  constructor
  · intro h
    have hi := h (𝟙 T)
    rw [inverse_id] at hi
    have := immersionPresentation I hi
    have := SmoothOfRelativeDimension.smooth 1 X.hom
    exact ⟨relativeFinite X hs hp I h, relativeFlat X hs I h,
      inferInstanceAs (LocallyOfFinitePresentation (I.subschemeι ≫ proj X T))⟩
  · rintro ⟨hf,ht,hl⟩ U f
    obtain ⟨_,_,_,_⟩ := pullbackRank X I hf ht hl f
    exact finiteEffective X hs U (inverse X f I)

set_option maxHeartbeats 600000 in
/-- Comparison with the two fixed-degree functors, including degree zero. -/
theorem degreeIff {k : Type u} [CommRing k] [IsNoetherianRing k] (X : SchemeOverRing k)
    (hs : SmoothOfRelativeDimension 1 X.hom) (hp : IsProper X.hom) (T : SchemeOverRing k)
    (I : (space X T).IdealSheafData) (d : ℕ) :
    Degree (I.subschemeι ≫ proj X T) d ↔ Relative X I ∧ HasDegree X I d := by
  constructor
  · rintro ⟨hf,ht,hl,hr⟩
    refine ⟨(finiteFreeIff X hs hp T I).mpr ⟨hf,ht,hl⟩, ?_⟩
    intro K _ _ b f
    exact (fibreDegree X I hf ht hl K b f (IsLocalRing.closedPoint K)).trans (hr _)
  · rintro ⟨h,hd⟩
    obtain ⟨hf,ht,hl⟩ := (finiteFreeIff X hs hp T I).mp h
    refine ⟨hf,ht,hl,fun t => ?_⟩
    let K := AlgebraicClosure (T.left.residueField t)
    let j := Spec.map (CommRingCat.ofHom (algebraMap (T.left.residueField t) K))
    let g := j ≫
      T.left.fromSpecResidueField t
    let f : Over.mk (g ≫ T.hom) ⟶ T := Over.homMk g rfl
    have e := (fibreDegree X I hf ht hl K _ f (IsLocalRing.closedPoint K)).symm.trans (hd K _ f)
    have he : f.left (IsLocalRing.closedPoint K) = t := T.left.fromSpecResidueField_apply t (j (IsLocalRing.closedPoint K))
    rwa [he] at e

theorem fieldDegreeIff {k : Type u} [Field k] (X : SchemeOverRing k)
    (hc : IsCurve X.hom) (hs : Smooth X.hom) (hp : IsProper X.hom) (T : SchemeOverRing k)
    (I : (space X T).IdealSheafData) (d : ℕ) :
    Degree (I.subschemeι ≫ proj X T) d ↔ Relative X I ∧ HasDegree X I d :=
  degreeIff X (fieldCurve X.hom hc hs hp) hp T I d

theorem lineDegreeIff (T : SchemeOverRing (ULift.{u} ℤ)) :
    let X := projectiveSpace (Spec (.of (ULift.{u} ℤ))) 1
    ∀ (I : (space X T).IdealSheafData) (d : ℕ),
      Degree (I.subschemeι ≫ proj X T) d ↔ Relative X I ∧ HasDegree X I d := by
  let S := Spec (.of (ULift.{u} ℤ))
  have : IsNoetherianRing (ULift.{u} ℤ) := isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm
  exact degreeIff (projectiveSpace S 1) (projectiveLine S).2 (projectiveLine S).1 T

end GeoVolumeTwo.MODA03
