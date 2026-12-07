import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.FiniteProjectiveLineModel
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.IntegralCurves
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteIntegralClosureOfAffineDomain
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperProjectiveSpace
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteProper
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Localization.Integral

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Specs.SchemeFoundations.FiniteProjectiveLineModel
open SchemeFoundations.Specs.IntegralCurves
open SchemeFoundations.Specs.IntegralSchemeDimension (functionFieldAlgebra)

namespace SchemeFoundations.FiniteProjectiveLineModel

universe u

noncomputable section

private theorem exists_parameter {k : Type u} [Field k] (F : FieldExtension k) :
    ∃ t : F.carrier, Transcendental k t ∧
      Module.Finite ↥(IntermediateField.adjoin k ({t} : Set F.carrier)) F.carrier := by
  have h : Algebra.Transcendental k F.carrier :=
    trdeg_ne_zero_iff.mp (by rw [F.trdeg]; exact one_ne_zero)
  obtain ⟨t, ht⟩ := h
  let T := IntermediateField.adjoin k ({t} : Set F.carrier)
  have hi : AlgebraicIndependent k (fun _ : Unit ↦ t) :=
    algebraicIndependent_unique_type_iff.mpr ht
  have hb := hi.isTranscendenceBasis_of_lift_trdeg_le_of_finite (by simp [F.trdeg])
  have hr : Set.range (fun _ : Unit ↦ t) = {t} := by simp
  have : Algebra.IsAlgebraic T F.carrier := by
    exact Eq.mp (congrArg (fun U : Set F.carrier ↦
      Algebra.IsAlgebraic ↥(IntermediateField.adjoin k U) F.carrier) hr) hb.isAlgebraic_field
  have : Algebra.EssFiniteType k F.carrier := IntermediateField.fg_top_iff.mp F.fg
  have : Algebra.EssFiniteType T F.carrier := Algebra.EssFiniteType.of_comp k T F.carrier
  exact ⟨t, ht, Algebra.finite_of_essFiniteType_of_isAlgebraic⟩

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

private abbrev rationalSubfield (k : Type u) [Field k] [Algebra k K] (t : K) :=
  IntermediateField.adjoin k ({t} : Set K)

private theorem rationalSubfield_inv (t : K) :
    rationalSubfield k t⁻¹ = rationalSubfield k t := by
  apply le_antisymm
  · exact IntermediateField.adjoin_le_iff.mpr
      (Set.singleton_subset_iff.mpr (IntermediateField.inv_mem _ (IntermediateField.mem_adjoin_simple_self k t)))
  · apply IntermediateField.adjoin_le_iff.mpr
    apply Set.singleton_subset_iff.mpr
    change t ∈ IntermediateField.adjoin k ({t⁻¹} : Set K)
    simpa only [inv_inv] using
      (IntermediateField.inv_mem _ (IntermediateField.mem_adjoin_simple_self k t⁻¹))

private theorem parameter_transcendental {t : K} (ht : Transcendental k t) (b : Bool) :
    Transcendental k (parameter t b) := by
  cases b
  · exact ht
  · exact fun h ↦ ht (IsAlgebraic.inv_iff.mp h)

private abbrev evalInSubfield (t : K) : Polynomial k →ₐ[k] rationalSubfield k t :=
  Polynomial.aeval (IntermediateField.AdjoinSimple.gen k t)

private theorem evalInSubfield_comp (t : K) :
    (rationalSubfield k t).val.comp (evalInSubfield (k := k) t) = Polynomial.aeval t := by
  ext
  simp [IntermediateField.AdjoinSimple.gen]

private theorem evalInSubfield_fractionRing {t : K} (ht : Transcendental k t) :
    letI := (evalInSubfield (k := k) t).toRingHom.toAlgebra
    IsFractionRing (Polynomial k) (rationalSubfield k t) := by
  let := (evalInSubfield (k := k) t).toRingHom.toAlgebra
  have he (p : Polynomial k) :
      ((algebraMap (Polynomial k) (rationalSubfield k t) p : rationalSubfield k t) : K) =
        Polynomial.aeval t p := DFunLike.congr_fun (evalInSubfield_comp t) p
  have : FaithfulSMul (Polynomial k) (rationalSubfield k t) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (fun x y h ↦
      (transcendental_iff_injective.mp ht) (by rw [← he, ← he, h]))
  apply IsFractionRing.of_field
  intro z
  obtain ⟨p, q, e⟩ := (IntermediateField.mem_adjoin_simple_iff k (z : K)).mp z.property
  exact ⟨p, q, Subtype.ext (by simpa only [IntermediateField.coe_div, he] using e)⟩

private theorem chart_properties {t : K} (ht : Transcendental k t)
    (hf : Module.Finite (rationalSubfield k t) K) (b : Bool) :
    letI := chartAlgebra k t b
    Module.Finite (Polynomial k) (chartRing k t b) ∧
      IsFractionRing (chartRing k t b) K ∧ IsIntegrallyClosed (chartRing k t b) := by
  let s := parameter t b
  have hfin : Module.Finite (rationalSubfield k s) K := by
    cases b
    · exact hf
    · change Module.Finite (rationalSubfield k t⁻¹) K
      rw [rationalSubfield_inv]
      exact hf
  let := chartAlgebra k t b
  let := (evalInSubfield (k := k) s).toRingHom.toAlgebra
  have := evalInSubfield_fractionRing (parameter_transcendental ht b)
  have : IsScalarTower (Polynomial k) (rationalSubfield k s) K :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (DFunLike.congr_fun (evalInSubfield_comp s) a).symm
  have : IsScalarTower k (Polynomial k) K :=
    IsScalarTower.of_algebraMap_eq fun a ↦ ((chartEvaluation k t b).commutes a).symm
  exact ⟨(finiteIntegralClosureOfAffineDomain k (Polynomial k) (rationalSubfield k s) K).1,
    integralClosure.isFractionRing_of_finite_extension (rationalSubfield k s) K,
    integralClosure.isIntegrallyClosedOfFiniteExtension (rationalSubfield k s)⟩

private abbrev laurentEval (k : Type u) [Field k] [Algebra k K] {t : K} (ht : t ≠ 0) :
    LaurentPolynomial k →+* K :=
  LaurentPolynomial.eval₂ (algebraMap k K) (Units.mk0 t ht)

private abbrev overlapClosure (k : Type u) [Field k] [Algebra k K] {t : K} (ht : t ≠ 0) :=
  letI := (laurentEval k ht).toAlgebra
  integralClosure (LaurentPolynomial k) K

private abbrev polynomialToLaurent (k : Type u) [Field k] (b : Bool) :
    Polynomial k →+* LaurentPolynomial k :=
  if b then LaurentPolynomial.invert.toRingEquiv.toRingHom.comp Polynomial.toLaurent
  else Polynomial.toLaurent

private theorem laurentEval_comp {t : K} (ht : t ≠ 0) (b : Bool) :
    (laurentEval k ht).comp (polynomialToLaurent k b) = (chartEvaluation k t b).toRingHom := by
  apply Polynomial.ringHom_ext
  · intro c
    cases b <;> simp [polynomialToLaurent]
  · cases b
    · simp [polynomialToLaurent, parameter]
    · simp [polynomialToLaurent, parameter, Polynomial.toLaurent_X, LaurentPolynomial.invert_T]

private abbrev overlapMap (k : Type u) [Field k] [Algebra k K] {t : K} (ht : t ≠ 0)
    (b : Bool) : chartRing k t b →+* overlapClosure k ht := by
  letI := chartAlgebra k t b
  letI := (laurentEval k ht).toAlgebra
  letI := (polynomialToLaurent k b).toAlgebra
  haveI : IsScalarTower (Polynomial k) (LaurentPolynomial k) K :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (DFunLike.congr_fun (laurentEval_comp ht b) a).symm
  exact (chartRing k t b).val.toRingHom.codRestrict _ fun x ↦ x.property.tower_top

private theorem laurent_isLocalization (k : Type u) [Field k] (b : Bool) :
    letI := (polynomialToLaurent k b).toAlgebra
    IsLocalization.Away (Polynomial.X : Polynomial k) (LaurentPolynomial k) := by
  cases b
  · exact LaurentPolynomial.isLocalization
  · exact (IsLocalization.isLocalization_iff_of_ringEquiv (Submonoid.powers (Polynomial.X : Polynomial k))
      (LaurentPolynomial.invert (R := k)).toRingEquiv).mp (LaurentPolynomial.isLocalization (R := k))

private theorem overlap_localization {t : K} (ht : t ≠ 0) (b : Bool) :
    letI := (overlapMap k ht b).toAlgebra
    IsLocalization.Away (algebraMap (Polynomial k) (chartRing k t b) Polynomial.X)
      (overlapClosure k ht) := by
  let := chartAlgebra k t b
  let := (laurentEval k ht).toAlgebra
  let := (polynomialToLaurent k b).toAlgebra
  let := (overlapMap k ht b).toAlgebra
  have : IsScalarTower (Polynomial k) (LaurentPolynomial k) K :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (DFunLike.congr_fun (laurentEval_comp ht b) a).symm
  have := laurent_isLocalization k b
  have hunit : IsUnit (algebraMap (Polynomial k) K Polynomial.X) := by
    change IsUnit (Polynomial.aeval (parameter t b) Polynomial.X)
    cases b <;> simp [parameter, isUnit_iff_ne_zero, ht]
  have : IsLocalization.Away (algebraMap (Polynomial k) K Polynomial.X) K :=
    IsLocalization.self (Submonoid.powers_le.mpr hunit)
  have : IsScalarTower (chartRing k t b) (overlapClosure k ht) K :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hTower : IsScalarTower (Polynomial k) (chartRing k t b) (overlapClosure k ht) :=
    IsScalarTower.of_algebraMap_eq fun a ↦ Subtype.ext rfl
  exact @IsLocalization.Away.integralClosure (Polynomial k) _ K _ _ (LaurentPolynomial k) K
    _ _ _ _ _ _ _ _ Polynomial.X _ _ _ _ hTower


section TwoOpenGluing

variable {W : Scheme.{u}} {V : Bool → Scheme.{u}} (i : ∀ b, W ⟶ V b)
    [∀ b, IsOpenImmersion (i b)]

private abbrev gluingDiagram := WidePushoutShape.wideSpan W V i

private instance : ∀ {a b} (m : a ⟶ b), IsOpenImmersion ((gluingDiagram i).map m) := by
  intro a b m
  cases m
  · change IsOpenImmersion (𝟙 ((gluingDiagram i).obj _))
    infer_instance
  · exact inferInstanceAs (IsOpenImmersion (i _))

private abbrev glued := colimit (gluingDiagram i)

private abbrev inclusion (b : Bool) : V b ⟶ glued i :=
  colimit.ι (gluingDiagram i) (some b)

private instance (b : Bool) : IsOpenImmersion (inclusion i b) :=
  (Scheme.IsLocallyDirected.openCover (gluingDiagram i)).map_prop (some b)

private theorem overlap_condition (b c : Bool) :
    i b ≫ inclusion i b = i c ≫ inclusion i c :=
  (WidePushout.arrow_ι i b).trans (WidePushout.arrow_ι i c).symm

private theorem inclusion_surjective (x : glued i) : ∃ (b : Bool) (y : V b), inclusion i b y = x := by
  obtain ⟨b, y, hy⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (gluingDiagram i) x
  cases b with
  | some b => exact ⟨b, y, hy⟩
  | none =>
    refine ⟨false, i false y, ?_⟩
    rw [← Scheme.Hom.comp_apply, WidePushout.arrow_ι]
    exact hy

private theorem inclusion_eq_iff {b c : Bool} (h : b ≠ c) (x : V b) (y : V c) :
    inclusion i b x = inclusion i c y ↔ ∃ z : W, i b z = x ∧ i c z = y := by
  rw [Scheme.IsLocallyDirected.ι_eq_ι_iff]
  constructor
  · rintro ⟨j, f, g, z, h₁, h₂⟩
    cases f
    · cases g
      · exact (h rfl).elim
    · cases g
      exact ⟨z, h₁, h₂⟩
  · rintro ⟨z, rfl, rfl⟩
    exact ⟨none, .init _, .init _, z, rfl, rfl⟩

private def chartCover : (glued i).OpenCover where
  I₀ := Bool
  X := V
  f := inclusion i
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    exact ⟨inclusion_surjective i, inferInstance⟩

private theorem openSquare {D X U Y : Scheme.{u}} {s : D ⟶ U} {j : D ⟶ X}
    {l : U ⟶ Y} {f : X ⟶ Y} [IsOpenImmersion l] [IsOpenImmersion j]
    (hc : s ≫ l = j ≫ f) (hr : Set.range j = f ⁻¹' Set.range l) :
    IsPullback s j l f :=
  IsOpenImmersion.isPullback s j l f hc.symm (TopologicalSpace.Opens.ext hr.symm)

private theorem glued_overlap :
    IsPullback (i false) (i true) (inclusion i false) (inclusion i true) := by
  apply openSquare (overlap_condition i false true)
  ext y
  change (∃ z, i true z = y) ↔ ∃ x, inclusion i false x = inclusion i true y
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨i false z, congrArg (fun m : W ⟶ glued i ↦ m z) (overlap_condition i false true)⟩
  · rintro ⟨x, hx⟩
    obtain ⟨z, _, hz⟩ := (inclusion_eq_iff i (by decide) x y).mp hx
    exact ⟨z, hz⟩

private def glueMap {Y : Scheme.{u}} (f : ∀ b, V b ⟶ Y)
    (h : i false ≫ f false = i true ≫ f true) : glued i ⟶ Y :=
  WidePushout.desc (i false ≫ f false) f (by intro b; cases b; exacts [rfl, h.symm])

@[reassoc]
private theorem inclusion_glueMap {Y : Scheme.{u}} (f : ∀ b, V b ⟶ Y)
    (h : i false ≫ f false = i true ≫ f true) (b : Bool) :
    inclusion i b ≫ glueMap i f h = f b :=
  WidePushout.ι_desc _ _ _ _ b

end TwoOpenGluing


open Specs.SchemeFoundations
open Specs.SchemeFoundations.RelativeProjectiveSpace
open TopologicalSpace

private theorem localizationSpec {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (a : A) [IsLocalization.Away a B] :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A B))) := by
  let e := IsLocalization.algEquiv (Submonoid.powers a) (Localization.Away a) B
  have he : e.toRingEquiv.toRingHom.comp (algebraMap A (Localization.Away a)) = algebraMap A B :=
    e.toAlgHom.comp_algebraMap
  rw [← he, CommRingCat.ofHom_comp, Spec.map_comp]
  change IsOpenImmersion ((Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op).hom ≫ _)
  infer_instance

variable {t : K} (ht : t ≠ 0)

private abbrev overlapInclusion (k : Type u) [Field k] [Algebra k K] {t : K} (ht : t ≠ 0)
    (b : Bool) : Spec (.of (overlapClosure k ht)) ⟶ Spec (.of (chartRing k t b)) :=
  Spec.map (CommRingCat.ofHom (overlapMap k ht b))

private instance (b : Bool) : IsOpenImmersion (overlapInclusion k ht b) := by
  let := (overlapMap k ht b).toAlgebra
  have := overlap_localization (k := k) ht b
  exact localizationSpec (algebraMap (Polynomial k) (chartRing k t b) Polynomial.X)

private abbrev baseInclusion (k : Type u) [Field k] (b : Bool) :=
  GluedAffineLines.chart k .inversion b

private instance (b : Bool) : IsOpenImmersion (baseInclusion k b) :=
  (SchemeFoundations.GluedAffineLines.charts_are_open_and_cover k .inversion).1 b

private abbrev baseOverlap (k : Type u) [Field k] (b : Bool) :
    GluedAffineLines.laurentSpectrum k ⟶ GluedAffineLines.affineLine k :=
  Spec.map (CommRingCat.ofHom (polynomialToLaurent k b))

private theorem baseOverlap_eq (k : Type u) [Field k] :
    baseOverlap k false = GluedAffineLines.punctureInclusion k ∧
      baseOverlap k true = (GluedAffineLines.overlapIso k .inversion).hom ≫
        GluedAffineLines.punctureInclusion k := by
  have H : GluedAffineLines.punctureInclusion k = baseOverlap k false :=
    SchemeFoundations.GluedAffineLines.puncture_inclusion_eq_spec_map k
  refine ⟨H.symm, ?_⟩
  rw [H]
  let φ := CommRingCat.ofHom (Polynomial.toLaurent (R := k))
  let ψ := CommRingCat.ofHom (LaurentPolynomial.invert (R := k)).toRingEquiv.toRingHom
  change Spec.map (φ ≫ ψ) = Spec.map ψ ≫ Spec.map φ
  exact Spec.map_comp φ ψ

private theorem baseOverlap_pullback (k : Type u) [Field k] {b c : Bool} (h : b ≠ c) :
    IsPullback (baseOverlap k b) (baseOverlap k c) (baseInclusion k b) (baseInclusion k c) := by
  have hp : IsPullback (GluedAffineLines.punctureInclusion k)
      ((GluedAffineLines.overlapIso k .inversion).hom ≫ GluedAffineLines.punctureInclusion k)
      (baseInclusion k false) (baseInclusion k true) :=
    SchemeFoundations.GluedAffineLines.overlap_is_pullback k .inversion
  rw [← (baseOverlap_eq k).2, ← (baseOverlap_eq k).1] at hp
  cases b <;> cases c
  · exact (h rfl).elim
  · exact hp
  · exact hp.flip
  · exact (h rfl).elim

private theorem proj_overlap (b : Bool) :
    overlapInclusion k ht b ≫ chartProjection k t b =
      Spec.map (CommRingCat.ofHom (algebraMap (LaurentPolynomial k) (overlapClosure k ht))) ≫
        baseOverlap k b := by
  simp only [overlapInclusion, chartProjection, baseOverlap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact RingHom.ext fun a ↦ Subtype.ext (DFunLike.congr_fun (laurentEval_comp ht b) a).symm

private theorem proj_condition :
    overlapInclusion k ht false ≫ chartProjection k t false ≫ baseInclusion k false =
      overlapInclusion k ht true ≫ chartProjection k t true ≫ baseInclusion k true := by
  calc
    _ = (_ ≫ baseOverlap k false) ≫ baseInclusion k false := by
      rw [← Category.assoc, proj_overlap ht]
    _ = (_ ≫ baseOverlap k true) ≫ baseInclusion k true := by
      rw [Category.assoc, Category.assoc,
        (baseOverlap_pullback k (b := false) (c := true) (by decide)).w]
    _ = _ := by rw [← proj_overlap ht, Category.assoc]

private abbrev model := glued (overlapInclusion k ht)

private abbrev modelChart (b : Bool) := inclusion (overlapInclusion k ht) b

private def toGluedLine : model (k := k) ht ⟶ GluedAffineLines.projectiveLineModel k :=
  glueMap (overlapInclusion k ht) (fun b ↦ chartProjection k t b ≫ baseInclusion k b)
    (proj_condition ht)

@[reassoc]
private theorem chart_toGluedLine (b : Bool) :
    modelChart ht b ≫ toGluedLine ht = chartProjection k t b ≫ baseInclusion k b :=
  inclusion_glueMap _ _ _ _

private theorem baseOverlap_range (k : Type u) [Field k] (b : Bool) :
    Set.range (baseOverlap k b) = (PrimeSpectrum.basicOpen (Polynomial.X : Polynomial k) : Set (PrimeSpectrum (Polynomial k))) := by
  let := (polynomialToLaurent k b).toAlgebra
  have := laurent_isLocalization k b
  exact PrimeSpectrum.localization_away_comap_range _ _

private theorem overlap_range (b : Bool) :
    Set.range (overlapInclusion k ht b) =
      chartProjection k t b ⁻¹' Set.range (baseOverlap k b) := by
  let := (overlapMap k ht b).toAlgebra
  have := overlap_localization (k := k) ht b
  rw [baseOverlap_range]
  exact (PrimeSpectrum.localization_away_comap_range (overlapClosure k ht) _).trans
    (congrArg SetLike.coe (PrimeSpectrum.comap_basicOpen
      (algebraMap (Polynomial k) (chartRing k t b)) Polynomial.X)).symm

private theorem chart_pullback (b : Bool) :
    IsPullback (chartProjection k t b) (modelChart ht b) (baseInclusion k b) (toGluedLine ht) := by
  apply openSquare (chart_toGluedLine ht b).symm
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨chartProjection k t b y,
      (congrArg (fun m : _ ⟶ GluedAffineLines.projectiveLineModel k ↦ m y)
        (chart_toGluedLine ht b)).symm⟩
  · intro hx
    obtain ⟨c, y, rfl⟩ := inclusion_surjective (overlapInclusion k ht) x
    by_cases hc : c = b
    · subst c
      exact ⟨y, rfl⟩
    · have H := baseOverlap_pullback k (Ne.symm hc)
      have hr : Set.range (baseOverlap k c) = baseInclusion k c ⁻¹' Set.range (baseInclusion k b) := by
        have hs : Function.Surjective ⇑H.isoPullback.hom :=
          H.isoPullback.hom.homeomorph.surjective
        rw [← H.isoPullback_hom_snd, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
          Set.range_eq_univ.mpr hs, Set.image_univ]
        exact IsOpenImmersion.range_pullbackSnd _ _
      have hy : y ∈ Set.range (overlapInclusion k ht c) := by
        rw [overlap_range, hr]
        change (chartProjection k t c ≫ baseInclusion k c) y ∈ Set.range (baseInclusion k b)
        rw [← chart_toGluedLine ht c]
        exact hx
      obtain ⟨z, rfl⟩ := hy
      exact ⟨overlapInclusion k ht b z,
        congrArg (fun m : _ ⟶ model ht ↦ m z) (overlap_condition (overlapInclusion k ht) b c)⟩

private def lineCover (k : Type u) [Field k] : (GluedAffineLines.projectiveLineModel k).OpenCover where
  I₀ := Bool
  X _ := GluedAffineLines.affineLine k
  f := baseInclusion k
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    exact ⟨(SchemeFoundations.GluedAffineLines.charts_are_open_and_cover k .inversion).2,
      fun b ↦ (SchemeFoundations.GluedAffineLines.charts_are_open_and_cover k .inversion).1 b⟩

set_option backward.isDefEq.respectTransparency false in
private theorem finite_toGluedLine (h : Transcendental k t)
    (hf : Module.Finite (rationalSubfield k t) K) : IsFinite (toGluedLine (k := k) ht) := by
  refine (IsZariskiLocalAtTarget.iff_of_openCover (P := @IsFinite.{u}) (lineCover k)).mpr fun b ↦ ?_
  have hchart : IsFinite (chartProjection k t b) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr (chart_properties h hf b).1)
  let E := (chart_pullback (k := k) ht b).flip.isoPullback
  have he : E.hom ≫ (lineCover k).pullbackHom (toGluedLine (k := k) ht) b =
      chartProjection k t b := (chart_pullback (k := k) ht b).flip.isoPullback_hom_snd
  exact (MorphismProperty.cancel_left_of_respectsIso @IsFinite E.hom _).mp (he.symm ▸ hchart)

private theorem model_integral : IsIntegral (model (k := k) ht) := by
  let W := Spec (CommRingCat.of (overlapClosure k ht))
  let z := genericPoint W
  let m := modelChart (k := k) ht false (overlapInclusion k ht false z)
  have hm (b : Bool) : modelChart ht b (overlapInclusion k ht b z) = m :=
    congrArg (fun g : W ⟶ model ht ↦ g z) (overlap_condition (overlapInclusion k ht) b false)
  have hgen : IsGenericPoint m (Set.univ : Set (model ht)) := by
    rw [isGenericPoint_def]
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨b, y, rfl⟩ := inclusion_surjective (overlapInclusion k ht) x
    have H := (genericPoint_spec (Spec (CommRingCat.of (chartRing k t b)))).image
      (modelChart ht b).continuous
    rw [← genericPoint_eq_of_isOpenImmersion (overlapInclusion k ht b), hm,
      Set.image_univ] at H
    rw [H.def]
    exact subset_closure (Set.mem_range_self y)
  have : IrreducibleSpace (model ht) := (irreducibleSpace_def _).mpr hgen.isIrreducible
  let cov := chartCover (overlapInclusion k ht)
  have (i : cov.I₀) : IsReduced (cov.X i) := by
    change IsReduced (Spec (CommRingCat.of (chartRing k t i)))
    infer_instance
  have : IsReduced (model ht) := IsReduced.of_openCover _ cov
  exact isIntegral_of_irreducibleSpace_of_isReduced _

private theorem model_normal (h : Transcendental k t)
    (hf : Module.Finite (rationalSubfield k t) K) :
    Specs.SchemeFoundations.NormalSchemes.isNormal (model (k := k) ht) := by
  intro x
  obtain ⟨b, y, rfl⟩ := inclusion_surjective (overlapInclusion k ht) x
  let A := CommRingCat.of (chartRing k t b)
  have : IsIntegral (model (k := k) ht) := model_integral ht
  change PrimeSpectrum A at y
  have := y.isPrime
  have : IsIntegrallyClosed A := (chart_properties h hf b).2.2
  have : IsIso ((modelChart ht b).stalkMap y) :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp (inferInstance :
      IsOpenImmersion (modelChart ht b))).2 y
  let E := asIso ((modelChart ht b).stalkMap y) ≪≫ Spec.stalkIso A y
  have : IsIntegrallyClosed (Localization.AtPrime y.asIdeal) :=
    isIntegrallyClosed_of_isLocalization _ y.asIdeal.primeCompl y.asIdeal.primeCompl_le_nonZeroDivisors
  exact ⟨inferInstance, IsIntegrallyClosed.of_equiv E.commRingCatIsoToRingEquiv.symm⟩

set_option backward.isDefEq.respectTransparency false in
private theorem affineFieldEquiv (h : Transcendental k t)
    (hf : Module.Finite (rationalSubfield k t) K) :
    let q := chartProjection k t false ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k))
    letI := functionFieldAlgebra q
    Nonempty ((Spec (CommRingCat.of (chartRing k t false))).functionField ≃ₐ[k] K) := by
  let A := CommRingCat.of (chartRing k t false)
  let X := Spec A
  let c : CommRingCat.of k ⟶ A :=
    CommRingCat.ofHom ((algebraMap (Polynomial k) A).comp Polynomial.C)
  have : IsDomain A := inferInstanceAs (IsDomain (chartRing k t false))
  let : Algebra k A := c.hom.toAlgebra
  let : Algebra A X.functionField :=
    (StructureSheaf.toStalk A (genericPoint X)).hom.toAlgebra
  have : IsFractionRing A X.functionField := functionField_isFractionRing_of_affine A
  have : IsFractionRing A K := (chart_properties h hf false).2.1
  have : IsScalarTower k A K := IsScalarTower.of_algebraMap_eq fun a ↦ by
    change algebraMap k K a = Polynomial.aeval t (Polynomial.C a)
    simp
  let q := chartProjection k t false ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k))
  have hq : q = Spec.map c := (Spec.map_comp _ _).symm
  let := functionFieldAlgebra q
  have : IsScalarTower k A X.functionField := IsScalarTower.of_algebraMap_eq fun a ↦ by
    change ((Scheme.ΓSpecIso (.of k)).inv ≫ q.appTop ≫
      X.presheaf.germ ⊤ (genericPoint X) trivial) a =
        (algebraMap A X.functionField) (c a)
    rw [hq, ← Scheme.ΓSpecIso_inv_naturality_assoc]
    rfl
  exact ⟨(IsLocalization.algEquiv (nonZeroDivisors A) X.functionField K).restrictScalars k⟩

private theorem modelFieldEquiv (h : Transcendental k t)
    (hf : Module.Finite (rationalSubfield k t) K) [IsIntegral (model (k := k) ht)]
    (p : model (k := k) ht ⟶ Spec (CommRingCat.of k))
    (hp : modelChart ht false ≫ p =
      chartProjection k t false ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k))) :
    letI := functionFieldAlgebra p
    Nonempty ((model (k := k) ht).functionField ≃ₐ[k] K) := by
  let j := modelChart (k := k) ht false
  let X := Spec (CommRingCat.of (chartRing k t false))
  let Y := model (k := k) ht
  have : IsDominant j := ⟨j.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace j⟩
  let g := SchemeFoundations.IntegralCurves.genericStalkMap j
  have : IsIso g := by
    dsimp only [g, SchemeFoundations.IntegralCurves.genericStalkMap,
      SchemeFoundations.Specs.IntegralCurves.genericStalkMap]
    infer_instance
  let := functionFieldAlgebra p
  let := functionFieldAlgebra (j ≫ p)
  let e : Y.functionField ≃ₐ[k] X.functionField :=
    AlgEquiv.ofRingEquiv (f := (asIso g).commRingCatIsoToRingEquiv) fun a ↦ by
      change ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop ≫
        Y.presheaf.germ ⊤ (genericPoint Y) trivial ≫ g) a =
        ((Scheme.ΓSpecIso (.of k)).inv ≫ (j ≫ p).appTop ≫
          X.presheaf.germ ⊤ (genericPoint X) trivial) a
      simp only [g, SchemeFoundations.IntegralCurves.germ_top_genericStalkMap,
        ← Scheme.Hom.comp_appTop_assoc]
      rfl
  have hX :
      letI := functionFieldAlgebra (j ≫ p)
      Nonempty (X.functionField ≃ₐ[k] K) :=
    Eq.mpr (congrArg (fun r : X ⟶ Spec (CommRingCat.of k) ↦
      letI := functionFieldAlgebra r
      Nonempty (X.functionField ≃ₐ[k] K)) hp) (affineFieldEquiv h hf)
  exact hX.map e.trans

set_option backward.isDefEq.respectTransparency false in
/-- The normal proper model obtained from the integral closures on the two
standard opens of the projective line. -/
theorem finiteModel : finiteModelType.{u} := by
  intro k _ F
  obtain ⟨t, ht, hfin⟩ := exists_parameter F
  let hn := ht.ne_zero
  obtain ⟨C⟩ := SchemeFoundations.RelativeProjectiveSpace.standardCharts (Spec (CommRingCat.of k)) 1
  obtain ⟨e, he⟩ := SchemeFoundations.RelativeProjectiveSpace.projectiveLine k C
  choose a ha hbase hcoord using he
  let f := toGluedLine (k := k) hn ≫ e.hom
  let p := f ≫ (projectiveSpace (Spec (CommRingCat.of k)) 1).hom
  have : IsIntegral (model (k := k) hn) := model_integral hn
  have : IsFinite (toGluedLine (k := k) hn) := finite_toGluedLine hn ht hfin
  have : IsFinite f := by dsimp [f]; infer_instance
  have : IsProper f := FiniteProper.isProper_of_isFinite f inferInstance
  have : IsProper (projectiveSpace (Spec (CommRingCat.of k)) 1).hom :=
    ProperProjectiveSpace.isProper _ _
  have : IsProper p := by dsimp [p]; infer_instance
  have hfield := modelFieldEquiv hn ht hfin p (by
    dsimp [p, f]
    simp only [Category.assoc, chart_toGluedLine_assoc, ← reassoc_of% (ha false), hbase false])
  have hd : topologicalKrullDim (model (k := k) hn) = 1 := by
    apply (SchemeFoundations.IntegralCurves.functionField_trdeg_iff p).mpr
    let := functionFieldAlgebra p
    obtain ⟨m⟩ := hfield
    exact m.trdeg_eq.trans F.trdeg
  let X : NormalProperCurve k :=
    { scheme := model hn
      structureMap := p
      isCurve := ⟨inferInstance, inferInstance, inferInstance, hd⟩
      normal := model_normal hn ht hfin
      proper := inferInstance }
  refine ⟨t, ht, hfin, X, f, C, inferInstance, rfl, hfield, e, a,
    modelChart hn, fun b ↦ ⟨ha b, hbase b, hcoord b⟩, ?_, ?_⟩
  · intro b
    rw [ha]
    exact (chart_pullback hn b).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) e
      (by simp) (by simp) (Category.id_comp _).symm (Category.id_comp _).symm
  · let := (laurentEval k hn).toAlgebra
    exact ⟨(overlapClosure k hn).toSubring, overlapMap k hn,
      fun b ↦ ⟨rfl, overlap_localization hn b⟩, glued_overlap (overlapInclusion k hn)⟩

end

end SchemeFoundations.FiniteProjectiveLineModel
