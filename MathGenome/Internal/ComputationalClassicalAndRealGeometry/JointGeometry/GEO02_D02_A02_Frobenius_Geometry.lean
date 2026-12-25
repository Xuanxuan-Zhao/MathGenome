import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_A02_Frobenius_Geometry
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_A02_Simple

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open scoped WeierstrassCurve.Affine

universe u v
set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false

namespace JointGeometry.ShortWeierstrass.Frobenius.Geometry

open Specs.JointGeometry.ShortWeierstrass
open Specs.JointGeometry.ShortWeierstrass.Frobenius
open Specs.JointGeometry.ShortWeierstrass.Cubic (chartRatio)
open Specs.JointGeometry.PlaneCurveCharts (chartPolynomials equation)
open Specs.SchemeFoundations.ProjectiveDehomogenization (Coordinates coordinate)
open private chart imagePoint chartPull chartPull_mem chartPull_eq chartPull_congr chartPoint_eq
  short_equation_chart chart_equation_vanishes chart_constants specPoint_chart specPoint_ratio
  pointChart ratio_self from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_A01_Cubic
open private polynomialKernel polynomialSurjective from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_04_Charts
open private fromSpec_factor fromSpec_pullback from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_04_Charts
open private fieldPoint_ext from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_A01_Regular

attribute [local instance] Classical.decEq
set_option linter.style.haveILetI false

local notation "Data" => Specs.JointGeometry.ShortWeierstrass.Data
local notation "Point" => Specs.JointGeometry.ShortWeierstrass.Point
local notation "coordinates" => Specs.JointGeometry.ShortWeierstrass.coordinates
local notation "specPoint" => Specs.JointGeometry.ShortWeierstrass.specPoint
local notation "scheme" => Specs.JointGeometry.ShortWeierstrass.scheme
local notation "structureMap" => Specs.JointGeometry.ShortWeierstrass.structureMap
local notation "planeCurve" => Specs.JointGeometry.ShortWeierstrass.planeCurve
local notation "weierstrass" => Specs.JointGeometry.ShortWeierstrass.weierstrass
local notation "Endomorphism" => Specs.JointGeometry.ShortWeierstrass.Endomorphism
local notation "degree" => Specs.JointGeometry.ShortWeierstrass.degree
local notation "origin" => Specs.JointGeometry.ShortWeierstrass.origin
local notation "frobenius" => Specs.JointGeometry.ShortWeierstrass.frobenius

private theorem coordinates_injective {K L : Type u} [Field K] [Field L] [Algebra K L]
    (E : Data K) : Function.Injective (fun P : Point E L => coordinates P) := by
  intro P Q h
  cases P <;> cases Q
  · rfl
  · have hh := congrFun h 2
    change (0 : L) = 1 at hh
    exact (zero_ne_one hh).elim
  · have hh := congrFun h 2
    change (1 : L) = 0 at hh
    exact (one_ne_zero hh).elim
  · have hx := congrFun h 0
    have hy := congrFun h 1
    dsimp [Specs.JointGeometry.ShortWeierstrass.coordinates] at hx hy
    subst_vars
    rfl

variable {k : Type u} [Field k] [Fintype k]

private theorem pow_fixed_iff {L : Type u} [Field L] [Algebra k L] (z : L) :
    z ^ Fintype.card k = z ↔ z ∈ Set.range (algebraMap k L) := by
  let f : Polynomial k := Polynomial.X ^ Fintype.card k - Polynomial.X
  have hne : Polynomial.X ^ Fintype.card k - Polynomial.X ≠ (0 : Polynomial L) :=
    FiniteField.X_pow_card_sub_X_ne_zero L Fintype.one_lt_card
  have hs : f.Splits := by
    rw [Polynomial.splits_iff_card_roots]
    change (Polynomial.X ^ Fintype.card k - Polynomial.X : Polynomial k).roots.card = _
    rw [FiniteField.roots_X_pow_card_sub_X, FiniteField.X_pow_card_sub_X_natDegree_eq k]
    · simp
    · exact Fintype.one_lt_card
  have hr := hs.roots_map (algebraMap k L)
  change (f.map (algebraMap k L)).roots = _ at hr
  rw [FiniteField.roots_X_pow_card_sub_X k] at hr
  have hm : f.map (algebraMap k L) = Polynomial.X ^ Fintype.card k - Polynomial.X := by
    simp [f]
  rw [hm] at hr
  have he : z ^ Fintype.card k = z ↔
      (Polynomial.X ^ Fintype.card k - Polynomial.X : Polynomial L).IsRoot z := by
    simp [Polynomial.IsRoot, sub_eq_zero]
  rw [he, ← Polynomial.mem_roots hne, hr]
  simp [Set.mem_range]

private def chartFrobInput {K : Type u} [Field K] [Algebra k K]
    (E : Data k) (i : Fin 3) :
    Coordinates K i →+* Γ(scheme (extend (L := K) E), chart (extend E) i) :=
  let R := Γ(scheme (extend (L := K) E), chart (extend E) i)
  let c := chartPolynomials (planeCurve (extend (L := K) E)) i
  eval₂Hom (c.comp C) (fun j => (c (X j) : R) ^ Fintype.card k)

private theorem chartFrobInput_coordinate {K : Type u} [Field K] [Algebra k K]
    (E : Data k) (i j : Fin 3) :
    chartFrobInput (K := K) E i (coordinate K i j) =
      chartRatio (extend E) i j ^ Fintype.card k := by
  by_cases h : j = i
  · subst j
    rw [ratio_self]
    simp [chartFrobInput, coordinate]
  · simp [chartFrobInput, coordinate, h, chartRatio]

set_option backward.isDefEq.respectTransparency true in
private theorem chartFrobInput_equation {K : Type u} [Field K] [Algebra k K]
    (E : Data k) (i : Fin 3) :
    chartFrobInput (K := K) E i (equation (planeCurve (extend (L := K) E)) i) = 0 := by
  let E' := extend (L := K) E
  let R := Γ(scheme E', chart E' i)
  let c := chartPolynomials (planeCurve E') i
  let b : k →+* R := (c.comp C).comp (algebraMap k K)
  letI : Algebra k R := b.toAlgebra
  let F : R →+* R := (FiniteField.frobeniusAlgHom k R).toRingHom
  have hA : F (c (C E'.A)) = c (C E'.A) :=
    (FiniteField.frobeniusAlgHom k R).commutes E.A
  have hB : F (c (C E'.B)) = c (C E'.B) :=
    (FiniteField.frobeniusAlgHom k R).commutes E.B
  have hz := congrArg F (chart_equation_vanishes E' i)
  rw [map_zero, short_equation_chart] at hz
  rw [short_equation_chart]
  simp only [map_sub, map_add, map_mul, map_pow] at hz ⊢
  simp only [chartFrobInput_coordinate]
  have hC (t : K) : chartFrobInput E i (C t) = c (C t) := eval₂Hom_C _ _ _
  rw [hC, hC]
  rw [hA, hB] at hz
  simpa only [show ∀ r : R, F r = r ^ Fintype.card k from fun _ => rfl] using hz

private def chartFrob {K : Type u} [Field K] [Algebra k K] (E : Data k) (i : Fin 3) :
    Γ(scheme (extend (L := K) E), chart (extend E) i) →+*
      Γ(scheme (extend (L := K) E), chart (extend E) i) :=
  let E' := extend (L := K) E
  let c := chartPolynomials (planeCurve E') i
  c.liftOfSurjective (polynomialSurjective (planeCurve E') i)
    ⟨chartFrobInput E i, by
      rw [polynomialKernel]
      exact Ideal.span_le.mpr fun f hf =>
        RingHom.mem_ker.mpr ((Set.mem_singleton_iff.mp hf).symm ▸ chartFrobInput_equation E i)⟩

private theorem chartFrob_polynomial {K : Type u} [Field K] [Algebra k K]
    (E : Data k) (i : Fin 3) (p : Coordinates K i) :
    chartFrob (K := K) E i (chartPolynomials (planeCurve (extend E)) i p) = chartFrobInput E i p :=
  RingHom.liftOfSurjective_comp_apply _ _ _ _

private theorem chartFrob_ratio {K : Type u} [Field K] [Algebra k K]
    (E : Data k) (i j : Fin 3) :
    chartFrob (K := K) E i (chartRatio (extend E) i j) =
      chartRatio (extend E) i j ^ Fintype.card k :=
  (chartFrob_polynomial E i _).trans (chartFrobInput_coordinate E i j)

private theorem chartFrob_constant {K : Type u} [Field K] [Algebra k K]
    (E : Data k) (i : Fin 3) (t : K) :
    chartFrob (K := K) E i (chartPolynomials (planeCurve (extend E)) i (C t)) =
      chartPolynomials (planeCurve (extend E)) i (C t) := by
  rw [chartFrob_polynomial]
  exact eval₂Hom_C _ _ _


private def pointCoordinates {L : Type u} [Field L] {W : WeierstrassCurve.Affine L} :
    W.Point → Fin 3 → L
  | .zero => ![0, 1, 0]
  | .some x y _ => ![x, y, 1]

private theorem coordinates_eq {K L : Type u} [Field K] [Field L] [Algebra K L]
    {E : Data K} (P : Point E L) : coordinates P = pointCoordinates P := by
  cases P <;> rfl

private def pointCongr {L : Type u} [Field L] {W V : WeierstrassCurve.Affine L}
    (h : W = V) : W.Point ≃+ V.Point := by
  subst V
  exact AddEquiv.refl _

private theorem pointCongr_symm {L : Type u} [Field L] {W V : WeierstrassCurve.Affine L}
    (h : W = V) : (pointCongr h).symm = pointCongr h.symm := by
  subst V
  rfl

private theorem pointCongr_coordinates {L : Type u} [Field L] {W V : WeierstrassCurve.Affine L}
    (h : W = V) (P : W.Point) :
    pointCoordinates (pointCongr h P) = pointCoordinates P := by
  subst V
  rfl

omit [Fintype k] in
private theorem baseChange_eq {K L : Type u} [Field K] [Field L] [Algebra k K] [Algebra K L]
    [Algebra k L] [IsScalarTower k K L] (E : Data k) :
    (weierstrass (extend (L := K) E).A (extend (L := K) E).B).toAffine⁄L =
      (weierstrass E.A E.B).toAffine⁄L := by
  change (weierstrass (extend (L := K) E).A (extend (L := K) E).B).map (algebraMap K L) =
    (weierstrass E.A E.B).map (algebraMap k L)
  rw [IsScalarTower.algebraMap_eq k K L, ← WeierstrassCurve.map_map]
  congr 1
  simp [Specs.JointGeometry.ShortWeierstrass.weierstrass, extend, WeierstrassCurve.map]

private def pointFrob {K L : Type u} [Field K] [Field L] [Algebra k K] [Algebra K L]
    (E : Data k) : Point (extend (L := K) E) L →+ Point (extend (L := K) E) L := by
  letI : Algebra k L := ((algebraMap K L).comp (algebraMap k K)).toAlgebra
  letI : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq' rfl
  let e := pointCongr (baseChange_eq (K := K) (L := L) E)
  exact e.symm.toAddMonoidHom.comp ((frobenius E L).comp e.toAddMonoidHom)

private theorem pointFrob_coordinates {K L : Type u} [Field K] [Field L]
    [Algebra k K] [Algebra K L] (E : Data k) (P : Point (extend (L := K) E) L) (i : Fin 3) :
    coordinates (pointFrob E P) i = coordinates P i ^ Fintype.card k := by
  letI : Algebra k L := ((algebraMap K L).comp (algebraMap k K)).toAlgebra
  letI : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq' rfl
  let h := baseChange_eq (K := K) (L := L) E
  simp only [coordinates_eq, pointFrob, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
  change pointCoordinates ((pointCongr h).symm (frobenius E L (pointCongr h P))) i =
    pointCoordinates P i ^ Fintype.card k
  rw [pointCongr_symm, pointCongr_coordinates]
  have e := congrFun (pointCongr_coordinates h P) i
  rw [← coordinates_eq (pointCongr h P)] at e
  rw [← e]
  simpa only [coordinates_eq] using
    (JointGeometry.ShortWeierstrass.frobenius_coordinates (E := E) (L := L) (pointCongr h P) i)

private abbrev affineChart {K : Type u} [Field K] (E : Data K) (i : Fin 3) :
    IsAffineOpen (chart E i) :=
  (JointGeometry.PlaneCurveCharts.chartCover (planeCurve E)).1 i

private theorem chart_fromSpec_mem {K : Type u} [Field K] (E : Data K) (i : Fin 3)
    (y : Spec Γ(scheme E, chart E i)) : (affineChart E i).fromSpec y ∈ chart E i := by
  change (affineChart E i).fromSpec y ∈ (chart E i : Set (scheme E))
  rw [← (affineChart E i).range_fromSpec]
  exact ⟨y, rfl⟩

private theorem chart_base {K : Type u} [Field K] (E : Data K) (i : Fin 3) :
    (affineChart E i).fromSpec ≫ structureMap E =
      Spec.map ((Scheme.ΓSpecIso (.of K)).inv ≫
        (structureMap E).appLE ⊤ (chart E i) (by simp)) := by
  have h := IsAffineOpen.SpecMap_appLE_fromSpec (structureMap E)
    (isAffineOpen_top _) (affineChart E i) (by simp)
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp] at h
  exact h.symm

private def chartMap {K : Type u} [Field K] [Algebra k K] (E : Data k) (i : Fin 3) :
    Spec Γ(scheme (extend (L := K) E), chart (extend E) i) ⟶ scheme (extend (L := K) E) :=
  Spec.map (CommRingCat.ofHom (chartFrob E i)) ≫ (affineChart (extend E) i).fromSpec

private theorem chartMap_over_base {K : Type u} [Field K] [Algebra k K] (E : Data k) (i : Fin 3) :
    chartMap (K := K) E i ≫ structureMap (extend E) =
      (affineChart (extend E) i).fromSpec ≫ structureMap (extend E) := by
  rw [chartMap, Category.assoc, chart_base, ← Spec.map_comp]
  congr 1
  ext t
  change chartFrob (K := K) E i (((Scheme.ΓSpecIso (.of K)).inv ≫
    (structureMap (extend E)).appLE ⊤ (chart (extend E) i) (by simp)) t) = _
  rw [← chart_constants]
  exact chartFrob_constant E i t

open private ratio_relation from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_A01_Cubic

private theorem specPoint_mem_iff {K L : Type u} [Field K] [Field L] [Algebra K L]
    {E : Data K} (P : Point E L) (i : Fin 3) :
    imagePoint (specPoint P) ∈ chart E i ↔ coordinates P i ≠ 0 := by
  rw [chartPull_mem (specPoint P) (specPoint_chart P), specPoint_ratio]

private theorem specPoint_ratio_on {K L : Type u} [Field K] [Field L] [Algebra K L]
    {E : Data K} (P : Point E L) (i j : Fin 3) (hi : imagePoint (specPoint P) ∈ chart E i) :
    chartPull (specPoint P) hi (chartRatio E i j) = coordinates P j / coordinates P i := by
  apply (eq_div_iff ((specPoint_mem_iff P i).mp hi)).mpr
  have h := congrArg (Scheme.stalkClosedPointTo (specPoint P))
    (ratio_relation E (pointChart P) i j _ (specPoint_chart P) hi)
  simp only [map_mul] at h
  change (((scheme E).presheaf.germ _ _ hi) ≫ Scheme.stalkClosedPointTo (specPoint P))
      (chartRatio E i j) *
    (((scheme E).presheaf.germ _ _ (specPoint_chart P)) ≫ Scheme.stalkClosedPointTo (specPoint P))
      (chartRatio E (pointChart P) i) =
    (((scheme E).presheaf.germ _ _ (specPoint_chart P)) ≫ Scheme.stalkClosedPointTo (specPoint P))
      (chartRatio E (pointChart P) j) at h
  rw [← chartPull_eq (specPoint P) hi,
    ← chartPull_eq (specPoint P) (specPoint_chart P), specPoint_ratio, specPoint_ratio] at h
  exact h

private theorem chartMap_realizes {K L : Type u} [Field K] [Field L]
    [Algebra k K] [Algebra K L] (E : Data k) (i : Fin 3)
    (b : Spec (.of L) ⟶ Spec Γ(scheme (extend (L := K) E), chart (extend E) i))
    (P : Point (extend (L := K) E) L)
    (hb : b ≫ (affineChart (extend E) i).fromSpec = specPoint P) :
    b ≫ chartMap E i = specPoint (pointFrob E P) := by
  let E' := extend (L := K) E
  let a := affineChart E' i
  let g := b ≫ chartMap E i
  let Q := pointFrob E P
  have hi : imagePoint (specPoint P) ∈ chart E' i := by
    rw [← hb]
    exact chart_fromSpec_mem E' i _
  have hg : imagePoint g ∈ chart E' i := by
    exact chart_fromSpec_mem E' i _
  have hQ : imagePoint (specPoint Q) ∈ chart E' i := by
    rw [specPoint_mem_iff, pointFrob_coordinates]
    exact pow_ne_zero _ ((specPoint_mem_iff P i).mp hi)
  have he : b = Spec.map (chartPull (specPoint P) hi) :=
    (cancel_mono a.fromSpec).mp (hb.trans (fromSpec_factor a (specPoint P) hi).symm)
  refine chartPoint_eq (E := E') (g₁ := g) (g₂ := specPoint Q) ?_ ?_ hg hQ ?_
  · dsimp only [g]
    rw [Category.assoc, chartMap_over_base, ← Category.assoc, hb]
    exact JointGeometry.ShortWeierstrass.specPoint_over_base P
  · exact JointGeometry.ShortWeierstrass.specPoint_over_base Q
  · intro j
    have hf : g = Spec.map (CommRingCat.ofHom (chartFrob E i) ≫ chartPull (specPoint P) hi) ≫
        a.fromSpec := by
      dsimp only [g, chartMap]
      rw [he, ← Category.assoc, ← Spec.map_comp]
    have hn := fromSpec_pullback a
      (CommRingCat.ofHom (chartFrob E i) ≫ chartPull (specPoint P) hi) (hf ▸ hg)
    have hpb : chartPull g hg = CommRingCat.ofHom (chartFrob E i) ≫ chartPull (specPoint P) hi := by
      exact (chartPull_congr hf hg (hf ▸ hg)).trans hn
    rw [hpb, ConcreteCategory.comp_apply]
    change chartPull (specPoint P) hi (chartFrob E i (chartRatio E' i j)) = _
    rw [chartFrob_ratio, map_pow, specPoint_ratio_on, specPoint_ratio_on,
      pointFrob_coordinates, pointFrob_coordinates, div_pow]


private def basePoint {K : Type u} [Field K] [Algebra k K] (E : Data k) :
    Point E k →+ Point (extend (L := K) E) K :=
  (pointCongr (baseChange_eq (K := K) (L := K) E).symm).toAddMonoidHom.comp
    (WeierstrassCurve.Affine.Point.map (W' := (weierstrass E.A E.B).toAffine) (Algebra.ofId k K))

omit [Fintype k] in
private theorem basePoint_coordinates {K : Type u} [Field K] [Algebra k K]
    (E : Data k) (P : Point E k) (i : Fin 3) :
    coordinates (basePoint (K := K) E P) i = algebraMap k K (coordinates P i) := by
  simp only [coordinates_eq, basePoint, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
  change pointCoordinates (pointCongr (baseChange_eq (K := K) (L := K) E).symm
    (WeierstrassCurve.Affine.Point.map (W' := (weierstrass E.A E.B).toAffine)
      (Algebra.ofId k K) P)) i = _
  rw [pointCongr_coordinates]
  cases P <;> fin_cases i <;>
    simp [pointCoordinates, WeierstrassCurve.Affine.Point.map]

omit [Fintype k] in
private theorem point_from_coordinates {K : Type u} [Field K] [Algebra k K]
    (E : Data k) (P : Point (extend (L := K) E) K)
    (h : ∀ i : Fin 3, coordinates P i ∈ Set.range (algebraMap k K)) :
    ∃ Q : Point E k, basePoint E Q = P := by
  cases P with
  | zero => exact ⟨0, map_zero _⟩
  | some x y hxy =>
    obtain ⟨a, ha⟩ := h 0
    obtain ⟨b, hb⟩ := h 1
    change algebraMap k K a = x at ha
    change algebraMap k K b = y at hb
    have hn : ((weierstrass E.A E.B).toAffine⁄K).Nonsingular
        (Algebra.ofId k K a) (Algebra.ofId k K b) := by
      rw [← baseChange_eq (K := K) (L := K) E]
      exact ha.symm ▸ hb.symm ▸ hxy
    have hn' := ((weierstrass E.A E.B).toAffine.baseChange_nonsingular
      (Algebra.ofId k K).injective a b).mp hn
    let Q : Point E k := .some a b hn'
    refine ⟨Q, coordinates_injective _ (funext fun i => ?_)⟩
    change coordinates (basePoint E Q) i = coordinates (.some x y hxy : Point (extend E) K) i
    rw [basePoint_coordinates]
    fin_cases i <;> first | exact ha | exact hb | exact map_one _

theorem fixedPoints : FixedPoints.{u} := by
  intro k _ _ _ E π hπ P
  constructor
  · intro hP
    have hm (i : Fin 3) : coordinates P i ∈ Set.range (algebraMap k (AlgebraicClosure k)) :=
      (pow_fixed_iff _).mp ((hπ _ P i).symm.trans (congrArg (fun P => coordinates P i) hP))
    obtain ⟨Q, hQ⟩ := point_from_coordinates E P hm
    exact ⟨Q, fun i => hQ ▸ basePoint_coordinates E Q i⟩
  · rintro ⟨Q, hQ⟩
    apply coordinates_injective _
    funext i
    change coordinates (π.mapPoint (AlgebraicClosure k) P) i = coordinates P i
    rw [hπ _ P i, hQ i]
    exact (pow_fixed_iff _).mpr ⟨coordinates Q i, rfl⟩

private def cover {K : Type u} [Field K] (E : Data K) : (scheme E).OpenCover :=
  Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) (Fin 3)
    (fun i => Spec Γ(scheme E, chart E i)) (fun i => (affineChart E i).fromSpec)
    (by
      intro x
      have hx := (JointGeometry.PlaneCurveCharts.chartCover (planeCurve E)).2
      have hm : x ∈ (⨆ i, chart E i) := by rw [hx]; trivial
      obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hm
      have hi' : x ∈ Set.range (affineChart E i).fromSpec :=
        (affineChart E i).range_fromSpec.symm ▸ hi
      obtain ⟨y, hy⟩ := hi'
      exact ⟨i, y, hy⟩)
    (fun _ => inferInstance)

private theorem chartMaps_agree {K : Type u} [Field K] [Algebra k K]
    (E : Data k) (i j : Fin 3) :
    pullback.fst ((affineChart (extend (L := K) E) i).fromSpec)
      ((affineChart (extend (L := K) E) j).fromSpec) ≫ chartMap E i =
    pullback.snd _ _ ≫ chartMap E j := by
  let E' := extend (L := K) E
  let a := (affineChart E' i).fromSpec
  let b := (affineChart E' j).fromSpec
  let l := pullback.fst a b
  let r := pullback.snd a b
  have lr : l ≫ a = r ≫ b := pullback.condition
  letI : IsIntegral (scheme E') := JointGeometry.ShortWeierstrass.scheme_integral E'
  letI : IsReduced (Spec Γ(scheme E', chart E' i)) := isReduced_of_isOpenImmersion a
  letI : IsReduced (pullback a b) := isReduced_of_isOpenImmersion l
  apply fieldPoint_ext (E := E') (l ≫ a ≫ structureMap E')
  · rw [Category.assoc, chartMap_over_base]
  · rw [Category.assoc, chartMap_over_base, ← Category.assoc, ← lr, Category.assoc]
  · intro L _ _ t ht
    obtain ⟨P, hP⟩ := (JointGeometry.ShortWeierstrass.Cubic.fieldPoints E' L).2
      (t ≫ l ≫ a) |>.mp (by simpa only [Category.assoc] using ht)
    rw [← Category.assoc, ← Category.assoc]
    exact (chartMap_realizes E i (t ≫ l) P (by simpa only [Category.assoc] using hP.symm)).trans
      (chartMap_realizes E j (t ≫ r) P
        (by rw [Category.assoc, ← lr]; exact hP.symm)).symm

private def curveFrob {K : Type u} [Field K] [Algebra k K] (E : Data k) :
    Endomorphism (extend (L := K) E) where
  hom := (cover (extend E)).glueMorphisms (chartMap E) (chartMaps_agree E)
  over_base := by
    apply (cover (extend (L := K) E)).hom_ext
    intro i
    rw [← Category.assoc, Scheme.Cover.ι_glueMorphisms]
    exact chartMap_over_base E i
  mapPoint := fun _ _ _ => pointFrob E
  realizes := by
    intro L _ _ P
    let i := pointChart P
    let a := affineChart (extend (L := K) E) i
    have hP := specPoint_chart P
    have hb := fromSpec_factor a (specPoint P) hP
    calc
      specPoint P ≫ _ = _ := congrArg (fun g => g ≫ _) hb.symm
      _ = _ := by
        rw [Category.assoc]
        exact congrArg (fun g => Spec.map (chartPull (specPoint P) hP) ≫ g)
          ((cover (extend E)).ι_glueMorphisms (chartMap E) (chartMaps_agree E) i)
      _ = _ := chartMap_realizes E i _ P hb

theorem existsFrobenius : ExistsFrobenius.{u} := by
  intro k _ _ _ E
  exact ⟨curveFrob E, fun _ _ _ P i => pointFrob_coordinates E P i⟩

open private maps_maximal from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_A02_Simple

private theorem coordinateFrobenius_unique {E : Data k} (π : Endomorphism (geometric E))
    (hπ : IsCoordinateFrobenius π) : π.hom = (curveFrob E).hom := by
  letI : IsIntegral (scheme (geometric E)) :=
    JointGeometry.ShortWeierstrass.scheme_integral (geometric E)
  apply fieldPoint_ext (structureMap (geometric E)) _ _ π.over_base (curveFrob E).over_base
  intro L _ _ a ha
  obtain ⟨P, rfl⟩ := (JointGeometry.ShortWeierstrass.Cubic.fieldPoints (geometric E) L).2 a |>.mp ha
  rw [π.realizes, (curveFrob E).realizes]
  congr 1
  apply coordinates_injective _
  funext i
  exact (hπ L P i).trans (pointFrob_coordinates E P i).symm

private theorem chart_comp_curveFrob {K : Type u} [Field K] [Algebra k K]
    (E : Data k) (i : Fin 3) :
    (affineChart (extend (L := K) E) i).fromSpec ≫ (curveFrob E).hom = chartMap E i :=
  (cover (extend E)).ι_glueMorphisms (chartMap E) (chartMaps_agree E) i

private theorem curveFrob_preserves_chart {K : Type u} [Field K] [Algebra k K]
    (E : Data k) (i : Fin 3) :
    chart (extend (L := K) E) i ≤ (curveFrob E).hom ⁻¹ᵁ chart (extend E) i := by
  intro x hx
  change x ∈ (chart (extend (L := K) E) i : Set (scheme (extend E))) at hx
  rw [← (affineChart (extend (L := K) E) i).range_fromSpec] at hx
  obtain ⟨y, rfl⟩ := hx
  change ((affineChart (extend E) i).fromSpec ≫ (curveFrob E).hom) y ∈ chart (extend E) i
  rw [chart_comp_curveFrob]
  exact chart_fromSpec_mem (extend E) i _

private theorem curveFrob_app {K : Type u} [Field K] [Algebra k K]
    (E : Data k) (i : Fin 3) :
    (curveFrob E).hom.appLE (chart (extend (L := K) E) i) (chart (extend E) i)
      (curveFrob_preserves_chart E i) = CommRingCat.ofHom (chartFrob E i) := by
  let a := affineChart (extend (L := K) E) i
  apply Spec.map_injective
  apply (cancel_mono a.fromSpec).mp
  exact (IsAffineOpen.SpecMap_appLE_fromSpec (curveFrob E).hom a a
    (curveFrob_preserves_chart E i)).trans (chart_comp_curveFrob E i)

private theorem curveFrob_germ {K : Type u} [Field K] [Algebra k K]
    (E : Data k) (i : Fin 3) (x : scheme (extend (L := K) E))
    (hx : x ∈ chart (extend E) i) (s : Γ(scheme (extend (L := K) E), chart (extend E) i)) :
    (curveFrob E).hom.stalkMap x ((scheme (extend (L := K) E)).presheaf.germ (chart (extend E) i)
      ((curveFrob E).hom x) (curveFrob_preserves_chart E i hx) s) =
      (scheme (extend E)).presheaf.germ _ x hx (chartFrob E i s) := by
  rw [Scheme.Hom.germ_stalkMap_apply]
  change _ = (scheme (extend (L := K) E)).presheaf.germ (chart (extend E) i) x hx
    ((CommRingCat.ofHom (chartFrob (K := K) E i)) s)
  rw [← curveFrob_app (K := K) E i]
  unfold Scheme.Hom.appLE
  rw [ConcreteCategory.comp_apply]
  exact (ConcreteCategory.congr_hom
    ((scheme (extend (L := K) E)).presheaf.germ_res
      (homOfLE (curveFrob_preserves_chart E i)) x hx) _).symm

set_option backward.isDefEq.respectTransparency true in
private theorem polynomial_image_in_range {K R : Type u} {σ : Type v}
    [CommRing K] [CommRing R] (F : R →+* R) (m : MvPolynomial σ K →+* R)
    (hC : ∀ t, m (C t) ∈ Set.range F) (hX : ∀ j, m (X j) ∈ Set.range F)
    (p : MvPolynomial σ K) : m p ∈ Set.range F := by
  induction p using MvPolynomial.induction_on with
  | C a => exact hC a
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨a + b, (F.map_add a b).trans ?_⟩
    exact (congrArg₂ (· + ·) ha hb).trans (m.map_add p q).symm
  | mul_X p j hp =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hX j
    refine ⟨a * b, (F.map_mul a b).trans ?_⟩
    exact (congrArg₂ (· * ·) ha hb).trans (m.map_mul p (X j)).symm

private theorem chartFrob_isPower {K : Type u} [Field K] [Algebra k K] [IsAlgClosed K]
    (E : Data k) (i : Fin 3)
    (s : Γ(scheme (extend (L := K) E), chart (extend E) i)) :
    ∃ r : Γ(scheme (extend (L := K) E), chart (extend E) i),
      r ^ Fintype.card k = chartFrob E i s := by
  let E' := extend (L := K) E
  let R := Γ(scheme E', chart E' i)
  let c : Coordinates K i →+* R := chartPolynomials (planeCurve E') i
  obtain ⟨p, rfl⟩ := polynomialSurjective (planeCurve E') i s
  change ∃ r : R, r ^ Fintype.card k = chartFrob E i (c p)
  rw [chartFrob_polynomial]
  letI : Algebra k R := ((c.comp C).comp (algebraMap k K)).toAlgebra
  let F : R →+* R := (FiniteField.frobeniusAlgHom k R).toRingHom
  have hpow (r : R) : F r = r ^ Fintype.card k := rfl
  change chartFrobInput E i p ∈ Set.range F
  apply polynomial_image_in_range F (chartFrobInput E i) ?_ ?_ p
  · intro a
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq a (Fintype.card_pos (α := k))
    refine ⟨c (C b), ?_⟩
    rw [hpow, ← map_pow c, ← map_pow (C : K →+* Coordinates K i), hb]
    exact ((chartFrob_polynomial E i (C a)).symm.trans (chartFrob_constant E i a)).symm
  · intro j
    refine ⟨c (X j), ?_⟩
    change c (X j) ^ Fintype.card k = chartFrobInput (K := K) E i (X j)
    exact (eval₂Hom_X' (c.comp C) (fun j => c (X j) ^ Fintype.card k) j).symm

private theorem curveFrob_stalk_isPower {E : Data k} (x : scheme (geometric E))
    (t : (scheme (geometric E)).presheaf.stalk ((curveFrob E).hom x)) :
    ∃ w : (scheme (geometric E)).presheaf.stalk x,
      w ^ Fintype.card k = (curveFrob E).hom.stalkMap x t := by
  let E' := geometric E
  let f : scheme E' ⟶ scheme E' := (curveFrob E).hom
  have hxCover : x ∈ (⨆ i, chart E' i) := by
    rw [(JointGeometry.PlaneCurveCharts.chartCover (planeCurve E')).2]
    trivial
  obtain ⟨i, hx⟩ := TopologicalSpace.Opens.mem_iSup.mp hxCover
  have hy : f x ∈ chart E' i := curveFrob_preserves_chart E i hx
  let R := Γ(scheme E', chart E' i)
  let S := (scheme E').presheaf.stalk (f x)
  let p := ((affineChart E' i).primeIdealOf ⟨f x, hy⟩).asIdeal.primeCompl
  change ↥S at t
  letI : Algebra R S := (scheme E').presheaf.algebra_section_stalk ⟨f x, hy⟩
  letI : IsLocalization p S := (affineChart E' i).isLocalization_stalk ⟨f x, hy⟩
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj p (show S from t)
  let g : R ⟶ S := (scheme E').presheaf.germ (chart E' i) (f x) hy
  let g₀ : R ⟶ (scheme E').presheaf.stalk x := (scheme E').presheaf.germ (chart E' i) x hx
  have hg (s : R) : f.stalkMap x (g.hom s) =
      g₀.hom (chartFrob (K := AlgebraicClosure k) E i s) :=
    curveFrob_germ E i x hx s
  change t * g b = g a at hab
  have he : f.stalkMap x (t * g b) = f.stalkMap x (g a) :=
    congrArg (f.stalkMap x) hab
  rw [map_mul, hg b.val, hg a] at he
  obtain ⟨a', ha⟩ := chartFrob_isPower (K := AlgebraicClosure k) E i a
  obtain ⟨b', hb⟩ := chartFrob_isPower (K := AlgebraicClosure k) E i b.val
  rw [← ha, ← hb, map_pow, map_pow] at he
  have hu : IsUnit (f.stalkMap x (g b)) :=
    (IsLocalization.map_units S b).map (f.stalkMap x).hom
  rw [hg b.val, ← hb, map_pow, isUnit_pow_iff Fintype.card_pos.ne'] at hu
  obtain ⟨v, hv⟩ := hu
  rw [← hv] at he
  refine ⟨g₀.hom a' * ↑v⁻¹, ?_⟩
  apply (Units.mul_left_inj (v ^ Fintype.card k)).mp
  rw [Units.val_pow_eq_pow_val, he, ← mul_pow]
  simp [mul_assoc]

theorem frobeniusDifferential : FrobeniusDifferential.{u} := by
  intro k _ _ _ E π hπ x
  rw [coordinateFrobenius_unique π hπ]
  rintro ⟨t, ht, hn⟩
  obtain ⟨w, hw⟩ := curveFrob_stalk_isPower x t
  apply hn
  rw [← hw]
  have ht' := maps_maximal
    ((curveFrob E).hom.stalkMap x).hom ht
  rw [← hw] at ht'
  have hm := (Ideal.IsPrime.pow_mem_iff_mem (I := IsLocalRing.maximalIdeal _)
    inferInstance _ Fintype.card_pos).mp ht'
  exact Ideal.pow_le_pow_right Fintype.one_lt_card (Ideal.pow_mem_pow hm _)

open Specs.JointGeometry.ShortWeierstrass.Cubic (originValue)
open Specs.JointGeometry.ShortWeierstrass.Frobenius.Geometry
open private endomorphism_atOrigin from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_A02_Simple

theorem originChartAction : OriginChartActionSpec.{u} := by
  intro k _ _ _ E π hπ
  unfold OriginChartAction
  dsimp only
  rw [coordinateFrobenius_unique π hπ]
  refine ⟨curveFrob_preserves_chart E 2, fun hx => ?_⟩
  let W := geometric E
  let o := originValue W
  let s : Γ(scheme W, chart W 1) := chartRatio W 1 0
  let g := (scheme W).presheaf.germ (chart W 1) o hx
  refine ⟨curveFrob_preserves_chart E 1 hx, ?_⟩
  exact (curveFrob_germ E 1 o hx s).trans <|
    (congrArg g.hom (chartFrob_ratio (K := AlgebraicClosure k) E 1 0)).trans (map_pow g.hom s _)

open Specs.JointGeometry.ShortWeierstrass.Differential
open Specs.JointGeometry.ShortWeierstrass.Regular (Square)

theorem oneSubDegree : OneSubDegree.{u} := by
  intro k _ _ hk E _ π hπ
  let K := AlgebraicClosure k
  let W := geometric E
  have hc : 3 < ringChar K := by rwa [← Algebra.ringChar_eq k K]
  obtain ⟨n, hn⟩ := (JointGeometry.ShortWeierstrass.Regular.additiveOperations hc W π π).2
  obtain ⟨f, hf⟩ := (JointGeometry.ShortWeierstrass.Regular.additiveOperations hc W
    (Specs.JointGeometry.ShortWeierstrass.CurveDegree.idEndomorphism W) n).1
  have hsub (L : Type u) [Field L] [Algebra K L] (P : Point W L) :
      f.mapPoint L P = P - π.mapPoint L P := by
    rw [hf, hn]
    rfl
  refine ⟨f, hsub, ?_⟩
  obtain ⟨s, hs⟩ := JointGeometry.ShortWeierstrass.Regular.addition hc W
  let l : scheme W ⟶ Square W := pullback.lift f.hom π.hom (by rw [f.over_base, π.over_base])
  have he : l ≫ s = 𝟙 _ := by
    apply fieldPoint_ext (structureMap W)
    · rw [Category.assoc, hs.1]
      simp [l, f.over_base]
    · exact Category.id_comp _
    · intro L _ _ a ha
      obtain ⟨P, rfl⟩ := (JointGeometry.ShortWeierstrass.Cubic.fieldPoints W L).2 a |>.mp ha
      rw [Category.comp_id, ← Category.assoc]
      have e := hs.2 L (f.mapPoint L P) (π.mapPoint L P) (specPoint P ≫ l)
        (by simp [l, f.realizes]) (by simp [l, π.realizes])
      simpa only [hsub, sub_add_cancel] using e
  have hd : NonzeroDifferentialAt f.hom (originValue W) := by
    obtain ⟨a, ⟨ha, ha1⟩, _⟩ := JointGeometry.ShortWeierstrass.Differential.originTangentCoordinates W 1
    have h1 : (a ≫ l) ≫ pullback.fst _ _ = a ≫ f.hom := by simp [l]
    have h2 : (a ≫ l) ≫ pullback.snd _ _ = a ≫ π.hom := by simp [l]
    have h0 : originCoordinate (a ≫ π.hom) = 0 := by
      by_contra hv
      exact frobeniusDifferential hk π hπ _ <|
        (JointGeometry.ShortWeierstrass.Differential.originDifferentialCriterion W π).mpr
          ⟨a, ha, hv⟩
    have hsum := (JointGeometry.ShortWeierstrass.Differential.additionDifferential hc W s hs
      (a ≫ l) (h1.symm ▸ endomorphism_atOrigin f a ha)
      (h2.symm ▸ endomorphism_atOrigin π a ha)).2
    rw [Category.assoc, he, Category.comp_id, h1, h2, h0, add_zero, ha1] at hsum
    exact (JointGeometry.ShortWeierstrass.Differential.originDifferentialCriterion W f).mpr
      ⟨a, ha, hsum ▸ one_ne_zero⟩
  refine ⟨hd, ?_⟩
  have hdcard := (JointGeometry.ShortWeierstrass.Differential.kernelCard hc W f hd).2
  rw [← hdcard]
  symm
  apply Nat.card_congr
  have hmem (Q : Point E k) : f.mapPoint K (basePoint E Q) = 0 := by
    rw [hsub, sub_eq_zero]
    exact ((fixedPoints hk π hπ (basePoint E Q)).mpr ⟨Q, basePoint_coordinates E Q⟩).symm
  apply Equiv.ofBijective (fun Q : Point E k => (⟨basePoint E Q, hmem Q⟩ :
    {P : Point W K // f.mapPoint K P = 0}))
  constructor
  · intro P Q h
    apply coordinates_injective _
    funext i
    change coordinates P i = coordinates Q i
    apply (algebraMap k K).injective
    rw [← basePoint_coordinates, ← basePoint_coordinates]
    exact congrArg (fun p : {P : Point W K // f.mapPoint K P = 0} => coordinates p.val i) h
  · rintro ⟨P, hP⟩
    have heq : π.mapPoint K P = P := (sub_eq_zero.mp ((hsub K P).symm.trans hP)).symm
    obtain ⟨Q, hQ⟩ := (fixedPoints hk π hπ P).mp heq
    refine ⟨Q, Subtype.ext (coordinates_injective _ (funext fun i => ?_))⟩
    exact (basePoint_coordinates E Q i).trans (hQ i).symm

end JointGeometry.ShortWeierstrass.Frobenius.Geometry
