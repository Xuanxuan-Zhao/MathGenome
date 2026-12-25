import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_A01_Regular
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_A01_Translation

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry WeierstrassCurve.Affine

universe u

namespace JointGeometry.ShortWeierstrass.Regular

open Specs.JointGeometry.ShortWeierstrass.Regular

open private translation translation_over_base translation_realizes translation_on_generic_image
  closed_of_ne_generic pointMap specPoint_pointMap isCurve_structureMap genericPointOnCubic
  specPoint_genericPointOnCubic from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_A01_Translation

open Specs.SchemeFoundations.IntegralSchemeNormalization (genericPointMorphism)
open SchemeFoundations.Specs.IntegralSchemeDimension (functionFieldAlgebra)
open private genericRestriction from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.NormalCurveExtension
open private genericPointMorphism_dominant from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.NormalizationDominantFactorization

attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000

variable {k : Type u} [Field k] {E : Data k}

local instance (E : Data k) : IsProper (structureMap E) :=
  PlaneCurveCharts.proper (planeCurve E)

private theorem translation_fieldPoint [IsAlgClosed k]
    (T : Point E k) {L : Type u} [Field L] [Algebra k L] (P : Point E L) :
    specPoint P ≫ translation T = specPoint (P + pointMap (Algebra.ofId k L) T) := by
  by_cases h : specPoint P (IsLocalRing.closedPoint L) = genericPoint (scheme E)
  · exact translation_on_generic_image P h T
  let g := specPoint P
  let x := g (IsLocalRing.closedPoint L)
  have hx := closed_of_ne_generic x h
  let p := structureMap E
  let a := pointOfClosedPoint p x hx
  have ha : a ≫ p = 𝟙 _ := pointOfClosedPoint_comp .. 
  obtain ⟨Q, hQ⟩ := (Cubic.fieldPoints E k).2 a |>.mp (by simpa using ha)
  have hg : g ≫ p = Spec.map (CommRingCat.ofHom (algebraMap k L)) :=
    specPoint_over_base P
  have fact : Spec.map (CommRingCat.ofHom (algebraMap k L)) ≫ a = g := by
    rw [← hg]
    let m := (scheme E).descResidueField (Scheme.stalkClosedPointTo g)
    have e := Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField L (scheme E) g
    change Spec.map m ≫ (scheme E).fromSpecResidueField x = g at e
    rw [← e]
    simp only [a, pointOfClosedPoint, Category.assoc, ← SpecMap_residueFieldIsoBase_inv,
      ← Spec.map_comp_assoc, Iso.hom_inv_id_assoc]
  have eqP : pointMap (Algebra.ofId k L) Q = P := by
    apply (Cubic.fieldPoints E L).1
    change specPoint (pointMap (Algebra.ofId k L) Q) = g
    refine (specPoint_pointMap _ _).trans ?_
    change Spec.map (CommRingCat.ofHom (algebraMap k L)) ≫ Specs.JointGeometry.ShortWeierstrass.specPoint Q = g
    rw [hQ]
    exact fact
  rw [← eqP]
  refine (congrArg (fun t => t ≫ translation T) (specPoint_pointMap _ Q)).trans ?_
  rw [Category.assoc, translation_realizes, ← map_add]
  exact (specPoint_pointMap _ _).symm

private def squareMap (f g : scheme E ⟶ scheme E)
    (hf : f ≫ structureMap E = structureMap E)
    (hg : g ≫ structureMap E = structureMap E) : Square E ⟶ Square E :=
  pullback.lift (pullback.fst _ _ ≫ f) (pullback.snd _ _ ≫ g)
    (by simp only [Category.assoc, hf, hg, pullback.condition])

private abbrev squareBase (E : Data k) : Square E ⟶ Spec (.of k) :=
  pullback.fst _ _ ≫ structureMap E

private def pairPoint {L : Type u} [Field L] [Algebra k L] (P Q : Point E L) :
    Spec (.of L) ⟶ Square E :=
  pullback.lift (specPoint P) (specPoint Q) (by rw [specPoint_over_base, specPoint_over_base])

private theorem realize_pair {L : Type u} [Field L] [Algebra k L]
    {op : ∀ (L : Type u) [Field L] [Algebra k L], Point E L → Point E L → Point E L}
    {f : Square E ⟶ scheme E} (hf : Realizes E op f) (P Q : Point E L) :
    pairPoint P Q ≫ f = specPoint (op L P Q) := by
  exact hf.2 L P Q _ (by simp [pairPoint]) (by simp [pairPoint])

/-- Morphisms over the field from a reduced scheme are determined by their
values on residue-field points when the target is separated. -/
private theorem fieldPoint_ext {X : Scheme.{u}} [IsReduced X]
    (p : X ⟶ Spec (.of k)) (f g : X ⟶ scheme E)
    (hf : f ≫ structureMap E = p) (hg : g ≫ structureMap E = p)
    (h : ∀ (L : Type u) [Field L] [Algebra k L] (a : Spec (.of L) ⟶ X),
      a ≫ p = Spec.map (CommRingCat.ofHom (algebraMap k L)) → a ≫ f = a ≫ g) :
    f = g := by
  apply ext_of_fromSpecResidueField_eq f g (structureMap E) Set.univ dense_univ _ (hf.trans hg.symm)
  intro x _
  let a := X.fromSpecResidueField x
  let r := Spec.preimage (a ≫ p)
  letI : Algebra k (X.residueField x) := r.hom.toAlgebra
  exact @h (X.residueField x) _ ‹Algebra k (X.residueField x)› a (Spec.map_preimage _).symm

/-- Local realizations can be glued after checking their values over fields. -/
private theorem glue_local_addition [IsReduced (Square E)]
    (C : (Square E).OpenCover)
    (m : ∀ i, C.X i ⟶ scheme E)
    (hm : ∀ i, m i ≫ structureMap E = C.f i ≫ squareBase E)
    (hp : ∀ i (L : Type u) [Field L] [Algebra k L] (a : Spec (.of L) ⟶ C.X i)
      (P Q : Point E L),
      a ≫ C.f i ≫ pullback.fst _ _ = specPoint P →
      a ≫ C.f i ≫ pullback.snd _ _ = specPoint Q →
      a ≫ m i = specPoint (P + Q)) :
    ∃ f, Realizes E (fun L [Field L] [Algebra k L] P Q => P + Q) f := by
  have agree (i j : C.I₀) : pullback.fst (C.f i) (C.f j) ≫ m i =
      pullback.snd (C.f i) (C.f j) ≫ m j := by
    let l := pullback.fst (C.f i) (C.f j)
    let r := pullback.snd (C.f i) (C.f j)
    have lr : l ≫ C.f i = r ≫ C.f j := pullback.condition
    letI : IsReduced (C.X i) := isReduced_of_isOpenImmersion (C.f i)
    letI : IsReduced (pullback (C.f i) (C.f j)) := isReduced_of_isOpenImmersion l
    apply fieldPoint_ext (l ≫ C.f i ≫ squareBase E)
    · simp [hm, l]
    · rw [Category.assoc, hm, ← Category.assoc, ← lr, Category.assoc]
    · intro L _ _ a ha
      let w := a ≫ l ≫ C.f i
      have hb : w ≫ squareBase E = Spec.map (CommRingCat.ofHom (algebraMap k L)) := by
        simpa [w, Category.assoc] using ha
      obtain ⟨P, hP⟩ := (Cubic.fieldPoints E L).2
        (w ≫ pullback.fst _ _) |>.mp (by simpa [squareBase, Category.assoc] using hb)
      obtain ⟨Q, hQ⟩ := (Cubic.fieldPoints E L).2
        (w ≫ pullback.snd _ _) |>.mp (by
          simpa only [squareBase, Category.assoc, ← pullback.condition] using hb)
      have hw : a ≫ r ≫ C.f j = w := congrArg (fun x => a ≫ x) lr.symm
      exact (hp i L (a ≫ l) P Q
        (by simpa [w, Category.assoc] using hP.symm)
        (by simpa [w, Category.assoc] using hQ.symm)).trans
        (hp j L (a ≫ r) P Q
          (by simpa only [Category.assoc] using (congrArg (fun z => z ≫ pullback.fst _ _) hw).trans hP.symm)
          (by simpa only [Category.assoc] using (congrArg (fun z => z ≫ pullback.snd _ _) hw).trans hQ.symm)).symm
  let f := C.glueMorphisms m agree
  refine ⟨f, C.hom_ext _ _ (fun i => by rw [← Category.assoc, C.ι_glueMorphisms]; exact hm i),
    fun L _ _ P Q a hP hQ => ?_⟩
  let x := a (IsLocalRing.closedPoint L)
  let i := C.idx x
  have hx := C.covers x
  have hr : Set.range a ⊆ Set.range (C.f i) := by
    rintro _ ⟨y, rfl⟩
    rw [Subsingleton.elim y (IsLocalRing.closedPoint L)]
    exact hx
  let b := IsOpenImmersion.lift (C.f i) a hr
  have hb : b ≫ C.f i = a := IsOpenImmersion.lift_fac _ _ _
  calc
    a ≫ f = b ≫ m i := by rw [← hb, Category.assoc, C.ι_glueMorphisms]
    _ = specPoint (P + Q) := hp i L b P Q
      (by rw [← Category.assoc, hb, hP]) (by rw [← Category.assoc, hb, hQ])

open Specs.JointGeometry.ShortWeierstrass.Cubic (chartRatio)
open Specs.JointGeometry.PlaneCurveCharts (chartPolynomials equation)
open Specs.SchemeFoundations.ProjectiveDehomogenization (coordinate)
open private chart imagePoint chartPull chartPull_mem chartPull_eq chartPoint_eq chart_equation_map
  short_equation_chart chart_equation_vanishes chart_constants specPoint_chart specPoint_ratio
  pointChart chartPull_constant
  affine_nonsingular equation_short from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_A01_Cubic
open private chartEquiv polynomialSurjective from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_04_Charts
open private evaluateAt evaluateAt_comp evaluateAt_res evaluateAt_congr
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_A01_Translation
open private fromSpec_factor fromSpec_pullback pullback_eq_germ from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_04_Charts

open Opposite

private theorem secant_equation {R : Type*} [CommRing R] (x y x' y' A B s : R)
    (h : IsUnit (x' - x)) (hs : s * (x' - x) = y' - y)
    (h₁ : y ^ 2 = x ^ 3 + A * x + B) (h₂ : y' ^ 2 = x' ^ 3 + A * x' + B) :
    let X := s ^ 2 - x - x'
    let Y := s * (x - X) - y
    Y ^ 2 = X ^ 3 + A * X + B := by
  have ht : 2 * y * s + s ^ 2 * (x' - x) = x' ^ 2 + x' * x + x ^ 2 + A := by
    apply h.mul_left_cancel
    linear_combination (s * (x' - x) + y' + y) * hs + h₂ - h₁
  dsimp
  linear_combination h₁ + (s ^ 2 - x - x' - x) * ht

private abbrev fstSquare (E : Data k) : Square E ⟶ scheme E := pullback.fst _ _
private abbrev sndSquare (E : Data k) : Square E ⟶ scheme E := pullback.snd _ _

private def affinePairs (E : Data k) : (Square E).Opens :=
  fstSquare E ⁻¹ᵁ chart E 2 ⊓ sndSquare E ⁻¹ᵁ chart E 2

private def leftRatio (E : Data k) (i : Fin 3) : Γ(Square E, affinePairs E) :=
  (fstSquare E).appLE _ _ inf_le_left (chartRatio E 2 i)

private def rightRatio (E : Data k) (i : Fin 3) : Γ(Square E, affinePairs E) :=
  (sndSquare E).appLE _ _ inf_le_right (chartRatio E 2 i)

private def secantOpen (E : Data k) : (Square E).Opens :=
  (Square E).basicOpen (rightRatio E 0 - leftRatio E 0)

private theorem mem_secantOpen {L : Type u} [Field L] [Algebra k L]
    (P Q : Point E L) :
    pairPoint P Q (IsLocalRing.closedPoint L) ∈ secantOpen E ↔
      coordinates P 2 = 1 ∧ coordinates Q 2 = 1 ∧ coordinates P 0 ≠ coordinates Q 0 := by
  let a := pairPoint P Q
  let x := a (IsLocalRing.closedPoint L)
  have hleft : (a ≫ fstSquare E) = specPoint P := by simp [a, pairPoint]
  have hright : (a ≫ sndSquare E) = specPoint Q := by simp [a, pairPoint]
  have inChart (T : Point E L) :
      specPoint T (IsLocalRing.closedPoint L) ∈ chart E 2 ↔ coordinates T 2 = 1 := by
    cases T with
    | zero =>
      change imagePoint (specPoint (0 : Point E L)) ∈ chart E 2 ↔ (0 : L) = 1
      rw [chartPull_mem _ (specPoint_chart (0 : Point E L)), specPoint_ratio]
      change (0 : L) ≠ 0 ↔ (0 : L) = 1
      simp
    | some x y h =>
      change imagePoint (specPoint (.some x y h : Point E L)) ∈ chart E 2 ↔ (1 : L) = 1
      exact iff_of_true (specPoint_chart (.some x y h : Point E L)) rfl
  have happ : x ∈ affinePairs E ↔ coordinates P 2 = 1 ∧ coordinates Q 2 = 1 := by
    change ((a ≫ fstSquare E) (IsLocalRing.closedPoint L) ∈ chart E 2 ∧
      (a ≫ sndSquare E) (IsLocalRing.closedPoint L) ∈ chart E 2) ↔ _
    rw [hleft, hright, inChart, inChart]
  have ratios (hx : x ∈ affinePairs E) :
      evaluateAt a hx (rightRatio E 0 - leftRatio E 0) = coordinates Q 0 - coordinates P 0 := by
    rw [map_sub]
    have evalSide (T : Point E L) (f : Square E ⟶ scheme E) (hf : a ≫ f = specPoint T)
        (hle : affinePairs E ≤ f ⁻¹ᵁ chart E 2) :
        evaluateAt a hx (f.appLE _ _ hle (chartRatio E 2 0)) = coordinates T 0 := by
      rw [← ConcreteCategory.comp_apply, ← evaluateAt_comp a f hx hle,
        evaluateAt_congr hf _ (show specPoint T (IsLocalRing.closedPoint L) ∈ chart E 2 from
          hf ▸ hle hx)]
      cases T with
      | zero =>
        have ht := (inChart (0 : Point E L)).mp (hf ▸ hle hx)
        exact (zero_ne_one (show (0 : L) = 1 from ht)).elim
      | some z w h => exact specPoint_ratio (.some z w h : Point E L) 0
    rw [show evaluateAt a hx (rightRatio E 0) = coordinates Q 0 from evalSide Q _ hright inf_le_right,
      show evaluateAt a hx (leftRatio E 0) = coordinates P 0 from evalSide P _ hleft inf_le_left]
  have hb (hx : x ∈ affinePairs E) :
      x ∈ secantOpen E ↔ coordinates P 0 ≠ coordinates Q 0 := by
    rw [ne_comm, ← sub_ne_zero, ← ratios hx, ← isUnit_iff_ne_zero]
    rw [evaluateAt, pullback_eq_germ a hx, ConcreteCategory.comp_apply, isUnit_map_iff]
    exact (Square E).mem_basicOpen _ x hx
  constructor
  · intro hx
    exact ⟨(happ.mp ((Square E).basicOpen_le _ hx)).1,
      (happ.mp ((Square E).basicOpen_le _ hx)).2, (hb ((Square E).basicOpen_le _ hx)).mp hx⟩
  · rintro ⟨hP, hQ, h⟩
    exact (hb (happ.mpr ⟨hP, hQ⟩)).mpr h


private abbrev secantRing (E : Data k) := Γ((secantOpen E).toScheme, ⊤)

private def restrictToSecant (E : Data k) : Γ(Square E, affinePairs E) ⟶ secantRing E :=
  (secantOpen E).ι.appLE _ ⊤ (by
    intro x _
    exact (Square E).basicOpen_le _ x.2)

private def secantScalar (E : Data k) : k →+* secantRing E :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ ((secantOpen E).ι ≫ squareBase E).appTop).hom

private theorem secant_unit (E : Data k) :
    IsUnit (restrictToSecant E (rightRatio E 0 - leftRatio E 0)) := by
  let X := Square E
  let d := rightRatio E 0 - leftRatio E 0
  have he : restrictToSecant E =
      X.presheaf.map (homOfLE (X.basicOpen_le d)).op ≫ (secantOpen E).topIso.inv := by
    unfold restrictToSecant
    rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv, ← Functor.map_comp]
    congr 1
  rw [he, ConcreteCategory.comp_apply]
  exact IsUnit.map (secantOpen E).topIso.inv.hom (X.toRingedSpace.isUnit_res_basicOpen d)

private theorem secant_input_equation (E : Data k) (f : Square E ⟶ scheme E)
    (hf : f ≫ structureMap E = squareBase E) (hle : affinePairs E ≤ f ⁻¹ᵁ chart E 2) :
    let p (j : Fin 3) := restrictToSecant E (f.appLE _ _ hle (chartRatio E 2 j))
    p 1 ^ 2 = p 0 ^ 3 + secantScalar E E.A * p 0 + secantScalar E E.B := by
  let r : Γ(scheme E, chart E 2) ⟶ secantRing E := f.appLE _ _ hle ≫ restrictToSecant E
  let q := r.hom.comp (chartPolynomials (planeCurve E) 2)
  have hq : q (equation (planeCurve E) 2) = 0 := by
    change r (chartPolynomials (planeCurve E) 2 (equation (planeCurve E) 2)) = 0
    rw [chart_equation_vanishes, map_zero]
  have hs (t : k) : q (MvPolynomial.C t) = secantScalar E t := by
    change (f.appLE _ _ hle ≫ restrictToSecant E) (chartPolynomials (planeCurve E) 2 (MvPolynomial.C t)) = _
    rw [chart_constants]
    change ((Scheme.ΓSpecIso (.of k)).inv ≫ (structureMap E).appLE ⊤ (chart E 2) (by simp) ≫
      f.appLE (chart E 2) (affinePairs E) hle ≫ (secantOpen E).ι.appLE _ _ _) t = _
    rw [Scheme.Hom.appLE_comp_appLE_assoc, hf, Scheme.Hom.appLE_comp_appLE]
    simp [secantScalar, Scheme.Hom.appLE]
    rfl
  have hOne : q (coordinate k 2 2) = 1 := by
    rw [show coordinate k 2 2 = 1 by simp [coordinate], map_one]
  change q (coordinate k 2 1) ^ 2 = q (coordinate k 2 0) ^ 3 +
    secantScalar E E.A * q (coordinate k 2 0) + secantScalar E E.B
  simpa only [hs, hOne, mul_one, one_pow, sub_eq_zero] using chart_equation_map E 2 q hq

private def secantX (E : Data k) (i : Fin 3) : secantRing E :=
  restrictToSecant E (leftRatio E i)

private def secantX' (E : Data k) (i : Fin 3) : secantRing E :=
  restrictToSecant E (rightRatio E i)

private def secantSlope (E : Data k) : secantRing E :=
  (secantX' E 1 - secantX E 1) * ↑((secant_unit E).unit⁻¹)

private def secantOutX (E : Data k) : secantRing E :=
  secantSlope E ^ 2 - secantX E 0 - secantX' E 0

private def secantOutY (E : Data k) : secantRing E :=
  secantSlope E * (secantX E 0 - secantOutX E) - secantX E 1

private theorem secantOut_equation (E : Data k) :
    secantOutY E ^ 2 = secantOutX E ^ 3 + secantScalar E E.A * secantOutX E + secantScalar E E.B := by
  have hd : ↑(secant_unit E).unit = secantX' E 0 - secantX E 0 := by
    rw [IsUnit.unit_spec, map_sub]
    rfl
  apply secant_equation _ _ _ _ _ _ _ (hd ▸ Units.isUnit (secant_unit E).unit)
  · rw [secantSlope, ← hd, mul_assoc, Units.inv_mul, mul_one]
  · exact secant_input_equation E (fstSquare E) rfl inf_le_left
  · exact secant_input_equation E (sndSquare E) pullback.condition.symm inf_le_right

private def secantValues (E : Data k) (i : Fin 3) : secantRing E :=
  ![secantOutX E, secantOutY E, 1] i

private def secantPoly (E : Data k) :
    Specs.SchemeFoundations.ProjectiveDehomogenization.Coordinates k (2 : Fin 3) →+* secantRing E :=
  MvPolynomial.eval₂Hom (secantScalar E) (fun i => secantValues E i.1)

private theorem secantPoly_coordinate (E : Data k) (i : Fin 3) :
    secantPoly E (coordinate k 2 i) = secantValues E i := by
  by_cases h : i = 2
  · subst i
    simp [coordinate, secantValues]
  · simp [coordinate, h, secantPoly]

private theorem map_affine_equation {R : Type u} [CommRing R] (E : Data k)
    (f : Specs.SchemeFoundations.ProjectiveDehomogenization.Coordinates k (2 : Fin 3) →+* R) :
    f (equation (planeCurve E) 2) =
      f (coordinate k 2 1) ^ 2 * f (coordinate k 2 2) -
        (f (coordinate k 2 0) ^ 3 + f (MvPolynomial.C E.A) * f (coordinate k 2 0) *
          f (coordinate k 2 2) ^ 2 + f (MvPolynomial.C E.B) * f (coordinate k 2 2) ^ 3) := by
  rw [short_equation_chart]
  simp only [map_pow, RingHom.map_mul, RingHom.map_add, RingHom.map_sub]

private theorem secantPoly_equation (E : Data k) : secantPoly E (equation (planeCurve E) 2) = 0 := by
  have hconst (t : k) : secantPoly E (MvPolynomial.C t) = secantScalar E t :=
    MvPolynomial.eval₂Hom_C ..
  rw [map_affine_equation E (secantPoly E)]
  simp only [secantPoly_coordinate, hconst]
  change secantOutY E ^ 2 * 1 - (secantOutX E ^ 3 +
    secantScalar E E.A * secantOutX E * 1 ^ 2 + secantScalar E E.B * 1 ^ 3) = 0
  simpa only [mul_one, one_pow, sub_eq_zero] using secantOut_equation E

private theorem secantPoly_kernel (E : Data k) :
    Ideal.span {equation (planeCurve E) 2} ≤ RingHom.ker (secantPoly E) :=
  Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (RingHom.mem_ker.mpr (secantPoly_equation E)))

private def secantLift (E : Data k) :
    Specs.JointGeometry.PlaneCurveCharts.ChartRing (planeCurve E) 2 →+* secantRing E :=
  Ideal.Quotient.lift (Ideal.span {equation (planeCurve E) 2}) (secantPoly E) (secantPoly_kernel E)

private def secantChartMap (E : Data k) : Γ(scheme E, chart E 2) ⟶ secantRing E :=
  CommRingCat.ofHom ((secantLift E).comp (chartEquiv (planeCurve E) 2).symm.toRingHom)

private theorem secantChartMap_polynomial (E : Data k) (p :
    Specs.SchemeFoundations.ProjectiveDehomogenization.Coordinates k (2 : Fin 3)) :
    secantChartMap E (chartPolynomials (planeCurve E) 2 p) = secantPoly E p := by
  change secantLift E ((chartEquiv (planeCurve E) 2).symm
    ((chartEquiv (planeCurve E) 2) (Ideal.Quotient.mk _ p))) = _
  rw [RingEquiv.symm_apply_apply]
  exact Ideal.Quotient.lift_mk _ _ _

private def secantMorphism (E : Data k) : (secantOpen E).toScheme ⟶ scheme E :=
  (secantOpen E).toScheme.toSpecΓ ≫ Spec.map (secantChartMap E) ≫
    ((PlaneCurveCharts.chartCover (planeCurve E)).1 2).fromSpec

private theorem secantMorphism_fieldPoint {L : Type u} [Field L] [Algebra k L]
    (a : Spec (.of L) ⟶ (secantOpen E).toScheme) (P Q : Point E L)
    (hp : a ≫ (secantOpen E).ι ≫ fstSquare E = specPoint P)
    (hq : a ≫ (secantOpen E).ι ≫ sndSquare E = specPoint Q) :
    a ≫ secantMorphism E = specPoint (P + Q) := by
  let w := a ≫ (secantOpen E).ι
  have hw : w = pairPoint P Q := by
    apply pullback.hom_ext <;> simp [w, pairPoint, hp, hq]
  have hmem : w (IsLocalRing.closedPoint L) ∈ secantOpen E := (a _).2
  rw [hw, mem_secantOpen] at hmem
  obtain ⟨hpz, hqz, hne⟩ := hmem
  let e := evaluateAt a (U := ⊤) trivial
  have hfactor (R : CommRingCat.{u}) (φ : R ⟶ secantRing E) :
      a ≫ (secantOpen E).toScheme.toSpecΓ ≫ Spec.map φ = Spec.map (φ ≫ e) := by
    rw [← Category.assoc, Scheme.toSpecΓ_naturality, Category.assoc, ← Spec.map_comp]
    have ha : (Spec (.of L)).toSpecΓ = Spec.map (Scheme.ΓSpecIso (.of L)).hom :=
      (SpecMap_ΓSpecIso_hom _).symm
    rw [ha, ← Spec.map_comp]
    congr 1
  have hcoeff (t : k) : e (secantScalar E t) = algebraMap k L t := by
    have hbase : a ≫ (secantOpen E).ι ≫ squareBase E =
        Spec.map (CommRingCat.ofHom (algebraMap k L)) := by
      exact (Category.assoc a (secantOpen E).ι _).symm.trans
        ((Category.assoc w (fstSquare E) _).symm.trans
          ((congrArg (fun g => g ≫ structureMap E) (by simpa [w, Category.assoc] using hp)).trans
            (specPoint_over_base P)))
    change (((Scheme.ΓSpecIso (.of k)).inv ≫
      ((secantOpen E).ι ≫ squareBase E).appTop) ≫ e) t = _
    change ((Scheme.ΓSpecIso (.of k)).inv ≫ ((secantOpen E).ι ≫ squareBase E).appTop ≫
      a.appTop ≫ (Scheme.ΓSpecIso (.of L)).hom) t = _
    rw [← Scheme.Hom.comp_appTop_assoc, hbase,
      Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
    rfl
  cases P with
  | zero => exact (zero_ne_one (show (0 : L) = 1 from hpz)).elim
  | some x y hx =>
    cases Q with
    | zero => exact (zero_ne_one (show (0 : L) = 1 from hqz)).elim
    | some x' y' hx' =>
      let P : Point E L := .some x y hx
      let Q : Point E L := .some x' y' hx'
      have heval (T : Point E L) (f : Square E ⟶ scheme E)
          (hh : w ≫ f = specPoint T) (hz : pointChart T = 2)
          (hle : affinePairs E ≤ f ⁻¹ᵁ chart E 2) (i : Fin 3) :
          e (restrictToSecant E (f.appLE _ _ hle (chartRatio E 2 i))) = coordinates T i := by
        let hwn : w (IsLocalRing.closedPoint L) ∈ affinePairs E :=
          (Square E).basicOpen_le _ (a _).2
        change ((f.appLE _ _ hle ≫ restrictToSecant E) ≫ e) (chartRatio E 2 i) = _
        have hres : restrictToSecant E ≫ e = evaluateAt w hwn :=
          (evaluateAt_comp a (secantOpen E).ι (V := ⊤) trivial _).symm
        rw [Category.assoc, hres, ← evaluateAt_comp w f hwn hle]
        have ht := specPoint_chart T
        change _ ∈ chart E (pointChart T) at ht
        rw [evaluateAt_congr hh _ (show _ ∈ chart E 2 from hz ▸ ht)]
        cases T with
        | zero => exact (by decide : (1 : Fin 3) ≠ 2) hz |>.elim
        | some x y h => exact specPoint_ratio (.some x y h : Point E L) i
      have hleft i : e (secantX E i) = coordinates P i := heval P _ (by simpa [w, Category.assoc] using hp) rfl inf_le_left i
      have hright i : e (secantX' E i) = coordinates Q i := heval Q _ (by simpa [w, Category.assoc] using hq) rfl inf_le_right i
      have hd : x ≠ x' := hne
      let s := (y' - y) / (x' - x)
      have hs : e (secantSlope E) = s := by
        have huv : e (↑(secant_unit E).unit : secantRing E) = x' - x := by
          rw [IsUnit.unit_spec, map_sub, map_sub]
          change e (secantX' E 0) - e (secantX E 0) = _
          rw [hright, hleft]
          rfl
        have hu : e (↑((secant_unit E).unit⁻¹) : secantRing E) = (x' - x)⁻¹ := by
          apply (mul_eq_one_iff_eq_inv₀ (sub_ne_zero.mpr hd.symm)).mp
          rw [← huv, ← map_mul, Units.inv_mul, map_one]
        rw [secantSlope, map_mul, map_sub, hu, hright, hleft]
        exact (div_eq_mul_inv _ _).symm
      have hformula := ((Cubic.chordTangent E L).2.2.2 x y x' y' hx hx').2.1 hd
      change coordinates (P + Q) = ![s ^ 2 - x - x', s * (x - (s ^ 2 - x - x')) - y, 1] at hformula
      have hval (i : Fin 3) : e (secantValues E i) = coordinates (P + Q) i := by
        rw [hformula]
        fin_cases i
        · change e (secantOutX E) = _
          rw [secantOutX, map_sub, map_sub, map_pow, hs, hleft, hright]
          rfl
        · change e (secantOutY E) = _
          rw [secantOutY, secantOutX, map_sub, map_mul, map_sub, map_sub, map_sub,
            map_pow, hs, hleft, hleft, hright]
          rfl
        · exact map_one _
      have hsum : pointChart (P + Q) = 2 := by
        revert hformula
        cases (P + Q) with
        | zero =>
          intro h
          have hz := congrFun h 2
          exact (zero_ne_one (show (0 : L) = 1 from hz)).elim
        | some _ _ _ => intro _; rfl
      let aZ := (PlaneCurveCharts.chartCover (planeCurve E)).1 2
      have hm : specPoint (P + Q) (IsLocalRing.closedPoint L) ∈ chart E 2 := by
        have ht := specPoint_chart (P + Q)
        rwa [show pointChart (P + Q) = 2 from hsum] at ht
      change a ≫ (secantOpen E).toScheme.toSpecΓ ≫ Spec.map (secantChartMap E) ≫ aZ.fromSpec = _
      rw [← Category.assoc ((secantOpen E).toScheme.toSpecΓ), ← Category.assoc, hfactor]
      suffices heq : secantChartMap E ≫ e = chartPull (specPoint (P + Q)) hm by
        rw [heq]
        exact fromSpec_factor aZ _ hm
      apply CommRingCat.hom_ext
      apply (RingHom.cancel_right (f := chartPolynomials (planeCurve E) 2)
        (polynomialSurjective (planeCurve E) 2)).mp
      apply MvPolynomial.ringHom_ext
      · intro t
        change e (secantChartMap E (chartPolynomials (planeCurve E) 2 (MvPolynomial.C t))) =
          chartPull (specPoint (P + Q)) hm (chartPolynomials (planeCurve E) 2 (MvPolynomial.C t))
        rw [secantChartMap_polynomial, chartPull_constant _ (specPoint_over_base _) hm,
          show secantPoly E (MvPolynomial.C t) = secantScalar E t from MvPolynomial.eval₂Hom_C .., hcoeff]
      · rintro ⟨i, hi⟩
        have hratio : chartPull (specPoint (P + Q)) hm (chartRatio E 2 i) =
            coordinates (P + Q) i := by
          revert hm hsum
          cases P + Q with
          | zero => intro hbad _; exact ((by decide : (1 : Fin 3) ≠ 2) hbad).elim
          | some x y h => intro _ _; exact specPoint_ratio (.some x y h : Point E L) i
        have hcoord : coordinate k 2 i = MvPolynomial.X ⟨i, hi⟩ := by
          simp [coordinate, hi]
        change e (secantChartMap E (chartPolynomials (planeCurve E) 2 _)) =
          chartPull (specPoint (P + Q)) hm (chartPolynomials (planeCurve E) 2 _)
        rw [← hcoord, secantChartMap_polynomial, secantPoly_coordinate, hval]
        exact hratio.symm

private theorem secantMorphism_over_base (E : Data k) [IsReduced (Square E)] :
    secantMorphism E ≫ structureMap E = (secantOpen E).ι ≫ squareBase E := by
  let X := (secantOpen E).toScheme
  haveI : IsReduced X := @isReduced_of_isOpenImmersion _ _ (secantOpen E).ι _ ‹IsReduced (Square E)›
  apply ext_of_fromSpecResidueField_eq _ _ (terminal.from (Spec (.of k))) Set.univ dense_univ _ (terminal.hom_ext _ _)
  · intro x _
    let a := X.fromSpecResidueField x
    let w := a ≫ (secantOpen E).ι
    let L := X.residueField x
    let r : CommRingCat.of k ⟶ CommRingCat.of L := Spec.preimage (w ≫ squareBase E)
    letI alg : Algebra k L := r.hom.toAlgebra
    have hbase : w ≫ squareBase E = Spec.map (CommRingCat.ofHom (algebraMap k L)) := by
      change w ≫ squareBase E = Spec.map r
      exact (Spec.map_preimage _).symm
    obtain ⟨P, hP⟩ := (Cubic.fieldPoints E L).2 (w ≫ fstSquare E) |>.mp (by
      simpa only [Category.assoc, squareBase] using hbase)
    obtain ⟨Q, hQ⟩ := (Cubic.fieldPoints E L).2 (w ≫ sndSquare E) |>.mp (by
      simpa only [Category.assoc, squareBase, ← pullback.condition] using hbase)
    change a ≫ (secantMorphism E ≫ structureMap E) = _
    have he := @secantMorphism_fieldPoint k _ E L _ alg a P Q
      (by simpa [w, Category.assoc] using hP.symm)
      (by simpa [w, Category.assoc] using hQ.symm)
    rw [← Category.assoc, he, @specPoint_over_base k _ E L _ alg (P + Q)]
    simpa [w, Category.assoc] using hbase.symm
private def translatePair (T U : Point E k) : Square E ⟶ Square E :=
  squareMap (translation T) (translation U) (translation_over_base T) (translation_over_base U)

private theorem translatePair_base (T U : Point E k) :
    translatePair T U ≫ squareBase E = squareBase E := by
  simp [translatePair, squareMap, squareBase, translation_over_base]

private theorem translatePair_fieldPoint [IsAlgClosed k] {L : Type u} [Field L] [Algebra k L]
    (P Q : Point E L) (T U : Point E k) :
    pairPoint P Q ≫ translatePair T U =
      pairPoint (P + pointMap (Algebra.ofId k L) T) (Q + pointMap (Algebra.ofId k L) U) := by
  apply pullback.hom_ext
  · simp [pairPoint, translatePair, squareMap, translation_fieldPoint]
  · simp [pairPoint, translatePair, squareMap, translation_fieldPoint]

private theorem translatePair_ground [IsAlgClosed k] (P Q T U : Point E k) :
    pairPoint P Q ≫ translatePair T U = pairPoint (P + T) (Q + U) := by
  have hm (V : Point E k) : pointMap (Algebra.ofId k k) V = V := by
    apply (Cubic.fieldPoints E k).1
    exact (specPoint_pointMap (Algebra.ofId k k) V).trans (by
      change Spec.map (𝟙 (CommRingCat.of k)) ≫ _ = _
      rw [Spec.map_id, Category.id_comp])
  simpa only [hm] using translatePair_fieldPoint P Q T U

private def translatedOpen (T U : Point E k) : (Square E).Opens :=
  translatePair T U ⁻¹ᵁ secantOpen E

private def translatedToSecant (T U : Point E k) :
    (translatedOpen T U).toScheme ⟶ (secantOpen E).toScheme :=
  IsOpenImmersion.lift (secantOpen E).ι ((translatedOpen T U).ι ≫ translatePair T U)
    (by
      rintro _ ⟨x, rfl⟩
      exact ⟨⟨_, x.2⟩, rfl⟩)

@[reassoc]
private theorem translatedToSecant_fac (T U : Point E k) :
    translatedToSecant T U ≫ (secantOpen E).ι =
      (translatedOpen T U).ι ≫ translatePair T U :=
  IsOpenImmersion.lift_fac _ _ _

private theorem translatedOpen_cover [IsAlgClosed k] (E : Data k) :
    TopologicalSpace.IsOpenCover (fun t : Point E k × Point E k => translatedOpen t.1 t.2) := by
  let p := squareBase E
  letI : LocallyOfFiniteType p := by
    dsimp only [p, squareBase]
    infer_instance
  letI : JacobsonSpace (Square E) := LocallyOfFiniteType.jacobsonSpace p
  have affinePoint (x : k) : ∃ P : Point E k, coordinates P 0 = x ∧ coordinates P 2 = 1 := by
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x ^ 3 + E.A * x + E.B) zero_lt_two
    exact ⟨.some x y (affine_nonsingular E k x y (by simpa using hy)), rfl, rfl⟩
  obtain ⟨P₀, hP₀, hPz⟩ := affinePoint 0
  obtain ⟨Q₁, hQ₁, hQz⟩ := affinePoint 1
  show (⨆ t : Point E k × Point E k, translatedOpen t.1 t.2) = ⊤
  let V := ⨆ t : Point E k × Point E k, translatedOpen t.1 t.2
  by_contra hV
  have hnonempty : ((V : Set (Square E))ᶜ).Nonempty := by
    rw [Set.nonempty_compl]
    intro hv
    exact hV (TopologicalSpace.Opens.ext hv)
  obtain ⟨x, hxV, hx⟩ := nonempty_inter_closedPoints hnonempty V.2.isClosed_compl.isLocallyClosed
  let a := pointOfClosedPoint p x hx
  have ha : a ≫ p = 𝟙 _ := pointOfClosedPoint_comp ..
  obtain ⟨P, hP⟩ := (Cubic.fieldPoints E k).2 (a ≫ fstSquare E) |>.mp (by
    simpa [p, squareBase, Category.assoc] using ha)
  obtain ⟨Q, hQ⟩ := (Cubic.fieldPoints E k).2 (a ≫ sndSquare E) |>.mp (by
    simpa [p, squareBase, Category.assoc, ← pullback.condition] using ha)
  have hw : a = pairPoint P Q := by
    apply pullback.hom_ext
    · simpa [pairPoint] using hP.symm
    · simpa [pairPoint] using hQ.symm
  let T := P₀ - P
  let U := Q₁ - Q
  have hm : x ∈ translatedOpen T U := by
    change translatePair T U x ∈ secantOpen E
    rw [← pointOfClosedPoint_apply p x hx (IsLocalRing.closedPoint k)]
    change (a ≫ translatePair T U) (IsLocalRing.closedPoint k) ∈ secantOpen E
    rw [hw, translatePair_ground, show P + T = P₀ by dsimp [T]; abel, show Q + U = Q₁ by dsimp [U]; abel,
      mem_secantOpen, hP₀, hQ₁]
    exact ⟨hPz, hQz, zero_ne_one⟩
  exact hxV ((le_iSup (fun t : Point E k × Point E k => translatedOpen t.1 t.2) (T, U)) hm)

theorem addition : Addition.{u} := by
  intro k _ _ _ E
  letI : Smooth (structureMap E) := Cubic.smooth E
  letI : AlgebraicGeometry.GeometricallyIntegral (structureMap E) := Cubic.geometricallyIntegral E
  letI : IsLocallyNoetherian (scheme E) := LocallyOfFiniteType.isLocallyNoetherian (structureMap E)
  letI : IsReduced (Square E) := GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian
    (pullback.snd (structureMap E) (structureMap E))
  let C := (Square E).openCoverOfIsOpenCover _ (translatedOpen_cover E)
  let m (t : Point E k × Point E k) :=
    translatedToSecant t.1 t.2 ≫ secantMorphism E ≫ translation (-(t.1 + t.2))
  apply glue_local_addition C m
  · rintro ⟨T, U⟩
    simp [m, C, translation_over_base, secantMorphism_over_base, translatedToSecant_fac_assoc,
      translatePair_base]
  · rintro ⟨T, U⟩ L _ _ a P Q hp hq
    let w := a ≫ (translatedOpen T U).ι
    have hw : w = pairPoint P Q := by
      apply pullback.hom_ext
      · simpa [C, pairPoint, w, Category.assoc] using hp
      · simpa [C, pairPoint, w, Category.assoc] using hq
    let T' := pointMap (Algebra.ofId k L) T
    let U' := pointMap (Algebra.ofId k L) U
    have ht : a ≫ translatedToSecant T U ≫ (secantOpen E).ι = pairPoint (P + T') (Q + U') := by
      rw [translatedToSecant_fac, ← Category.assoc, show a ≫ (translatedOpen T U).ι = _ from hw]
      exact translatePair_fieldPoint P Q T U
    have hv := secantMorphism_fieldPoint (a ≫ translatedToSecant T U) (P + T') (Q + U')
      (by simpa [pairPoint, Category.assoc] using congrArg (fun g => g ≫ fstSquare E) ht)
      (by simpa [pairPoint, Category.assoc] using congrArg (fun g => g ≫ sndSquare E) ht)
    change a ≫ translatedToSecant T U ≫ secantMorphism E ≫ translation (-(T + U)) = _
    rw [← Category.assoc a, ← Category.assoc, hv, translation_fieldPoint]
    congr 1
    rw [map_neg, map_add]
    change (P + T' + (Q + U')) + -(T' + U') = P + Q
    abel

theorem composition : Specs.JointGeometry.ShortWeierstrass.Regular.Composition.{u} := by
  intro k _ _ _ E a b
  refine ⟨⟨a.hom ≫ b.hom, ?_, fun L => (b.mapPoint L).comp (a.mapPoint L), ?_⟩, rfl,
    fun _ _ _ _ => rfl⟩
  · rw [Category.assoc, b.over_base, a.over_base]
  · intro L _ _ P
    rw [← Category.assoc, a.realizes, b.realizes]
    rfl

private def addEndomorphism (a b : Endomorphism E) (f : Square E ⟶ scheme E)
    (hf : Realizes E (fun L [Field L] [Algebra k L] P Q => P + Q) f) :
    Endomorphism E where
  hom := pullback.lift a.hom b.hom (a.over_base.trans b.over_base.symm) ≫ f
  over_base := by simp [hf.1, a.over_base]
  mapPoint L := a.mapPoint L + b.mapPoint L
  realizes L _ _ P := by
    rw [← Category.assoc]
    exact hf.2 L _ _ _ (by simp [a.realizes]) (by simp [b.realizes])

private def zeroEndomorphism (E : Data k) : Endomorphism E where
  hom := zeroMorphism E
  over_base := by
    change (structureMap E ≫ specPoint (0 : Point E k)) ≫ structureMap E = _
    rw [Category.assoc, specPoint_over_base]
    simp
  mapPoint _ := 0
  realizes L _ _ P := by
    change specPoint P ≫ structureMap E ≫ specPoint (0 : Point E k) = specPoint (0 : Point E L)
    rw [← Category.assoc, specPoint_over_base]
    change Spec.map (CommRingCat.ofHom (Algebra.ofId k L).toRingHom) ≫ specPoint (0 : Point E k) = _
    simpa only [map_zero] using (specPoint_pointMap (Algebra.ofId k L) (0 : Point E k)).symm

private def identityEndomorphism (E : Data k) : Endomorphism E where
  hom := 𝟙 _
  over_base := Category.id_comp _
  mapPoint _ := AddMonoidHom.id _
  realizes _ _ _ _ := Category.comp_id _

private def negateEndomorphism (a : Endomorphism E) (f : Square E ⟶ scheme E)
    (hf : Realizes E (fun L [Field L] [Algebra k L] P Q => P - Q) f) :
    Endomorphism E where
  hom := pullback.lift (zeroEndomorphism E).hom a.hom
    ((zeroEndomorphism E).over_base.trans a.over_base.symm) ≫ f
  over_base := by simp [hf.1, (zeroEndomorphism E).over_base]
  mapPoint L := -a.mapPoint L
  realizes L _ _ P := by
    rw [← Category.assoc]
    simpa only [zero_sub, AddMonoidHom.neg_apply] using
      hf.2 L 0 (a.mapPoint L P) (specPoint P ≫ pullback.lift
        (zeroEndomorphism E).hom a.hom ((zeroEndomorphism E).over_base.trans a.over_base.symm))
        (by simpa [zeroEndomorphism] using (zeroEndomorphism E).realizes L P) (by simp [a.realizes])

private theorem inverse_of_addition [IsAlgClosed k] (f : Square E ⟶ scheme E)
    (hf : Realizes E (fun L [Field L] [Algebra k L] P Q => P + Q) f) :
    ∃ inv : scheme E ⟶ scheme E, inv ≫ structureMap E = structureMap E ∧
      ∀ (L : Type u) [Field L] [Algebra k L] (P : Point E L),
        specPoint P ≫ inv = specPoint (-P) := by
  let X := scheme E
  let p := structureMap E
  let F := X.functionField
  letI : Algebra k F := functionFieldAlgebra p
  let G := genericPointOnCubic E
  let η := genericPointMorphism X
  have hη : specPoint G = η := specPoint_genericPointOnCubic E
  have hn := PlaneCurveCharts.normal (planeCurve E) (Cubic.smooth E) (Cubic.geometricallyIntegral E)
  obtain ⟨g, ⟨hg, hG⟩⟩ := (GeoVolumeTwo.CurveModel.extend p p (isCurve_structureMap E)
    hn (specPoint (-G)) (by rw [genericRestriction]; exact specPoint_over_base _)).exists
  let d : X ⟶ Square E := pullback.lift (𝟙 X) g (by simpa using hg.symm)
  have eqZero : d ≫ f = zeroMorphism E := by
    haveI : IsDominant η := genericPointMorphism_dominant X
    apply ext_of_isDominant_of_isSeparated p
      (show (d ≫ f) ≫ p = zeroMorphism E ≫ p from by
        change (d ≫ f) ≫ structureMap E = (zeroEndomorphism E).hom ≫ structureMap E
        rw [Category.assoc, hf.1, ← Category.assoc d, (zeroEndomorphism E).over_base]
        simp [d])
      η
    rw [← Category.assoc]
    have hp : η ≫ d = pairPoint G (-G) := by
      apply pullback.hom_ext <;> simp [d, pairPoint, hη, show η ≫ g = _ from hG]
    rw [hp, realize_pair hf, add_neg_cancel, ← hη]
    exact ((zeroEndomorphism E).realizes F G).symm
  refine ⟨g, hg, fun L _ _ P => ?_⟩
  obtain ⟨Q, hQ⟩ := (Cubic.fieldPoints E L).2 (specPoint P ≫ g) |>.mp (by
    rw [Category.assoc, hg]; exact specPoint_over_base _)
  have e : specPoint P ≫ d = pairPoint P Q := by
    apply pullback.hom_ext
    · simp only [Category.assoc, d, pairPoint, pullback.lift_fst]
      exact Category.comp_id _
    · simp [d, pairPoint, hQ]
  have hzero : specPoint (P + Q) = specPoint (0 : Point E L) := by
    rw [← realize_pair hf, ← e, Category.assoc, eqZero]
    exact (zeroEndomorphism E).realizes L P
  have hz := (Cubic.fieldPoints E L).1 hzero
  have hneg : Q = -P := eq_neg_of_add_eq_zero_right hz
  rw [← hQ, hneg]

private theorem subtraction_of_addition (ha : Addition.{u}) : Subtraction.{u} := by
  intro k _ _ h E
  obtain ⟨f, hf⟩ := ha h E
  obtain ⟨g, hg, hi⟩ := inverse_of_addition f hf
  let a := squareMap (𝟙 (scheme E)) g (Category.id_comp _) hg
  refine ⟨a ≫ f, ?_, ?_⟩
  · simp [a, squareMap, hf.1]
  · intro L _ _ P Q w hw₁ hw₂
    change w ≫ (a ≫ f) = specPoint (P - Q)
    rw [← Category.assoc, sub_eq_add_neg]
    apply hf.2 L P (-Q)
    · simpa [a, squareMap] using hw₁
    · simp [a, squareMap, reassoc_of% hw₂, hi]

private theorem additiveOperations_of_regular (ha : Addition.{u}) (hs : Subtraction.{u}) :
    AdditiveOperations.{u} := by
  intro k _ _ h E a b
  obtain ⟨f, hf⟩ := ha h E
  obtain ⟨g, hg⟩ := hs h E
  exact ⟨⟨addEndomorphism a b f hf, fun _ _ _ _ => rfl⟩,
    ⟨negateEndomorphism a g hg, fun _ _ _ _ => rfl⟩⟩

private theorem integerMultiplication_of_regular (ha : Addition.{u}) (hs : Subtraction.{u}) :
    IntegerMultiplication.{u} := by
  intro k _ _ h E n
  obtain ⟨f, hf⟩ := ha h E
  obtain ⟨g, hg⟩ := hs h E
  have natMul (m : ℕ) :
      ∃ c : Endomorphism E, ∀ (L : Type u) [Field L] [Algebra k L] (P : Point E L),
        c.mapPoint L P = m • P := by
    induction m with
    | zero => exact ⟨zeroEndomorphism E, by intros; simp [zeroEndomorphism]⟩
    | succ m ih =>
      obtain ⟨c, hc⟩ := ih
      exact ⟨addEndomorphism c (identityEndomorphism E) f hf, by
        intro L _ _ P
        change c.mapPoint L P + P = _
        rw [hc, succ_nsmul]⟩
  cases n with
  | ofNat m => exact natMul m
  | negSucc m =>
    obtain ⟨c, hc⟩ := natMul (m + 1)
    exact ⟨negateEndomorphism c g hg, by
      intro L _ _ P
      change -c.mapPoint L P = _
      rw [hc, negSucc_zsmul]⟩

theorem subtraction : Subtraction.{u} := subtraction_of_addition addition

theorem additiveOperations : AdditiveOperations.{u} :=
  additiveOperations_of_regular addition subtraction

theorem integerMultiplication : IntegerMultiplication.{u} :=
  integerMultiplication_of_regular addition subtraction

end JointGeometry.ShortWeierstrass.Regular
