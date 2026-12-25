import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_05_Lines
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C05_05
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_04_Charts
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_05_Divisors
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Homogenize
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.PlaneCurveLines

open Specs.JointGeometry.PlaneCurve
open Specs.JointGeometry.PlaneCurveLines
open Polynomial hiding restriction
open scoped BigOperators


private noncomputable def binaryForm (C : Data ℚ) (L : Line) : MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.aeval (L.param (MvPolynomial.X 0) (MvPolynomial.X 1)) C.equation.val

private theorem binaryForm_homogeneous (C : Data ℚ) (L : Line) :
    (binaryForm C L).IsHomogeneous C.degree := by
  simpa only [one_mul, binaryForm] using C.equation.property.aeval
    (L.param (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) (MvPolynomial.X 1)) (n := 1)
    (fun i => by
      unfold Line.param
      split
      · exact MvPolynomial.isHomogeneous_X _ _
      split
      · exact MvPolynomial.isHomogeneous_X _ _
      · exact (MvPolynomial.isHomogeneous_C_mul_X _ _).add
          (MvPolynomial.isHomogeneous_C_mul_X _ _))

private theorem binaryForm_eval (C : Data ℚ) (L : Line) (s t : ℚ[X]) :
    MvPolynomial.aeval ![s, t] (binaryForm C L) =
      MvPolynomial.aeval (L.param s t) C.equation.val := by
  change ((MvPolynomial.aeval ![s, t]).comp
    (MvPolynomial.aeval (L.param (MvPolynomial.X 0) (MvPolynomial.X 1)))) _ = _
  congr 1
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
  unfold Line.param
  split <;> try split <;>
    simp only [MvPolynomial.aeval_X, map_add, map_mul, AlgHom.commutes,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  all_goals rw [MvPolynomial.aeval_X]; rfl

private theorem binary_monomial_eval (s t : ℚ[X]) (u : Fin 2 →₀ ℕ) (a : ℚ) :
    MvPolynomial.aeval ![s, t] (MvPolynomial.monomial u a) =
      Polynomial.C a * (s ^ u 0 * t ^ u 1) := by
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_two]
  rfl

private theorem binary_degree_sum {d : ℕ} {B : MvPolynomial (Fin 2) ℚ}
    (hB : B.IsHomogeneous d) {u : Fin 2 →₀ ℕ} (hu : u ∈ B.support) :
    u 0 + u 1 = d := by
  rw [hB.degree_eq_sum_deg_support hu]
  change _ = u.sum (fun _ n => n)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

private theorem restriction_degree_le (C : Data ℚ) (L : Line) :
    (restriction C L).natDegree ≤ C.degree := by
  unfold restriction
  rw [← binaryForm_eval]
  let B := binaryForm C L
  change (MvPolynomial.aeval ![1, Polynomial.X] B).natDegree ≤ _
  conv_lhs => rw [B.as_sum]
  rw [map_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun u hu => ?_
  rw [binary_monomial_eval, one_pow, one_mul]
  exact (natDegree_C_mul_le _ _).trans (by
    rw [natDegree_X_pow]
    have he := binary_degree_sum (binaryForm_homogeneous C L) hu
    omega)

open private coefficientPower coefficientPower_eq from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C05_05

private def linearPolynomial (L : Line) : ℚ[X] :=
  Polynomial.ofFn 2 (fun i => if i = 0 then L.a else L.b)

private theorem linearPolynomial_eq (L : Line) :
    linearPolynomial L = Polynomial.C L.a + Polynomial.C L.b * X := by
  rw [linearPolynomial, Polynomial.ofFn_eq_sum_monomial, Fin.sum_univ_two]
  simp [Polynomial.C_mul_X_eq_monomial, Polynomial.monomial_zero_left]

private def restrictionCoeff (C : Data ℚ) (L : Line) (n : ℕ) : ℚ :=
  ∑ u ∈ C.equation.val.support,
    if n < u (L.order 1) then 0 else
      C.equation.val.coeff u *
        (coefficientPower (linearPolynomial L) (u (L.order 2))).coeff (n - u (L.order 1))

private theorem restrictionCoeff_eq (C : Data ℚ) (L : Line) (n : ℕ) :
    restrictionCoeff C L n = (restriction C L).coeff n := by
  unfold restrictionCoeff restriction
  conv_rhs => rw [C.equation.val.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    ← Equiv.prod_comp L.order, Fin.prod_univ_three, coefficientPower_eq, linearPolynomial_eq]
  have h01 : L.order 0 ≠ L.order 1 := L.order.injective.ne (by decide)
  have h02 : L.order 0 ≠ L.order 2 := L.order.injective.ne (by decide)
  have h12 : L.order 1 ≠ L.order 2 := L.order.injective.ne (by decide)
  simp only [Line.param, ite_true, ite_eq_right h01.symm, ite_eq_right h02.symm,
    ite_eq_right h12.symm, one_pow, one_mul, ← Polynomial.C_eq_algebraMap]
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
  by_cases h : n < u (L.order 1)
  · simp [h, Nat.not_le.mpr h]
  · simp [h, Nat.le_of_not_gt h]

/-- Evaluate the restriction using its finitely many rational coefficients. -/
def restrictionValue (C : Data ℚ) (L : Line) : Polynomial ℚ :=
  Polynomial.ofFn (C.degree + 1) (fun i => restrictionCoeff C L i)

theorem restrictionValue_eq (C : Data ℚ) (L : Line) :
    restrictionValue C L = restriction C L := by
  ext n
  have hfun : (fun i : Fin (C.degree + 1) => restrictionCoeff C L i) =
      (fun i : Fin (C.degree + 1) => (restriction C L).coeff i) :=
    funext fun i => restrictionCoeff_eq C L i
  rw [restrictionValue, hfun]
  by_cases hn : n < C.degree + 1
  · exact ofFn_coeff_eq_val_of_lt _ hn
  · rw [ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt hn),
      coeff_eq_zero_of_natDegree_lt (by
        have h := restriction_degree_le C L
        omega)]

open JointGeometry.GEO02.RationalFactorization (rationalCode rationalPolynomial_rationalCode
  factor factor_correct)

private theorem factorInput_ne_zero (C : Data ℚ) (L : Line) (h : restriction C L ≠ 0) :
    Specs.GEO02.RationalFactorization.rationalPolynomial
      (rationalCode (restrictionValue C L)) ≠ 0 := by
  rwa [rationalPolynomial_rationalCode, restrictionValue_eq]

def runFactorLine : FactorLineType := fun C L h =>
  let out := factor (rationalCode (restrictionValue C L)) (factorInput_ne_zero C L h)
  let deficit := C.degree - (restrictionValue C L).natDegree
  (out, out.2.map (fun (g, m) => (some g, m)) ++
    if deficit = 0 then [] else [(none, deficit)])

theorem factor_line : FactorLine := by
  refine ⟨runFactorLine, ?_⟩
  intro C L h
  unfold runFactorLine
  dsimp only
  have hc := (factor_correct _ (factorInput_ne_zero C L h)).1.1
  refine ⟨?_, ?_⟩
  · simpa only [rationalPolynomial_rationalCode, restrictionValue_eq] using hc
  · unfold entries infinityOrder
    rw [show (restrictionValue C L).natDegree = (restriction C L).natDegree by
      rw [restrictionValue_eq]]

theorem otherRestriction_reflect (C : Data ℚ) (L : Line) :
    otherRestriction C L = (restriction C L).reflect C.degree := by
  unfold restriction otherRestriction
  rw [← binaryForm_eval, ← binaryForm_eval]
  let B := binaryForm C L
  change MvPolynomial.aeval ![Polynomial.X, 1] B =
    (MvPolynomial.aeval ![1, Polynomial.X] B).reflect C.degree
  have hB := binaryForm_homogeneous C L
  rw [B.as_sum]
  simp only [map_sum]
  let reflectAdd : ℚ[X] →+ ℚ[X] :=
    ⟨⟨Polynomial.reflect C.degree, Polynomial.reflect_zero⟩,
      fun a b => Polynomial.reflect_add a b C.degree⟩
  change _ = reflectAdd (∑ x ∈ B.support, _)
  rw [map_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [binary_monomial_eval, binary_monomial_eval, one_pow, mul_one, one_pow, one_mul]
  change Polynomial.C (B.coeff u) * X ^ u 0 =
    Polynomial.reflect C.degree (Polynomial.C (B.coeff u) * X ^ u 1)
  rw [Polynomial.reflect_C_mul_X_pow, Polynomial.revAt_le (by
      have he := binary_degree_sum hB hu
      omega)]
  rw [← binary_degree_sum hB hu]
  simp

theorem infinity_multiplicity : InfinityMultiplicity := by
  intro C L hf
  rw [otherRestriction_reflect]
  let f := restriction C L
  have hd : f.natDegree ≤ C.degree := restriction_degree_le C L
  unfold infinityOrder
  change multiplicity Polynomial.X (f.reflect C.degree) = C.degree - f.natDegree
  apply multiplicity_eq_of_dvd_of_not_dvd
  · rw [Polynomial.X_pow_dvd_iff]
    intro i hi
    rw [Polynomial.coeff_reflect, Polynomial.revAt_le (by omega)]
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    omega
  · rw [Polynomial.X_pow_dvd_iff]
    intro h
    have he := h (C.degree - f.natDegree) (Nat.lt_succ_self _)
    rw [Polynomial.coeff_reflect, Polynomial.revAt_le (by omega),
      show C.degree - (C.degree - f.natDegree) = f.natDegree by omega,
      ← Polynomial.leadingCoeff] at he
    exact hf (Polynomial.leadingCoeff_eq_zero.mp he)

theorem line_parametrization : LineParametrization := by
  intro c hc
  obtain ⟨k, hk⟩ : ∃ k, c k ≠ 0 := by
    by_contra! h
    exact hc (funext h)
  let e : Equiv.Perm (Fin 3) := Equiv.swap 2 k
  have he : e 2 = k := Equiv.swap_apply_left _ _
  have hck : c (e 2) ≠ 0 := he ▸ hk
  let L : Line := ⟨e, -(c (e 0) / c (e 2)), -(c (e 1) / c (e 2))⟩
  refine ⟨L, (c (e 2))⁻¹, inv_ne_zero hck, ?_⟩
  rw [← Equiv.sum_comp e (fun i => MvPolynomial.C (c i) * MvPolynomial.X i),
    Fin.sum_univ_three]
  have hprod : (c (e 2))⁻¹ * c (e 2) = 1 := inv_mul_cancel₀ hck
  simp only [L, Line.form, map_neg, sub_neg_eq_add, neg_mul, mul_add, ← mul_assoc,
    ← map_mul, hprod, map_one, one_mul, div_eq_mul_inv]
  rw [mul_comm (c (e 2))⁻¹ (c (e 0)), mul_comm (c (e 2))⁻¹ (c (e 1))]
  ring


section AffineLine

open Specs.SchemeFoundations.ProjectiveDehomogenization (Coordinates coordinate dehomogenize)

private abbrev LineChart (L : Line) := Coordinates ℚ (L.order 0)

private def parameterIndex (L : Line) : {j : Fin 3 // j ≠ L.order 0} :=
  ⟨L.order 1, L.order.injective.ne (by decide)⟩

private def solvedIndex (L : Line) : {j : Fin 3 // j ≠ L.order 0} :=
  ⟨L.order 2, L.order.injective.ne (by decide)⟩

private theorem chartIndex_cases (L : Line) (j : {j : Fin 3 // j ≠ L.order 0}) :
    j = parameterIndex L ∨ j = solvedIndex L := by
  obtain ⟨i, hi⟩ := L.order.surjective j.val
  have h0 : i ≠ 0 := fun h => j.property (h ▸ hi.symm)
  fin_cases i
  · contradiction
  · exact Or.inl (Subtype.ext hi.symm)
  · exact Or.inr (Subtype.ext hi.symm)

private noncomputable def parameterSubstitution (L : Line) : LineChart L →ₐ[ℚ] ℚ[X] :=
  MvPolynomial.aeval (fun j => L.param 1 Polynomial.X j.val)

private theorem parameterSubstitution_X (L : Line) :
    parameterSubstitution L (MvPolynomial.X (parameterIndex L)) = Polynomial.X := by
  rw [parameterSubstitution, MvPolynomial.aeval_X]
  simp [parameterIndex, Line.param, L.order.injective.eq_iff]

private theorem parameterSubstitution_Y (L : Line) :
    parameterSubstitution L (MvPolynomial.X (solvedIndex L)) = linearPolynomial L := by
  rw [parameterSubstitution, MvPolynomial.aeval_X, linearPolynomial_eq]
  simp [solvedIndex, Line.param, L.order.injective.eq_iff, Polynomial.C_eq_algebraMap]

private theorem parameterSubstitution_surjective (L : Line) :
    Function.Surjective (parameterSubstitution L) := by
  intro f
  refine ⟨Polynomial.aeval (MvPolynomial.X (parameterIndex L)) f, ?_⟩
  change ((parameterSubstitution L).comp
    (Polynomial.aeval (MvPolynomial.X (parameterIndex L)))) f = f
  rw [show (parameterSubstitution L).comp
      (Polynomial.aeval (MvPolynomial.X (parameterIndex L))) = AlgHom.id ℚ ℚ[X] by
    apply Polynomial.algHom_ext
    simp [parameterSubstitution_X]]
  rfl

private theorem parameterSubstitution_dehomogenize (L : Line) (f : MvPolynomial (Fin 3) ℚ) :
    parameterSubstitution L (dehomogenize ℚ (L.order 0) f) =
      MvPolynomial.aeval (L.param 1 Polynomial.X) f := by
  change ((parameterSubstitution L).comp (dehomogenize ℚ (L.order 0))) f = _
  congr 1
  apply MvPolynomial.algHom_ext
  intro j
  simp only [AlgHom.comp_apply, dehomogenize, MvPolynomial.aeval_X]
  by_cases h : j = L.order 0
  · subst j
    simp [coordinate, Line.param]
  · simp [coordinate, h, parameterSubstitution]

private noncomputable def affineLine (L : Line) : LineChart L :=
  dehomogenize ℚ (L.order 0) L.form

private theorem affineLine_eq (L : Line) :
    affineLine L = MvPolynomial.X (solvedIndex L) -
      MvPolynomial.C L.a - MvPolynomial.C L.b * MvPolynomial.X (parameterIndex L) := by
  simp [affineLine, Line.form, dehomogenize, coordinate, solvedIndex, parameterIndex,
    L.order.injective.eq_iff]

private theorem parameterSubstitution_line (L : Line) :
    parameterSubstitution L (affineLine L) = 0 := by
  rw [affineLine_eq]
  simp only [map_sub, map_mul, parameterSubstitution_X, parameterSubstitution_Y,
    linearPolynomial_eq]
  simp only [parameterSubstitution, MvPolynomial.aeval_C, ← Polynomial.C_eq_algebraMap]
  ring

/-- Eliminating the solved coordinate has kernel exactly the affine line ideal. -/
private theorem parameterSubstitution_ker (L : Line) :
    RingHom.ker (parameterSubstitution L).toRingHom = Ideal.span {affineLine L} := by
  let I : Ideal (LineChart L) := Ideal.span {affineLine L}
  let q := Ideal.Quotient.mkₐ ℚ I
  let r : ℚ[X] →ₐ[ℚ] (LineChart L ⧸ I) :=
    Polynomial.aeval (q (MvPolynomial.X (parameterIndex L)))
  have hcomp : r.comp (parameterSubstitution L) = q := by
    apply MvPolynomial.algHom_ext
    intro j
    rcases chartIndex_cases L j with rfl | rfl
    · simp [r, parameterSubstitution_X]
    · simp only [AlgHom.comp_apply, parameterSubstitution_Y, linearPolynomial_eq,
        map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, r]
      have hzero : q (affineLine L) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
      rw [affineLine_eq, map_sub, map_sub, map_mul] at hzero
      have hc (a : ℚ) : q (MvPolynomial.C a) = algebraMap ℚ (LineChart L ⧸ I) a :=
        q.commutes a
      rw [hc, hc] at hzero
      calc
        _ = q (MvPolynomial.X (solvedIndex L)) -
          (q (MvPolynomial.X (solvedIndex L)) - algebraMap ℚ _ L.a -
            algebraMap ℚ _ L.b * q (MvPolynomial.X (parameterIndex L))) := by ring
        _ = _ := by rw [hzero, sub_zero]
  apply le_antisymm
  · intro f hf
    have hz : parameterSubstitution L f = 0 := hf
    change f ∈ I
    apply (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp
    change q f = 0
    have h := DFunLike.congr_fun hcomp f
    simpa only [AlgHom.comp_apply, hz, map_zero] using h.symm
  · apply Ideal.span_le.mpr
    rintro _ (rfl : _ = _)
    exact parameterSubstitution_line L

end AffineLine


section Nonzero

open AlgebraicGeometry
open scoped AlgebraicGeometry
open Specs.JointGeometry.PlaneCurveCharts (ChartRing equation)
open Specs.SchemeFoundations.PlaneHypersurfaceTwistSequence (Equation)
open Specs.SchemeFoundations.ProjectiveDehomogenization (coordinate dehomogenize ratios)
attribute [local instance] MvPolynomial.gradedAlgebra

private def flipLine (L : Line) : Line :=
  ⟨(Equiv.swap 0 1).trans L.order, L.b, L.a⟩

private theorem flipLine_order_zero (L : Line) : (flipLine L).order 0 = L.order 1 := by
  simp [flipLine]

private theorem flipLine_order_one (L : Line) : (flipLine L).order 1 = L.order 0 := by
  simp [flipLine]

private theorem flipLine_order_two (L : Line) : (flipLine L).order 2 = L.order 2 := by
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp [flipLine, Equiv.swap_apply_of_ne_of_ne h20 h21]

private theorem flipLine_param {R : Type*} [CommRing R] [Algebra ℚ R]
    (L : Line) (s t : R) : (flipLine L).param s t = L.param t s := by
  funext j
  by_cases h0 : j = L.order 0
  · simp [Line.param, flipLine_order_zero, flipLine_order_one, h0]
  · by_cases h1 : j = L.order 1
    · simp [Line.param, flipLine_order_zero, h1]
    · simp [Line.param, h0, h1, flipLine, add_comm]

private theorem flipLine_form (L : Line) : (flipLine L).form = L.form := by
  simp only [Line.form, flipLine_order_zero, flipLine_order_one, flipLine_order_two]
  change _ - MvPolynomial.C L.b * _ - MvPolynomial.C L.a * _ = _
  ring

private theorem lineForm_homogeneous (L : Line) : L.form.IsHomogeneous 1 :=
  ((MvPolynomial.isHomogeneous_X _ _).sub (MvPolynomial.isHomogeneous_C_mul_X _ _)).sub
    (MvPolynomial.isHomogeneous_C_mul_X _ _)

private theorem lineForm_ne_zero (L : Line) : L.form ≠ 0 := by
  let x : Fin 3 → ℚ := fun i => if i = L.order 2 then 1 else 0
  have h : MvPolynomial.eval x L.form = 1 := by
    simp [Line.form, x, L.order.injective.eq_iff]
  exact fun hz => by simp [hz] at h

private theorem homogeneous_eq_of_dehomogenize_eq (i : Fin 3) {d : ℕ}
    {f g : MvPolynomial (Fin 3) ℚ} (hf : f.IsHomogeneous d) (hg : g.IsHomogeneous d)
    (he : dehomogenize ℚ i f = dehomogenize ℚ i g) : f = g := by
  by_contra h
  have hn := SchemeFoundations.PlaneHypersurfaceTwistSequence.planeChartEquation_ne_zero
    (⟨f - g, hf.sub hg⟩ : Equation ℚ d) (sub_ne_zero.mpr h) i
  apply hn
  change ratios ℚ i (dehomogenize ℚ i (f - g)) = 0
  rw [map_sub, he, sub_self, map_zero]

private theorem equation_if_restriction_zero (C : Data ℚ) [IsIntegral (scheme C)]
    (L : Line) (hr : restriction C L = 0) :
    ∃ a : ℚ, a ≠ 0 ∧ C.equation.val =
      L.form * (MvPolynomial.C a * MvPolynomial.X (L.order 0) ^ (C.degree - 1)) := by
  let i := L.order 0
  let q : LineChart L →+* ChartRing C i := Ideal.Quotient.mk _
  have heval : parameterSubstitution L (equation C i) = 0 :=
    (parameterSubstitution_dehomogenize L C.equation.val).trans hr
  have hdvd : affineLine L ∣ equation C i := by
    have hm : equation C i ∈ RingHom.ker (parameterSubstitution L).toRingHom := heval
    rwa [parameterSubstitution_ker, Ideal.mem_span_singleton] at hm
  have hnF : equation C i ≠ 0 := by
    intro h
    apply C.nonzero
    exact homogeneous_eq_of_dehomogenize_eq i C.equation.property
      (MvPolynomial.isHomogeneous_zero _ _ _) (h.trans (map_zero _).symm)
  have hnonunit : ¬ IsUnit (affineLine L) := by
    intro h
    have h' := h.map (parameterSubstitution L).toRingHom
    change IsUnit (parameterSubstitution L (affineLine L)) at h'
    rw [parameterSubstitution_line] at h'
    exact not_isUnit_zero h'
  have hle : Ideal.span {equation C i} ≤ RingHom.ker (parameterSubstitution L).toRingHom :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr heval)
  let u : ChartRing C i →+* ℚ[X] :=
    Ideal.Quotient.lift _ (parameterSubstitution L).toRingHom (fun f hf => hle hf)
  obtain ⟨e, _, _⟩ := JointGeometry.PlaneCurveCharts.chartPresentation C i
  let V := standardOpen C i
  let hB : Nontrivial (ChartRing C i) := u.domain_nontrivial
  let hV : Nontrivial Γ(scheme C, V) :=
    @Function.Injective.nontrivial _ _ hB e e.injective
  have AV := (JointGeometry.PlaneCurveCharts.chartCover C).1 i
  let : Nonempty V := Nonempty.map AV.isoSpec.inv (inferInstance : Nonempty
    (PrimeSpectrum Γ(scheme C, V)))
  let hDomain : IsDomain (ChartRing C i) := e.injective.isDomain e.toRingHom
  obtain ⟨g, hg⟩ := hdvd
  have hzero : q (equation C i) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_singleton _))
  have hzero' : q (affineLine L) * q g = 0 := (map_mul q _ _).symm.trans
    ((congrArg q hg).symm.trans hzero)
  have hl : q (affineLine L) = 0 := (mul_eq_zero.mp hzero').resolve_right (by
    intro h
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
    have hg' : g ≠ 0 := fun hgz => hnF (by rw [hg, hgz, mul_zero])
    have hh : 1 = affineLine L * w := by
      apply mul_left_cancel₀ hg'
      calc
        g * 1 = g := mul_one _
        _ = equation C i * w := hw
        _ = g * (affineLine L * w) := by rw [hg]; ring
    exact hnonunit (IsUnit.of_mul_eq_one _ hh.symm))
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hl)
  have hgunit : IsUnit g := by
    apply IsUnit.of_mul_eq_one w
    have hL : affineLine L ≠ 0 := fun hz => hnF (by rw [hg, hz, zero_mul])
    apply mul_left_cancel₀ hL
    calc
      affineLine L * (g * w) = equation C i * w := by rw [hg, mul_assoc]
      _ = affineLine L := hw.symm
      _ = affineLine L * 1 := (mul_one _).symm
  obtain ⟨a, ha, heq⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hgunit
  refine ⟨a, isUnit_iff_ne_zero.mp ha, ?_⟩
  apply homogeneous_eq_of_dehomogenize_eq i C.equation.property
  · have hd : 1 + (C.degree - 1) = C.degree := by have := C.positive; omega
    have hh := (lineForm_homogeneous L).mul
      (MvPolynomial.isHomogeneous_C_mul_X_pow a (L.order 0) (C.degree - 1))
    rwa [hd] at hh
  · change equation C i = _
    rw [hg, heq]
    simp [affineLine, dehomogenize, coordinate, i]

theorem restriction_nonzero : RestrictionNonzero := by
  intro C hC hd L h
  let : IsIntegral (scheme C) :=
    JointGeometry.PlaneCurve.integral_of_geometricallyIntegral C hC
  have hf : restriction C (flipLine L) = 0 := by
    unfold restriction
    rw [flipLine_param]
    change otherRestriction C L = 0
    rw [otherRestriction_reflect, h, Polynomial.reflect_zero]
  obtain ⟨a, ha, hA⟩ := equation_if_restriction_zero C L h
  obtain ⟨b, _, hB⟩ := equation_if_restriction_zero C (flipLine L) hf
  rw [flipLine_form, flipLine_order_zero] at hB
  have heq := mul_left_cancel₀ (lineForm_ne_zero L) (hA.symm.trans hB)
  let x : Fin 3 → ℚ := fun i => if i = L.order 0 then 1 else 0
  have he := congrArg (MvPolynomial.eval x) heq
  have hn : C.degree - 1 ≠ 0 := by omega
  simp [x, L.order.injective.eq_iff, zero_pow hn] at he
  exact ha he

end Nonzero


section Support

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open Specs.JointGeometry.PlaneCurveCharts (Indices chartPolynomials evaluation equation)
open Specs.SchemeFoundations.PlaneHypersurfaceTwistSequence (fixedChart Equation)
open Specs.SchemeFoundations.ProjectiveDehomogenization (coordinate dehomogenize ratios)
open Specs.SchemeFoundations.RelativeProjectiveSpace (grading)
open Specs.GEO02.RationalFactorization (rationalPolynomial Correct)
attribute [local instance] MvPolynomial.gradedAlgebra

set_option backward.isDefEq.respectTransparency false in
private theorem ambient_basicOpen_fraction (i : Fin 3) (d : ℕ) (hd : 0 < d)
    (f : Equation ℚ d) :
    (Proj (grading ℚ 2)).basicOpen
        (Proj.awayToSection _ (MvPolynomial.X i) (ratios ℚ i (dehomogenize ℚ i f.val))) =
      fixedChart ℚ i ⊓ Proj.basicOpen (grading ℚ 2) f.val := by
  let G := grading ℚ 2
  let p : MvPolynomial (Fin 3) ℚ := MvPolynomial.X i
  let hp : p ∈ G 1 := MvPolynomial.isHomogeneous_X ℚ i
  let hq : f.val ∈ G d := f.property
  let U := fixedChart ℚ i
  let E := Proj.basicOpenIsoSpec G p hp Nat.one_pos
  let j := Proj.awayι G p hp Nat.one_pos
  let t := ratios ℚ i (dehomogenize ℚ i f.val)
  let s := Proj.awayToSection G p t
  have he : E.hom ⁻¹ᵁ PrimeSpectrum.basicOpen t = U.ι ⁻¹ᵁ (Proj G).basicOpen s := by
    change (Proj.basicOpenToSpec G p) ⁻¹ᵁ PrimeSpectrum.basicOpen t = _
    rw [Proj.basicOpenToSpec, Scheme.Hom.comp_preimage, SpecMap_preimage_basicOpen,
      Scheme.Opens.toSpecΓ_preimage_basicOpen]
  have hj : j ⁻¹ᵁ (Proj G).basicOpen s = PrimeSpectrum.basicOpen t := by
    rw [show j = E.inv ≫ U.ι from rfl, Scheme.Hom.comp_preimage, ← he,
      ← Scheme.Hom.comp_preimage, E.inv_hom_id, Scheme.Hom.id_preimage]
  have ht : j ⁻¹ᵁ Proj.basicOpen G f.val = PrimeSpectrum.basicOpen t := by
    rw [show j = Proj.awayι G p hp Nat.one_pos from rfl,
      Proj.awayι_preimage_basicOpen G hp Nat.one_pos hq hd]
    congr 1
    rw [show t = ratios ℚ i (dehomogenize ℚ i f.val) from rfl,
      SchemeFoundations.PlaneHypersurfaceTwistSequence.planeChartEquation_eq_fraction]
    unfold HomogeneousLocalization.Away.isLocalizationElem
    simp only [pow_one]
    rfl
  have h := congrArg (fun V => j ''ᵁ V) (hj.trans ht.symm)
  simp only [Scheme.Hom.image_preimage_eq_opensRange_inf, j, Proj.opensRange_awayι] at h
  rwa [inf_eq_right.mpr (Scheme.basicOpen_le _ _)] at h

set_option backward.isDefEq.respectTransparency false in
private theorem homogeneous_mem_iff_evaluation_positive (C : Data ℚ) (P : ClosedPoint C)
    (i : Fin 3) (hi : P.val ∈ standardOpen C i) {d : ℕ} (hd : 0 < d)
    (f : MvPolynomial (Fin 3) ℚ) (hf : f.IsHomogeneous d) :
    f ∈ (inclusion C P.val).asHomogeneousIdeal ↔
      evaluation C P i hi (dehomogenize ℚ i f) = 0 := by
  let s := Proj.awayToSection (grading ℚ 2) (MvPolynomial.X i) (ratios ℚ i (dehomogenize ℚ i f))
  change _ ↔ (scheme C).evaluation _ P.val hi ((inclusion C).app _ s) = 0
  have he := Scheme.evaluation_naturality_apply (f := inclusion C) P.val
    (V := fixedChart ℚ i) hi s
  rw [show (scheme C).evaluation (standardOpen C i) P.val hi ((inclusion C).app _ s) =
    (inclusion C).residueFieldMap P.val
      ((Proj (grading ℚ 2)).evaluation (fixedChart ℚ i) (inclusion C P.val) hi s) from he.symm]
  rw [map_eq_zero_iff _ (RingHom.injective ((inclusion C).residueFieldMap P.val).hom)]
  have h := (Proj (grading ℚ 2)).evaluation_ne_zero_iff_mem_basicOpen
    (inclusion C P.val) hi s
  rw [ambient_basicOpen_fraction i d hd (⟨f, hf⟩ : Equation ℚ d)] at h
  have hn := (not_iff_not.mpr (h.trans ⟨fun h => h.2, fun h => ⟨hi, h⟩⟩)).symm
  change (¬ f ∉ (inclusion C P.val).asHomogeneousIdeal) ↔ _ at hn
  exact not_not.symm.trans (hn.trans not_not)

private theorem homogeneous_mem_iff_evaluation (C : Data ℚ) (P : ClosedPoint C)
    (i : Fin 3) (hi : P.val ∈ standardOpen C i) {d : ℕ}
    (f : MvPolynomial (Fin 3) ℚ) (hf : f.IsHomogeneous d) :
    f ∈ (inclusion C P.val).asHomogeneousIdeal ↔
      evaluation C P i hi (dehomogenize ℚ i f) = 0 := by
  have hp := (inclusion C P.val).isPrime
  have hX : MvPolynomial.X i ∉ (inclusion C P.val).asHomogeneousIdeal := hi
  have h := homogeneous_mem_iff_evaluation_positive C P i hi (Nat.succ_pos d)
    (f * MvPolynomial.X i) (hf.mul (MvPolynomial.isHomogeneous_X _ _))
  change _ ∉ (inclusion C P.val).asHomogeneousIdeal.toIdeal at hX
  change (_ * _ ∈ (inclusion C P.val).asHomogeneousIdeal.toIdeal ↔ _) at h
  rw [hp.mul_mem_iff_mem_or_mem, or_iff_left hX, map_mul, map_mul] at h
  simpa [dehomogenize, coordinate] using h

private theorem aeval_dehomogenize {K : Type*} [CommRing K] [Algebra ℚ K] (i : Fin 3)
    (v : Fin 3 → K) (hi : v i = 1) (f : MvPolynomial (Fin 3) ℚ) :
    MvPolynomial.aeval (fun j : Indices i => v j.val) (dehomogenize ℚ i f) =
      MvPolynomial.aeval v f := by
  change ((MvPolynomial.aeval _).comp (dehomogenize ℚ i)) f = _
  congr 1
  apply MvPolynomial.algHom_ext
  intro j
  by_cases h : j = i
  · subst j
    simp [dehomogenize, coordinate, hi]
  · simp [dehomogenize, coordinate, h]

private theorem point_from_normalized_coordinates (C : Data ℚ)
    (i : Fin 3) (K : Type) [Field K] [Algebra ℚ K] [Module.Finite ℚ K]
    (v : Fin 3 → K) (hi : v i = 1)
    (hF : MvPolynomial.aeval v C.equation.val = 0)
    (hs : Function.Surjective (MvPolynomial.aeval (R := ℚ) (fun j : Indices i => v j.val))) :
    ∃ (P : ClosedPoint C) (hP : P.val ∈ standardOpen C i) (e : K ≃+* residueField C P),
      e.symm.toRingHom.comp (evaluation C P i hP) =
        (MvPolynomial.aeval fun j : Indices i => v j.val).toRingHom ∧
      e.toRingHom.comp (algebraMap ℚ K) = residueScalars C P ∧
      ∀ (d : ℕ) (f : MvPolynomial (Fin 3) ℚ), f.IsHomogeneous d →
        (f ∈ (inclusion C P.val).asHomogeneousIdeal ↔ MvPolynomial.aeval v f = 0) := by
  have hEval : MvPolynomial.aeval (fun j : Indices i => v j.val) (equation C i) = 0 :=
    (aeval_dehomogenize i v hi _).trans hF
  obtain ⟨P, hP, e, he, hscalar, hcomp, _⟩ :=
    JointGeometry.PlaneCurveCharts.coordinatesClosedPoint C i K _ hEval
  have hsurj : Function.Surjective e := by
    intro a
    obtain ⟨p, hp⟩ := hs a
    exact ⟨evaluation C P i hP p, (DFunLike.congr_fun hcomp p).trans hp⟩
  let E := RingEquiv.ofBijective e ⟨he, hsurj⟩
  refine ⟨P, hP, E.symm, hcomp, ?_, fun d f hf => ?_⟩
  · ext a
    change E.symm (algebraMap ℚ K a) = residueScalars C P a
    apply E.injective
    rw [E.apply_symm_apply]
    exact (DFunLike.congr_fun hscalar a).symm
  · rw [homogeneous_mem_iff_evaluation C P i hP f hf, ← map_eq_zero_iff e he]
    exact Iff.of_eq (congrArg (· = 0)
      ((DFunLike.congr_fun hcomp (dehomogenize ℚ i f)).trans
        (aeval_dehomogenize i v hi f)))

open private homogeneousIdeal_le from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ClassicalProjectiveComparison

private theorem homogeneous_point_unique (C : Data ℚ) {P Q : ClosedPoint C}
    (h : ∀ (d : ℕ) (f : MvPolynomial (Fin 3) ℚ), f.IsHomogeneous d →
      (f ∈ (inclusion C P.val).asHomogeneousIdeal ↔
        f ∈ (inclusion C Q.val).asHomogeneousIdeal)) : P = Q := by
  apply Subtype.ext
  let : IsClosedImmersion (inclusion C) := JointGeometry.PlaneCurve.inclusion_closed C
  apply (inclusion C).isClosedEmbedding.injective
  apply ProjectiveSpectrum.ext
  exact le_antisymm (homogeneousIdeal_le fun d f hf => (h d f hf).mp)
    (homogeneousIdeal_le fun d f hf => (h d f hf).mpr)


private theorem restrict_eval {K : Type*} [CommRing K] [Algebra ℚ K]
    (L : Line) (s t : ℚ[X]) (z : K) (f : MvPolynomial (Fin 3) ℚ) :
    Polynomial.aeval z (MvPolynomial.aeval (L.param s t) f) =
      MvPolynomial.aeval (L.param (Polynomial.aeval z s) (Polynomial.aeval z t)) f := by
  change ((Polynomial.aeval z).comp (MvPolynomial.aeval (L.param s t))) f = _
  congr 1
  apply MvPolynomial.algHom_ext
  intro j
  simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
  unfold Line.param
  by_cases h0 : j = L.order 0
  · rw [ite_eq_left h0, ite_eq_left h0]
  · rw [ite_eq_right h0, ite_eq_right h0]
    by_cases h1 : j = L.order 1
    · rw [ite_eq_left h1, ite_eq_left h1]
    · rw [ite_eq_right h1, ite_eq_right h1, map_add, map_mul, map_mul, AlgHom.commutes,
        AlgHom.commutes]

private theorem restrict_finite_eval {K : Type*} [CommRing K] [Algebra ℚ K]
    (C : Data ℚ) (L : Line) (z : K) :
    Polynomial.aeval z (restriction C L) = MvPolynomial.aeval (L.param 1 z) C.equation.val := by
  simpa [restriction] using restrict_eval L 1 Polynomial.X z C.equation.val

private theorem restrict_infinity_eval {K : Type*} [CommRing K] [Algebra ℚ K]
    (C : Data ℚ) (L : Line) :
    Polynomial.aeval (0 : K) (otherRestriction C L) =
      MvPolynomial.aeval (L.param 0 (1 : K)) C.equation.val := by
  simpa [otherRestriction] using restrict_eval L Polynomial.X 1 (0 : K) C.equation.val

private theorem infinity_iff_root (C : Data ℚ) (L : Line) (hf : restriction C L ≠ 0) :
    infinityOrder C L ≠ 0 ↔ (otherRestriction C L).coeff 0 = 0 := by
  rw [otherRestriction_reflect, Polynomial.coeff_reflect, Polynomial.revAt_zero]
  have hd := restriction_degree_le C L
  unfold infinityOrder
  constructor
  · intro h
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  · intro h hn
    have he : (restriction C L).natDegree = C.degree := by omega
    rw [← he, ← Polynomial.leadingCoeff] at h
    exact hf (Polynomial.leadingCoeff_eq_zero.mp h)

private theorem code_of_factor (C : Data ℚ) (L : Line)
    (out : Specs.GEO02.RationalFactorization.Output) (hc : Correct (restriction C L) out)
    (g : Specs.GEO02.RationalFactorization.RationalCode) (n : ℕ) (h : (g, n) ∈ out.2) :
    (rationalPolynomial g).Monic ∧ Irreducible (rationalPolynomial g) ∧
      0 < n ∧ rationalPolynomial g ∣ restriction C L := by
  have hh := hc.2.1 (rationalPolynomial g, n) (List.mem_map_of_mem h)
  refine ⟨hh.1, hh.2.1, hh.2.2.1, ?_⟩
  rw [hc.2.2.2]
  refine dvd_mul_of_dvd_right ?_ _
  exact (dvd_pow_self _ hh.2.2.1.ne').trans (List.dvd_prod
    (List.mem_map_of_mem (List.mem_map_of_mem h)))

private theorem representedPoint_of_entry (C : Data ℚ) (L : Line)
    (out : Specs.GEO02.RationalFactorization.Output)
    (hf : restriction C L ≠ 0) (hc : Correct (restriction C L) out)
    (p : Entry) (hp : p ∈ entries C L out.2) :
    ∃ (P : ClosedPoint C) (e : pointRing p.1 ≃+* residueField C P),
      Represents C L p.1 P ∧
      e.toRingHom.comp (algebraMap ℚ (pointRing p.1)) = residueScalars C P := by
  rcases p with ⟨p, n⟩
  cases p with
  | none =>
    have hinf : infinityOrder C L ≠ 0 := by
      intro h
      simp [entries, h] at hp
    let i := L.order 1
    let v := L.param (R := ℚ) 0 1
    have hi : v i = 1 := by simp [v, i, Line.param, L.order.injective.eq_iff]
    have hF : MvPolynomial.aeval v C.equation.val = 0 := by
      rw [← restrict_infinity_eval]
      simpa [Polynomial.aeval_def, Polynomial.coeff_zero_eq_eval_zero] using
        (infinity_iff_root C L hf).mp hinf
    have hs : Function.Surjective (MvPolynomial.aeval (R := ℚ) (fun j : Indices i => v j.val)) :=
      fun a => ⟨MvPolynomial.C a, by simp⟩
    obtain ⟨P, _, e, _, hsc, hP⟩ := point_from_normalized_coordinates C i ℚ v hi hF hs
    exact ⟨P, e, hP, hsc⟩
  | some g =>
    have hmem : (g, n) ∈ out.2 := by
      simp only [entries, List.mem_append] at hp
      rcases hp with hh | hh
      · obtain ⟨⟨f, m⟩, hm, he⟩ := List.mem_map.mp hh
        cases he
        exact hm
      · split at hh <;> simp_all
    obtain ⟨hm, hirr, _, hdvd⟩ := code_of_factor C L out hc g n hmem
    let f := rationalPolynomial g
    let : Fact (Irreducible f) := ⟨hirr⟩
    let K := AdjoinRoot f
    let : Module.Finite ℚ K := hm.finite_adjoinRoot
    let i := L.order 0
    let v : Fin 3 → K := L.param 1 (AdjoinRoot.root f)
    have hi : v i = 1 := by simp [v, i, Line.param]
    have hF : MvPolynomial.aeval v C.equation.val = 0 := by
      rw [← restrict_finite_eval]
      have hh := AdjoinRoot.aeval_eq (f := f) (restriction C L)
      exact hh.trans ((AdjoinRoot.mk_eq_zero).mpr hdvd)
    have hs : Function.Surjective (MvPolynomial.aeval (R := ℚ) (fun j : Indices i => v j.val)) := by
      intro z
      obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
      refine ⟨Polynomial.aeval (MvPolynomial.X (parameterIndex L)) p, ?_⟩
      rw [← AdjoinRoot.aeval_eq]
      change ((MvPolynomial.aeval _).comp (Polynomial.aeval _)) p = _
      congr 1
      apply Polynomial.algHom_ext
      simp [v, parameterIndex, Line.param, L.order.injective.eq_iff]
      exact (Polynomial.aeval_X _).symm
    obtain ⟨P, _, e, _, hsc, hP⟩ := point_from_normalized_coordinates C i K v hi hF hs
    exact ⟨P, e, hP, hsc⟩


private theorem line_param_evaluate {K : Type*} [CommRing K] [Algebra ℚ K]
    (L : Line) (s t : K) : MvPolynomial.aeval (L.param s t) L.form = 0 := by
  simp [Line.form, Line.param, L.order.injective.eq_iff]

private theorem param_of_evaluate_zero {K : Type*} [CommRing K] [Algebra ℚ K]
    (L : Line) (v : Fin 3 → K) (h : MvPolynomial.aeval v L.form = 0) :
    v = L.param (v (L.order 0)) (v (L.order 1)) := by
  have he : v (L.order 2) =
      algebraMap ℚ K L.a * v (L.order 0) + algebraMap ℚ K L.b * v (L.order 1) := by
    simpa [Line.form, sub_sub, sub_eq_zero] using h
  funext j
  obtain ⟨j, rfl⟩ := L.order.surjective j
  fin_cases j <;> simp [Line.param, L.order.injective.eq_iff, he]

private noncomputable def chartCoordinates (C : Data ℚ) (P : ClosedPoint C)
    (i : Fin 3) (hi : P.val ∈ standardOpen C i) : Fin 3 → residueField C P :=
  fun j => evaluation C P i hi (coordinate ℚ i j)

private theorem chartCoordinates_self (C : Data ℚ) (P : ClosedPoint C)
    (i : Fin 3) (hi : P.val ∈ standardOpen C i) : chartCoordinates C P i hi i = 1 := by
  simp [chartCoordinates, coordinate]

private theorem homogeneous_mem_iff_chartCoordinates (C : Data ℚ) (P : ClosedPoint C)
    (i : Fin 3) (hi : P.val ∈ standardOpen C i) {d : ℕ}
    (f : MvPolynomial (Fin 3) ℚ) (hf : f.IsHomogeneous d) :
    let : Algebra ℚ (residueField C P) := (residueScalars C P).toAlgebra
    f ∈ (inclusion C P.val).asHomogeneousIdeal ↔
      MvPolynomial.aeval (chartCoordinates C P i hi) f = 0 := by
  let : Algebra ℚ (residueField C P) := (residueScalars C P).toAlgebra
  change _ ↔ MvPolynomial.aeval (chartCoordinates C P i hi) f = 0
  rw [homogeneous_mem_iff_evaluation C P i hi f hf,
    ← aeval_dehomogenize i (chartCoordinates C P i hi) (chartCoordinates_self C P i hi)]
  have he := (JointGeometry.PlaneCurveCharts.closedPointCoordinates C P i hi).2.2.1
  have hcoords : (fun j : Indices i => chartCoordinates C P i hi j.val) =
      fun j => evaluation C P i hi (MvPolynomial.X j) := by
    funext j
    simp [chartCoordinates, coordinate, j.property]
  rw [hcoords]
  have hh := DFunLike.congr_fun he (dehomogenize ℚ i f)
  exact (congrArg (· = 0) hh.symm).to_iff

private theorem chartCoordinates_cover_line (C : Data ℚ) (L : Line) (P : ClosedPoint C)
    (hL : L.form ∈ (inclusion C P.val).asHomogeneousIdeal) :
    P.val ∈ standardOpen C (L.order 0) ∨ P.val ∈ standardOpen C (L.order 1) := by
  classical
  by_contra! hn
  obtain ⟨i, hi⟩ : ∃ i, P.val ∈ standardOpen C i := by
    have hh : P.val ∈ ⨆ i, standardOpen C i := by
      rw [(JointGeometry.PlaneCurveCharts.chartCover C).2]
      trivial
    exact TopologicalSpace.Opens.mem_iSup.mp hh
  let : Algebra ℚ (residueField C P) := (residueScalars C P).toAlgebra
  let v := chartCoordinates C P i hi
  have h0 : v (L.order 0) = 0 := by
    by_contra hne
    exact hn.1 ((JointGeometry.PlaneCurveCharts.coordinateChange C P i hi _).1.mpr hne)
  have h1 : v (L.order 1) = 0 := by
    by_contra hne
    exact hn.2 ((JointGeometry.PlaneCurveCharts.coordinateChange C P i hi _).1.mpr hne)
  have hv := param_of_evaluate_zero L
    v ((homogeneous_mem_iff_chartCoordinates C P i hi L.form (lineForm_homogeneous L)).mp hL)
  rw [h0, h1] at hv
  have he := (congrFun hv i)
  rw [show v i = 1 from chartCoordinates_self C P i hi] at he
  simp [Line.param] at he

private theorem aeval_map_param {K E : Type*} [CommRing K] [Algebra ℚ K]
    [CommRing E] [Algebra ℚ E] (k : K →ₐ[ℚ] E) (L : Line) (s t : K)
    (f : MvPolynomial (Fin 3) ℚ) :
    k (MvPolynomial.aeval (L.param s t) f) =
      MvPolynomial.aeval (L.param (k s) (k t)) f := by
  change (k.comp (MvPolynomial.aeval _)) f = _
  congr 1
  apply MvPolynomial.algHom_ext
  intro j
  simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
  unfold Line.param
  by_cases h0 : j = L.order 0
  · rw [ite_eq_left h0, ite_eq_left h0]
  · rw [ite_eq_right h0, ite_eq_right h0]
    by_cases h1 : j = L.order 1
    · rw [ite_eq_left h1, ite_eq_left h1]
    · rw [ite_eq_right h1, ite_eq_right h1, map_add, map_mul, map_mul, AlgHom.commutes,
        AlgHom.commutes]

private theorem factor_eval_zero {K : Type*} [Field K] [Algebra ℚ K]
    (C : Data ℚ) (L : Line) (out : Specs.GEO02.RationalFactorization.Output)
    (hf : restriction C L ≠ 0) (hc : Correct (restriction C L) out)
    (z : K) (hz : Polynomial.aeval z (restriction C L) = 0) :
    ∃ g n, (g, n) ∈ out.2 ∧ Polynomial.aeval z (rationalPolynomial g) = 0 := by
  have hlead : algebraMap ℚ K out.1 ≠ 0 := by
    rw [hc.1]
    simpa using (algebraMap ℚ K).injective.ne (leadingCoeff_ne_zero.mpr hf)
  rw [hc.2.2.2, map_mul, Polynomial.aeval_C, mul_eq_zero] at hz
  have hp := hz.resolve_left hlead
  rw [map_list_prod, List.prod_eq_zero_iff, List.mem_map] at hp
  obtain ⟨p, hp, he⟩ := hp
  rw [List.map_map, List.mem_map] at hp
  obtain ⟨⟨g, n⟩, hg, rfl⟩ := hp
  simp only [Function.comp_apply, map_pow] at he
  refine ⟨g, n, hg, ?_⟩
  exact eq_zero_of_pow_eq_zero he

private theorem curveEquation_mem (C : Data ℚ) (P : ClosedPoint C) :
    C.equation.val ∈ (inclusion C P.val).asHomogeneousIdeal := by
  let J := ideal C
  have h : inclusion C P.val ∈ Set.range (inclusion C) := ⟨P.val, rfl⟩
  change _ ∈ Set.range (Specs.SchemeFoundations.ProjHomogeneousQuotients.quotientMapValue J) at h
  rw [SchemeFoundations.ProjHomogeneousQuotients.image] at h
  exact h (Ideal.subset_span (Set.mem_singleton _))

set_option backward.isDefEq.respectTransparency false in
private theorem entry_of_point (C : Data ℚ) (L : Line)
    (out : Specs.GEO02.RationalFactorization.Output)
    (hf : restriction C L ≠ 0) (hc : Correct (restriction C L) out)
    (P : ClosedPoint C) (hP : L.form ∈ (inclusion C P.val).asHomogeneousIdeal) :
    ∃ p ∈ entries C L out.2, Represents C L p.1 P := by
  classical
  let K := residueField C P
  let : Algebra ℚ K := (residueScalars C P).toAlgebra
  by_cases h0 : P.val ∈ standardOpen C (L.order 0)
  · let v := chartCoordinates C P (L.order 0) h0
    let z : K := v (L.order 1)
    have hv := param_of_evaluate_zero L v
      ((homogeneous_mem_iff_chartCoordinates C P _ h0 L.form (lineForm_homogeneous L)).mp hP)
    rw [show v (L.order 0) = 1 from chartCoordinates_self C P _ h0] at hv
    have hz : Polynomial.aeval z (restriction C L) = 0 := by
      rw [restrict_finite_eval, ← hv]
      exact (homogeneous_mem_iff_chartCoordinates C P _ h0 _ C.equation.property).mp
        (curveEquation_mem C P)
    obtain ⟨g, n, hg, hgz⟩ := factor_eval_zero C L out hf hc z hz
    have hirr := (code_of_factor C L out hc g n hg).2.1
    let : Fact (Irreducible (rationalPolynomial g)) := ⟨hirr⟩
    let e : AdjoinRoot (rationalPolynomial g) →ₐ[ℚ] K :=
      AdjoinRoot.liftAlgHom _ (Algebra.ofId ℚ K) z hgz
    refine ⟨(some g, n), by simp [entries, hg], ?_⟩
    intro d f hhom
    refine (homogeneous_mem_iff_chartCoordinates C P _ h0 f hhom).trans ?_
    change MvPolynomial.aeval v f = 0 ↔
      MvPolynomial.aeval (L.param 1 (AdjoinRoot.root (rationalPolynomial g))) f = 0
    rw [← map_eq_zero_iff e.toRingHom (RingHom.injective e.toRingHom)]
    change MvPolynomial.aeval v f = 0 ↔ e (MvPolynomial.aeval _ f) = 0
    rw [aeval_map_param, map_one, AdjoinRoot.liftAlgHom_root]
    exact (congrArg (fun (w : Fin 3 → K) => MvPolynomial.aeval w f = 0) hv).to_iff
  · have h1 := (chartCoordinates_cover_line C L P hP).resolve_left h0
    let v := chartCoordinates C P (L.order 1) h1
    have hvanish : v (L.order 0) = 0 := by
      by_contra hne
      exact h0 ((JointGeometry.PlaneCurveCharts.coordinateChange C P _ h1 _).1.mpr hne)
    have hv := param_of_evaluate_zero L v
      ((homogeneous_mem_iff_chartCoordinates C P _ h1 L.form (lineForm_homogeneous L)).mp hP)
    rw [hvanish, show v (L.order 1) = 1 from chartCoordinates_self C P _ h1] at hv
    have hzero : Polynomial.aeval (0 : K) (otherRestriction C L) = 0 := by
      rw [restrict_infinity_eval, ← hv]
      exact (homogeneous_mem_iff_chartCoordinates C P _ h1 _ C.equation.property).mp
        (curveEquation_mem C P)
    have hinf := (infinity_iff_root C L hf).mpr (by
      have he := (map_eq_zero_iff (algebraMap ℚ K) (RingHom.injective (algebraMap ℚ K))).mp
        (by simpa [Polynomial.aeval_def, ← Polynomial.coeff_zero_eq_eval_zero] using hzero)
      exact he)
    refine ⟨(none, infinityOrder C L), by simp [entries, hinf], ?_⟩
    intro d f hhom
    refine (homogeneous_mem_iff_chartCoordinates C P _ h1 f hhom).trans ?_
    change MvPolynomial.aeval v f = 0 ↔ _
    rw [hv]
    let e : ℚ →ₐ[ℚ] K := Algebra.ofId ℚ K
    change MvPolynomial.aeval (L.param (0 : K) 1) f = 0 ↔
      MvPolynomial.aeval (L.param (0 : ℚ) 1) f = 0
    rw [← map_eq_zero_iff e.toRingHom (RingHom.injective e.toRingHom)]
    change _ ↔ e (MvPolynomial.aeval _ f) = 0
    rw [aeval_map_param, map_zero, map_one]

theorem line_support : LineSupport := by
  intro C L out hf hc
  constructor
  · intro p hp
    obtain ⟨P, e, hP, he⟩ := representedPoint_of_entry C L out hf hc p hp
    exact ⟨P, e, hP, he, fun Q hQ => homogeneous_point_unique C
      (fun d f hhom => (hQ d f hhom).trans (hP d f hhom).symm)⟩
  · intro P
    refine ⟨entry_of_point C L out hf hc P, ?_⟩
    rintro ⟨⟨p, n⟩, hp, hP⟩
    exact (hP 1 L.form (lineForm_homogeneous L)).mpr (by
      cases p <;> exact line_param_evaluate L _ _)

end Support


section Quotients

open AlgebraicGeometry
open scoped AlgebraicGeometry
open Specs.JointGeometry.PlaneCurveCharts (ChartRing equation chartPolynomials evaluation)
open Specs.SchemeFoundations.ProjectiveDehomogenization (dehomogenize)
attribute [local instance] MvPolynomial.gradedAlgebra

private noncomputable def affineIntersectionMap (C : Data ℚ) (L : Line) :
    ChartRing C (L.order 0) →+* AdjoinRoot (restriction C L) := by
  let e := (AdjoinRoot.mk (restriction C L)).comp (parameterSubstitution L).toRingHom
  refine Ideal.Quotient.lift _ e ?_
  have hle : Ideal.span {equation C (L.order 0)} ≤ RingHom.ker e := by
    apply Ideal.span_le.mpr
    rw [Set.singleton_subset_iff]
    change AdjoinRoot.mk _ (parameterSubstitution L (equation C (L.order 0))) = 0
    rw [equation, parameterSubstitution_dehomogenize]
    exact AdjoinRoot.mk_self
  exact fun f hf => hle hf

private theorem affineIntersectionMap_mk (C : Data ℚ) (L : Line) (f : LineChart L) :
    affineIntersectionMap C L (Ideal.Quotient.mk _ f) =
      AdjoinRoot.mk (restriction C L) (parameterSubstitution L f) := rfl

private theorem affineIntersectionMap_surjective (C : Data ℚ) (L : Line) :
    Function.Surjective (affineIntersectionMap C L) := by
  intro z
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective z
  obtain ⟨g, rfl⟩ := parameterSubstitution_surjective L f
  exact ⟨Ideal.Quotient.mk _ g, rfl⟩

private theorem affineIntersectionMap_ker (C : Data ℚ) (L : Line) :
    RingHom.ker (affineIntersectionMap C L) =
      Ideal.span {Ideal.Quotient.mk _ (affineLine L)} := by
  let q : LineChart L →+* ChartRing C (L.order 0) := Ideal.Quotient.mk _
  apply le_antisymm
  · intro x hx
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    change affineIntersectionMap C L (q f) = 0 at hx
    rw [affineIntersectionMap_mk, AdjoinRoot.mk_eq_zero] at hx
    obtain ⟨g, hg⟩ := hx
    obtain ⟨p, hp⟩ := parameterSubstitution_surjective L g
    have hm : f - equation C (L.order 0) * p ∈
        RingHom.ker (parameterSubstitution L).toRingHom := by
      change parameterSubstitution L (f - equation C (L.order 0) * p) = _
      rw [map_sub, map_mul, equation, parameterSubstitution_dehomogenize, hp]
      exact sub_eq_zero.mpr hg
    rw [parameterSubstitution_ker, Ideal.mem_span_singleton] at hm
    obtain ⟨w, hw⟩ := hm
    have hF : q (equation C (L.order 0)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Set.mem_singleton _))
    have hh : q f = q (affineLine L) * q w := by
      have h := congrArg q hw
      simpa only [map_sub, map_mul, hF, zero_mul, sub_zero] using h
    exact Ideal.mem_span_singleton.mpr ⟨q w, hh⟩
  · apply Ideal.span_le.mpr
    rw [Set.singleton_subset_iff]
    change affineIntersectionMap C L (Ideal.Quotient.mk _ (affineLine L)) = 0
    rw [affineIntersectionMap_mk, parameterSubstitution_line, map_zero]

/-- On the finite parameter chart, the common affine intersection ring
is the polynomial quotient by the restricted curve equation. -/
noncomputable def affineIntersection (C : Data ℚ) (L : Line) :
    (ChartRing C (L.order 0) ⧸ Ideal.span {Ideal.Quotient.mk _ (affineLine L)}) ≃+*
      AdjoinRoot (restriction C L) :=
  ((Ideal.quotientEquivAlgOfEq ℚ (affineIntersectionMap_ker C L).symm).toRingEquiv).trans
    (RingHom.quotientKerEquivOfSurjective (affineIntersectionMap_surjective C L))

private theorem length_ringEquiv {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B) :
    Module.length A A = Module.length B B := by
  rw [Module.length_eq_height, Module.length_eq_height]
  change Order.height (⊤ : Ideal A) = Order.height (⊤ : Ideal B)
  have h := Order.height_orderIso (e.idealComapOrderIso.symm) (⊤ : Ideal A)
  simpa using h.symm

private theorem principal_length_of_DVR {A K : Type*} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Field K] [Algebra A K] [IsFractionRing A K]
    {a : A} (ha : a ≠ 0) :
    ∃ n : ℕ, Module.length A (A ⧸ Ideal.span {a}) = n ∧
      Ring.ordFrac A (algebraMap A K a) = WithZero.exp (n : ℤ) := by
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible A
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha ht
  refine ⟨n, ?_, ?_⟩
  · have h : Ideal.span ({(u : A) * t ^ n} : Set A) = IsLocalRing.maximalIdeal A ^ n := by
      rw [ht.maximalIdeal_eq, Ideal.span_singleton_pow]
      exact Ideal.span_singleton_eq_span_singleton.mpr (associated_unit_mul_left _ _ u.isUnit)
    rw [h, IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]
  · rw [map_mul, map_pow, map_mul, map_pow,
      Ring.ordFrac_of_isUnit u.isUnit, one_mul, Ring.ordFrac_irreducible ht]
    simp


private theorem map_primeCompl_comap {R T : Type*} [CommRing R] [CommRing T]
    (f : R →+* T) (hf : Function.Surjective f) (p : Ideal T) [p.IsPrime] :
    (p.comap f).primeCompl.map f = p.primeCompl := by
  ext t
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact hr
  · intro ht
    obtain ⟨r, rfl⟩ := hf t
    exact ⟨r, ht, rfl⟩

/-- Forming a quotient by the extended kernel of a surjection commutes with
localization at the preimage of a prime. -/
private noncomputable def localizedQuotientEquiv {R S T : Type*}
    [CommRing R] [CommRing S] [CommRing T] [Algebra R S]
    (f : R →+* T) (hf : Function.Surjective f) (p : Ideal T) [p.IsPrime]
    [IsLocalization.AtPrime S (p.comap f)] :
    (S ⧸ (RingHom.ker f).map (algebraMap R S)) ≃+* Localization.AtPrime p := by
  let J := (RingHom.ker f).map (algebraMap R S)
  let g : S →+* S ⧸ J := Ideal.Quotient.mk J
  have hker : RingHom.ker f ≤ RingHom.ker (g.comp (algebraMap R S)) := by
    rw [← RingHom.comap_ker, Ideal.mk_ker]
    exact Ideal.le_comap_map
  let l := f.liftOfSurjective hf ⟨g.comp (algebraMap R S), hker⟩
  letI : Algebra T (S ⧸ J) := l.toAlgebra
  have hl : g.comp (algebraMap R S) = (algebraMap T (S ⧸ J)).comp f := by
    change g.comp (algebraMap R S) = l.comp f
    exact (RingHom.liftOfSurjective_comp f hf ⟨g.comp (algebraMap R S), hker⟩).symm
  haveI : IsLocalization.AtPrime (S ⧸ J) p := by
    rw [IsLocalization.AtPrime, ← map_primeCompl_comap f hf p]
    exact IsLocalization.of_surjective (p.comap f).primeCompl S f hf g
      Ideal.Quotient.mk_surjective hl (by simp [g, J])
  exact (IsLocalization.algEquiv p.primeCompl (S ⧸ J) (Localization.AtPrime p)).toRingEquiv

private theorem length_self_of_quotient {R : Type*} [CommRing R] (I : Ideal R) :
    Module.length R (R ⧸ I) = Module.length (R ⧸ I) (R ⧸ I) :=
  Module.length_eq_of_surjective (Ideal.Quotient.mk_surjective (I := I))

private theorem orderFrac_of_length {A K : Type*} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Field K] [Algebra A K] [IsFractionRing A K]
    {a : A} (ha : a ≠ 0) {n : ℕ}
    (hn : Module.length A (A ⧸ Ideal.span {a}) = n) :
    Ring.ordFrac A (algebraMap A K a) = WithZero.exp (n : ℤ) := by
  obtain ⟨m, hm, hord⟩ := principal_length_of_DVR (K := K) ha
  have he : n = m := by exact_mod_cast hn.symm.trans hm
  rwa [he]


private theorem polynomialLocalQuotientLength (r g : ℚ[X]) (hr : r ≠ 0)
    (hg : g.Monic) (hgi : Irreducible g) :
    let p : Ideal ℚ[X] := Ideal.span {g}
    let : p.IsPrime := (Ideal.span_singleton_prime hgi.ne_zero).mpr hgi.prime
    let S := Localization.AtPrime p
    Module.length S (S ⧸ Ideal.span {algebraMap ℚ[X] S r}) = multiplicity g r := by
  let p : Ideal ℚ[X] := Ideal.span {g}
  let : p.IsPrime := (Ideal.span_singleton_prime hgi.ne_zero).mpr hgi.prime
  let S := Localization.AtPrime p
  change Module.length S (S ⧸ Ideal.span {algebraMap ℚ[X] S r}) = _
  have hpb : p ≠ ⊥ := (Ideal.span_singleton_eq_bot.not).mpr hgi.ne_zero
  let : IsDiscreteValuationRing S :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℚ[X] hpb S
  let n := multiplicity g r
  have hfin : FiniteMultiplicity g r := Polynomial.finiteMultiplicity_of_degree_pos_of_monic
    (Polynomial.degree_pos_of_irreducible hgi) hg hr
  obtain ⟨u, hu⟩ := pow_multiplicity_dvd g r
  have hnu : ¬ g ∣ u := by
    rintro ⟨w, rfl⟩
    apply hfin.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self n)
    exact ⟨w, by rw [hu, pow_succ, mul_assoc]⟩
  have hunit : IsUnit (algebraMap ℚ[X] S u) :=
    (IsLocalization.AtPrime.isUnit_to_map_iff S p u).mpr
      (by exact hnu ∘ Ideal.mem_span_singleton.mp)
  have hJ : Ideal.span {algebraMap ℚ[X] S r} = IsLocalRing.maximalIdeal S ^ n := by
    have he : algebraMap ℚ[X] S r = (algebraMap ℚ[X] S g) ^ n * algebraMap ℚ[X] S u := by
      conv_lhs => rw [hu]
      rw [map_mul, map_pow]
    rw [he, Ideal.span_singleton_mul_right_unit hunit, ← Ideal.span_singleton_pow,
      ← IsLocalization.AtPrime.map_eq_maximalIdeal p S]
    congr 1
    rw [Ideal.map_span, Set.image_singleton]
  rw [hJ, IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]

/-- The length of the localized line intersection quotient is the
multiplicity of the irreducible parameter polynomial. -/
theorem localizedAffineIntersectionLength
    {B S : Type*} [CommRing B] [CommRing S] [Algebra B S]
    (r g : ℚ[X]) (hr : r ≠ 0) (hg : g.Monic) (hgi : Irreducible g)
    (f : B →+* AdjoinRoot r) (hf : Function.Surjective f)
    (a : B) (hker : RingHom.ker f = Ideal.span {a})
    (hd : g ∣ r) :
    let _p : Ideal ℚ[X] := Ideal.span {g}
    let : Fact (Irreducible g) := ⟨hgi⟩
    let q : AdjoinRoot r →+* AdjoinRoot g :=
      Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr hd)
    let m := (RingHom.ker q).comap f
    letI : m.IsPrime := (RingHom.ker_isPrime q).comap f
    ∀ [IsLocalization.AtPrime S m],
      Module.length S (S ⧸ Ideal.span {algebraMap B S a}) = multiplicity g r := by
  intro p factG q m inst
  let : Fact (Irreducible g) := ⟨hgi⟩
  let t := RingHom.ker q
  let : t.IsPrime := RingHom.ker_isPrime q
  let p' : Ideal ℚ[X] := t.comap (AdjoinRoot.mk r)
  have hp' : p' = p := by
    change t.comap (AdjoinRoot.mk r) = _
    rw [RingHom.comap_ker]
    rw [show q.comp (AdjoinRoot.mk r) = AdjoinRoot.mk g from rfl]
    exact Ideal.mk_ker
  let : p.IsPrime := (Ideal.span_singleton_prime hgi.ne_zero).mpr hgi.prime
  let S' := Localization.AtPrime p
  let hloc : IsLocalization.AtPrime S' p' := by
    have hsub : p'.primeCompl = p.primeCompl := by
      ext x
      simp only [Ideal.mem_primeCompl_iff, hp']
    change IsLocalization p'.primeCompl S'
    rw [hsub]
    infer_instance
  let ES := localizedQuotientEquiv (S := S) f hf t
  let ES' := localizedQuotientEquiv (S := S') (AdjoinRoot.mk r) AdjoinRoot.mk_surjective t
  have hb : (RingHom.ker f).map (algebraMap B S) =
      Ideal.span {algebraMap B S a} := by rw [hker, Ideal.map_span, Set.image_singleton]
  have hpol : (RingHom.ker (AdjoinRoot.mk r)).map (algebraMap ℚ[X] S') =
      Ideal.span {algebraMap ℚ[X] S' r} := by
    rw [show RingHom.ker (AdjoinRoot.mk r) = Ideal.span {r} from Ideal.mk_ker,
      Ideal.map_span, Set.image_singleton]
  rw [length_self_of_quotient, ← hb, length_ringEquiv (ES.trans ES'.symm), hpol,
    ← length_self_of_quotient]
  exact polynomialLocalQuotientLength r g hr hg hgi


private theorem chartLine_not_mem_curve_ideal (C : Data ℚ) (L : Line)
    (hr : restriction C L ≠ 0) (hF : ¬ IsUnit (equation C (L.order 0))) :
    affineLine L ∉ (Ideal.span {equation C (L.order 0)} : Ideal (LineChart L)) := by
  intro h
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp h
  have hz := congrArg (parameterSubstitution L) ha
  rw [parameterSubstitution_line, map_mul, equation, parameterSubstitution_dehomogenize] at hz
  have ha0 := (mul_eq_zero.mp hz.symm).resolve_left hr
  have hka : a ∈ RingHom.ker (parameterSubstitution L).toRingHom := ha0
  rw [parameterSubstitution_ker, Ideal.mem_span_singleton] at hka
  obtain ⟨b, hb⟩ := hka
  have hl : affineLine L ≠ 0 := by
    intro hzero
    apply lineForm_ne_zero L
    exact homogeneous_eq_of_dehomogenize_eq (L.order 0) (lineForm_homogeneous L)
      (MvPolynomial.isHomogeneous_zero _ _ _) (hzero.trans (map_zero _).symm)
  have he : (1 : LineChart L) = equation C (L.order 0) * b := by
    apply mul_left_cancel₀ hl
    calc
      affineLine L * 1 = affineLine L := mul_one _
      _ = equation C (L.order 0) * a := ha
      _ = affineLine L * (equation C (L.order 0) * b) := by rw [hb]; ring
  -- A unit equation would make this affine chart empty.
  exact hF (IsUnit.of_mul_eq_one b he.symm)

set_option backward.isDefEq.respectTransparency false in
private theorem chartPrime_eq_ker_evaluation (C : Data ℚ) (P : ClosedPoint C)
    (i : Fin 3) (hi : P.val ∈ standardOpen C i) :
    ((JointGeometry.PlaneCurveCharts.chartCover C).1 i |>.primeIdealOf ⟨P.val, hi⟩).asIdeal =
      RingHom.ker ((scheme C).evaluation (standardOpen C i) P.val hi).hom := by
  rw [IsAffineOpen.primeIdealOf_eq_map_closedPoint]
  change (IsLocalRing.maximalIdeal (localRing C P)).comap _ =
    RingHom.ker (((scheme C).residue P.val).hom.comp
      ((scheme C).presheaf.germ (standardOpen C i) P.val hi).hom)
  rw [← RingHom.comap_ker]
  exact congrArg (Ideal.comap _) IsLocalRing.ker_residue.symm


private theorem parameterSubstitution_then_aeval {K : Type*} [CommRing K] [Algebra ℚ K]
    (L : Line) (z : K) :
    (Polynomial.aeval z).comp (parameterSubstitution L) =
      MvPolynomial.aeval (fun j : Specs.JointGeometry.PlaneCurveCharts.Indices (L.order 0) =>
        L.param 1 z j.val) := by
  apply MvPolynomial.algHom_ext
  intro j
  rcases chartIndex_cases L j with rfl | rfl
  · simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, parameterSubstitution_X, aeval_X]
    simp [parameterIndex, Line.param, L.order.injective.eq_iff]
  · simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, parameterSubstitution_Y,
      linearPolynomial_eq, map_add, map_mul, aeval_C, aeval_X]
    simp [solvedIndex, Line.param, L.order.injective.eq_iff]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 500000 in
theorem lineOrder_at_parameter (C : Data ℚ) [IsIntegral (scheme C)]
    (hC : IsSmooth C) (hgiC : IsGeometricallyIntegral C) (L : Line)
    (P : ClosedPoint C) (hi : P.val ∈ standardOpen C (L.order 0))
    (r0 : restriction C L ≠ 0)
    (g : ℚ[X]) (hgm : g.Monic) (hgi : Irreducible g) (hd : g ∣ restriction C L)
    (eP : residueField C P →+* AdjoinRoot g)
    (heP : eP.comp (evaluation C P (L.order 0) hi) =
      (AdjoinRoot.mk g).comp (parameterSubstitution L).toRingHom) :
    lineFunction C L (L.order 0) P hi ≠ 0 ∧
    functionOrder C hC P (lineFunction C L (L.order 0) P hi) =
      (multiplicity g (restriction C L) : ℤ) := by
  let X := scheme C
  let i := L.order 0
  let U := standardOpen C i
  let S := localRing C P
  let hU := (JointGeometry.PlaneCurveCharts.chartCover C).1 i
  let : Nonempty U := ⟨⟨P.val, hi⟩⟩
  let ψ := chartPolynomials C i
  let s := ψ (affineLine L)
  let k : Γ(X, U) →+* S := (X.presheaf.germ U P.val hi).hom
  let : Algebra Γ(X, U) S := k.toAlgebra
  let : Fact (Irreducible g) := ⟨hgi⟩
  let r := restriction C L
  let q : AdjoinRoot r →+* AdjoinRoot g :=
    Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr hd)
  obtain ⟨e, he, _⟩ := JointGeometry.PlaneCurveCharts.chartPresentation C i
  let f := (affineIntersectionMap C L).comp e.symm.toRingHom
  have hf := (affineIntersectionMap_surjective C L).comp e.symm.surjective
  have hψ (p : LineChart L) : e (Ideal.Quotient.mk _ p) = ψ p := DFunLike.congr_fun he p
  have hfψ (p : LineChart L) : f (ψ p) = AdjoinRoot.mk r (parameterSubstitution L p) := by
    change affineIntersectionMap C L (e.symm (ψ p)) = _
    rw [← hψ, e.symm_apply_apply, affineIntersectionMap_mk]
  have hker : RingHom.ker f = Ideal.span {s} := by
    change RingHom.ker ((affineIntersectionMap C L).comp e.symm.toRingHom) = _
    rw [← RingHom.comap_ker, affineIntersectionMap_ker]
    change Ideal.comap e.symm _ = _
    rw [Ideal.comap_symm, Ideal.map_span, Set.image_singleton]
    exact congrArg (fun x => Ideal.span {x}) (hψ _)
  let evalP := (X.evaluation U P.val hi).hom
  have hcomp : q.comp f = eP.comp evalP := by
    apply RingHom.ext
    intro z
    obtain ⟨x, rfl⟩ := e.surjective z
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [hψ]
    change q (f (ψ p)) = eP (evalP (ψ p))
    rw [hfψ]
    exact (DFunLike.congr_fun heP p).symm
  let m := (RingHom.ker q).comap f
  have hm : m = (hU.primeIdealOf ⟨P.val, hi⟩).asIdeal := by
    change RingHom.ker (q.comp f) = _
    rw [hcomp, chartPrime_eq_ker_evaluation, RingHom.ker_comp_of_injective _ (RingHom.injective eP)]
  let : m.IsPrime := (RingHom.ker_isPrime q).comap f
  have hloc : IsLocalization.AtPrime S m := by
    have hh : m.primeCompl = (hU.primeIdealOf ⟨P.val, hi⟩).asIdeal.primeCompl := by
      ext z
      simp only [Ideal.mem_primeCompl_iff, hm]
    change IsLocalization m.primeCompl _
    rw [hh]
    exact hU.isLocalization_stalk ⟨P.val, hi⟩
  have hlength : Module.length S (S ⧸ Ideal.span {k s}) = multiplicity g r :=
    localizedAffineIntersectionLength r g r0 hgm hgi f hf s hker hd
  have hnunit : ¬ IsUnit (equation C i) := by
    intro hu
    have hh := hu.map (evaluation C P i hi)
    rw [(JointGeometry.PlaneCurveCharts.closedPointCoordinates C P i hi).2.2.2] at hh
    exact not_isUnit_zero hh
  have hs : s ≠ 0 := by
    intro hs
    have hz : Ideal.Quotient.mk (Ideal.span {equation C i}) (affineLine L) = 0 :=
      e.injective ((hψ _).trans (hs.trans (map_zero e).symm))
    exact chartLine_not_mem_curve_ideal C L r0 hnunit (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  have hks : k s ≠ 0 := (map_ne_zero_iff _ (germ_injective_of_isIntegral _ _ hi)).mpr hs
  obtain ⟨hD, hDVR⟩ := JointGeometry.PlaneCurveCharts.closedPointDVR C hC hgiC P
  let : IsDiscreteValuationRing S := hDVR
  have hfrac : lineFunction C L i P hi = algebraMap S (functionField C) (k s) :=
    (Scheme.algebraMap_germ_eq_germToFunctionField X hi s).symm
  have hval : Ring.ordFrac S (lineFunction C L i P hi) =
      WithZero.exp (multiplicity g r : ℤ) := by
    rw [hfrac]
    exact orderFrac_of_length hks hlength
  have hne : lineFunction C L i P hi ≠ 0 :=
    (map_ne_zero_iff _ (X.germToFunctionField_injective U)).mpr hs
  refine ⟨hne, ?_⟩
  change functionOrder C hC P (lineFunction C L i P hi) = (multiplicity g r : ℤ)
  rw [JointGeometry.PlaneCurve.functionOrder_atDVR C hC P (lineFunction C L i P hi) hne,
    ← Ring.ordFrac_eq_valuation_inv, hval]
  simp [WithZero.exp_eq_coe_ofAdd]


open Specs.JointGeometry.PlaneCurveCharts (Indices)

private theorem normalized_parameter_order (C : Data ℚ) [IsIntegral (scheme C)]
    (hC : IsSmooth C) (hgiC : IsGeometricallyIntegral C) (L : Line)
    (r0 : restriction C L ≠ 0)
    (g : ℚ[X]) (hgm : g.Monic) (hgi : Irreducible g) (hd : g ∣ restriction C L) :
    letI : Fact (Irreducible g) := ⟨hgi⟩
    ∃ (P : ClosedPoint C) (hi : P.val ∈ standardOpen C (L.order 0)),
      (∀ (d : ℕ) (f : MvPolynomial (Fin 3) ℚ), f.IsHomogeneous d →
        (f ∈ (inclusion C P.val).asHomogeneousIdeal ↔
          MvPolynomial.aeval (L.param (1 : AdjoinRoot g) (AdjoinRoot.root g)) f = 0)) ∧
      lineFunction C L (L.order 0) P hi ≠ 0 ∧
      functionOrder C hC P (lineFunction C L (L.order 0) P hi) =
        (multiplicity g (restriction C L) : ℤ) := by
  let : Fact (Irreducible g) := ⟨hgi⟩
  let K := AdjoinRoot g
  let : Module.Finite ℚ K := hgm.finite_adjoinRoot
  let i := L.order 0
  let v : Fin 3 → K := L.param 1 (AdjoinRoot.root g)
  have hi : v i = 1 := by simp [v, i, Line.param]
  have hf : MvPolynomial.aeval v C.equation.val = 0 := by
    rw [← restrict_finite_eval]
    exact (AdjoinRoot.aeval_eq (f := g) _).trans (AdjoinRoot.mk_eq_zero.mpr hd)
  have hcomp : (MvPolynomial.aeval (R := ℚ) (fun j : Indices i => v j.val)).toRingHom =
      (AdjoinRoot.mk g).comp (parameterSubstitution L).toRingHom := by
    rw [← parameterSubstitution_then_aeval L (AdjoinRoot.root g)]
    apply RingHom.ext
    intro p
    exact AdjoinRoot.aeval_eq _
  have hs : Function.Surjective (MvPolynomial.aeval (R := ℚ) (fun j : Indices i => v j.val)) := by
    change Function.Surjective ⇑(MvPolynomial.aeval (R := ℚ) (fun j : Indices i => v j.val)).toRingHom
    rw [hcomp]
    exact AdjoinRoot.mk_surjective.comp (parameterSubstitution_surjective L)
  obtain ⟨P, hP, e, he, _, h⟩ := point_from_normalized_coordinates C i K v hi hf hs
  rw [hcomp] at he
  exact ⟨P, hP, h, lineOrder_at_parameter C hC hgiC L P hP r0 g hgm hgi hd e.symm.toRingHom he⟩

theorem finite_entry_order (C : Data ℚ) [IsIntegral (scheme C)]
    (hC : IsSmooth C) (hgiC : IsGeometricallyIntegral C) (L : Line)
    (r0 : restriction C L ≠ 0)
    (out : Specs.GEO02.RationalFactorization.Output) (hc : Specs.GEO02.RationalFactorization.Correct
      (restriction C L) out)
    (g : Specs.GEO02.RationalFactorization.RationalCode) (n : ℕ) (h : (g, n) ∈ out.2)
    (P : ClosedPoint C) (hP : Represents C L (some g) P) :
    ∃ hi : P.val ∈ standardOpen C (L.order 0),
      lineFunction C L (L.order 0) P hi ≠ 0 ∧
      functionOrder C hC P (lineFunction C L (L.order 0) P hi) = (n : ℤ) := by
  obtain ⟨hgm, hgi, _, hd⟩ := code_of_factor C L out hc g n h
  obtain ⟨Q, hQ, hrep, hn, hord⟩ :=
    normalized_parameter_order C hC hgiC L r0 _ hgm hgi hd
  have hEq : P = Q := homogeneous_point_unique C (fun d f hf =>
    (hP d f hf).trans (hrep d f hf).symm)
  subst Q
  have hn' := (hc.2.1 _ (List.mem_map_of_mem h)).2.2.2
  exact ⟨hQ, hn, hord.trans (congrArg Nat.cast hn'.symm)⟩

theorem infinity_entry_order (C : Data ℚ) [IsIntegral (scheme C)]
    (hC : IsSmooth C) (hgiC : IsGeometricallyIntegral C) (L : Line)
    (r0 : restriction C L ≠ 0) (hinf : infinityOrder C L ≠ 0)
    (P : ClosedPoint C) (hP : Represents C L none P) :
    ∃ hi : P.val ∈ standardOpen C (L.order 1),
      lineFunction C L (L.order 1) P hi ≠ 0 ∧
      functionOrder C hC P (lineFunction C L (L.order 1) P hi) = (infinityOrder C L : ℤ) := by
  have hflip : restriction C (flipLine L) = otherRestriction C L := by
    unfold restriction otherRestriction
    rw [flipLine_param]
  have hd : Polynomial.X ∣ restriction C (flipLine L) := by
    rw [hflip, Polynomial.X_dvd_iff]
    exact (infinity_iff_root C L r0).mp hinf
  have h0 : restriction C (flipLine L) ≠ 0 := by
    rw [hflip, otherRestriction_reflect]
    exact fun h => r0 (Polynomial.reflect_eq_zero_iff.mp h)
  obtain ⟨Q, hQ, hrep, hne, hord⟩ :=
    normalized_parameter_order C hC hgiC (flipLine L) h0 Polynomial.X
      Polynomial.monic_X Polynomial.irreducible_X hd
  let : Fact (Irreducible (Polynomial.X : ℚ[X])) := ⟨Polynomial.irreducible_X⟩
  let e : ℚ →ₐ[ℚ] AdjoinRoot (Polynomial.X : ℚ[X]) := Algebra.ofId _ _
  have hr : (AdjoinRoot.root (Polynomial.X : ℚ[X])) = 0 := by
    exact (Polynomial.aeval_X (R := ℚ) (AdjoinRoot.root (Polynomial.X : ℚ[X]))).symm.trans
      ((AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self)
  have hEq : P = Q := by
    apply homogeneous_point_unique C
    intro d f hf
    refine (hP d f hf).trans (Iff.trans ?_ (hrep d f hf).symm)
    change MvPolynomial.aeval (L.param (0 : ℚ) 1) f = 0 ↔
      MvPolynomial.aeval ((flipLine L).param (1 : AdjoinRoot (Polynomial.X : ℚ[X]))
        (AdjoinRoot.root Polynomial.X)) f = 0
    rw [flipLine_param, hr, ← map_eq_zero_iff e.toRingHom (RingHom.injective e.toRingHom)]
    change e (MvPolynomial.aeval _ f) = 0 ↔ _
    rw [aeval_map_param, map_zero, map_one]
  subst Q
  have hm := infinity_multiplicity C L r0
  rw [hflip, hm] at hord
  have hChart : P.val ∈ standardOpen C (L.order 1) := flipLine_order_zero L ▸ hQ
  have heq (L₁ L₂ : Line) (hh : L₁.form = L₂.form) (i j : Fin 3) (hij : i = j)
      (hi : P.val ∈ standardOpen C i) (hj : P.val ∈ standardOpen C j) :
      lineFunction C L₁ i P hi = lineFunction C L₂ j P hj := by
    subst j
    unfold lineFunction
    rw [hh]
  have hc' := heq (flipLine L) L (flipLine_form L) _ _ (flipLine_order_zero L) hQ hChart
  exact ⟨hChart, hc' ▸ hne, hc' ▸ hord⟩

end Quotients


section ChartTransition

open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry
open Specs.JointGeometry.PlaneCurveCharts (chartPolynomials evaluation)
open Specs.SchemeFoundations.ProjectiveDehomogenization (coordinate dehomogenize)
open Specs.SchemeFoundations.PlaneHypersurfaceTwistSequence (fixedChart)
open Specs.SchemeFoundations.RelativeProjectiveSpace (grading)
attribute [local instance] MvPolynomial.gradedAlgebra

open private affineRatioSection affineRatio_restrict from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProjectiveSpace
open private polynomial_coordinate from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_04_Charts

set_option backward.isDefEq.respectTransparency false in
private theorem stalkRatios_mul (C : Data ℚ) (P : ClosedPoint C)
    (i j : Fin 3) (hi : P.val ∈ standardOpen C i) (hj : P.val ∈ standardOpen C j) (l : Fin 3) :
    let r (a b : Fin 3) (h : P.val ∈ standardOpen C a) :=
      (scheme C).presheaf.germ (standardOpen C a) P.val h
        (chartPolynomials C a (coordinate ℚ a b))
    r j l hj * r i j hi = r i l hi := by
  let G := grading ℚ 2
  let X := Proj G
  let y := inclusion C P.val
  let V := Proj.basicOpen G (MvPolynomial.X i * MvPolynomial.X j)
  have hy : y ∈ V := by
    change y ∈ Proj.basicOpen G _
    rw [Proj.basicOpen_mul]
    exact ⟨hi, hj⟩
  let li : V ≤ fixedChart ℚ i := Proj.basicOpen_mono _ _ _ ⟨_, rfl⟩
  let lj : V ≤ fixedChart ℚ j := Proj.basicOpen_mono _ _ _ ⟨_, mul_comm _ _⟩
  let f := inclusion C
  let ev := X.presheaf.germ V y hy ≫ f.stalkMap P.val
  have ht (a : Fin 3) (ha : V ≤ fixedChart ℚ a) (b : Fin 3) :
      ev (X.presheaf.map (homOfLE ha).op (affineRatioSection ℚ a b)) =
        (scheme C).presheaf.germ (standardOpen C a) P.val (ha hy)
          (chartPolynomials C a (coordinate ℚ a b)) := by
    rw [polynomial_coordinate, ← ConcreteCategory.comp_apply]
    change ((X.presheaf.map (homOfLE ha).op ≫ X.presheaf.germ V y hy) ≫
      f.stalkMap P.val) _ = _
    rw [X.presheaf.germ_res, f.germ_stalkMap]
    rfl
  have hr := congrArg (fun z : Γ(X, V) => ev z) (affineRatio_restrict ℚ i j l)
  change ev (X.presheaf.map (homOfLE lj).op (affineRatioSection ℚ j l) *
    X.presheaf.map (homOfLE li).op (affineRatioSection ℚ i j)) =
    ev (X.presheaf.map (homOfLE li).op (affineRatioSection ℚ i l)) at hr
  change ev.hom _ = ev.hom _ at hr
  rw [map_mul] at hr
  exact (congrArg₂ (· * ·) (ht j lj l).symm (ht i li j).symm).trans
    (hr.trans (ht i li l))

private theorem lineCoeff_mul (C : Data ℚ) (P : ClosedPoint C) (L : Line)
    (i j : Fin 3) (hi : P.val ∈ standardOpen C i) (hj : P.val ∈ standardOpen C j) :
    let k₁ := ((scheme C).presheaf.germ (standardOpen C i) P.val hi).hom
    let k₂ := ((scheme C).presheaf.germ (standardOpen C j) P.val hj).hom
    k₂ (chartPolynomials C j (dehomogenize ℚ j L.form)) *
      k₁ (chartPolynomials C i (coordinate ℚ i j)) =
      k₁ (chartPolynomials C i (dehomogenize ℚ i L.form)) := by
  intro k₁ k₂
  let q₁ := k₁.comp (chartPolynomials C i)
  let q₂ := k₂.comp (chartPolynomials C j)
  change q₂ _ * q₁ _ = q₁ _
  have hC (a : ℚ) : q₂ (MvPolynomial.C a) = q₁ (MvPolynomial.C a) :=
    DFunLike.congr_fun (RingHom.ext_rat
      (q₂.comp MvPolynomial.C) (q₁.comp MvPolynomial.C)) a
  have hR (l : Fin 3) : q₂ (coordinate ℚ j l) * q₁ (coordinate ℚ i j) =
      q₁ (coordinate ℚ i l) := stalkRatios_mul C P i j hi hj l
  simp only [Line.form, map_sub, map_mul, dehomogenize, MvPolynomial.aeval_X,
    MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, hC, sub_mul, mul_assoc, hR]

private theorem coord_germ_unit (C : Data ℚ) (P : ClosedPoint C)
    (i j : Fin 3) (hi : P.val ∈ standardOpen C i) (hj : P.val ∈ standardOpen C j) :
    IsUnit ((scheme C).presheaf.germ (standardOpen C i) P.val hi
      (chartPolynomials C i (coordinate ℚ i j))) := by
  have h := (JointGeometry.PlaneCurveCharts.coordinateChange C P i hi j).1.mp hj
  change (IsLocalRing.residue (localRing C P)) _ ≠ 0 at h
  rw [IsLocalRing.residue_ne_zero_iff_isUnit] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
private theorem lineOrder_change_chart (C : Data ℚ) [IsIntegral (scheme C)]
    (hC : IsSmooth C) (hgi : IsGeometricallyIntegral C) (P : ClosedPoint C) (L : Line)
    (i j : Fin 3) (hi : P.val ∈ standardOpen C i) (hj : P.val ∈ standardOpen C j)
    (hn : lineFunction C L j P hj ≠ 0) :
    lineFunction C L i P hi ≠ 0 ∧
      functionOrder C hC P (lineFunction C L i P hi) =
        functionOrder C hC P (lineFunction C L j P hj) := by
  let : Nonempty (standardOpen C i) := ⟨⟨P.val, hi⟩⟩
  let : Nonempty (standardOpen C j) := ⟨⟨P.val, hj⟩⟩
  let R := localRing C P
  let K := functionField C
  let b := (scheme C).presheaf.germ (standardOpen C i) P.val hi
    (chartPolynomials C i (coordinate ℚ i j))
  have hb : IsUnit b := coord_germ_unit C P i j hi hj
  have hb' : IsUnit (algebraMap R K b) := hb.map _
  have hi_eq : algebraMap R K ((scheme C).presheaf.germ (standardOpen C i) P.val hi
      (chartPolynomials C i (dehomogenize ℚ i L.form))) = lineFunction C L i P hi :=
    Scheme.algebraMap_germ_eq_germToFunctionField _ hi _
  have hj_eq : algebraMap R K ((scheme C).presheaf.germ (standardOpen C j) P.val hj
      (chartPolynomials C j (dehomogenize ℚ j L.form))) = lineFunction C L j P hj :=
    Scheme.algebraMap_germ_eq_germToFunctionField _ hj _
  have he := congrArg (algebraMap R K) (lineCoeff_mul C P L i j hi hj)
  change (algebraMap R K) (_ * b) = _ at he
  rw [map_mul, hj_eq, hi_eq] at he
  have hmul : lineFunction C L j P hj * algebraMap R K b = lineFunction C L i P hi := he
  have hne : lineFunction C L i P hi ≠ 0 := hmul ▸ mul_ne_zero hn hb'.ne_zero
  refine ⟨hne, ?_⟩
  obtain ⟨hD, hDVR⟩ := JointGeometry.PlaneCurveCharts.closedPointDVR C hC hgi P
  let : IsDiscreteValuationRing R := hDVR
  rw [JointGeometry.PlaneCurve.functionOrder_atDVR C hC P _ hne,
    JointGeometry.PlaneCurve.functionOrder_atDVR C hC P _ hn,
    ← Ring.ordFrac_eq_valuation_inv, ← Ring.ordFrac_eq_valuation_inv, ← hmul,
    map_mul, Ring.ordFrac_of_isUnit hb, mul_one]

end ChartTransition


section Orders

open AlgebraicGeometry
open Specs.GEO02.RationalFactorization (rationalPolynomial Correct)
open Specs.SchemeFoundations.ProjectiveDehomogenization (dehomogenize)
open Specs.JointGeometry.PlaneCurveCharts (chartPolynomials evaluation)
attribute [local instance] MvPolynomial.gradedAlgebra

private noncomputable def homogenizedFactor (L : Line) (g : ℚ[X]) :
    MvPolynomial (Fin 3) ℚ :=
  MvPolynomial.rename ![L.order 1, L.order 0] (g.homogenize g.natDegree)

private theorem homogenizedFactor_homogeneous (L : Line) (g : ℚ[X]) :
    (homogenizedFactor L g).IsHomogeneous g.natDegree :=
  (Polynomial.isHomogeneous_homogenize g).rename_isHomogeneous

private theorem homogenizedFactor_param {K : Type*} [CommRing K] [Algebra ℚ K]
    (L : Line) (g : ℚ[X]) (z : K) :
    MvPolynomial.aeval (L.param 1 z) (homogenizedFactor L g) = Polynomial.aeval z g := by
  rw [homogenizedFactor, MvPolynomial.aeval_rename]
  rw [Polynomial.aeval_homogenize_of_eq_one (Nat.le_refl _)]
  · simp [Line.param, L.order.injective.eq_iff]
  · simp [Line.param]

private theorem same_represented_factor (C : Data ℚ) (L : Line) (P : ClosedPoint C)
    (g h : Specs.GEO02.RationalFactorization.RationalCode)
    (hgm : (rationalPolynomial g).Monic) (hhm : (rationalPolynomial h).Monic)
    (hg : Represents C L (some g) P) (hh : Represents C L (some h) P) :
    rationalPolynomial g = rationalPolynomial h := by
  have he (a b : Specs.GEO02.RationalFactorization.RationalCode)
      (ha : Represents C L (some a) P) (hb : Represents C L (some b) P) :
      rationalPolynomial a ∣ rationalPolynomial b := by
    let f := homogenizedFactor L (rationalPolynomial b)
    have hhom := homogenizedFactor_homogeneous L (rationalPolynomial b)
    have hzero : MvPolynomial.aeval (pointCoordinates L (some b)) f = 0 := by
      change MvPolynomial.aeval (L.param 1 (AdjoinRoot.root (rationalPolynomial b))) f = 0
      rw [show f = homogenizedFactor L (rationalPolynomial b) from rfl,
        homogenizedFactor_param]
      exact (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
    have hzero' := (ha _ _ hhom).mp ((hb _ _ hhom).mpr hzero)
    change MvPolynomial.aeval (L.param 1 (AdjoinRoot.root (rationalPolynomial a)))
      (homogenizedFactor L (rationalPolynomial b)) = 0 at hzero'
    rw [homogenizedFactor_param, AdjoinRoot.aeval_eq] at hzero'
    exact AdjoinRoot.mk_eq_zero.mp hzero'
  exact Polynomial.eq_of_monic_of_associated hgm hhm (associated_of_dvd_dvd (he g h hg hh) (he h g hh hg))

private theorem finite_infinity_distinct (C : Data ℚ) (L : Line) (P : ClosedPoint C)
    (g : Specs.GEO02.RationalFactorization.RationalCode) (hgi : Irreducible (rationalPolynomial g))
    (hg : Represents C L (some g) P) (hi : Represents C L none P) : False := by
  let : Fact (Irreducible (rationalPolynomial g)) := ⟨hgi⟩
  have hhom := MvPolynomial.isHomogeneous_X ℚ (L.order 0)
  have h : MvPolynomial.aeval (pointCoordinates L (some g)) (MvPolynomial.X (L.order 0)) = 0 :=
    (hg _ _ hhom).mp ((hi _ _ hhom).mpr (by
      change MvPolynomial.aeval (L.param (0 : ℚ) 1) (MvPolynomial.X (L.order 0)) = 0
      rw [MvPolynomial.aeval_X]
      simp [Line.param]))
  change MvPolynomial.aeval (L.param 1 (AdjoinRoot.root (rationalPolynomial g)))
    (MvPolynomial.X (L.order 0)) = 0 at h
  simp [Line.param] at h

private theorem sum_one_match {A : Type*} (l : List A) (nd : l.Nodup) (a : A) (ha : a ∈ l)
    (p : A → Prop) [DecidablePred p] (hp : p a) (f : A → ℤ)
    (huniq : ∀ b ∈ l, p b → b = a) :
    (l.map (fun b => if p b then f b else 0)).sum = f a := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | h
    · rw [List.map_cons, List.sum_cons, ite_eq_left hp]
      have hz : (xs.map (fun b => if p b then f b else 0)).sum = 0 := by
        apply List.sum_eq_zero
        intro b hb
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
        have hn : ¬ p y := fun hpy => (List.nodup_cons.mp nd).1
          ((huniq y (List.mem_cons_of_mem _ hy) hpy) ▸ hy)
        simp [hn]
      rw [hz, add_zero]
    · have hn : ¬ p x := fun hpx =>
        (List.nodup_cons.mp nd).1 ((huniq x List.mem_cons_self hpx).symm ▸ h)
      rw [List.map_cons, List.sum_cons, ite_eq_right hn, zero_add]
      exact ih (List.nodup_cons.mp nd).2 h fun b hb => huniq b (List.mem_cons_of_mem _ hb)

private theorem finite_entry_mem (C : Data ℚ) (L : Line)
    (l : List (Specs.GEO02.RationalFactorization.RationalCode × ℕ)) (g : List ℚ) (n : ℕ) :
    (some g, n) ∈ entries C L l ↔ (g, n) ∈ l := by
  unfold entries
  split <;> simp

private theorem infinity_entry_mem (C : Data ℚ) (L : Line)
    (l : List (Specs.GEO02.RationalFactorization.RationalCode × ℕ)) (n : ℕ) :
    (none, n) ∈ entries C L l ↔ infinityOrder C L ≠ 0 ∧ n = infinityOrder C L := by
  unfold entries
  split <;> simp_all

private theorem entries_nodup (C : Data ℚ) (L : Line)
    (out : Specs.GEO02.RationalFactorization.Output) (hc : Correct (restriction C L) out) :
    (entries C L out.2).Nodup := by
  have hh : out.2.Nodup := List.Nodup.of_map
    (fun x => rationalPolynomial x.1) (by simpa [List.map_map, Function.comp_def] using hc.2.2.1)
  unfold entries
  rw [List.nodup_append']
  refine ⟨hh.map (fun ⟨a, b⟩ ⟨c, d⟩ h => by cases h; rfl), ?_, ?_⟩
  · split <;> simp
  · intro p hp₁ hp₂
    obtain ⟨⟨g, n⟩, _, rfl⟩ := List.mem_map.mp hp₁
    split at hp₂ <;> simp_all

private theorem entries_point_unique (C : Data ℚ) (L : Line)
    (out : Specs.GEO02.RationalFactorization.Output) (hc : Correct (restriction C L) out)
    (P : ClosedPoint C) (a b : Entry)
    (ha : a ∈ entries C L out.2) (hb : b ∈ entries C L out.2)
    (hra : Represents C L a.1 P) (hrb : Represents C L b.1 P) : a = b := by
  rcases a with ⟨a, n⟩
  rcases b with ⟨b, m⟩
  cases a <;> cases b
  · rw [infinity_entry_mem] at ha hb
    rw [ha.2, hb.2]
  · rename_i b
    exact (finite_infinity_distinct C L P b
      (code_of_factor C L out hc b m ((finite_entry_mem ..).mp hb)).2.1 hrb hra).elim
  · rename_i a
    exact (finite_infinity_distinct C L P a
      (code_of_factor C L out hc a n ((finite_entry_mem ..).mp ha)).2.1 hra hrb).elim
  · rename_i a b
    have ha' := (finite_entry_mem C L out.2 a n).mp ha
    have hb' := (finite_entry_mem C L out.2 b m).mp hb
    have haz := (code_of_factor C L out hc a n ha').1
    have hbz := (code_of_factor C L out hc b m hb').1
    have he := same_represented_factor C L P a b haz hbz hra hrb
    have hdup : (out.2.map fun p => rationalPolynomial p.1).Nodup := by
      simpa [List.map_map, Function.comp_def] using hc.2.2.1
    have he' := List.inj_on_of_nodup_map hdup ha' hb' he
    cases he'
    rfl

private theorem lineOrder_off_line (C : Data ℚ) [IsIntegral (scheme C)]
    (hC : IsSmooth C) (hgi : IsGeometricallyIntegral C) (L : Line)
    (P : ClosedPoint C) (i : Fin 3) (hi : P.val ∈ standardOpen C i)
    (ho : L.form ∉ (inclusion C P.val).asHomogeneousIdeal) :
    lineFunction C L i P hi ≠ 0 ∧ functionOrder C hC P (lineFunction C L i P hi) = 0 := by
  let : Nonempty (standardOpen C i) := ⟨⟨P.val, hi⟩⟩
  let R := localRing C P
  let s := chartPolynomials C i (dehomogenize ℚ i L.form)
  let a := (scheme C).presheaf.germ (standardOpen C i) P.val hi s
  have hunit : IsUnit a := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    ((homogeneous_mem_iff_evaluation C P i hi _ (lineForm_homogeneous L)).not.mp ho)
  have hf : lineFunction C L i P hi = algebraMap R (functionField C) a :=
    (Scheme.algebraMap_germ_eq_germToFunctionField _ hi s).symm
  have hn : lineFunction C L i P hi ≠ 0 := hf ▸ (hunit.map (algebraMap R (functionField C))).ne_zero
  obtain ⟨hD, hDVR⟩ := JointGeometry.PlaneCurveCharts.closedPointDVR C hC hgi P
  let : IsDiscreteValuationRing R := hDVR
  refine ⟨hn, ?_⟩
  rw [JointGeometry.PlaneCurve.functionOrder_atDVR C hC P _ hn,
    ← Ring.ordFrac_eq_valuation_inv, hf, Ring.ordFrac_of_isUnit hunit]
  rfl

theorem line_orders : LineOrders := by
  classical
  intro C _ hC hgi hd L out hc P i hi
  have h0 := restriction_nonzero C hgi hd L
  have hsupport := (line_support C L out h0 hc).2 P
  by_cases h : L.form ∈ (inclusion C P.val).asHomogeneousIdeal
  · obtain ⟨⟨p, n⟩, hp, hr⟩ := hsupport.mp h
    have hsum := sum_one_match _ (entries_nodup C L out hc) (p, n) hp
      (fun a : Entry => Represents C L a.1 P) hr (fun a => (a.2 : ℤ))
      (fun a ha hra => entries_point_unique C L out hc P a (p, n) ha hp hra hr)
    rw [hsum]
    cases p with
    | none =>
      obtain ⟨hpos, rfl⟩ := (infinity_entry_mem C L out.2 n).mp hp
      obtain ⟨hj, hn, hord⟩ := infinity_entry_order C hC hgi L h0 hpos P hr
      have hval := lineOrder_change_chart C hC hgi P L i (L.order 1) hi hj hn
      exact ⟨hval.1, hval.2.trans hord⟩
    | some g =>
      obtain ⟨hj, hn, hord⟩ := finite_entry_order C hC hgi L h0 out hc g n
        ((finite_entry_mem C L out.2 g n).mp hp) P hr
      have hval := lineOrder_change_chart C hC hgi P L i (L.order 0) hi hj hn
      exact ⟨hval.1, hval.2.trans hord⟩
  · have hsum : ((entries C L out.2).map fun (p, n) =>
          if Represents C L p P then (n : ℤ) else 0).sum = 0 := by
      apply List.sum_eq_zero
      intro a ha
      obtain ⟨⟨p, n⟩, hp, rfl⟩ := List.mem_map.mp ha
      exact ite_eq_right fun hr => h (hsupport.mpr ⟨(p, n), hp, hr⟩)
    rw [hsum]
    exact lineOrder_off_line C hC hgi L P i hi h

end Orders


section Comparison

open AlgebraicGeometry
open Specs.GEO02.RationalFactorization (RationalCode rationalPolynomial)
attribute [local instance] MvPolynomial.gradedAlgebra

open private coefficientConstant coefficientConstant_eq from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C05_05
open private coefficientMul coefficientMul_eq from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C05_03

private def polyAdd (p q : ℚ[X]) : ℚ[X] :=
  Polynomial.ofFn (max p.natDegree q.natDegree + 1) (fun i => p.coeff i + q.coeff i)

private theorem polyAdd_eq (p q : ℚ[X]) : polyAdd p q = p + q := by
  ext i
  rw [polyAdd, coeff_add]
  by_cases hi : i < max p.natDegree q.natDegree + 1
  · rw [ofFn_coeff_eq_val_of_lt _ hi]
  · rw [ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt hi),
      coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i),
      coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < i), zero_add]

private def polyMonomial (n : ℕ) (a : ℚ) : ℚ[X] :=
  Polynomial.ofFn (n + 1) (fun i => if (i : ℕ) = n then a else 0)

private theorem polyMonomial_eq (n : ℕ) (a : ℚ) :
    polyMonomial n a = Polynomial.monomial n a := by
  ext i
  rw [polyMonomial, coeff_monomial]
  by_cases hi : i < n + 1
  · rw [ofFn_coeff_eq_val_of_lt _ hi]
    simp [eq_comm]
  · rw [ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt hi), ite_eq_right (by omega)]

private def cancelLeading (p g : ℚ[X]) : ℚ[X] :=
  polyAdd p (coefficientMul (polyMonomial (p.natDegree - g.natDegree) (-p.leadingCoeff)) g)

private theorem cancelLeading_eq (p g : ℚ[X]) :
    cancelLeading p g = p -
      Polynomial.monomial (p.natDegree - g.natDegree) p.leadingCoeff * g := by
  rw [cancelLeading, polyAdd_eq, coefficientMul_eq, polyMonomial_eq, map_neg,
    neg_mul, sub_eq_add_neg]

private theorem cancelLeading_degree (p g : ℚ[X]) (hp : p ≠ 0) (hg : g.Monic)
    (hd : g.natDegree ≤ p.natDegree) :
    cancelLeading p g = 0 ∨ (cancelLeading p g).natDegree < p.natDegree := by
  let q := Polynomial.monomial (p.natDegree - g.natDegree) p.leadingCoeff * g
  have hq : q.natDegree = p.natDegree := by
    rw [show q = _ from rfl, natDegree_mul ((monomial_eq_zero_iff _ _).not.mpr (leadingCoeff_ne_zero.mpr hp))
      hg.ne_zero, natDegree_monomial_eq _ (leadingCoeff_ne_zero.mpr hp), Nat.sub_add_cancel hd]
  have hl : q.leadingCoeff = p.leadingCoeff := by
    rw [show q = _ from rfl, leadingCoeff_mul, leadingCoeff_monomial, hg.leadingCoeff, mul_one]
  by_cases hz : cancelLeading p g = 0
  · exact Or.inl hz
  · right
    have hle : (cancelLeading p g).natDegree ≤ p.natDegree := by
      rw [cancelLeading_eq]
      exact (natDegree_sub_le p q).trans (by rw [hq, max_self])
    have hcoeff : (cancelLeading p g).coeff p.natDegree = 0 := by
      rw [cancelLeading_eq, coeff_sub]
      change p.coeff p.natDegree - q.coeff p.natDegree = 0
      rw [← leadingCoeff, ← hq, ← leadingCoeff, hl, sub_self]
    have hne : (cancelLeading p g).natDegree ≠ p.natDegree := by
      intro he
      rw [← he, ← leadingCoeff, leadingCoeff_eq_zero] at hcoeff
      exact hz hcoeff
    omega

private def polynomialDivides : ℕ → ℚ[X] → ℚ[X] → Bool
  | 0, _, _ => false
  | fuel + 1, g, p =>
    if p = coefficientConstant 0 then true
    else if g.natDegree = 0 then true
    else if p.natDegree < g.natDegree then false
    else polynomialDivides fuel g (cancelLeading p g)

private theorem polynomialDivides_correct (fuel : ℕ) (g p : ℚ[X]) (hg : g.Monic)
    (hfuel : p.natDegree < fuel ∨ (p = 0 ∧ 0 < fuel)) :
    polynomialDivides fuel g p = true ↔ g ∣ p := by
  induction fuel generalizing p with
  | zero => simp at hfuel
  | succ fuel ih =>
    rw [polynomialDivides, coefficientConstant_eq, C_0]
    split_ifs with hp hconst hd
    · simp [hp]
    · have : g = 1 := by rw [eq_C_of_natDegree_eq_zero hconst, ← show g.leadingCoeff = g.coeff 0 by rw [leadingCoeff, hconst], hg.leadingCoeff, C_1]
      simp [this]
    · simp [hg.not_dvd_of_natDegree_lt hp hd]
    · have hdeg := hfuel.resolve_right (fun h => hp h.1)
      rw [ih _ (by
          rcases cancelLeading_degree p g hp hg (Nat.le_of_not_gt hd) with h | h
          · exact Or.inr ⟨h, by omega⟩
          · exact Or.inl (by omega))]
      rw [cancelLeading_eq, dvd_sub_left (dvd_mul_left _ _)]


private theorem evalHomogenizedFormula {K : Type*} [CommRing K] [Algebra ℚ K]
    (L : Line) (g : ℚ[X]) (v : Fin 3 → K) :
    MvPolynomial.aeval v (homogenizedFactor L g) =
      ∑ j ∈ Finset.range (g.natDegree + 1), algebraMap ℚ K (g.coeff j) *
        (v (L.order 1) ^ j * v (L.order 0) ^ (g.natDegree - j)) := by
  rw [homogenizedFactor, MvPolynomial.aeval_rename, Polynomial.homogenize,
    map_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_two]
  simp [Function.comp_apply]

private def sumPoly (f : ℕ → ℚ[X]) : ℕ → ℚ[X]
  | 0 => coefficientConstant 0
  | n + 1 => polyAdd (sumPoly f n) (f n)

private theorem sumPoly_eq (f : ℕ → ℚ[X]) (n : ℕ) :
    sumPoly f n = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp [sumPoly, coefficientConstant_eq]
  | succ n ih => rw [sumPoly, polyAdd_eq, ih, Finset.sum_range_succ]

private def realizeLineForm (L : Line) (v : Fin 3 → ℚ[X]) : ℚ[X] :=
  polyAdd (polyAdd (v (L.order 2)) (coefficientMul (coefficientConstant (-L.a)) (v (L.order 0))))
    (coefficientMul (coefficientConstant (-L.b)) (v (L.order 1)))

private def realizeHomogenized (L : Line) (g : ℚ[X]) (v : Fin 3 → ℚ[X]) : ℚ[X] :=
  sumPoly (fun j => coefficientMul (coefficientConstant (g.coeff j))
    (coefficientMul (coefficientPower (v (L.order 1)) j)
      (coefficientPower (v (L.order 0)) (g.natDegree - j)))) (g.natDegree + 1)

private def encodeCoordinates (L : Line) (p : PointCode) (i : Fin 3) : ℚ[X] :=
  let s := coefficientConstant (if p.isNone then 0 else 1)
  let t := if p.isNone then coefficientConstant 1 else polyMonomial 1 1
  if i = L.order 0 then s else if i = L.order 1 then t else
    polyAdd (coefficientMul (coefficientConstant L.a) s) (coefficientMul (coefficientConstant L.b) t)

private def polynomialZeroIn (p : PointCode) (f : ℚ[X]) : Bool :=
  match p with
  | none => decide (f.coeff 0 = 0)
  | some g => polynomialDivides (f.natDegree + 1) (rationalPolynomial g) f

private def testCoordinates (L : Line) (p q : PointCode) (v : Fin 3 → ℚ[X]) : Bool :=
  polynomialZeroIn q (realizeLineForm L v) &&
    polynomialZeroIn q (match p with
      | none => v (L.order 0)
      | some g => realizeHomogenized L (rationalPolynomial g) v)

private noncomputable def decodeCoordinate (p : PointCode) : ℚ[X] →ₐ[ℚ] pointRing p :=
  match p with
  | none => Polynomial.aeval (0 : ℚ)
  | some g => Polynomial.aeval (AdjoinRoot.root (rationalPolynomial g))

private theorem polynomialZeroIn_correct (p : PointCode) (f : ℚ[X])
    (hp : IrreducibleCode p) : polynomialZeroIn p f = true ↔ decodeCoordinate p f = 0 := by
  cases p with
  | none =>
    rw [polynomialZeroIn, decide_eq_true_eq, decodeCoordinate, coeff_zero_eq_aeval_zero]
    rfl
  | some g =>
    change (rationalPolynomial g).Monic ∧ _ at hp
    rw [polynomialZeroIn, polynomialDivides_correct _ _ _ hp.1 (Or.inl (Nat.lt_succ_self _))]
    change _ ↔ Polynomial.aeval (AdjoinRoot.root (rationalPolynomial g)) f = 0
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]

private theorem decodeCoordinate_C (p : PointCode) (r : ℚ) :
    decodeCoordinate p (Polynomial.C r) = algebraMap ℚ (pointRing p) r :=
  (decodeCoordinate p).commutes r

private theorem encodeCoordinates_correct (L : Line) (p : PointCode) (i : Fin 3) :
    decodeCoordinate p (encodeCoordinates L p i) = pointCoordinates L p i := by
  have hs : decodeCoordinate p (coefficientConstant (if p.isNone then 0 else 1)) =
      (if p.isNone then 0 else 1) := by
    rw [coefficientConstant_eq, decodeCoordinate_C]
    split <;> simp
  let t := if p.isNone then coefficientConstant 1 else polyMonomial 1 1
  have ht : decodeCoordinate p t =
      (match p with
       | none => (1 : ℚ)
       | some g => AdjoinRoot.root (rationalPolynomial g)) := by
    cases p with
    | none =>
      change decodeCoordinate none (coefficientConstant 1) = _
      rw [coefficientConstant_eq, decodeCoordinate_C, map_one]
      rfl
    | some g =>
      change Polynomial.aeval (AdjoinRoot.root (rationalPolynomial g)) (polyMonomial 1 1) = _
      rw [polyMonomial_eq, ← Polynomial.C_mul_X_eq_monomial, C_1, one_mul]
      exact Polynomial.aeval_X (R := ℚ) _
  unfold encodeCoordinates
  change decodeCoordinate p
    (if i = L.order 0 then _ else if i = L.order 1 then t else _) = _
  by_cases h0 : i = L.order 0
  · rw [ite_eq_left h0, hs]
    cases p <;> simp [pointCoordinates, Line.param, h0] <;> rfl
  · rw [ite_eq_right h0]
    by_cases h1 : i = L.order 1
    · rw [ite_eq_left h1, ht]
      cases p <;> simp [pointCoordinates, Line.param, h1] <;> rfl
    · rw [ite_eq_right h1, polyAdd_eq, map_add, coefficientMul_eq, coefficientMul_eq, map_mul,
        map_mul, hs, ht, coefficientConstant_eq, coefficientConstant_eq, decodeCoordinate_C,
        decodeCoordinate_C]
      cases p <;> simp [pointCoordinates, Line.param, h0, h1]
      · exact mul_one (L.b : ℚ)
      · rfl

private theorem realizeLineForm_correct (L : Line) (p : PointCode) (v : Fin 3 → ℚ[X]) :
    decodeCoordinate p (realizeLineForm L v) =
      MvPolynomial.aeval (fun i => decodeCoordinate p (v i)) L.form := by
  rw [realizeLineForm, polyAdd_eq, polyAdd_eq]
  simp [coefficientConstant_eq, coefficientMul_eq, Line.form,
    Polynomial.C_eq_algebraMap, sub_eq_add_neg]

private theorem realizeHomogenized_correct (L : Line) (p : PointCode)
    (g : ℚ[X]) (v : Fin 3 → ℚ[X]) :
    decodeCoordinate p (realizeHomogenized L g v) =
      MvPolynomial.aeval (fun i => decodeCoordinate p (v i)) (homogenizedFactor L g) := by
  rw [realizeHomogenized, sumPoly_eq, map_sum, evalHomogenizedFormula]
  exact Finset.sum_congr rfl fun j hj => by
    simp [coefficientConstant_eq, coefficientMul_eq, coefficientPower_eq,
      Polynomial.C_eq_algebraMap]

private noncomputable def codeEquation (L : Line) (p : PointCode) : MvPolynomial (Fin 3) ℚ :=
  match p with
  | none => MvPolynomial.X (L.order 0)
  | some g => homogenizedFactor L (rationalPolynomial g)

private def equationDegree (p : PointCode) : ℕ :=
  match p with
  | none => 1
  | some g => (rationalPolynomial g).natDegree

private theorem codeEquation_homogeneous (L : Line) (p : PointCode) :
    (codeEquation L p).IsHomogeneous (equationDegree p) := by
  cases p
  · exact MvPolynomial.isHomogeneous_X _ _
  · exact homogenizedFactor_homogeneous L _

private theorem testCoordinates_correct (L : Line) (p q : PointCode) (v : Fin 3 → ℚ[X])
    (hq : IrreducibleCode q) :
    testCoordinates L p q v = true ↔
      MvPolynomial.aeval (fun i => decodeCoordinate q (v i)) L.form = 0 ∧
      MvPolynomial.aeval (fun i => decodeCoordinate q (v i)) (codeEquation L p) = 0 := by
  simp only [testCoordinates, Bool.and_eq_true, polynomialZeroIn_correct _ _ hq,
    realizeLineForm_correct]
  cases p
  · rw [codeEquation, MvPolynomial.aeval_X]
  · rw [codeEquation, realizeHomogenized_correct]

private theorem aeval_scale {K : Type} [Field K] [Algebra ℚ K] {d : ℕ}
    (f : MvPolynomial (Fin 3) ℚ) (hf : f.IsHomogeneous d) (a : K) (v : Fin 3 → K) :
    MvPolynomial.aeval (a • v) f = a ^ d * MvPolynomial.aeval v f := by
  simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq_eval_map]
  exact SchemeFoundations.ClassicalProjectiveSets.eval_smul (hf.map _) a v

private theorem param_scale {K : Type*} [CommRing K] [Algebra ℚ K]
    (L : Line) (a s t : K) : a • L.param s t = L.param (a * s) (a * t) := by
  funext j
  change a * L.param s t j = L.param (a * s) (a * t) j
  unfold Line.param
  by_cases h0 : j = L.order 0
  · simp [h0]
  · by_cases h1 : j = L.order 1
    · simp [h1]
    · simp only [h0, h1, ite_false]
      ring

private theorem codeEquation_zero (L : Line) (p : PointCode) :
    MvPolynomial.aeval (pointCoordinates L p) (codeEquation L p) = 0 := by
  cases p with
  | none =>
    change MvPolynomial.aeval (L.param (0 : ℚ) 1) (MvPolynomial.X (L.order 0)) = 0
    rw [MvPolynomial.aeval_X]
    simp [Line.param]
  | some g =>
    change MvPolynomial.aeval (L.param 1 (AdjoinRoot.root (rationalPolynomial g)))
      (homogenizedFactor L (rationalPolynomial g)) = 0
    rw [homogenizedFactor_param]
    exact (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self

private theorem lineForm_zero_at_code (L : Line) (p : PointCode) :
    MvPolynomial.aeval (pointCoordinates L p) L.form = 0 := by
  cases p <;> exact line_param_evaluate L _ _

private theorem pointCoordinates_nonzero (L : Line) (p : PointCode) (hp : IrreducibleCode p) :
    pointCoordinates L p ≠ 0 := by
  intro h
  cases p with
  | none =>
    have hh := congrFun h (L.order 1)
    change L.param (0 : ℚ) 1 (L.order 1) = 0 at hh
    simp [Line.param, L.order.injective.eq_iff] at hh
  | some g =>
    let : Fact (Irreducible (rationalPolynomial g)) := ⟨hp.2⟩
    have hh := congrFun h (L.order 0)
    change L.param (1 : AdjoinRoot (rationalPolynomial g)) (AdjoinRoot.root _) (L.order 0) = 0 at hh
    simp [Line.param] at hh

private theorem eval_zeros_identify {K : Type} [Field K] [Algebra ℚ K] (L : Line)
    (p : PointCode) (hp : IrreducibleCode p) (v : Fin 3 → K) (hv : v ≠ 0)
    (hL : MvPolynomial.aeval v L.form = 0)
    (hE : MvPolynomial.aeval v (codeEquation L p) = 0)
    (d : ℕ) (f : MvPolynomial (Fin 3) ℚ) (hf : f.IsHomogeneous d) :
    MvPolynomial.aeval v f = 0 ↔ MvPolynomial.aeval (pointCoordinates L p) f = 0 := by
  let s := v (L.order 0)
  let t := v (L.order 1)
  have he : v = L.param s t := param_of_evaluate_zero L v hL
  have hn : s ≠ 0 ∨ t ≠ 0 := by
    by_contra! h
    apply hv
    rw [he, h.1, h.2]
    funext i
    simp [Line.param]
  cases p with
  | none =>
    have hs : s = 0 := (MvPolynomial.aeval_X v _).symm.trans hE
    have ht : t ≠ 0 := hn.resolve_left (not_not.mpr hs)
    have hnorm : v = t • L.param (0 : K) 1 := by rw [param_scale, mul_zero, mul_one, ← hs, ← he]
    let e : ℚ →ₐ[ℚ] K := Algebra.ofId ℚ K
    change _ ↔ MvPolynomial.aeval (L.param (0 : ℚ) 1) f = 0
    rw [hnorm, aeval_scale f hf, mul_eq_zero, or_iff_right (pow_ne_zero _ ht),
      ← map_eq_zero_iff e.toRingHom (RingHom.injective e.toRingHom)]
    change _ ↔ e (MvPolynomial.aeval _ f) = 0
    rw [aeval_map_param, map_zero, map_one]
  | some g =>
    let a := rationalPolynomial g
    have ha : a.Monic := hp.1
    let : Fact (Irreducible a) := ⟨hp.2⟩
    have hs : s ≠ 0 := by
      intro hs
      have ht := hn.resolve_left (not_not.mpr hs)
      change MvPolynomial.aeval v (homogenizedFactor L a) = 0 at hE
      rw [evalHomogenizedFormula, Finset.sum_eq_single a.natDegree] at hE
      · change algebraMap ℚ K (a.coeff a.natDegree) *
          (t ^ a.natDegree * s ^ (a.natDegree - a.natDegree)) = 0 at hE
        rw [← Polynomial.leadingCoeff, ha.leadingCoeff, map_one, Nat.sub_self,
          pow_zero, mul_one, one_mul] at hE
        exact pow_ne_zero a.natDegree ht hE
      · intro j hj hne
        have hj' : j < a.natDegree := by have := Finset.mem_range.mp hj; omega
        change algebraMap ℚ K (a.coeff j) * (t ^ j * s ^ (a.natDegree - j)) = 0
        rw [hs, zero_pow (by omega), mul_zero, mul_zero]
      · simp
    let z := t / s
    have hnorm : v = s • L.param (1 : K) z := by
      rw [param_scale, mul_one, show s * z = t by dsimp [z]; field_simp, ← he]
    have hz : Polynomial.aeval z a = 0 := by
      change MvPolynomial.aeval v (homogenizedFactor L a) = 0 at hE
      rw [hnorm, aeval_scale _ (homogenizedFactor_homogeneous L a), homogenizedFactor_param,
        mul_eq_zero, or_iff_right (pow_ne_zero _ hs)] at hE
      exact hE
    let e : AdjoinRoot a →ₐ[ℚ] K := AdjoinRoot.liftAlgHom a (Algebra.ofId ℚ K) z hz
    change _ ↔ MvPolynomial.aeval (L.param 1 (AdjoinRoot.root a)) f = 0
    rw [hnorm, aeval_scale f hf, mul_eq_zero, or_iff_right (pow_ne_zero _ hs),
      ← map_eq_zero_iff e.toRingHom (RingHom.injective e.toRingHom)]
    change _ ↔ e (MvPolynomial.aeval _ f) = 0
    rw [aeval_map_param, map_one,
      show e (AdjoinRoot.root a) = z from AdjoinRoot.liftAlgHom_root _ _ _ _]

private theorem compare_coordinates_iff {K : Type} [Field K] [Algebra ℚ K] (C : Data ℚ)
    (L : Line) (p : PointCode) (hp : IrreducibleCode p) (P Q : ClosedPoint C)
    (hP : Represents C L p P) (v : Fin 3 → K) (hv : v ≠ 0)
    (hQ : ∀ (d : ℕ) (f : MvPolynomial (Fin 3) ℚ), f.IsHomogeneous d →
      (f ∈ (inclusion C Q.val).asHomogeneousIdeal ↔ MvPolynomial.aeval v f = 0)) :
    (MvPolynomial.aeval v L.form = 0 ∧ MvPolynomial.aeval v (codeEquation L p) = 0) ↔ P = Q := by
  constructor
  · rintro ⟨hL, hE⟩
    exact homogeneous_point_unique C fun d f hf =>
      (hP d f hf).trans ((eval_zeros_identify L p hp v hv hL hE d f hf).symm.trans (hQ d f hf).symm)
  · rintro rfl
    exact ⟨(hQ _ _ (lineForm_homogeneous L)).mp ((hP _ _ (lineForm_homogeneous L)).mpr
      (lineForm_zero_at_code L p)),
      (hQ _ _ (codeEquation_homogeneous L p)).mp ((hP _ _ (codeEquation_homogeneous L p)).mpr
        (codeEquation_zero L p))⟩

def compareLinePoint : CompareLinePointType := fun L p M q =>
  testCoordinates L p q (encodeCoordinates M q)

def compareRationalPoint : CompareRationalPointType := fun L p v =>
  testCoordinates L p none (fun i => coefficientConstant (v i))

private theorem compareLinePoint_eval (L : Line) (p : PointCode) (M : Line) (q : PointCode)
    (hq : IrreducibleCode q) :
    compareLinePoint L p M q = true ↔
      MvPolynomial.aeval (pointCoordinates M q) L.form = 0 ∧
        MvPolynomial.aeval (pointCoordinates M q) (codeEquation L p) = 0 := by
  rw [compareLinePoint, testCoordinates_correct _ _ _ _ hq]
  have he : (fun i => decodeCoordinate q (encodeCoordinates M q i)) = pointCoordinates M q :=
    funext (encodeCoordinates_correct M q)
  rw [he]

set_option backward.isDefEq.respectTransparency false in
private theorem compareLinePoint_correct : CompareLinePointCorrect compareLinePoint := by
  intro C L p M q
  cases q with
  | none =>
    intro P Q hp hq hP hQ
    let v : Fin 3 → ℚ := M.param 0 1
    have hn : v ≠ 0 := pointCoordinates_nonzero M none hq
    exact (compareLinePoint_eval L p M none hq).trans
      (compare_coordinates_iff (K := ℚ) C L p hp P Q hP v hn hQ)
  | some g =>
    intro P Q hp hq hP hQ
    let : Fact (Irreducible (rationalPolynomial g)) := ⟨hq.2⟩
    let K := AdjoinRoot (rationalPolynomial g)
    let v : Fin 3 → K := M.param 1 (AdjoinRoot.root _)
    have hn : v ≠ 0 := pointCoordinates_nonzero M (some g) hq
    exact (compareLinePoint_eval L p M (some g) hq).trans
      (compare_coordinates_iff (K := K) C L p hp P Q hP v hn hQ)

private theorem compareRationalPoint_correct : CompareRationalPointCorrect compareRationalPoint := by
  intro C L p v P Q hp hP hQ
  rw [compareRationalPoint, testCoordinates_correct L p none _ trivial]
  have he : (fun i => decodeCoordinate none (coefficientConstant (v.coordinates i))) =
      v.coordinates := by
    funext i
    change Polynomial.aeval (0 : ℚ) (coefficientConstant (v.coordinates i)) = _
    rw [coefficientConstant_eq, Polynomial.aeval_C, Algebra.algebraMap_self_apply]
  rw [he]
  exact compare_coordinates_iff (K := ℚ) C L p hp P Q hP _ v.nonzero hQ

theorem compare_points : ComparePoints :=
  ⟨compareLinePoint, compareRationalPoint, compareLinePoint_correct, compareRationalPoint_correct⟩

end Comparison


section Merging

open AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

private def sameRationalTriple (v w : Fin 3 → ℚ) : Bool :=
  decide (∀ i j, v i * w j = v j * w i)

private theorem sameRationalTriple_correct (C : Data ℚ) (v w : RationalTriple C)
    (P Q : ClosedPoint C) (hP : RepresentsPoint C v P) (hQ : RepresentsPoint C w Q) :
    sameRationalTriple v.coordinates w.coordinates = true ↔ P = Q := by
  rw [sameRationalTriple, decide_eq_true_eq]
  constructor
  · intro h
    obtain ⟨i, hi⟩ : ∃ i, w.coordinates i ≠ 0 := by
      by_contra! hn
      exact w.nonzero (funext hn)
    have hv : v.coordinates i ≠ 0 := by
      intro hn
      apply v.nonzero
      funext j
      exact (mul_eq_zero.mp ((h j i).trans (by simp [hn]))).resolve_right hi
    have he : v.coordinates = (v.coordinates i / w.coordinates i) • w.coordinates := by
      funext j
      change v.coordinates j = v.coordinates i / w.coordinates i * w.coordinates j
      rw [div_mul_eq_mul_div]
      exact (eq_div_iff hi).mpr (h j i)
    apply homogeneous_point_unique C
    intro d f hf
    rw [hP d f hf, hQ d f hf, he, SchemeFoundations.ClassicalProjectiveSets.eval_smul hf,
      mul_eq_zero, or_iff_right (pow_ne_zero _ (div_ne_zero hv hi))]
  · rintro rfl i j
    let f := MvPolynomial.C (w.coordinates j) * MvPolynomial.X i -
      MvPolynomial.C (w.coordinates i) * MvPolynomial.X j
    have hf : f.IsHomogeneous 1 :=
      (MvPolynomial.isHomogeneous_C_mul_X _ _).sub (MvPolynomial.isHomogeneous_C_mul_X _ _)
    have hwf : MvPolynomial.eval w.coordinates f = 0 := by simp [f, mul_comm]
    have hvf := (hP 1 f hf).mp ((hQ 1 f hf).mpr hwf)
    simpa [f, sub_eq_zero, mul_comm] using hvf

def compareSupport : SupportCode → SupportCode → Bool
  | .inl (L, p), .inl (M, q) => compareLinePoint L p M q
  | .inl (L, p), .inr v | .inr v, .inl (L, p) => compareRationalPoint L p v
  | .inr v, .inr w => sameRationalTriple v w

theorem compareSupport_correct (C : Data ℚ) (x y : SupportCode) (P Q : ClosedPoint C)
    (hx : representsSupport C x P) (hy : representsSupport C y Q) :
    compareSupport x y = true ↔ P = Q := by
  cases x with
  | inl x =>
    obtain ⟨L, p⟩ := x
    cases y with
    | inl y =>
      obtain ⟨M, q⟩ := y
      exact compareLinePoint_correct C L p M q P Q hx.1 hy.1 hx.2 hy.2
    | inr w =>
      obtain ⟨v, rfl, hQ⟩ := hy
      exact compareRationalPoint_correct C L p v P Q hx.1 hx.2 hQ
  | inr w =>
    obtain ⟨v, rfl, hP⟩ := hx
    cases y with
    | inl y =>
      obtain ⟨L, p⟩ := y
      exact (compareRationalPoint_correct C L p v Q P hy.1 hy.2 hP).trans eq_comm
    | inr w =>
      obtain ⟨u, rfl, hQ⟩ := hy
      exact sameRationalTriple_correct C v u P Q hP hQ

private def addSupportEntry (x : SupportCode) (n : ℤ) :
    List (SupportCode × ℤ) → List (SupportCode × ℤ)
  | [] => [(x, n)]
  | (y, m) :: ys =>
    if compareSupport x y then (y, n + m) :: ys else (y, m) :: addSupportEntry x n ys

/-- Collect weighted line entries and rational input entries by their closed point. -/
def mergeSupport : List (SupportCode × ℤ) → List (SupportCode × ℤ)
  | [] => []
  | (x, n) :: xs => addSupportEntry x n (mergeSupport xs)

private theorem addSupportEntry_valid (C : Data ℚ) (x : SupportCode) (n : ℤ)
    (l : List (SupportCode × ℤ)) (hx : ∃ P, representsSupport C x P)
    (hl : ∀ y ∈ l, ∃ P, representsSupport C y.1 P) :
    ∀ y ∈ addSupportEntry x n l, ∃ P, representsSupport C y.1 P := by
  induction l with
  | nil => simpa [addSupportEntry] using hx
  | cons y ys ih =>
    obtain ⟨z, m⟩ := y
    intro y hy
    simp only [addSupportEntry] at hy
    split at hy
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact hl (z, m) List.mem_cons_self
      · exact hl y (List.mem_cons_of_mem _ hy)
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact hl (z, m) List.mem_cons_self
      · exact ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)) y hy

private theorem support_unique (C : Data ℚ) (x : SupportCode) {P Q : ClosedPoint C}
    (hP : representsSupport C x P) (hQ : representsSupport C x Q) : P = Q := by
  have hh := (compareSupport_correct C x x P P hP hP).mpr rfl
  exact (compareSupport_correct C x x P Q hP hQ).mp hh

private theorem addSupportEntry_weight (C : Data ℚ) (P : ClosedPoint C)
    (x : SupportCode) (n : ℤ) (l : List (SupportCode × ℤ))
    (hx : ∃ Q, representsSupport C x Q) (hl : ∀ y ∈ l, ∃ Q, representsSupport C y.1 Q) :
    supportWeight C P (addSupportEntry x n l) = supportWeight C P ((x, n) :: l) := by
  classical
  induction l with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨z, m⟩ := y
    simp only [addSupportEntry]
    split
    · rename_i h
      obtain ⟨Q, hxQ⟩ := hx
      obtain ⟨R, hzR⟩ := hl (z, m) List.mem_cons_self
      have he := (compareSupport_correct C x z Q R hxQ hzR).mp h
      subst R
      have hh : representsSupport C x P ↔ representsSupport C z P := by
        constructor
        · intro hxP
          exact (support_unique C x hxQ hxP) ▸ hzR
        · intro hzP
          exact (support_unique C z hzR hzP) ▸ hxQ
      simp only [supportWeight, List.map_cons, List.sum_cons, hh]
      split <;> simp [add_assoc]
    · have hi := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
      simp only [supportWeight, List.map_cons, List.sum_cons] at hi ⊢
      rw [hi]
      abel

private theorem mergeSupport_valid (C : Data ℚ) (l : List (SupportCode × ℤ))
    (hl : ∀ y ∈ l, ∃ Q, representsSupport C y.1 Q) :
    ∀ y ∈ mergeSupport l, ∃ Q, representsSupport C y.1 Q := by
  induction l with
  | nil => simp [mergeSupport]
  | cons x xs ih =>
    exact addSupportEntry_valid C x.1 x.2 _ (hl x List.mem_cons_self)
      (ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)))

theorem mergeSupport_weight (C : Data ℚ) (l : List (SupportCode × ℤ))
    (hl : ∀ y ∈ l, ∃ Q, representsSupport C y.1 Q) (P : ClosedPoint C) :
    supportWeight C P (mergeSupport l) = supportWeight C P l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have ht (y) (hy : y ∈ xs) := hl y (List.mem_cons_of_mem _ hy)
    rw [mergeSupport, addSupportEntry_weight C P _ _ _ (hl x List.mem_cons_self)
      (mergeSupport_valid C xs ht)]
    rcases x with ⟨x, n⟩
    simp only [supportWeight, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih ht]

private theorem addSupportEntry_codes (x : SupportCode) (n : ℤ)
    (l : List (SupportCode × ℤ)) :
    ∀ y ∈ (addSupportEntry x n l).map Prod.fst, y = x ∨ y ∈ l.map Prod.fst := by
  induction l with
  | nil => simp [addSupportEntry]
  | cons z zs ih =>
    obtain ⟨z, m⟩ := z
    intro y hy
    simp only [addSupportEntry] at hy
    split at hy
    · exact Or.inr (by simpa only [List.map_cons] using hy)
    · simp only [List.map_cons, List.mem_cons] at hy ⊢
      rcases hy with rfl | hy
      · exact Or.inr (Or.inl rfl)
      · rcases ih y hy with he | hm
        · exact Or.inl he
        · exact Or.inr (Or.inr hm)

private theorem addSupportEntry_distinct (C : Data ℚ) (x : SupportCode) (n : ℤ)
    (l : List (SupportCode × ℤ)) (hx : ∃ P, representsSupport C x P)
    (hl : ∀ y ∈ l, ∃ P, representsSupport C y.1 P)
    (hd : (l.map Prod.fst).Pairwise (fun x y => compareSupport x y = false)) :
    ((addSupportEntry x n l).map Prod.fst).Pairwise (fun x y => compareSupport x y = false) := by
  induction l with
  | nil => simp [addSupportEntry]
  | cons y ys ih =>
    obtain ⟨z, m⟩ := y
    simp only [addSupportEntry]
    split
    · exact hd
    · rename_i h
      rw [List.map_cons, List.pairwise_cons] at hd ⊢
      refine ⟨fun w hw => ?_, ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)) hd.2⟩
      rcases addSupportEntry_codes x n ys w hw with he | hm
      · subst w
        obtain ⟨P, hxP⟩ := hx
        obtain ⟨Q, hzQ⟩ := hl (z, m) List.mem_cons_self
        exact Bool.eq_false_iff.mpr (fun ht =>
          h ((compareSupport_correct C x z P Q hxP hzQ).mpr
            ((compareSupport_correct C z x Q P hzQ hxP).mp ht).symm))
      · exact hd.1 w hm

theorem mergeSupport_distinct (C : Data ℚ) (l : List (SupportCode × ℤ))
    (hl : ∀ y ∈ l, ∃ Q, representsSupport C y.1 Q) :
    ((mergeSupport l).map Prod.fst).Pairwise (fun x y => compareSupport x y = false) := by
  induction l with
  | nil => simp [mergeSupport]
  | cons x xs ih =>
    have ht (y) (hy : y ∈ xs) := hl y (List.mem_cons_of_mem _ hy)
    exact addSupportEntry_distinct C x.1 x.2 _ (hl x List.mem_cons_self)
      (mergeSupport_valid C xs ht) (ih ht)

theorem merge_support : MergeSupport := by
  refine ⟨mergeSupport, fun C l hl => ⟨mergeSupport_valid C l hl, ?_, mergeSupport_weight C l hl⟩⟩
  refine (mergeSupport_distinct C l hl).imp ?_
  intro x y h P hP
  have he := (compareSupport_correct C x y P P hP.1 hP.2).mpr rfl
  rw [he] at h
  contradiction

end Merging

end JointGeometry.PlaneCurveLines
