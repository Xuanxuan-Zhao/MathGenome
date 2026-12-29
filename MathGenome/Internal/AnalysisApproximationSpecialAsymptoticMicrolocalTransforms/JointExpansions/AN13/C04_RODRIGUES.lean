import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C04_RODRIGUES
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.C04_FINITE_MEASURE_DENSITY
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.JacobiDegree
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.LegendreNorm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Polynomial NumAnalysis206.Quadrature
open Set hiding pair_comm
open Polynomial.Chebyshev
namespace JointExpansions.AN13
open private pair_comm pair_smul pair_add from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.OrthogonalFamily

variable {a b : ℝ}

private lemma concentrated (ha : -1 < a) (hb : -1 < b) :
    ∀ᵐ x ∂jacobiMeasure a b, x ∈ Ioo (-1 : ℝ) 1 := by
  rw [ae_iff, jacobiMeasure, Specs.JointExpansions.AN13.jacobiMeasure,
    withDensity_apply_eq_zero' (jacobiWeight_integrable a b ha hb).aemeasurable.ennreal_ofReal]
  suffices {x | ENNReal.ofReal (jacobiWeight a b x) ≠ 0} ∩ {x | x ∉ Ioo (-1 : ℝ) 1} = ∅ by
    rw [this, measure_empty]
  apply Set.eq_empty_of_forall_notMem
  rintro x ⟨hx,hn⟩
  apply hx
  simp [jacobiWeight, Specs.JointExpansions.AN13.jacobiWeight, show ¬(-1 < x ∧ x < 1) from hn]

private lemma liftJacobi (ha : -1 < a) (hb : -1 < b) :
    ∃ μ : Measure (Icc (-1 : ℝ) 1), IsFiniteMeasure μ ∧
      μ.map Subtype.val = jacobiMeasure a b ∧ μ.support.Infinite := by
  have := jacobiFinite a b ha hb
  let μ := (jacobiMeasure a b).comap (Subtype.val : Icc (-1 : ℝ) 1 → ℝ)
  have e : μ.map Subtype.val = jacobiMeasure a b := by
    unfold μ
    rw [map_comap_subtype_coe measurableSet_Icc]
    exact Measure.restrict_eq_self_of_ae_mem ((concentrated ha hb).mono fun _ h => Ioo_subset_Icc_self h)
  refine ⟨μ, inferInstance, e, fun hf => jacobiInfiniteSupport a b ha hb ?_⟩
  rw [← e]
  have h := hf.image Subtype.val
  refine h.subset (Measure.support_subset_of_isClosed h.isClosed ?_)
  apply (ae_map_iff measurable_subtype_coe.aemeasurable h.measurableSet).mpr
  filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx
  exact mem_image_of_mem _ hx

private lemma pairIntegral (ha : -1 < a) (hb : -1 < b) (p q : ℝ[X]) :
    polyPair (jacobiMeasure a b) p q =
      ∫ x in (-1 : ℝ)..1, p.eval x * q.eval x * jacobiWeight a b x := by
  unfold polyPair
  rw [← Measure.restrict_eq_self_of_ae_mem ((concentrated ha hb).mono fun _ h => Ioo_subset_Ioc_self h),
    intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    jacobiMeasure, Specs.JointExpansions.AN13.jacobiMeasure,
    setIntegral_withDensity_eq_setIntegral_toReal_smul₀
      (jacobiWeight_integrable a b ha hb).aemeasurable.ennreal_ofReal.restrict
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _ measurableSet_Ioc]
  simp only [ENNReal.toReal_ofReal (jacobiWeight_nonneg a b _), smul_eq_mul, mul_comm]

/-- Cancelling the leading coefficient gives a lower-degree difference orthogonal to itself. -/
private lemma jacobiCompare (ha : -1 < a) (hb : -1 < b)
    (p : Polynomial.Sequence ℝ)
    (ho : ∀ i j, i < j → polyPair (jacobiMeasure a b) (p i) (p j) = 0)
    (n : ℕ) :
    ∃ c : ℝ, c ≠ 0 ∧ jacobi a b n = c • p n := by
  let ν := jacobiMeasure a b
  have : IsFiniteMeasure ν := jacobiFinite a b ha hb
  obtain ⟨μ, hμ, e, hi⟩ := liftJacobi ha hb
  obtain ⟨hm, hs, _⟩ := orthogonalFamily _ isCompact_Icc μ hi
  rw [e] at hm hs
  let q := jacobi a b n
  have hd : q.degree = n := jacobiDegree a b n ha hb
  have hn : q ≠ 0 := degree_ne_bot.mp (by simp [hd])
  let c := q.leadingCoeff / (p n).leadingCoeff
  have hl := leadingCoeff_ne_zero.mpr (p.ne_zero n)
  have hc : c ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.mpr hn) hl
  refine ⟨c, hc, sub_eq_zero.mp ?_⟩
  let d := q - c • p n
  change d = 0
  have dd : d.degree < n := by
    dsimp only [d]
    rw [smul_eq_C_mul]
    refine (degree_sub_lt_left (by rw [degree_C_mul hc, p.degree_eq, hd]) hn ?_).trans_eq hd
    rw [leadingCoeff_mul, leadingCoeff_C, div_mul_cancel₀ _ hl]
  have orth : polyPair ν d (p n) = 0 := by
    have mem : d ∈ Submodule.span ℝ (p '' Iio n) := by
      rw [p.span_degreeLT (fun i _ => isUnit_iff_ne_zero.mpr
        (leadingCoeff_ne_zero.mpr (p.ne_zero i))), mem_degreeLT]
      exact dd
    clear dd
    clear_value d
    induction mem using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,h,rfl⟩ := hx
      exact ho i n h
    | zero => simp [polyPair]
    | add x y _ _ hx hy => rw [pair_add ν hm, hx, hy, add_zero]
    | smul k x _ hx => rw [pair_smul, hx, mul_zero]
  have hz : polyPair ν q d = 0 := by
    unfold ν
    rw [pair_comm, pairIntegral ha hb]
    exact jacobiOrthogonal a b n ha hb d dd
  have h := pair_add ν hm d (c • p n) d
  rw [show d + c • p n = q from sub_add_cancel _ _, hz, pair_smul,
    pair_comm ν (p n), orth, mul_zero, add_zero] at h
  by_contra he
  have hg := (gram_support ν d.natDegree (hm _)).mpr (hs _)
  have hp : 0 < polyPair ν d d := by
    simpa only [polyPair, pow_two] using polynomial_square_positive ν d.natDegree
      (hm _) hg d he le_rfl
  exact hp.ne h

theorem jacobiComplete : Specs.JointExpansions.AN13.jacobiComplete := by
  intro a b ha hb
  obtain ⟨μ, hμ, e, hi⟩ := liftJacobi ha hb
  obtain ⟨⟨p,hp⟩, dense⟩ := finiteMeasureDensity _ μ hi
  have h := dense p hp
  have hm := (orthogonalFamily _ isCompact_Icc μ hi).1
  rw [e] at hp hm
  have := jacobiFinite a b ha hb
  let P : Polynomial.Sequence ℝ := ⟨p, hp.degree_eq⟩
  choose c _ hc using jacobiCompare ha hb P (fun i j hij =>
    (hp.orthonormal i j).trans (ite_eq_right hij.ne))
  refine ⟨μ, hμ, e, p, c, fun n => ⟨?_, hc n⟩, hp, h⟩
  have hd := hp.degree_eq n
  have hn : p n ≠ 0 := (P.ne_zero n)
  -- Pairing with the leading monomial determines the sign of the normalizing factor.
  have hlow := (degree_eraseLead_lt hn).trans_eq hd
  have he := pair_add (jacobiMeasure a b) hm (p n).eraseLead
    ((p n).leadingCoeff • (X : ℝ[X]) ^ (p n).natDegree) (jacobi a b n)
  rw [smul_eq_C_mul, eraseLead_add_C_mul_X_pow, ← smul_eq_C_mul, pair_smul,
      natDegree_eq_of_degree_eq_some hd, pairIntegral ha hb (p n).eraseLead,
      jacobiOrthogonal a b n ha hb _ hlow, zero_add, pairIntegral ha hb (X^n),
      pair_comm, show polyPair (jacobiMeasure a b) (jacobi a b n) (p n) =
        c n * polyPair (jacobiMeasure a b) (p n) (p n) by rw [hc n, pair_smul]] at he
  rw [hp.orthonormal, ite_eq_left rfl, mul_one] at he
  rw [he]
  exact mul_pos (hp.positive n) (jacobiMoment_pos a b n ha hb)

private lemma chebyshevPair (i j : ℕ) (hij : i < j) :
    polyPair (jacobiMeasure (-1/2) (-1/2)) (T ℝ i) (T ℝ j) = 0 := by
  have hh : (-1:ℝ) < -1/2 := by norm_num
  rw [pairIntegral hh hh, ← integral_eval_T_real_mul_eval_T_real_measureT_of_ne hij.ne,
    integral_measureT]
  simp only [intervalIntegral.integral_of_le (show (-1:ℝ) ≤ 1 by norm_num),
    integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  dsimp only
  congr 1
  rw [jacobiWeight, Specs.JointExpansions.AN13.jacobiWeight, ite_eq_left (show -1 < x ∧ x < 1 from hx),
    ← Real.mul_rpow (by linarith [hx.2] : 0 ≤ 1-x) (by linarith [hx.1] : 0 ≤ 1+x),
    show (1-x)*(1+x) = 1-x^2 by ring, neg_div, Real.rpow_neg (by nlinarith [hx.1,hx.2] : 0 ≤ 1-x^2),
    ← Real.sqrt_eq_rpow]
  simp [Real.sqrt_inv]

theorem jacobiChebyshev : Specs.JointExpansions.AN13.jacobiChebyshev := by
  intro n
  have hh : (-1:ℝ) < -1/2 := by norm_num
  exact ⟨jacobiCompare hh hh (chebyshevTSequence ℝ) chebyshevPair n,
    fun θ => by simpa using T_real_cos θ n⟩

theorem rodrigues : Specs.JointExpansions.AN13.rodrigues :=
  ⟨jacobiRodrigues, jacobiDegree, jacobiOrthogonal, jacobiComplete,
    legendreAtOne, legendreAtNegOne, legendreNorm, jacobiChebyshev⟩

end JointExpansions.AN13
