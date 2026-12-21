import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.SymmetricMatrixExponential
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.PositiveLogSmooth
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Batteries.Tactic.OpenPrivate

open scoped Classical ContDiff InnerProductSpace Topology NNReal
open NormedSpace Module
open Specs.GeoEleven.PositiveLogSmooth
open GeoEleven.SymmetricMatrixExponential

noncomputable section

namespace GeoEleven.PositiveLogSmooth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

abbrev positiveSqrt := positiveSqrtValue (E := E)

private theorem exp_twice (A : E →L[ℝ] E) : exp ((2 : ℝ) • A) = exp A ^ 2 := by
  let : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ _
  rw [show (2 : ℝ) • A = (2 : ℕ) • A by exact two_smul ℝ A |>.trans (two_nsmul A).symm]
  exact NormedSpace.exp_nsmul 2 A

omit [FiniteDimensional ℝ E] in
private theorem twice_half (A : E →L[ℝ] E) : (2 : ℝ) • ((2 : ℝ)⁻¹ • A) = A := by
  rw [smul_smul]
  norm_num

theorem positiveSqrtUnique : positiveSqrtUniqueType := by
  intro E _ _ _ P hP
  obtain ⟨hL, hexp⟩ := (positiveLogInverse (E := E)).1 P hP
  have hhalf : (((2 : ℝ)⁻¹ • positiveLog P hP) : E →L[ℝ] E).toLinearMap.IsSymmetric :=
    hL.smul (by simp)
  change PositiveDefinite (exp ((2 : ℝ)⁻¹ • positiveLog P hP)) ∧
    exp ((2 : ℝ)⁻¹ • positiveLog P hP) ^ 2 = P ∧ _
  refine ⟨(expBijOn (E := E)).1 hhalf, ?_, ?_⟩
  · rw [← exp_twice, twice_half, hexp]
  · intro Q hQ hsquare
    obtain ⟨A, hA, rfl⟩ := (expBijOn (E := E)).2.2 hQ
    have htwo : (((2 : ℝ) • A) : E →L[ℝ] E).toLinearMap.IsSymmetric :=
      hA.smul (by simp)
    have heq : (2 : ℝ) • A = positiveLog P hP :=
      (expBijOn (E := E)).2.1 htwo hL (by rw [exp_twice, hsquare, hexp])
    change exp A = exp ((2 : ℝ)⁻¹ • positiveLog P hP)
    rw [← heq, smul_smul]
    norm_num

private def logCoefficients (n : ℕ) : ℝ := -(n : ℝ)⁻¹

private def logSeries (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    FormalMultilinearSeries ℝ (E →L[ℝ] E) (E →L[ℝ] E) :=
  FormalMultilinearSeries.ofScalars _ logCoefficients

omit [FiniteDimensional ℝ E] in
private theorem logSeries_radius : 1 ≤ (logSeries E).radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr => ?_
  have hr' : (r : ℝ) < 1 := by exact_mod_cast hr
  refine FormalMultilinearSeries.le_radius_of_summable_norm (p := logSeries E) ?_
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_
    (summable_geometric_of_lt_one r.coe_nonneg hr')
  intro n
  refine mul_le_of_le_one_left (by positivity) ?_
  cases n with
  | zero =>
    rw [logSeries, FormalMultilinearSeries.ofScalars_norm_eq_mul]
    norm_num [logCoefficients]
  | succ n =>
    refine (FormalMultilinearSeries.ofScalars_norm_le _ _ _ (Nat.succ_pos n)).trans ?_
    rw [logCoefficients, norm_neg, norm_inv, Real.norm_natCast]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))

omit [FiniteDimensional ℝ E] in
private theorem norm_le_of_eigenbasis {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (A : E →L[ℝ] E) (d : ι → ℝ)
    (h : ∀ i, A (b i) = d i • b i) (hsym : A.toLinearMap.IsSymmetric) :
    ‖A‖ ≤ ‖d‖ := by
  apply A.opNorm_le_bound (norm_nonneg _) fun x => ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, ← b.sum_sq_norm_inner_right (A x),
    ← b.sum_sq_norm_inner_right x, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hi : ⟪b i, A x⟫_ℝ = d i * ⟪b i, x⟫_ℝ := by
    exact (hsym (b i) x).symm.trans (by rw [ContinuousLinearMap.coe_coe, h i, real_inner_smul_left])
  rw [hi, norm_mul, mul_pow]
  gcongr
  exact norm_le_pi_norm d i

open private positive_eigenvalues from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.SymmetricMatrixExponential in
private theorem exists_log_scale (P : E →L[ℝ] E) (hP : PositiveDefinite P) :
    ∃ c : ℝ, 0 < c ∧ ‖1 - c • P‖ < 1 := by
  let c : ℝ := (‖P‖ + 1)⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  let b := hP.1.eigenvectorBasis rfl
  let d := hP.1.eigenvalues rfl
  have he : ∀ i, (1 - c • P : E →L[ℝ] E) (b i) = (1 - c * d i) • b i := by
    intro i
    simp only [sub_apply, one_apply_eq_self,
      smul_apply, ← ContinuousLinearMap.coe_coe P,
      ← smul_smul, sub_smul, one_smul]
    rw [smul_smul, hP.1.apply_eigenvectorBasis]
    simp [d, b, smul_smul]
  have hsym : ((1 - c • P : E →L[ℝ] E)).toLinearMap.IsSymmetric :=
    LinearMap.IsSymmetric.id.sub (hP.1.smul (by simp))
  refine ⟨c, hc, (norm_le_of_eigenbasis b _ _ he hsym).trans_lt ((pi_norm_lt_iff zero_lt_one).2 ?_)⟩
  intro i
  have hd : 0 < d i := positive_eigenvalues P hP i
  have hb : P (b i) = d i • b i := hP.1.apply_eigenvectorBasis rfl i
  have hbound := P.le_opNorm (b i)
  rw [hb, norm_smul, b.norm_eq_one, mul_one, mul_one, Real.norm_of_nonneg hd.le] at hbound
  have hcd : c * d i < 1 := by
    rw [show c * d i = d i / (‖P‖ + 1) by simp [c, div_eq_mul_inv, mul_comm]]
    exact (div_lt_one (by positivity)).2 (hbound.trans_lt (lt_add_one _))
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hcd.le)]
  linarith [mul_pos hc hd]


omit [FiniteDimensional ℝ E] in
private theorem mem_logSeries_ball {Z : E →L[ℝ] E} (hZ : ‖Z‖ < 1) :
    Z ∈ Metric.eball 0 (logSeries E).radius := by
  apply lt_of_lt_of_le _ (logSeries_radius (E := E))
  rw [edist_dist, dist_zero_right, ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 hZ

private theorem hasSum_logCoefficients {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n => logCoefficients n * x ^ n) (Real.log (1 - x)) := by
  rw [← hasSum_nat_add_iff' 1]
  simpa [logCoefficients, div_eq_mul_inv, mul_comm, neg_mul] using
    (Real.hasSum_pow_div_log_of_abs_lt_one hx).neg

/-- On a unit ball after rescaling, the ambient series agrees with the spectral
logarithm. Agreement is checked on the eigenvectors of the operator being evaluated. -/
private theorem rescaled_log_eq (P : E →L[ℝ] E) (hP : PositiveDefinite P)
    (c : ℝ) (hc : 0 < c) (hnorm : ‖1 - c • P‖ < 1) :
    (logSeries E).sum (1 - c • P) - Real.log c • 1 = positiveLog P hP := by
  let Z : E →L[ℝ] E := 1 - c • P
  let b := hP.1.eigenvectorBasis rfl
  let d := hP.1.eigenvalues rfl
  have hr : 0 < (logSeries E).radius := zero_lt_one.trans_le logSeries_radius
  have hsum := ((logSeries E).hasFPowerSeriesOnBall hr).hasSum_sub (mem_logSeries_ball (Z := Z) hnorm)
  apply ContinuousLinearMap.coe_injective
  apply b.toBasis.ext
  intro i
  let x := 1 - c * d i
  have heig : P (b i) = d i • b i := hP.1.apply_eigenvectorBasis rfl i
  have hZ : Z (b i) = x • b i := by
    simp [Z, x, heig, sub_smul, smul_smul]
  have hx : |x| < 1 := by
    have hbound := Z.le_opNorm (b i)
    rw [hZ, norm_smul, b.norm_eq_one, mul_one, mul_one, Real.norm_eq_abs] at hbound
    exact hbound.trans_lt hnorm
  have hpows (n : ℕ) : (Z ^ n) (b i) = x ^ n • b i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hZ, smul_smul, mul_comm, ← pow_succ']
  have h1 : HasSum (fun n => (logCoefficients n * x ^ n) • b i)
      ((logSeries E).sum Z (b i)) := by
    have h := hsum.mapL (ContinuousLinearMap.apply ℝ E (b i))
    simpa only [logSeries, FormalMultilinearSeries.ofScalars_apply_eq, ContinuousLinearMap.apply_apply,
      smul_apply, sub_zero, hpows, smul_smul, zero_add] using h
  have h2 := (hasSum_logCoefficients hx).smul_const (b i)
  have hval := h1.unique h2
  have hx' : 1 - x = c * d i := by dsimp [x]; ring
  have hd : d i ≠ 0 := by
    intro hz
    simp [x, hz] at hx
  change ((logSeries E).sum Z - Real.log c • 1) (b i) = positiveLog P hP (b i)
  rw [sub_apply, smul_apply, one_apply_eq_self, hval, hx', Real.log_mul hc.ne' hd,
    add_smul, add_sub_cancel_left, positiveLogEigenvector P hP _ _ heig]

theorem positiveLogSmooth : positiveLogSmoothType := by
  intro E _ _ _ P hP
  obtain ⟨c, hc, hn⟩ := exists_log_scale P.val hP
  let affine : symmetricEnd E → E →L[ℝ] E := fun Q => 1 - c • Q.val
  let incl : symmetricEnd E →L[ℝ] (E →L[ℝ] E) := (symmetricEnd E).subtypeL
  have hval := ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := symmetricEnd E)
    (F := E →L[ℝ] E) (n := ∞) incl
  change ContDiff ℝ ∞ (fun Q : symmetricEnd E => Q.val) at hval
  have hf : ContDiff ℝ ∞ affine := contDiff_const.sub (hval.const_smul c)
  have hs : ContDiffAt ℝ ∞ (logSeries E).sum (affine P) :=
    ((logSeries E).analyticOnNhd (affine P) (mem_logSeries_ball hn)).contDiffAt
  have hg := (hs.comp P hf.contDiffAt).sub
    (contDiffAt_const (c := Real.log c • (1 : E →L[ℝ] E)))
  refine hg.contDiffWithinAt.congr_of_eventuallyEq_of_mem ?_ hP
  have hnear : ∀ᶠ Q in 𝓝 P, ‖affine Q‖ < 1 :=
    (hf.continuous.norm.continuousAt.eventually_lt continuousAt_const hn)
  filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with Q hQ hpos
  change PositiveDefinite Q.val at hpos
  exact (dite_eq_left hpos).trans (rescaled_log_eq Q.val hpos c hc hQ).symm

theorem positiveSqrtSmooth : positiveSqrtSmoothType := by
  intro E _ _ _
  have hexp : ContDiff ℝ ∞ (exp : (E →L[ℝ] E) → E →L[ℝ] E) :=
    AnalyticOnNhd.contDiff fun X _ => NormedSpace.exp_analytic X
  apply (hexp.comp_contDiffOn ((positiveLogSmooth (E := E)).const_smul ((2 : ℝ)⁻¹))).congr
  intro P hP
  change PositiveDefinite P.val at hP
  simp only [Function.comp_apply, dite_eq_left hP, positiveSqrtValue]

end GeoEleven.PositiveLogSmooth
