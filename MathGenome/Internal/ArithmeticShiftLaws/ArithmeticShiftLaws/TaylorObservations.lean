import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.TaylorObservations
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.CountingFunctions
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ConvolutionRules
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.RingTheory.AdjoinRoot

open Asymptotics Filter Polynomial
open scoped Asymptotics Topology

namespace ArithmeticShiftLaws

noncomputable section

abbrev HasTaylorExpansion := @TaylorObservationsSpec.HasTaylorExpansion
abbrev moebiusPowerFamily := TaylorObservationsSpec.moebiusPowerFamily

private abbrev TaylorAlgebra (k : ℕ) := AdjoinRoot ((X : ℂ[X]) ^ (k + 1))

private theorem taylorModulus_monic (k : ℕ) : ((X : ℂ[X]) ^ (k + 1)).Monic :=
  monic_X.pow _

private def taylorCoeff (k j : ℕ) : TaylorAlgebra k →ₗ[ℂ] ℂ :=
  (lcoeff ℂ j).comp (AdjoinRoot.modByMonicHom (taylorModulus_monic k))

private theorem taylorCoeff_mk (k j : ℕ) (hj : j ≤ k) (p : ℂ[X]) :
    taylorCoeff k j (AdjoinRoot.mk _ p) = p.coeff j := by
  change ((AdjoinRoot.modByMonicHom (taylorModulus_monic k)) (AdjoinRoot.mk _ p)).coeff j = _
  rw [AdjoinRoot.modByMonicHom_mk]
  rw [modByMonic_eq_sub_mul_div, coeff_sub, sub_eq_self]
  exact X_pow_dvd_iff.mp (dvd_mul_right _ _) j (Nat.lt_succ_of_le hj)

private theorem inScalarClass_of_truncated_polynomial (k j : ℕ) (hj : j ≤ k)
    (p : ℕ → ℂ[X]) (h : IsMultiplicative (fun n => AdjoinRoot.mk ((X : ℂ[X]) ^ (k + 1)) (p n)))
    (c : ℂ) : InScalarClass (fun n => c * (p n).coeff j) := by
  let : FiniteDimensional ℂ (TaylorAlgebra k) := (taylorModulus_monic k).finite_adjoinRoot
  refine ⟨_, TaylorAlgebra k, inferInstance, inferInstance, inferInstance, rfl,
    _, c • taylorCoeff k j, h, ?_⟩
  intro n hn
  change c * (p n).coeff j = c * taylorCoeff k j (AdjoinRoot.mk _ (p n))
  rw [taylorCoeff_mk k j hj]

private theorem inScalarClass_congr {f g : ℕ → ℂ} (h : EqOnPositive f g)
    (hf : InScalarClass f) : InScalarClass g := by
  obtain ⟨k, A, hR, hA, hD, hd, V, L, hV, hVL⟩ := hf
  exact ⟨k, A, hR, hA, hD, hd, V, L, hV, fun n hn => (h n hn).symm.trans (hVL n hn)⟩

section FiniteTaylor

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]

private theorem continuous_eval_algebraMap (p : ℂ[X]) :
    Continuous (fun t : 𝕜 => p.eval (algebraMap 𝕜 ℂ t)) :=
  p.continuous.comp (continuous_algebraMap 𝕜 ℂ)

/-- A polynomial that is little-o of the kth power has no coefficients through degree k. -/
private theorem pow_dvd_of_eval_isLittleO (p : ℂ[X]) (k : ℕ)
    (h : (fun t : 𝕜 => p.eval (algebraMap 𝕜 ℂ t)) =o[𝓝 0] (fun t => t ^ k)) :
    (X : ℂ[X]) ^ (k + 1) ∣ p := by
  apply X_pow_dvd_iff.mpr
  intro d hd
  induction d using Nat.strong_induction_on with
  | h d ih =>
    have hd' : d ≤ k := Nat.lt_succ_iff.mp hd
    obtain ⟨q, rfl⟩ := X_pow_dvd_iff.mpr (fun j hj => ih j hj (hj.trans hd))
    have hkd : (fun t : 𝕜 => t ^ k) =O[𝓝 0] (fun t => t ^ d) := by
      rcases hd'.eq_or_lt with rfl | hlt
      · exact isBigO_refl _ _
      · exact (isLittleO_pow_pow hlt).isBigO
    have hp : (fun t : 𝕜 => (algebraMap 𝕜 ℂ t) ^ d * q.eval (algebraMap 𝕜 ℂ t))
        =o[𝓝[≠] 0] (fun t => (algebraMap 𝕜 ℂ t) ^ d) := by
      apply IsLittleO.mono _ nhdsWithin_le_nhds
      have hn : (fun t : 𝕜 => t ^ d) =O[𝓝 0] (fun t => (algebraMap 𝕜 ℂ t) ^ d) :=
        isBigO_of_le _ (fun t => by simp [norm_pow, norm_algebraMap'])
      simpa only [eval_mul, eval_pow, eval_X] using h.trans_isBigO (hkd.trans hn)
    have hne : ∀ᶠ t : 𝕜 in 𝓝[≠] 0, (algebraMap 𝕜 ℂ t) ^ d ≠ 0 := by
      have hs : ∀ᶠ t : 𝕜 in 𝓝[≠] (0 : 𝕜), t ∈ ({0} : Set 𝕜)ᶜ :=
        eventually_mem_nhdsWithin (a := (0 : 𝕜)) (s := ({0} : Set 𝕜)ᶜ)
      exact hs.mono (fun t ht => pow_ne_zero _ ((_root_.map_ne_zero (algebraMap 𝕜 ℂ)).mpr ht))
    have hq := (isLittleO_mul_iff_isLittleO_div hne).mp hp
    have htend : Tendsto (fun t : 𝕜 => q.eval (algebraMap 𝕜 ℂ t)) (𝓝[≠] 0) (𝓝 0) :=
      (isLittleO_one_iff ℂ).mp (hq.congr' EventuallyEq.rfl (hne.mono fun t ht => div_self ht))
    have hq0 := ((continuous_eval_algebraMap (𝕜 := 𝕜) q).continuousAt (x := 0)).tendsto
    have heval : q.eval 0 = 0 :=
      tendsto_nhds_unique ((by simpa only [map_zero] using hq0 :
        Tendsto (fun t : 𝕜 => q.eval (algebraMap 𝕜 ℂ t)) (𝓝 0) (𝓝 (q.eval 0))).mono_left
        nhdsWithin_le_nhds) htend
    simpa [coeff_X_pow_mul', coeff_zero_eq_eval_zero] using heval

private theorem taylor_polynomial_multiplicative
    (k : ℕ) (f : 𝕜 → ℕ → ℂ) (x : 𝕜) (P : ℕ → ℂ[X])
    (hf : ∀ t, IsMultiplicative (f t))
    (hP : ∀ n, 0 < n → HasTaylorExpansion k (fun t => f t n) x (P n)) :
    IsMultiplicative (fun n => AdjoinRoot.mk ((X : ℂ[X]) ^ (k + 1)) (P n)) := by
  constructor
  · rw [← map_one (AdjoinRoot.mk ((X : ℂ[X]) ^ (k + 1))), AdjoinRoot.mk_eq_mk]
    apply pow_dvd_of_eval_isLittleO (𝕜 := 𝕜)
    have h := (hP 1 Nat.one_pos).2.neg_left
    simpa only [(hf _).1, eval_sub, eval_one, neg_sub] using h
  · intro m n hm hn hmn
    let qm := fun t : 𝕜 => (P m).eval (algebraMap 𝕜 ℂ t)
    let qn := fun t : 𝕜 => (P n).eval (algebraMap 𝕜 ℂ t)
    have hqm : qm =O[𝓝 0] (fun _ : 𝕜 => (1 : 𝕜)) :=
      (continuous_eval_algebraMap (P m)).continuousAt.tendsto.isBigO_one 𝕜
    have hr := (hP n hn).2
    have hfn : (fun t => f (x + t) n) =O[𝓝 0] (fun _ : 𝕜 => (1 : 𝕜)) := by
      have hq : qn =O[𝓝 0] (fun _ : 𝕜 => (1 : 𝕜)) :=
        (continuous_eval_algebraMap (P n)).continuousAt.tendsto.isBigO_one 𝕜
      have ht : (fun t : 𝕜 => t ^ k) =O[𝓝 0] (fun _ : 𝕜 => (1 : 𝕜)) :=
        (continuousAt_id.pow k (x := (0 : 𝕜))).tendsto.isBigO_one 𝕜
      exact ((hr.isBigO.trans ht).add hq).congr_left (fun t => sub_add_cancel ..)
    have hmul := ((hP m hm).2.mul_isBigO hfn).add (hr.mul_isBigO hqm)
    have hprod : (fun t => f (x + t) (m * n) - qm t * qn t) =o[𝓝 0] (fun t => t ^ k) := by
      refine (hmul.congr_left ?_).trans_isBigO ?_
      · intro t
        rw [(hf (x + t)).2 m n hm hn hmn]
        dsimp [qm, qn]
        ring
      · simp only [mul_one]
        exact isBigO_refl _ _
    rw [← map_mul, AdjoinRoot.mk_eq_mk]
    apply pow_dvd_of_eval_isLittleO (𝕜 := 𝕜)
    refine (hprod.sub (hP (m * n) (Nat.mul_pos hm hn)).2).congr_left (fun t => ?_)
    simp only [eval_sub, eval_mul, qm, qn]
    ring

theorem taylorCoefficient_inScalarClass :
    TaylorObservationsSpec.taylorCoefficient_inScalarClassStatement := by
  intro 𝕜 _ _ k f x P hf hP j hj
  simpa only [one_mul] using
    inScalarClass_of_truncated_polynomial k j hj P
      (taylor_polynomial_multiplicative k f x P hf hP) 1

theorem taylorDerivative_inScalarClass :
    TaylorObservationsSpec.taylorDerivative_inScalarClassStatement := by
  intro 𝕜 _ _ k f x P hf hP hderiv j hj
  apply inScalarClass_congr _ (inScalarClass_of_truncated_polynomial k j hj P
    (taylor_polynomial_multiplicative k f x P hf hP) (j.factorial : ℂ))
  intro n hn
  dsimp only
  rw [hderiv n hn j hj, mul_div_cancel₀]
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)

end FiniteTaylor

theorem moebiusPowerFamily_eq_rpow :
    TaylorObservationsSpec.moebiusPowerFamily_eq_rpowStatement := by
  intro t
  apply dirichletConvolution_congr (fun _ _ => rfl)
  intro n hn
  dsimp only
  rw [Real.rpow_def_of_pos (by exact_mod_cast hn)]

private theorem moebiusPowerFamily_multiplicative (t : ℝ) :
    IsMultiplicative (moebiusPowerFamily t) := by
  apply dirichletConvolution_isMultiplicative moebius_isMultiplicative
  constructor
  · simp
  · intro m n hm hn _
    have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    dsimp only
    rw [Nat.cast_mul, Real.log_mul hm' hn', add_mul, Real.exp_add, Complex.ofReal_mul]

private theorem contDiff_ofReal_exp_mul (c : ℝ) (k : ℕ) :
    ContDiff ℝ k (fun t : ℝ => (Real.exp (c * t) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

private theorem moebiusPowerFamily_contDiff (n k : ℕ) :
    ContDiff ℝ k (fun t : ℝ => moebiusPowerFamily t n) := by
  change ContDiff ℝ k (fun t : ℝ =>
    ∑ d ∈ n.divisors, moebius d * (Real.exp (Real.log ((n / d : ℕ) : ℝ) * t) : ℂ))
  apply ContDiff.sum
  intro d _
  exact contDiff_const.mul (contDiff_ofReal_exp_mul _ _)

private theorem iteratedDeriv_ofReal_exp_mul (c : ℝ) (k : ℕ) :
    (iteratedDeriv k fun t : ℝ => (Real.exp (c * t) : ℂ)) =
      fun t : ℝ => ((c ^ k * Real.exp (c * t) : ℝ) : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    have h := (((hasDerivAt_id t).const_mul c).exp.const_mul (c ^ k)).ofReal_comp
    simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using h.deriv

theorem lambdaK_as_derivative : TaylorObservationsSpec.lambdaK_as_derivativeStatement := by
  intro k n _
  change (∑ d ∈ n.divisors, moebius d * (Real.log ((n / d : ℕ) : ℝ) : ℂ) ^ k) =
    iteratedDeriv k (fun t : ℝ =>
      ∑ d ∈ n.divisors, moebius d * (Real.exp (Real.log ((n / d : ℕ) : ℝ) * t) : ℂ)) 0
  rw [iteratedDeriv_fun_sum]
  · apply Finset.sum_congr rfl
    intro d _
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_ofReal_exp_mul]
    simp
  · intro d _
    exact (contDiff_const.mul (contDiff_ofReal_exp_mul _ k)).contDiffAt

private def realTaylorPolynomial (k : ℕ) (f : ℝ → ℂ) : ℂ[X] :=
  ∑ j ∈ Finset.range (k + 1), monomial j (iteratedDeriv j f 0 / (j.factorial : ℂ))

private theorem realTaylorPolynomial_coeff (k : ℕ) (f : ℝ → ℂ) (j : ℕ) (hj : j ≤ k) :
    (realTaylorPolynomial k f).coeff j = iteratedDeriv j f 0 / (j.factorial : ℂ) := by
  simp [realTaylorPolynomial, finsetSum_coeff, coeff_monomial,
    Finset.mem_range.mpr (Nat.lt_succ_of_le hj)]

private theorem realTaylorPolynomial_expansion (k : ℕ) (f : ℝ → ℂ)
    (hf : ContDiff ℝ k f) : HasTaylorExpansion k f 0 (realTaylorPolynomial k f) := by
  refine ⟨natDegree_sum_le_of_forall_le _ _ (fun j hj => ?_), ?_⟩
  · exact (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  · have h := taylor_isLittleO_univ (x₀ := (0 : ℝ)) hf
    simp only [sub_zero, taylor_within_apply, iteratedDerivWithin_univ] at h
    refine h.congr_left (fun t => ?_)
    simp only [zero_add, realTaylorPolynomial, eval_finsetSum, eval_monomial, sub_right_inj]
    apply Finset.sum_congr rfl
    intro j _
    simp [Algebra.smul_def, div_eq_mul_inv, mul_comm, mul_assoc]

theorem lambdaK_inScalarClass : TaylorObservationsSpec.lambdaK_inScalarClassStatement := by
  intro k
  apply inScalarClass_congr (fun n hn => (lambdaK_as_derivative k n hn).symm)
  exact taylorDerivative_inScalarClass k moebiusPowerFamily 0
    (fun n => realTaylorPolynomial k (fun t => moebiusPowerFamily t n))
    moebiusPowerFamily_multiplicative
    (fun n _ => realTaylorPolynomial_expansion k _ (moebiusPowerFamily_contDiff n k))
    (fun _ _ j hj => realTaylorPolynomial_coeff k _ j hj) k le_rfl

theorem bigOmega_indicator : TaylorObservationsSpec.bigOmega_indicatorStatement := by
  intro k
  have hcoeff : EqOnPositive (fun n => ((X : ℂ[X]) ^ bigOmega n).coeff k)
      (fun n => if bigOmega n = k then 1 else 0) := by
    intro n _
    simp [coeff_X_pow, eq_comm]
  refine ⟨inScalarClass_congr hcoeff ?_, hcoeff⟩
  have hm : IsMultiplicative (fun n =>
      AdjoinRoot.mk ((X : ℂ[X]) ^ (k + 1)) ((X : ℂ[X]) ^ bigOmega n)) := by
    constructor
    · simp [bigOmega, CountingFunctionsSpec.bigOmega]
    · intro m n hm hn _
      dsimp only
      simp only [bigOmega_mul m n hm hn, pow_add, map_mul]
  simpa only [one_mul] using
    inScalarClass_of_truncated_polynomial k k le_rfl (fun n => (X : ℂ[X]) ^ bigOmega n) hm 1

end
end ArithmeticShiftLaws
