import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticSeries
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.DirichletCharacter.Bounds

/-! Complex power series and their coefficient conventions for Appendix B. -/

namespace OrdinaryV89.SexticSeries

noncomputable section

/-- Truncate to degrees strictly below `d`. -/
def truncLt (d : ℕ) (A : PowerSeries ℂ) : Polynomial ℂ := PowerSeries.trunc d A

/-- Truncate to degrees at most `d`. -/
def truncLe (d : ℕ) (A : PowerSeries ℂ) : Polynomial ℂ := PowerSeries.trunc (d + 1) A

@[simp] theorem coeff_truncLt (d : ℕ) (A : PowerSeries ℂ) (j : ℕ) :
    (truncLt d A).coeff j = if j < d then PowerSeries.coeff j A else 0 :=
  PowerSeries.coeff_trunc j d A

@[simp] theorem coeff_truncLe (d : ℕ) (A : PowerSeries ℂ) (j : ℕ) :
    (truncLe d A).coeff j = if j ≤ d then PowerSeries.coeff j A else 0 := by
  simpa only [truncLe, Nat.lt_succ_iff] using PowerSeries.coeff_trunc j (d + 1) A

/-- The sum of weighted absolute coefficients. Use `HasFiniteCoeffNorm` for its
convergence condition and view a polynomial as a power series for this norm. -/
def coeffNorm (t : ℝ) (A : PowerSeries ℂ) : ℝ :=
  ∑' j : ℕ, ‖PowerSeries.coeff j A‖ * t ^ j

/-- A positive radius with a summable sequence of weighted absolute coefficients. -/
def HasFiniteCoeffNorm (t : ℝ) (A : PowerSeries ℂ) : Prop :=
  0 < t ∧ Summable (fun j : ℕ => ‖PowerSeries.coeff j A‖ * t ^ j)

theorem hasSum_coeffNorm_polynomial (t : ℝ) (P : Polynomial ℂ) :
    HasSum (fun j : ℕ => ‖PowerSeries.coeff j (P : PowerSeries ℂ)‖ * t ^ j)
      (∑ j ∈ P.support, ‖P.coeff j‖ * t ^ j) := by
  simp only [Polynomial.coeff_coe]
  refine hasSum_sum_of_ne_finset_zero ?_
  intro j hj
  simp [Polynomial.notMem_support_iff.mp hj]

theorem hasFiniteCoeffNorm_polynomial {t : ℝ} (ht : 0 < t) (P : Polynomial ℂ) :
    HasFiniteCoeffNorm t (P : PowerSeries ℂ) :=
  ⟨ht, (hasSum_coeffNorm_polynomial t P).summable⟩

theorem coeffNorm_polynomial (t : ℝ) (P : Polynomial ℂ) :
    coeffNorm t (P : PowerSeries ℂ) = ∑ j ∈ P.support, ‖P.coeff j‖ * t ^ j :=
  (hasSum_coeffNorm_polynomial t P).tsum_eq

/-- Substitute `A - 1` in the series for `log(1 + X)`. -/
def formalLog (A : PowerSeries ℂ) (_h : PowerSeries.constantCoeff A = 1) : PowerSeries ℂ :=
  PowerSeries.logOf A

@[simp] theorem constantCoeff_formalLog (A : PowerSeries ℂ) (h : PowerSeries.constantCoeff A = 1) :
    PowerSeries.constantCoeff (formalLog A h) = 0 :=
  PowerSeries.constantCoeff_logOf h

/-- The summand at `l`, prior to division by `k!`. It is used for positive `l`. -/
def characterCoeffTerm {q : ℕ} [NeZero q] (η : DirichletCharacter ℂ q)
    (v : ℝ) (k l : ℕ) : ℂ :=
  η (l : ZMod q) * Complex.exp ((v : ℂ) * Complex.I * (Real.log (l : ℝ) : ℂ)) *
    (Real.log (l : ℝ) : ℂ) ^ k / (l : ℂ) ^ 2

/-- The series `A_η` in Appendix B. In each coefficient, `n + 1` runs over the
positive integers and the logarithm is raised to a natural power. -/
def characterSeries {q : ℕ} [NeZero q] (η : DirichletCharacter ℂ q) (v : ℝ) :
    PowerSeries ℂ :=
  PowerSeries.mk fun k => (∑' n : ℕ, characterCoeffTerm η v k (n + 1)) / (k.factorial : ℂ)

@[simp] theorem coeff_characterSeries {q : ℕ} [NeZero q] (η : DirichletCharacter ℂ q)
    (v : ℝ) (k : ℕ) :
    PowerSeries.coeff k (characterSeries η v) =
      (∑' n : ℕ, characterCoeffTerm η v k (n + 1)) / (k.factorial : ℂ) :=
  PowerSeries.coeff_mk _ _

/-- The Dirichlet sum defining each coefficient of `A_η` is absolutely convergent. -/
theorem summable_norm_characterCoeffTerm {q : ℕ} [NeZero q] (η : DirichletCharacter ℂ q)
    (v : ℝ) (k : ℕ) :
    Summable (fun n : ℕ => ‖characterCoeffTerm η v k (n + 1)‖) := by
  let C : ℝ := (2 : ℝ) ^ k * (k.factorial : ℝ)
  have hC : 0 < C := by dsimp [C]; positivity
  have hp : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2) : ℝ)) :=
    (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.mpr (by norm_num))
  refine (hp.mul_left C).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  intro n
  let l := n + 1
  have hl : 0 < (l : ℝ) := by dsimp [l]; positivity
  have hlOne : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hlog : 0 ≤ Real.log (l : ℝ) := Real.log_nonneg hlOne
  have hpow := Real.pow_div_factorial_le_exp (x := Real.log (l : ℝ) / 2) (by positivity) k
  have he : Real.exp (Real.log (l : ℝ) / 2) = (l : ℝ) ^ (1 / 2 : ℝ) := by
    rw [Real.rpow_def_of_pos hl, div_eq_mul_inv, one_div]
  rw [he, div_pow, div_div] at hpow
  have hlogPow : Real.log (l : ℝ) ^ k ≤ C * (l : ℝ) ^ (1 / 2 : ℝ) := by
    simpa only [mul_comm C] using (div_le_iff₀ hC).mp hpow
  have hphase :
      ‖Complex.exp ((v : ℂ) * Complex.I * (Real.log (l : ℝ) : ℂ))‖ = 1 := by
    rw [mul_right_comm, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  change ‖characterCoeffTerm η v k l‖ ≤ C * (l : ℝ) ^ (-(3 / 2) : ℝ)
  rw [characterCoeffTerm, norm_div, norm_mul, norm_mul, norm_pow, norm_pow,
    hphase, mul_one, Complex.norm_real, Real.norm_of_nonneg hlog, Complex.norm_natCast]
  calc
    ‖η (l : ZMod q)‖ * Real.log (l : ℝ) ^ k / (l : ℝ) ^ 2
        ≤ Real.log (l : ℝ) ^ k / (l : ℝ) ^ 2 := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right (η.norm_le_one (l : ZMod q)) (pow_nonneg hlog k)
    _ ≤ (C * (l : ℝ) ^ (1 / 2 : ℝ)) / (l : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hlogPow (by positivity)
    _ = C * (l : ℝ) ^ (-(3 / 2) : ℝ) := by
      rw [mul_div_assoc, ← Real.rpow_sub_natCast hl.ne', Nat.cast_ofNat]
      norm_num

end

end OrdinaryV89.SexticSeries
