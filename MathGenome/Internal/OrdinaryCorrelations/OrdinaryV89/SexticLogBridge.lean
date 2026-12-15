import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticSeries
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticLogBridge
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Comparison of holomorphic and formal logarithms at zero. -/

namespace OrdinaryV89.SexticLogBridge

open Filter PowerSeries
open scoped Topology
open OrdinaryV89.SexticSeries

noncomputable section

private theorem derivative_formalLog_mul (A : PowerSeries ℂ) (hA : constantCoeff A = 1) :
    d⁄dX (formalLog A hA) * A = d⁄dX A := by
  have hs : HasSubst (A - 1) := HasSubst.of_constantCoeff_zero' (by simp [hA])
  have hs₁ : (1 + X : PowerSeries ℂ).subst (A - 1) = A := by
    rw [← coe_substAlgHom hs, map_add, map_one, substAlgHom_X, add_comm, sub_add_cancel]
  have hInv := congrArg (substAlgHom hs) (derivative_log_mul_one_add_X (A := ℂ))
  rw [map_mul, map_one, coe_substAlgHom, hs₁] at hInv
  rw [formalLog, logOf_eq, derivative_subst hs, map_sub, derivative_one, sub_zero,
    mul_right_comm, hInv, one_mul]

/-- The normalized solution of the logarithmic derivative equation is determined
through degree `m` by the input through that same degree. -/
private theorem coeff_congr_of_log_derivatives {A B G H : PowerSeries ℂ}
    (hA : constantCoeff A = 1) (hB : constantCoeff B = 1)
    (h0 : constantCoeff G = constantCoeff H)
    (hG : d⁄dX G * A = d⁄dX A) (hH : d⁄dX H * B = d⁄dX B)
    {m : ℕ} (hab : ∀ i ≤ m, coeff i A = coeff i B) :
    ∀ i ≤ m, coeff i G = coeff i H := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro him
    cases i with
    | zero => simpa only [coeff_zero_eq_constantCoeff] using h0
    | succ n =>
      have recurrence (P L : PowerSeries ℂ) (hP : constantCoeff P = 1)
          (hL : d⁄dX L * P = d⁄dX P) :
          (∑ j ∈ Finset.range n, coeff (j + 1) L * (j + 1) * coeff (n - j) P) +
            coeff (n + 1) L * (n + 1) = coeff (n + 1) P * (n + 1) := by
        have h := congrArg (coeff n) hL
        rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          Finset.sum_range_succ] at h
        simpa only [coeff_derivative, Nat.sub_self, coeff_zero_eq_constantCoeff, hP, mul_one]
          using h
      have hSum :
          (∑ j ∈ Finset.range n, coeff (j + 1) G * (j + 1) * coeff (n - j) A) =
          ∑ j ∈ Finset.range n, coeff (j + 1) H * (j + 1) * coeff (n - j) B := by
        apply Finset.sum_congr rfl
        intro j hj
        have hjn := Finset.mem_range.mp hj
        rw [ih (j + 1) (by omega) (by omega), hab (n - j) (by omega)]
      have h := recurrence A G hA hG
      rw [hSum, hab (n + 1) him] at h
      have hm := add_left_cancel (h.trans (recurrence B H hB hH).symm)
      have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      exact mul_right_cancel₀ hn hm

theorem coeff_formalLog_congr (A B : PowerSeries ℂ)
    (hA : constantCoeff A = 1) (hB : constantCoeff B = 1) (m : ℕ)
    (hab : ∀ n ≤ m, coeff n A = coeff n B) :
    ∀ n ≤ m, coeff n (formalLog A hA) = coeff n (formalLog B hB) :=
  coeff_congr_of_log_derivatives hA hB (by simp)
    (derivative_formalLog_mul A hA) (derivative_formalLog_mul B hB) hab

theorem coeff_formalLog_truncLe (A : PowerSeries ℂ) (hA : constantCoeff A = 1) (m : ℕ)
    (hP : constantCoeff (↑(truncLe m A) : PowerSeries ℂ) = 1) :
    ∀ n ≤ m, coeff n (formalLog (↑(truncLe m A)) hP) = coeff n (formalLog A hA) := by
  apply coeff_formalLog_congr _ A hP hA m
  intro n hn
  rw [Polynomial.coeff_coe, coeff_truncLe, ite_eq_left hn]

private def taylorSeries (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => iteratedDeriv n f 0 / (n.factorial : ℂ)

private theorem taylorSeries_eq_of_hasFPowerSeriesAt {F : ℂ → ℂ} {A : PowerSeries ℂ}
    (hF : HasFPowerSeriesAt F (FormalMultilinearSeries.ofScalars ℂ (fun n => coeff n A)) 0) :
    taylorSeries F = A := by
  have h := hF.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries hF
  apply PowerSeries.ext
  intro n
  simpa only [taylorSeries, coeff_mk, FormalMultilinearSeries.coeff_ofScalars] using
    congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff n) h

private theorem taylorSeries_deriv (f : ℂ → ℂ) :
    taylorSeries (deriv f) = d⁄dX (taylorSeries f) := by
  ext n
  simp only [taylorSeries, coeff_mk, coeff_derivative, ← iteratedDeriv_succ']
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, div_mul_eq_div_div_swap]
  field_simp

private theorem taylorSeries_mul {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylorSeries (f * g) = taylorSeries f * taylorSeries g := by
  ext n
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [taylorSeries, coeff_mk]
  rw [iteratedDeriv_mul hf.contDiffAt hg.contDiffAt, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hfac : (n.choose i : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ) =
      (n.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
  rw [← hfac]
  have hc : (n.choose i : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hi').ne'
  field_simp

/-- A holomorphic logarithm vanishing at zero has the formal logarithm as its
Taylor expansion there. -/
theorem hasFPowerSeriesAt_formalLog (A : PowerSeries ℂ) (hA : constantCoeff A = 1)
    (F g : ℂ → ℂ)
    (hF : HasFPowerSeriesAt F (FormalMultilinearSeries.ofScalars ℂ (fun n => coeff n A)) 0)
    (hg : AnalyticAt ℂ g 0) (h0 : g 0 = 0) (hexp : (fun z => Complex.exp (g z)) =ᶠ[𝓝 0] F) :
    HasFPowerSeriesAt g
      (FormalMultilinearSeries.ofScalars ℂ (fun n => coeff n (formalLog A hA))) 0 := by
  have hderiv : deriv g * F =ᶠ[𝓝 0] deriv F := by
    filter_upwards [hg.eventually_analyticAt, hexp, hexp.deriv] with z hgz he hd
    have hchain := ((hgz.differentiableAt.hasDerivAt).cexp).deriv
    change deriv g z * F z = deriv F z
    rw [← he, ← hd, hchain, mul_comm]
  have hG : d⁄dX (taylorSeries g) * A = d⁄dX A := by
    rw [← taylorSeries_eq_of_hasFPowerSeriesAt hF, ← taylorSeries_deriv,
      ← taylorSeries_deriv, ← taylorSeries_mul hg.deriv hF.analyticAt]
    ext n
    simp only [taylorSeries, coeff_mk, hderiv.iteratedDeriv_eq n]
  have hG0 : constantCoeff (taylorSeries g) = constantCoeff (formalLog A hA) := by
    rw [← coeff_zero_eq_constantCoeff, taylorSeries, coeff_mk]
    simp [h0]
  have hGt : taylorSeries g = formalLog A hA := by
    ext n
    exact coeff_congr_of_log_derivatives hA hA hG0 hG
      (derivative_formalLog_mul A hA) (m := n) (fun _ _ => rfl) n le_rfl
  convert hg.hasFPowerSeriesAt using 2
  funext n
  rw [← hGt, taylorSeries, coeff_mk]

end

end OrdinaryV89.SexticLogBridge
