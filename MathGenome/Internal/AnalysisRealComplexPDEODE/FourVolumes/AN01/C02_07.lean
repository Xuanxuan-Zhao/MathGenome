import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.C02_03
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.C02_04
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.C02_05

open SingleVariableAnalysis

namespace FourVolumes.AN01

private theorem iterateBound {b : ℕ → ℝ} {N : ℕ} {q : ℝ} (hq : 0 ≤ q)
    (h : ∀ n ≥ N, b (n+1) ≤ q * b n) {p : ℕ} (hp : N ≤ p) (k : ℕ) :
    b (p+k) ≤ q^k * b p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, pow_succ', mul_assoc]
    exact (h _ (hp.trans (Nat.le_add_right p k))).trans (mul_le_mul_of_nonneg_left ih hq)

private theorem restorePrefix (b : ℕ → ℝ) (N : ℕ)
    (h : RealSeriesConverges (fun k => b (k+N))) : RealSeriesConverges b := by
  induction N with
  | zero => simpa using h
  | succ N ih =>
    apply ih
    apply real_series_converges_of_shift
    simpa only [Nat.add_right_comm _ 1 N, Nat.add_assoc] using h

private theorem geometricControl (b : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n)
    (N : ℕ) (q : ℝ) (hq : 0 ≤ q) (hlt : q < 1)
    (h : ∀ n ≥ N, b (n+1) ≤ q * b n) :
    RealSeriesConverges b ∧ ∀ j : ℕ, ∀ A : ℝ,
      RealSeriesHasSum (fun k => b (k+(N+j))) A →
      A ≤ q^j * b N / (1-q) ∧ A ≤ b (N+j) / (1-q) := by
  have hg := (realGeometricSeries q (by rwa [abs_of_nonneg hq])).1
  have bound (p : ℕ) (hp : N ≤ p) (k : ℕ) : b (k+p) ≤ b p * q^k := by
    rw [Nat.add_comm, mul_comm]
    exact iterateBound hq h hp k
  constructor
  · apply restorePrefix b N
    exact seriesComparison _ (fun k => q^k) (b N) (hb N)
      ⟨0, fun k _ => hb _⟩ ⟨0, fun k _ => pow_nonneg hq k⟩
      ⟨0, fun k _ => bound N le_rfl k⟩ ⟨_, hg⟩
  · intro j A hA
    have hu : A ≤ b (N+j) / (1-q) := by
      rw [div_eq_mul_inv]
      apply le_of_tendsto_of_tendsto' ((realSeriesHasSum_iff _ _).mp hA)
        ((realSeriesHasSum_iff _ _).mp (real_series_const_mul _ _ hg (b (N+j))))
      intro m
      exact Finset.sum_le_sum fun k _ => bound _ (Nat.le_add_right N j) k
    exact ⟨hu.trans (div_le_div_of_nonneg_right (iterateBound hq h le_rfl j)
      (sub_nonneg.mpr hlt.le)), hu⟩

theorem realGeometricRemainder :
  ∀ (a : ℕ → ℝ) (N : ℕ) (q : ℝ), 0 ≤ q → q < 1 →
    (∀ n ≥ N, |a (n+1)| ≤ q * |a n|) →
    RealSeriesAbsolutelyConverges a ∧ ∃ S : ℝ, RealSeriesHasSum a S ∧
      ∀ j : ℕ, |S - realPrefix a (N+j)| ≤ q^j * |a N| / (1-q) ∧
        |S - realPrefix a (N+j)| ≤ |a (N+j)| / (1-q) := by
  intro a N q hq hlt h
  obtain ⟨ha, control⟩ := geometricControl (fun n => |a n|)
    (fun _ => abs_nonneg _) N q hq hlt h
  obtain ⟨S, hS⟩ := realAbsoluteConvergence a ha
  refine ⟨ha, S, hS, ?_⟩
  intro j
  obtain ⟨A, hA, hrem⟩ := realAbsoluteRemainder a S ha hS (N+j)
  have hbounds := control j A hA
  exact ⟨hrem.trans hbounds.1, hrem.trans hbounds.2⟩

theorem realGeometricSharpness :
  ∀ q : ℝ, 0 ≤ q → q < 1 →
    ∃ (a : ℕ → ℝ) (S : ℝ), (∀ n : ℕ, |a (n+1)| ≤ q * |a n|) ∧
      RealSeriesHasSum a S ∧ |a 0| = 1 ∧
      |S - realPrefix a 0| = 1 / (1-q) := by
  intro q hq hlt
  have hg := (realGeometricSeries q (by simpa [abs_of_nonneg hq] using hlt)).1
  refine ⟨_, _, ?_, hg, by simp, ?_⟩
  · intro n
    simp [pow_succ', abs_mul, abs_of_nonneg hq]
  · have hp := sub_nonneg.mpr hlt.le
    simp [realPrefix, one_div,
      abs_of_nonneg hp]

theorem complexGeometricRemainder :
  ∀ (a : ℕ → ℂ) (N : ℕ) (q : ℝ), 0 ≤ q → q < 1 →
    (∀ n ≥ N, ‖a (n+1)‖ ≤ q * ‖a n‖) →
    ComplexSeriesAbsolutelyConverges a ∧ ∃ S : ℂ, ComplexSeriesHasSum a S ∧
      ∀ j : ℕ, ‖S - complexPrefix a (N+j)‖ ≤ q^j * ‖a N‖ / (1-q) ∧
        ‖S - complexPrefix a (N+j)‖ ≤ ‖a (N+j)‖ / (1-q) := by
  intro a N q hq hlt h
  obtain ⟨ha, control⟩ := geometricControl (fun n => ‖a n‖)
    (fun _ => norm_nonneg _) N q hq hlt h
  obtain ⟨S, hS⟩ := complexAbsoluteConvergence a ha
  refine ⟨ha, S, hS, ?_⟩
  intro j
  obtain ⟨A, hA, hrem⟩ := complexAbsoluteRemainder a S ha hS (N+j)
  have hbounds := control j A hA
  exact ⟨hrem.trans hbounds.1, hrem.trans hbounds.2⟩

theorem complexGeometricSharpness :
  ∀ q : ℝ, 0 ≤ q → q < 1 →
    ∃ (a : ℕ → ℂ) (S : ℂ), (∀ n : ℕ, ‖a (n+1)‖ ≤ q * ‖a n‖) ∧
      ComplexSeriesHasSum a S ∧ ‖a 0‖ = 1 ∧
      ‖S - complexPrefix a 0‖ = 1 / (1-q) := by
  intro q hq hlt
  have hg := (complexGeometricSeries (q : ℂ) (by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq] using hlt)).1
  refine ⟨_, _, ?_, hg, by simp, ?_⟩
  · intro n
    simp [pow_succ', norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq]
  · have hp := sub_nonneg.mpr hlt.le
    simp [complexPrefix, one_div, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp]

end FourVolumes.AN01
