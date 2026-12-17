import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.JointTaylor
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Polynomial
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FourierTests
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CombinationSums
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.Topology.Order.WithTop
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set
open scoped Topology BigOperators NNReal ENNReal

namespace ComplexShiftLimits.JointTaylor

open JointTaylorSpec ShiftSpec OscillationSpec

noncomputable section

/-- Extend a Fourier index by zero wherever the corresponding entry has no
lower Taylor coefficient at that degree. -/
private def padded {m : ℕ} {d : Fin m → Positive} (l : LowerIndex d → ℤ)
    (a : ℕ) (i : Fin m) : ℤ :=
  if h : a < (d i : ℕ) then l ⟨i, ⟨a, h⟩⟩ else 0

private def coefficient {m K : ℕ} {d : Fin m → Positive} (l : LowerIndex d → ℤ)
    (τ : ℕ → Fin m → ℝ) (N : ℕ → Positive) (j : ℕ) (a : Fin (K + 1)) : ℝ :=
  (∑ i, (padded l a.val i : ℝ) * τ j i) / ((N j : ℕ) : ℝ) ^ a.val

/-- The maximum norm of the vector supplied to CombinationSums diverges even
when several individual terms of the selected coefficient cancel. -/
private theorem coefficient_diverges {m K : ℕ} {d : Fin m → Positive}
    {N : ℕ → Positive} {τ : ℕ → Fin m → ℝ} {l : LowerIndex d → ℤ}
    (hd : ∀ i, (d i : ℕ) ≤ K + 1) (hs : IsSeparated (K + 1) d N τ)
    (hl : l ≠ 0) :
    Tendsto (fun j => ‖coefficient (K := K) l τ N j‖) atTop atTop := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, l a ≠ 0 := by
    by_contra! h
    exact hl (funext h)
  let A : Fin (K + 1) := ⟨a.2.val, a.2.isLt.trans_le (hd a.1)⟩
  have hpad : padded l A.val ≠ 0 := by
    intro h
    apply ha
    simpa [padded, A, a.2.isLt] using congrFun h a.1
  have hh := hs A.val A.isLt (padded l A.val) hpad
    (fun i hi => dite_eq_right (not_lt_of_ge hi))
  refine tendsto_atTop_mono (fun j => ?_) hh
  simpa only [coefficient, Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity :
    0 ≤ ((N j : ℕ) : ℝ) ^ A.val)] using norm_le_pi_norm (coefficient l τ N j) A

private theorem coefficient_polynomialBound {m K : ℕ} {d : Fin m → Positive}
    {N : ℕ → Positive} {τ : ℕ → Fin m → ℝ} (l : LowerIndex d → ℤ)
    {B : ℝ} (hB : 0 < B)
    (hτ : ∀ᶠ j in atTop, ∀ i, |τ j i| ≤ B * ((N j : ℕ) : ℝ) ^ (K + 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop,
      ‖coefficient (K := K) l τ N j‖ ≤ C * ((N j : ℕ) : ℝ) ^ ((K : ℝ) + 1) := by
  let C : ℝ := 1 + ∑ a : Fin (K + 1), ∑ i : Fin m, |(padded l a.val i : ℝ)| * B
  have hnon (a : Fin (K + 1)) :
      0 ≤ ∑ i : Fin m, |(padded l a.val i : ℝ)| * B :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) hB.le
  have hC : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun a _ => hnon a)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hτ] with j hj
  let x : ℝ := (N j : ℕ)
  have hx : 1 ≤ x := by
    change (1 : ℝ) ≤ ((N j : ℕ) : ℝ)
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (N j).property.ne')
  have hpow (a : ℕ) : 1 ≤ x ^ a := one_le_pow₀ hx
  change ‖coefficient l τ N j‖ ≤ C * x ^ ((K : ℝ) + 1)
  rw [← Nat.cast_succ, Real.rpow_natCast]
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hC.le (by positivity))).2
  intro a
  have hCa : (∑ i : Fin m, |(padded l a.val i : ℝ)| * B) ≤ C :=
    (Finset.single_le_sum (fun i _ => hnon i) (Finset.mem_univ a)).trans
      (le_add_of_nonneg_left zero_le_one)
  rw [coefficient, Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : 0 ≤ x ^ a.val)]
  calc
    _ ≤ |∑ i, (padded l a.val i : ℝ) * τ j i| :=
      div_le_self (abs_nonneg _) (hpow a.val)
    _ ≤ (∑ i : Fin m, |(padded l a.val i : ℝ)| * B) * x ^ (K + 1) := by
      refine (Finset.abs_sum_le_sum_abs ..).trans ?_
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => by
        rw [abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hj i) (abs_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right hCa (by positivity)

private theorem jointCoefficientCancellation {m K q : ℕ} {r : ℤ} {ε B : ℝ}
    {d : Fin m → Positive} {N : ℕ → Positive} {τ : ℕ → Fin m → ℝ}
    {l : LowerIndex d → ℤ}
    (hq : 0 < q) (hε : 0 < ε) (hB : 0 < B)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (hd : ∀ i, (d i : ℕ) ≤ K + 1) (hs : IsSeparated (K + 1) d N τ)
    (hτ : ∀ᶠ j in atTop, ∀ i, |τ j i| ≤ B * ((N j : ℕ) : ℝ) ^ (K + 1))
    (hl : l ≠ 0) :
    UniformCancellation q r (fun j => ((N j : ℕ) : ℝ))
      (fun j x => Specs.combinationPhaseValue K (coefficient l τ N j) (x / (N j : ℕ)))
      (fun j => Set.Icc (ε * (N j : ℕ)) (N j : ℕ)) := by
  obtain ⟨C, hC, hbound⟩ := coefficient_polynomialBound (K := K) l hB hτ
  exact combinationSumCancellation K q r ε C ((K : ℝ) + 1) _ _ hq hε hC
    (tendsto_natCast_atTop_atTop.comp hN) (coefficient_diverges hd hs hl) hbound

/-- Taylor coefficients in positive degrees, before converting them to phases. -/
private def positiveCoefficient (a : ℕ) (τ x : ℝ) : ℝ :=
  (-1 : ℝ) ^ (a - 1) * τ / ((a : ℝ) * x ^ a)

private theorem logTaylorBound (d : ℕ) {x : ℝ} (hx : |x| < 1) :
    |Real.log (1 + x) - ∑ a ∈ Finset.range d,
      (-1 : ℝ) ^ a * x ^ (a + 1) / (a + 1 : ℕ)| ≤
        |x| ^ (d + 1) / (1 - |x|) := by
  have hh := Real.abs_log_sub_add_sum_range_le (x := -x) (by simpa using hx) d
  rw [abs_neg, sub_neg_eq_add] at hh
  have he (a : ℕ) :
      (-x) ^ (a + 1) / (a + 1 : ℕ) =
        -((-1 : ℝ) ^ a * x ^ (a + 1) / (a + 1 : ℕ)) := by
    rw [neg_pow, pow_succ (-1 : ℝ)]
    ring
  push_cast at he
  simp_rw [he, Finset.sum_neg_distrib] at hh
  simpa only [neg_add_eq_sub, Nat.cast_add, Nat.cast_one] using hh

/-- A remainder bound holding for every starting point in a fixed bulk
interval and every row whose degree-d scale is bounded. -/
private theorem scaledLogTaylorBound (d : ℕ) {ε x N h τ C : ℝ}
    (hε : 0 < ε) (hN : 0 < N) (hx : ε * N ≤ x) (hh : 2 * |h| ≤ ε * N)
    (hC : 0 ≤ C) (hτ : |τ| ≤ C * N ^ d) :
    |τ * Real.log (x + h) -
      (τ * Real.log x + ∑ a ∈ Finset.range d,
        positiveCoefficient (a + 1) τ x * h ^ (a + 1))| ≤
      (2 * C * |h| ^ (d + 1) / ε ^ (d + 1)) / N := by
  have hxpos : 0 < x := (mul_pos hε hN).trans_le hx
  have hab : |h / x| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hxpos, div_le_iff₀ hxpos]
    linarith [hh.trans hx]
  have hhalf : 0 < 1 - |h / x| := by linarith
  have hnon : 0 < 1 + h / x := by
    linarith [(abs_le.mp hab).1]
  have hlog : Real.log (x + h) = Real.log x + Real.log (1 + h / x) := by
    conv_lhs => rw [show x + h = x * (1 + h / x) by field_simp]
    exact Real.log_mul hxpos.ne' hnon.ne'
  have he (a : ℕ) :
      positiveCoefficient (a + 1) τ x * h ^ (a + 1) =
        τ * ((-1 : ℝ) ^ a * (h / x) ^ (a + 1) / (a + 1 : ℕ)) := by
    rw [positiveCoefficient, Nat.add_sub_cancel, div_pow]
    have ha : (0 : ℝ) < ((a + 1 : ℕ) : ℝ) := by positivity
    push_cast at ha ⊢
    field_simp
  simp_rw [hlog, he, ← Finset.mul_sum, mul_add, add_sub_add_left_eq_sub, ← mul_sub, abs_mul]
  calc
    _ ≤ |τ| * (|h / x| ^ (d + 1) / (1 - |h / x|)) :=
      mul_le_mul_of_nonneg_left (logTaylorBound d (by linarith)) (abs_nonneg _)
    _ ≤ (C * N ^ d) * (|h / x| ^ (d + 1) * 2) := by
      gcongr
      rw [div_le_iff₀ hhalf]
      calc
        _ = |h / x| ^ (d + 1) * (2 * (1 / 2)) := by ring
        _ ≤ _ := by
          rw [mul_assoc]
          gcongr
          linarith
    _ ≤ (C * N ^ d) * ((|h| / (ε * N)) ^ (d + 1) * 2) := by
      rw [abs_div, abs_of_pos hxpos]
      gcongr
    _ = _ := by
      rw [div_pow, mul_pow, pow_succ N]
      field_simp


/-- The angle with its cutoff-dependent constant in degree zero removed. -/
private def relativeAngle (a : ℕ) (t x : ℝ) : ℝ :=
  if a = 0 then t * Real.log x else positiveCoefficient a t x

private theorem sum_padded {m K : ℕ} {d : Fin m → Positive}
    (hd : ∀ i, (d i : ℕ) ≤ K + 1) (l : LowerIndex d → ℤ)
    (f : Fin m → ℕ → ℝ) :
    (∑ a : LowerIndex d, (l a : ℝ) * f a.1 a.2.val) =
      ∑ a : Fin (K + 1), ∑ i, (padded l a.val i : ℝ) * f i a.val := by
  classical
  rw [Fintype.sum_sigma, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  let e : Fin (d i : ℕ) ↪ Fin (K + 1) :=
    ⟨fun a => ⟨a.val, a.isLt.trans_le (hd i)⟩, fun _ _ h => Fin.ext (congrArg (fun x : Fin (K + 1) => x.val) h)⟩
  let g : Fin (K + 1) → ℝ := fun a => (padded l a.val i : ℝ) * f i a.val
  have he (a : Fin (d i : ℕ)) : g (e a) = (l ⟨i, a⟩ : ℝ) * f i a.val := by
    change (padded l a.val i : ℝ) * f i a.val = _
    rw [padded, dite_eq_left a.isLt]
  simp_rw [← he]
  rw [← Finset.sum_map]
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro a _ ha
  have h : ¬ a.val < (d i : ℕ) := by
    intro h
    have hmem : a ∈ Finset.univ.map e :=
      Finset.mem_map.mpr ⟨⟨a.val, h⟩, Finset.mem_univ _, Fin.ext rfl⟩
    exact ha hmem
  simp [g, padded, h]

/-- The precise coefficient vector for a joint signed monomial in the lower
Taylor coefficients. The physical starting point here is `N * u`. -/
private theorem relativeAngle_sum {m K : ℕ} {d : Fin m → Positive}
    (hd : ∀ i, (d i : ℕ) ≤ K + 1) (l : LowerIndex d → ℤ)
    (τ : ℕ → Fin m → ℝ) (N : ℕ → Positive) (j : ℕ) (u : ℝ) :
    (∑ a : LowerIndex d, (l a : ℝ) *
      relativeAngle a.2.val (τ j a.1)
        (if a.2.val = 0 then u else (N j : ℕ) * u)) =
      Specs.combinationPhaseValue K (coefficient l τ N j) u := by
  unfold Specs.combinationPhaseValue
  rw [sum_padded hd l
    (fun i a => relativeAngle a (τ j i) (if a = 0 then u else (N j : ℕ) * u)),
    Fin.sum_univ_succ]
  congr 1
  · simp [coefficient, relativeAngle, Finset.sum_mul, mul_assoc]
  · apply Finset.sum_congr rfl
    intro a _
    simp only [Fin.val_succ, Nat.succ_ne_zero, ite_false, relativeAngle,
      positiveCoefficient, coefficient, Nat.add_sub_cancel, mul_pow]
    by_cases hu : u = 0
    · simp [hu]
    · have hN : (0 : ℝ) < (N j : ℕ) := by exact_mod_cast (N j).property
      have ha : (0 : ℝ) < ((a.val + 1 : ℕ) : ℝ) := by positivity
      rw [Finset.sum_div, Finset.mul_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      field_simp

/-- The nonzero integer characters integrate to zero under the angular
probability used in the polynomial model. -/
private theorem uniformAngle_integral (k : ℤ) (hk : k ≠ 0) :
    (∫ θ, ((Circle.exp θ ^ k : Circle) : ℂ)
      ∂(PolynomialSpec.uniformAngle : Measure ℝ)) = 0 := by
  change (∫ θ, ((Circle.exp θ ^ k : Circle) : ℂ)
    ∂((ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Ico 0 (2 * Real.pi)))) = 0
  rw [integral_smul_measure]
  suffices h : (∫ θ in Ico (0 : ℝ) (2 * Real.pi),
      ((Circle.exp θ ^ k : Circle) : ℂ)) = 0 by rw [h, smul_zero]
  rw [integral_Ico_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 2 * Real.pi by positivity)]
  have he (θ : ℝ) : ((Circle.exp θ ^ k : Circle) : ℂ) =
      Complex.exp (((k : ℂ) * Complex.I) * (θ : ℂ)) := by
    rw [← Circle.exp_intCast_mul, Circle.coe_exp, Complex.ofReal_mul, Complex.ofReal_intCast]
    ring_nf
  simp_rw [he]
  have hki : (k : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hk) Complex.I_ne_zero
  rw [integral_exp_mul_complex hki]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, div_eq_zero_iff,
    sub_eq_zero]
  left
  rw [show (k : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ) =
      (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

private theorem uniformAngles_integral {A : Type} [Fintype A] (l : A → ℤ) (hl : l ≠ 0) :
    (∫ θ : A → ℝ, ∏ a, ((Circle.exp (θ a) ^ l a : Circle) : ℂ)
      ∂Measure.pi (fun _ : A => (PolynomialSpec.uniformAngle : Measure ℝ))) = 0 := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, l a ≠ 0 := by
    by_contra! h
    exact hl (funext h)
  calc
    _ = ∏ i : A, ∫ θ, ((Circle.exp θ ^ l i : Circle) : ℂ)
        ∂(PolynomialSpec.uniformAngle : Measure ℝ) :=
      integral_fintype_prod_eq_prod
        (μ := fun _ : A => (PolynomialSpec.uniformAngle : Measure ℝ))
        (fun i θ => ((Circle.exp θ ^ l i : Circle) : ℂ))
    _ = 0 := Finset.prod_eq_zero (Finset.mem_univ a) (uniformAngle_integral _ ha)

private theorem polynomialScale_bound {m K : ℕ} {d : Fin m → Positive}
    {β : Fin m → ℝ} {N : ℕ → Positive} {τ : ℕ → Fin m → ℝ}
    (hd : ∀ i, (d i : ℕ) ≤ K + 1)
    (ht : ∀ i, PolynomialSpec.HasPolynomialScale (d i) (β i) N (fun j => τ j i)) :
    ∃ B : ℝ, 0 < B ∧
      ∀ᶠ j in atTop, ∀ i, |τ j i| ≤ B * ((N j : ℕ) : ℝ) ^ (K + 1) := by
  let B := 1 + ∑ i, |β i|
  have hB : 0 < B := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hC (i : Fin m) :
      ∀ᶠ j in atTop, |τ j i / ((N j : ℕ) : ℝ) ^ (d i : ℕ)| < |β i| + 1 :=
    (ht i).2.abs.eventually_lt_const (lt_add_one _)
  refine ⟨B, hB, ?_⟩
  filter_upwards [eventually_all.mpr hC] with j hj i
  let x : ℝ := (N j : ℕ)
  have hx : 1 ≤ x := by
    change (1 : ℝ) ≤ ((N j : ℕ) : ℝ)
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (N j).property.ne')
  have hp : 0 < x ^ (d i : ℕ) := pow_pos (zero_lt_one.trans_le hx) _
  have hh : |τ j i| / x ^ (d i : ℕ) < |β i| + 1 := by
    have hjc := hj i
    change |τ j i / x ^ (d i : ℕ)| < _ at hjc
    simpa only [abs_div, abs_of_pos hp] using hjc
  have hβ : |β i| + 1 ≤ B := by
    rw [add_comm]
    exact add_le_add_right (Finset.single_le_sum (fun k _ => abs_nonneg (β k))
      (Finset.mem_univ i)) _
  exact ((div_lt_iff₀ hp).mp hh).le.trans
    (mul_le_mul hβ (pow_le_pow_right₀ hx (hd i)) hp.le hB.le)

/-- Integer parameters of one residue class in the sampled position interval. -/
private def progressionIndices (q r : ℕ) (N : Positive) (a b : ℝ) : Finset ℤ :=
  (Finset.Icc (0 : ℤ) ((N : ℕ) : ℤ)).filter fun k =>
    let n : ℤ := (q : ℤ) * k + (r : ℤ)
    1 ≤ n ∧ n ≤ (N : ℕ) ∧ (n : ℝ) / (N : ℕ) ∈ Ioc a b

private theorem progressionIndices_admissible {q : ℕ} (_hq : 0 < q)
    (r : ℕ) (N : Positive) {ε a b : ℝ} (ha : ε ≤ a) :
    Admissible q (r : ℤ) (Icc (ε * (N : ℕ)) (N : ℕ)) (progressionIndices q r N a b) := by
  have hN : 0 < ((N : ℕ) : ℝ) := by exact_mod_cast N.property
  have hmono : Monotone fun k : ℤ => (q : ℤ) * k + (r : ℤ) := fun _ _ h =>
    add_le_add_left (mul_le_mul_of_nonneg_left h (Int.natCast_nonneg q)) _
  have hmonor : Monotone fun k : ℤ => ((((q : ℤ) * k + (r : ℤ) : ℤ) : ℝ) / (N : ℕ)) :=
    fun _ _ h => div_le_div_of_nonneg_right (Int.cast_mono (hmono h)) hN.le
  constructor
  · refine ⟨?_⟩
    intro x hx y hy z hz
    change x ∈ progressionIndices q r N a b at hx
    change y ∈ progressionIndices q r N a b at hy
    change z ∈ progressionIndices q r N a b
    simp only [progressionIndices, Finset.mem_filter, Finset.mem_Icc, mem_Ioc] at hx hy ⊢
    exact ⟨⟨hx.1.1.trans hz.1, hz.2.trans hy.1.2⟩,
      hx.2.1.trans (hmono hz.1), (hmono hz.2).trans hy.2.2.1,
      hx.2.2.2.1.trans_le (hmonor hz.1), (hmonor hz.2).trans hy.2.2.2.2⟩
  · intro k hk
    simp only [progressionIndices, Finset.mem_filter, Finset.mem_Icc, mem_Ioc] at hk
    have hl := (lt_div_iff₀ hN).mp (ha.trans_lt hk.2.2.2.1)
    have hu : (((q : ℤ) * k + (r : ℤ) : ℤ) : ℝ) ≤ (N : ℕ) := by
      exact_mod_cast hk.2.2.1
    simpa only [progression, Int.cast_add, Int.cast_mul, Int.cast_natCast, mem_Icc] using
      And.intro hl.le hu

private def sampledIndices (q : ℕ) (r : ZMod q) (N : Positive) (a b : ℝ) : Finset ℕ :=
  (Finset.Icc 1 (N : ℕ)).filter fun n =>
    (n : ZMod q) = r ∧ (n : ℝ) / (N : ℕ) ∈ Ioc a b

/-- A sum over the prefix restricted to one position interval and residue fiber
is exactly a sum over consecutive progression parameters. -/
private theorem sampledSum_progression {M : Type*} [AddCommMonoid M]
    (q : ℕ) [NeZero q] (r : ZMod q) (N : Positive) (a b : ℝ) (f : ℝ → M) :
    (∑ n ∈ sampledIndices q r N a b, f n) =
      ∑ k ∈ progressionIndices q r.val N a b, f (progression q (r.val : ℤ) k) := by
  classical
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hr : r.val < q := ZMod.val_lt r
  symm
  let n (k : ℤ) := ((q : ℤ) * k + (r.val : ℤ)).toNat
  have hn (k : ℤ) (hk : k ∈ progressionIndices q r.val N a b) :
      (n k : ℤ) = (q : ℤ) * k + (r.val : ℤ) := by
    rw [progressionIndices, Finset.mem_filter] at hk
    exact Int.toNat_of_nonneg (zero_le_one.trans hk.2.1)
  refine Finset.sum_bij (fun k _ => n k) ?_ ?_ ?_ ?_
  · intro k hk
    have he := hn k hk
    simp only [progressionIndices, Finset.mem_filter, Finset.mem_Icc] at hk
    simp only [sampledIndices, Finset.mem_filter, Finset.mem_Icc]
    have hm : ((n k : ℤ) : ZMod q) = r := by
      rw [he, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
        zero_add, Int.cast_natCast, ZMod.natCast_zmod_val]
    refine ⟨⟨by exact_mod_cast (he ▸ hk.2.1), by exact_mod_cast (he ▸ hk.2.2.1)⟩,
      by exact_mod_cast hm, ?_⟩
    have hreal : (n k : ℝ) = (((q : ℤ) * k + (r.val : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast he
    rw [hreal]
    exact hk.2.2.2
  · intro k hk k' hk' h
    have he : (q : ℤ) * k + (r.val : ℤ) = (q : ℤ) * k' + (r.val : ℤ) := by
      rw [← hn k hk, ← hn k' hk', h]
    exact mul_left_cancel₀ (by exact_mod_cast hq.ne') (add_right_cancel he)
  · intro t ht
    simp only [sampledIndices, Finset.mem_filter, Finset.mem_Icc] at ht
    have hmod : t % q = r.val := by
      have h := congrArg ZMod.val ht.2.1
      rwa [ZMod.val_natCast] at h
    have htdiv : q * (t / q) + r.val = t := by
      rw [add_comm, ← hmod, Nat.mod_add_div]
    have hte : (q : ℤ) * ((t / q : ℕ) : ℤ) + (r.val : ℤ) = (t : ℤ) := by
      exact_mod_cast htdiv
    refine ⟨(t / q : ℕ), ?_, ?_⟩
    · simp only [progressionIndices, Finset.mem_filter, Finset.mem_Icc, hte,
        Int.cast_natCast]
      exact ⟨⟨by positivity, by exact_mod_cast (Nat.div_le_self t q).trans ht.1.2⟩,
        by exact_mod_cast ht.1.1, by exact_mod_cast ht.1.2, ht.2.2⟩
    · change ((q : ℤ) * ((t / q : ℕ) : ℤ) + (r.val : ℤ)).toNat = t
      rw [hte, Int.toNat_natCast]
  · intro k hk
    congr 1
    have he := congrArg (fun x : ℤ => (x : ℝ)) (hn k hk)
    simpa [progression, eq_comm] using he

private def relativeAngles {m : ℕ} {d : Fin m → Positive}
    (N : Positive) (τ : Fin m → ℝ) (ρ : Fin m → Circle) (n : ℕ) (p : LowerIndex d) :
    Circle :=
  let u : ℝ := (n : ℝ) / (N : ℕ)
  (if p.2.val = 0 then ρ p.1 * Circle.exp (τ p.1 * Real.log (N : ℕ)) else 1) *
    Circle.exp (relativeAngle p.2.val (τ p.1) (if p.2.val = 0 then u else (N : ℕ) * u))

private def circleCharacter {A : Type*} [Fintype A] (l : A → ℤ) (z : A → Circle) : ℂ :=
  ∏ a, ((z a ^ l a : Circle) : ℂ)

private theorem circleCharacter_exp {A : Type*} [Fintype A] (l : A → ℤ) (θ : A → ℝ) :
    circleCharacter l (fun a => Circle.exp (θ a)) =
      Complex.exp (((∑ a, (l a : ℝ) * θ a : ℝ) : ℂ) * Complex.I) := by
  unfold circleCharacter
  simp_rw [← Circle.exp_intCast_mul, Circle.coe_exp, ← Complex.exp_sum]
  push_cast
  rw [Finset.sum_mul]

private theorem circleCharacter_relativeAngles {m K : ℕ} {d : Fin m → Positive}
    (hd : ∀ i, (d i : ℕ) ≤ K + 1) (l : LowerIndex d → ℤ)
    (τ : ℕ → Fin m → ℝ) (N : ℕ → Positive) (ρ : ℕ → Fin m → Circle)
    (j : ℕ) (n : ℕ) :
    circleCharacter l (relativeAngles (N j) (τ j) (ρ j) n) =
      circleCharacter l (fun p => if p.2.val = 0 then
        ρ j p.1 * Circle.exp (τ j p.1 * Real.log (N j : ℕ)) else 1) *
      Complex.exp ((Specs.combinationPhaseValue K (coefficient l τ N j)
        ((n : ℝ) / (N j : ℕ)) : ℂ) * Complex.I) := by
  calc
    _ = circleCharacter l (fun p => if p.2.val = 0 then
        ρ j p.1 * Circle.exp (τ j p.1 * Real.log (N j : ℕ)) else 1) *
        circleCharacter l (fun p =>
          Circle.exp (relativeAngle p.2.val (τ j p.1)
            (if p.2.val = 0 then (n : ℝ) / (N j : ℕ)
              else (N j : ℕ) * ((n : ℝ) / (N j : ℕ))))) := by
      simp only [circleCharacter, relativeAngles, mul_zpow, Circle.coe_mul, Finset.prod_mul_distrib]
    _ = _ := by
      rw [circleCharacter_exp, relativeAngle_sum hd]

private theorem bulk_characterSum_tendsto {m K q : ℕ} [NeZero q] {d : Fin m → Positive}
    {N : ℕ → Positive} {τ : ℕ → Fin m → ℝ} {β : Fin m → ℝ} {l : LowerIndex d → ℤ}
    (ρ : ℕ → Fin m → Circle) (r : ZMod q) {a b : ℝ} (ha : 0 < a)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) (hd : ∀ i, (d i : ℕ) ≤ K + 1)
    (hs : IsSeparated (K + 1) d N τ)
    (hτ : ∀ i, PolynomialSpec.HasPolynomialScale (d i) (β i) N (fun j => τ j i))
    (hl : l ≠ 0) :
    Tendsto (fun j =>
      (∑ n ∈ sampledIndices q r (N j) a b,
        circleCharacter l (relativeAngles (N j) (τ j) (ρ j) n)) /
        (((N j : ℕ) : ℂ))) atTop (𝓝 0) := by
  obtain ⟨B, hB, hbound⟩ := polynomialScale_bound hd hτ
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hh := jointCoefficientCancellation (q := q) (r := (r.val : ℤ)) hq ha hB hN hd hs hbound hl
  apply Metric.tendsto_atTop.mpr
  intro δ hδ
  refine eventually_atTop.mp ((hh δ hδ).mono (fun j hj => ?_))
  rw [dist_zero_right]
  simp_rw [circleCharacter_relativeAngles hd, ← Finset.mul_sum, norm_div, norm_mul]
  have hphase : ‖circleCharacter l (fun p => if p.2.val = 0 then
      ρ j p.1 * Circle.exp (τ j p.1 * Real.log (N j : ℕ)) else 1)‖ = 1 := by
    simp [circleCharacter, norm_prod]
  rw [hphase, one_mul, Complex.norm_natCast]
  rw [sampledSum_progression q r (N j) a b
    (fun x => Complex.exp ((Specs.combinationPhaseValue K
      (coefficient l τ N j) (x / (N j : ℕ)) : ℂ) * Complex.I))]
  exact hj _ (progressionIndices_admissible hq r.val (N j) le_rfl)

private theorem characterSum_tendsto {m K q : ℕ} [NeZero q] {d : Fin m → Positive}
    {N : ℕ → Positive} {τ : ℕ → Fin m → ℝ} {β : Fin m → ℝ} {l : LowerIndex d → ℤ}
    (ρ : ℕ → Fin m → Circle) (r : ZMod q) (a b : ℝ)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) (hd : ∀ i, (d i : ℕ) ≤ K + 1)
    (hs : IsSeparated (K + 1) d N τ)
    (hτ : ∀ i, PolynomialSpec.HasPolynomialScale (d i) (β i) N (fun j => τ j i))
    (hl : l ≠ 0) :
    Tendsto (fun j =>
      (∑ n ∈ sampledIndices q r (N j) a b,
        circleCharacter l (relativeAngles (N j) (τ j) (ρ j) n)) /
        (((N j : ℕ) : ℂ))) atTop (𝓝 0) := by
  classical
  apply Metric.tendsto_atTop.mpr
  intro δ hδ
  let ε := δ / 2
  have hε : 0 < ε := by positivity
  have hh := bulk_characterSum_tendsto ρ r (b := b)
    (lt_of_lt_of_le hε (le_max_right a ε)) hN hd hs hτ hl
  have hh' := Metric.tendsto_atTop.mp hh ε hε
  obtain ⟨J, hJ⟩ := hh'
  refine ⟨J, fun j hj => ?_⟩
  specialize hJ j hj
  rw [dist_zero_right] at hJ ⊢
  let s := sampledIndices q r (N j) (max a ε) b
  let t := sampledIndices q r (N j) a b
  let f := fun n : ℕ => circleCharacter l (relativeAngles (N j) (τ j) (ρ j) n)
  let x : ℝ := (N j : ℕ)
  have hx : 0 < x := by
    change 0 < ((N j : ℕ) : ℝ)
    exact_mod_cast (N j).property
  have hst : s ⊆ t := by
    intro n hn
    simp only [s, t, sampledIndices, Finset.mem_filter, mem_Ioc, max_lt_iff] at hn ⊢
    exact ⟨hn.1, hn.2.1, hn.2.2.1.1, hn.2.2.2⟩
  have hsmall : t \ s ⊆ Finset.Icc 1 ⌊ε * x⌋₊ := by
    intro n hn
    simp only [s, t, sampledIndices, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc,
      mem_Ioc, max_lt_iff] at hn
    simp only [Finset.mem_Icc]
    have hnle : (n : ℝ) / x ≤ ε := by
      by_contra! h
      exact hn.2 ⟨hn.1.1, hn.1.2.1, ⟨hn.1.2.2.1, h⟩, hn.1.2.2.2⟩
    exact ⟨hn.1.1.1, (Nat.le_floor_iff (mul_nonneg hε.le hx.le)).mpr
      ((div_le_iff₀ hx).mp hnle)⟩
  change ‖(∑ n ∈ t, f n) / _‖ < δ
  rw [← Finset.sum_sdiff hst (f := f), add_div]
  refine (norm_add_le _ _).trans_lt ?_
  have hmass : ‖(∑ n ∈ t \ s, f n) / ((N j : ℕ) : ℂ)‖ ≤ ε := by
    rw [norm_div, Complex.norm_natCast]
    change _ / x ≤ ε
    apply (div_le_iff₀ hx).mpr
    calc
      _ ≤ ∑ n ∈ t \ s, ‖f n‖ := norm_sum_le _ _
      _ = ((t \ s).card : ℝ) := by simp [f, circleCharacter, norm_prod]
      _ ≤ (⌊ε * x⌋₊ : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsmall).trans_eq (by simp [Nat.card_Icc])
      _ ≤ _ := Nat.floor_le (mul_nonneg hε.le hx.le)
  exact (add_lt_add_of_le_of_lt hmass hJ).trans_eq (by dsimp [ε]; ring)

private def rectangleMarginal {P A : Type} [MeasurableSpace P]
    (μ : ProbabilityMeasure (P × (A → Circle))) (S : Set P) :
    FiniteMeasure (A → Circle) :=
  ⟨Measure.map Prod.snd ((μ : Measure _).restrict (S ×ˢ univ)), by
    infer_instance⟩

private theorem rectangleMarginal_apply {P A : Type} [MeasurableSpace P]
    (μ : ProbabilityMeasure (P × (A → Circle))) (S : Set P)
    {T : Set (A → Circle)} (hT : MeasurableSet T) :
    rectangleMarginal μ S T = μ (S ×ˢ T) := by
  change (Measure.map Prod.snd ((μ : Measure _).restrict (S ×ˢ univ)) T).toNNReal =
    ((μ : Measure _) (S ×ˢ T)).toNNReal
  rw [Measure.map_apply measurable_snd hT, Measure.restrict_apply (measurable_snd hT)]
  congr 2
  ext x
  simp [and_comm]

private theorem circleCharacter_monomial {A : Type} [Fintype A] (H : Finset A) (a : A → ℤ) :
    ShiftLimits.MomentsSpec.circleMonomial H a =
      circleCharacter ((H : Set A).indicator a) := by
  classical
  funext z
  unfold ShiftLimits.MomentsSpec.circleMonomial circleCharacter
  rw [← Finset.prod_subset (Finset.subset_univ H)]
  · apply Finset.prod_congr rfl
    intro i hi
    simp [hi]
  · intro i _ hi
    simp [hi]

/-- Normalize the angle marginal over a base rectangle and use all its
Fourier moments. The zero-mass case only uses the bound from the base. -/
private theorem rectangle_tendsto {P A : Type} [MeasurableSpace P] [Fintype A]
    (μs : ℕ → ProbabilityMeasure (P × (A → Circle)))
    (ν : ProbabilityMeasure (A → Circle)) (S : Set P) (u : ℝ≥0)
    (hmass : Tendsto (fun j => μs j (S ×ˢ univ)) atTop (𝓝 u))
    (hmom : ∀ l : A → ℤ, Tendsto
      (fun j => ∫ z, circleCharacter l z ∂(rectangleMarginal (μs j) S : Measure _))
      atTop (𝓝 ((u : ℝ) • ∫ z, circleCharacter l z ∂(ν : Measure _))))
    {T : Set (A → Circle)} (hT : MeasurableSet T)
    (hb : (ν : Measure _) (frontier T) = 0) :
    Tendsto (fun j => μs j (S ×ˢ T)) atTop (𝓝 (u * ν T)) := by
  let M := fun j => rectangleMarginal (μs j) S
  have hM : Tendsto (fun j => (M j).mass) atTop (𝓝 u) := by
    simpa only [M, FiniteMeasure.mass, rectangleMarginal_apply _ _ MeasurableSet.univ]
      using hmass
  by_cases hu : u = 0
  · subst u
    simp only [zero_mul]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmass
      (fun _ => zero_le) (fun j => ProbabilityMeasure.apply_mono _ (prod_mono Subset.rfl (subset_univ _)))
  have hne : ∀ᶠ j in atTop, M j ≠ 0 := by
    filter_upwards [hM.eventually_ne hu] with j hj
    exact ((M j).mass_nonzero_iff).mp hj
  have hnorm : Tendsto (fun j => (M j).normalize) atTop (𝓝 ν) := by
    apply (FourierTests.torusLaw_weakConverges_iff_moments _ _).2
    intro H a
    let l : A → ℤ := (H : Set A).indicator a
    have hv : Tendsto (fun j => (((M j).mass : ℝ)⁻¹)) atTop (𝓝 ((u : ℝ)⁻¹)) :=
      (NNReal.continuous_coe.continuousAt.tendsto.comp hM).inv₀ (by exact_mod_cast hu)
    have h := hv.smul (hmom l)
    rw [smul_smul, inv_mul_cancel₀ (by exact_mod_cast hu : (u : ℝ) ≠ 0), one_smul] at h
    simp only [ShiftLimits.TorusTestsSpec.moment, circleCharacter_monomial]
    apply h.congr'
    filter_upwards [hne] with j hj
    rw [(M j).toMeasure_normalize_eq_of_nonzero hj, integral_smul_nnreal_measure]
    rw [NNReal.smul_def, NNReal.coe_inv]
  have htarget := hM.mul (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto hnorm
    (by simp [ProbabilityMeasure.coeFn_def, hb] : ν (frontier T) = 0))
  simpa only [← FiniteMeasure.self_eq_mass_mul_normalize, M, rectangleMarginal_apply _ _ hT] using htarget

open ResidueSpec ResidueSamplingSpec
open OrdinaryV89.ProfiniteInt (continuous_residue residue_compatible)

private def basePoint (N : Positive) (n : ℕ) : ProfiniteInt × ℝ :=
  ((n : ProfiniteInt), (n : ℝ) / (N : ℕ))

private def baseRectangle (q : ℕ) [NeZero q] (r : ZMod q) (a b : ℝ) :
    Set (ProfiniteInt × ℝ) :=
  {z | residue q z = r} ×ˢ Ioc a b

private theorem baseRectangle_measurable (q : ℕ) [NeZero q] (r : ZMod q) (a b : ℝ) :
    MeasurableSet (baseRectangle q r a b) :=
  ((continuous_residue q).measurable (measurableSet_singleton r)).prod measurableSet_Ioc

private theorem prefix_integral_restrict (N : Positive) (S : Set ℕ) [DecidablePred (· ∈ S)] (f : ℕ → ℂ) :
    (∫ n in S, f n ∂(uniformPrefix N : Measure ℕ)) =
      (∑ n ∈ (Finset.Icc 1 (N : ℕ)).filter (fun n => n ∈ S), f n) / ((N : ℕ) : ℂ) := by
  classical
  have hS : MeasurableSet S := Set.Countable.measurableSet (Set.to_countable _)
  have hI : MeasurableSet (Icc 1 (N : ℕ)) := measurableSet_Icc
  let F := (Finset.Icc 1 (N : ℕ)).filter (fun n => n ∈ S)
  have hF : (F : Set ℕ) = S ∩ Icc 1 (N : ℕ) := by
    ext n
    simp only [F, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, mem_inter_iff, mem_Icc]
    tauto
  change (∫ n, f n ∂(ProbabilityTheory.uniformOn (Icc 1 (N : ℕ))).restrict S) = _
  rw [ProbabilityTheory.uniformOn, ProbabilityTheory.cond, Measure.restrict_smul,
    Measure.restrict_restrict hS, ← hF, ← Finset.coe_Icc, Measure.count_apply_finset,
      Nat.card_Icc, Nat.add_sub_cancel, integral_smul_measure]
  have hf : IntegrableOn f (F : Set ℕ) Measure.count := by
    rw [← (F : Set ℕ).biUnion_of_singleton]
    simp [integrableOn_finset_iUnion]
  rw [setIntegral_finset F hf]
  simp only [Measure.count_singleton, ENNReal.toReal_one, measureReal_def, one_smul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.real_smul]
  push_cast
  ring

private def angleLaw {A : Type} [Fintype A] : ProbabilityMeasure (A → Circle) :=
  ProbabilityMeasure.map
    (⟨Measure.pi (fun _ : A => (PolynomialSpec.uniformAngle : Measure ℝ)), inferInstance⟩ :
      ProbabilityMeasure (A → ℝ)) (fun θ i => Circle.exp (θ i))

private theorem angleLaw_integral {A : Type} [Fintype A] (l : A → ℤ) (hl : l ≠ 0) :
    (∫ z, circleCharacter l z ∂(angleLaw : ProbabilityMeasure (A → Circle)).toMeasure) = 0 := by
  have h : Measurable (fun θ : A → ℝ => fun i => Circle.exp (θ i)) :=
    Measurable.of_eval fun i => Circle.exp.continuous.measurable.comp (measurable_pi_apply i)
  have htest : Measurable (circleCharacter l) := by
    apply Finset.measurable_prod
    intro i _
    exact (continuous_subtype_val.comp ((continuous_apply i).zpow (l i))).measurable
  let μ : ProbabilityMeasure (A → ℝ) :=
    ⟨Measure.pi (fun _ : A => (PolynomialSpec.uniformAngle : Measure ℝ)), inferInstance⟩
  change (∫ z, circleCharacter l z ∂(μ.map (fun θ i => Circle.exp (θ i))).toMeasure) = 0
  rw [ProbabilityMeasure.toMeasure_map, integral_map h.aemeasurable htest.aestronglyMeasurable]
  exact uniformAngles_integral l hl

private def lowerEmpirical {m : ℕ} {d : Fin m → Positive} (N : Positive)
    (τ : Fin m → ℝ) (ρ : Fin m → Circle) :
    ProbabilityMeasure ((ProfiniteInt × ℝ) × (LowerIndex d → Circle)) :=
  (uniformPrefix N).map fun n => (basePoint N n, relativeAngles N τ ρ n)

private theorem prefix_character_integral {m q : ℕ} [NeZero q] {d : Fin m → Positive}
    (N : Positive) (r : ZMod q) (a b : ℝ)
    (τ : Fin m → ℝ) (ρ : Fin m → Circle) (l : LowerIndex d → ℤ) :
    (∫ z, circleCharacter l z ∂(rectangleMarginal (lowerEmpirical (d := d) N τ ρ)
      (baseRectangle q r a b) : Measure _)) =
      (∑ n ∈ sampledIndices q r N a b,
        circleCharacter l (relativeAngles N τ ρ n)) / ((N : ℕ) : ℂ) := by
  classical
  let F := fun n => (basePoint N n, relativeAngles (d := d) N τ ρ n)
  let S := baseRectangle q r a b ×ˢ (univ : Set (LowerIndex d → Circle))
  have hF : Measurable F := measurable_of_countable _
  have hS : MeasurableSet S := (baseRectangle_measurable q r a b).prod MeasurableSet.univ
  have hχ : Measurable (circleCharacter l) := by
    apply Finset.measurable_prod
    intro i _
    exact (continuous_subtype_val.comp ((continuous_apply i).zpow (l i))).measurable
  change (∫ z, circleCharacter l z
      ∂Measure.map Prod.snd (((uniformPrefix N).map F : ProbabilityMeasure _).toMeasure.restrict S)) = _
  rw [ProbabilityMeasure.toMeasure_map, Measure.restrict_map hF hS,
    Measure.map_map measurable_snd hF, integral_map (measurable_snd.comp hF).aemeasurable
      hχ.aestronglyMeasurable, prefix_integral_restrict]
  congr 2
  ext n
  simp [F, S, basePoint, baseRectangle, sampledIndices]

open OrdinaryV89.ApResidueLawsSpec (Modulus)
open private fiber_subset_of_mem_nhds from
  MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApResidueLaws
open private fiber fiber_open from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling

private theorem baseRectangle_tendsto {q : ℕ} [NeZero q] (r : ZMod q) (a b : ℝ)
    (N : ℕ → Positive) (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) :
    Tendsto (fun j => residuePositionEmpirical (N j) (baseRectangle q r a b))
      atTop (𝓝 (residuePositionLaw (baseRectangle q r a b))) := by
  apply ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto
    (ResidueSampling.residuePosition N hN)
  apply ENNReal.coe_inj.mp
  simp only [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_zero]
  change residueHaar.prod positionMeasure (frontier (fiber q r ×ˢ Ioc a b)) = 0
  have hc : IsClopen (fiber q r) :=
    ⟨isClosed_singleton.preimage (continuous_residue q), fiber_open q r⟩
  let : IsProbabilityMeasure positionMeasure := ⟨by simp [positionMeasure]⟩
  rw [frontier_prod_eq, hc.frontier_eq, empty_prod, union_empty, Measure.prod_prod]
  have hn : positionMeasure (frontier (Ioc a b)) = 0 := by
    by_cases hab : a < b
    · rw [frontier_Ioc hab]
      have hn (x : ℝ) : positionMeasure {x} = 0 := by
        change (volume.restrict (Icc (0 : ℝ) 1)) {x} = 0
        exact measure_singleton _
      exact measure_union_null (hn a) (hn b)
    · simp [Ioc_eq_empty_of_le (not_lt.mp hab)]
  rw [hn, mul_zero]

private theorem residue_lcm_eq {q q' : Modulus} {z w : ProfiniteInt}
    (h : residue q.val z = residue q.val w) (h' : residue q'.val z = residue q'.val w) :
    let m := q.val.lcm q'.val
    letI : NeZero m := ⟨Nat.lcm_ne_zero q.property q'.property⟩
    residue m z = residue m w := by
  dsimp
  let m := q.val.lcm q'.val
  let : NeZero m := ⟨Nat.lcm_ne_zero q.property q'.property⟩
  change residue m z = residue m w
  let i := (residue m z).val
  let j := (residue m w).val
  have hmod (k : ℕ) [NeZero k] (hk : k ∣ m) (hh : residue k z = residue k w) :
      i ≡ j [MOD k] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    change ((residue m z).val : ZMod k) = ((residue m w).val : ZMod k)
    rw [← map_natCast (ZMod.castHom hk (ZMod k)), ZMod.natCast_zmod_val, residue_compatible,
      ← map_natCast (ZMod.castHom hk (ZMod k)), ZMod.natCast_zmod_val, residue_compatible, hh]
  have hh := Nat.mod_lcm (hmod q.val (Nat.dvd_lcm_left _ _) h)
    (hmod q'.val (Nat.dvd_lcm_right _ _) h')
  have hm : i ≡ j [MOD m] := hh
  simpa only [i, j, ZMod.natCast_zmod_val] using (ZMod.natCast_eq_natCast_iff i j m).2 hm

private theorem baseRectangle_inter {q q' : Modulus} (r : ZMod q.val) (r' : ZMod q'.val)
    (a b a' b' : ℝ) (z : ProfiniteInt)
    (hz : residue q.val z = r) (hz' : residue q'.val z = r') :
    ∃ (m : Modulus) (v : ZMod m.val),
      baseRectangle q.val r a b ∩ baseRectangle q'.val r' a' b' =
        baseRectangle m.val v (max a a') (min b b') := by
  let m : Modulus := ⟨q.val.lcm q'.val, Nat.lcm_ne_zero q.property q'.property⟩
  let : NeZero m.val := ⟨m.property⟩
  refine ⟨m, residue m.val z, ?_⟩
  ext x
  simp only [baseRectangle, mem_inter_iff, mem_prod, mem_ofPred_eq, mem_Ioc, max_lt_iff, le_min_iff]
  constructor
  · rintro ⟨⟨h, hx⟩, ⟨h', hx'⟩⟩
    exact ⟨residue_lcm_eq (h.trans hz.symm) (h'.trans hz'.symm),
      ⟨hx.1, hx'.1⟩, ⟨hx.2, hx'.2⟩⟩
  · rintro ⟨h, ⟨ha, ha'⟩, ⟨hb, hb'⟩⟩
    have hl (k : ℕ) [NeZero k] (hk : k ∣ m.val) : residue k x.1 = residue k z := by
      rw [← residue_compatible _ _ hk x.1, h, residue_compatible]
    exact ⟨⟨(hl _ (Nat.dvd_lcm_left _ _)).trans hz, ha, hb⟩,
      ⟨(hl _ (Nat.dvd_lcm_right _ _)).trans hz', ha', hb'⟩⟩

private theorem baseRectangle_basis {x : ProfiniteInt × ℝ} {W : Set (ProfiniteInt × ℝ)}
    (hW : W ∈ 𝓝 x) :
    ∃ (q : Modulus) (r : ZMod q.val) (a b : ℝ),
      baseRectangle q.val r a b ∈ 𝓝 x ∧ baseRectangle q.val r a b ⊆ W := by
  obtain ⟨V, hV, U, hU, hVU⟩ := mem_nhds_prod_iff.mp hW
  obtain ⟨q, hq⟩ := fiber_subset_of_mem_nhds hV
  obtain ⟨a, u, ⟨ha, hu⟩, hau⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
  obtain ⟨b, hxb, hbu⟩ := exists_between hu
  refine ⟨q, residue q.val x.1, a, b, ?_, ?_⟩
  · rw [nhds_prod_eq]
    exact Filter.prod_mem_prod ((fiber_open _ _).mem_nhds rfl) (Ioc_mem_nhds ha hxb)
  · exact (prod_mono hq (fun x hx => hau ⟨hx.1, hx.2.trans_lt hbu⟩)).trans hVU

private theorem lowerEmpirical_base {m : ℕ} {d : Fin m → Positive}
    (N : Positive) (τ : Fin m → ℝ) (ρ : Fin m → Circle)
    (S : Set (ProfiniteInt × ℝ)) (hS : MeasurableSet S) :
    lowerEmpirical (d := d) N τ ρ (S ×ˢ univ) = residuePositionEmpirical N S := by
  simp only [ProbabilityMeasure.coeFn_def, lowerEmpirical, residuePositionEmpirical, ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_apply (measurable_of_countable _) (hS.prod MeasurableSet.univ),
    Measure.map_apply (measurable_of_countable _) hS]
  congr 2
  ext n
  simp [basePoint]

private theorem circleCharacter_zero {A : Type*} [Fintype A] :
    circleCharacter (0 : A → ℤ) = fun _ => 1 := by
  funext z
  simp [circleCharacter]

/-- Joint weak convergence of all lower coefficients modulo a full turn,
retaining the actual residue and the rescaled starting point. -/
private theorem lowerEmpirical_tendsto {m K : ℕ} {d : Fin m → Positive}
    {N : ℕ → Positive} {τ : ℕ → Fin m → ℝ} {β : Fin m → ℝ}
    (ρ : ℕ → Fin m → Circle)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) (hd : ∀ i, (d i : ℕ) ≤ K + 1)
    (hs : IsSeparated (K + 1) d N τ)
    (hτ : ∀ i, PolynomialSpec.HasPolynomialScale (d i) (β i) N (fun j => τ j i)) :
    Tendsto (fun j => lowerEmpirical (d := d) (N j) (τ j) (ρ j)) atTop
      (𝓝 (residuePositionLaw.prod angleLaw)) := by
  classical
  let A := LowerIndex d
  let ν : ProbabilityMeasure (A → Circle) := angleLaw
  let S : Set (Set ((ProfiniteInt × ℝ) × (A → Circle))) :=
    {D | ∃ (q : Modulus) (r : ZMod q.val) (a b : ℝ) (T : Set (A → Circle)),
      IsOpen T ∧ (ν : Measure _) (frontier T) = 0 ∧ D = baseRectangle q.val r a b ×ˢ T}
  have hπ : IsPiSystem S := by
    rintro _ ⟨q, r, a, b, T, ho, hT, rfl⟩ _ ⟨q', r', a', b', T', ho', hT', rfl⟩
      ⟨⟨x, z⟩, hz, hz'⟩
    obtain ⟨m, v, hv⟩ := baseRectangle_inter r r' a b a' b' x.1 hz.1.1 hz'.1.1
    exact ⟨m, v, max a a', min b b', T ∩ T', ho.inter ho', null_frontier_inter hT hT',
      prod_inter_prod.trans (congrArg (· ×ˢ (T ∩ T')) hv)⟩
  apply hπ.tendsto_probabilityMeasure_of_tendsto_of_mem
  · rintro _ ⟨q, r, a, b, T, ho, _, rfl⟩
    exact (baseRectangle_measurable q.val r a b).prod ho.measurableSet
  · rintro U hU ⟨x, z⟩ hxz
    obtain ⟨V, hV, W, hW, hVW⟩ := mem_nhds_prod_iff.mp (hU.mem_nhds hxz)
    obtain ⟨q, r, a, b, hR, hRV⟩ := baseRectangle_basis hV
    obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.mp hW
    obtain ⟨δ, hδ, hbdry⟩ := exists_null_frontier_thickening (ν : Measure _) {z} hε
    rw [Metric.thickening_singleton] at hbdry
    refine ⟨_, ⟨q, r, a, b, Metric.ball z δ, Metric.isOpen_ball, hbdry, rfl⟩, ?_, ?_⟩
    · rw [nhds_prod_eq]
      exact Filter.prod_mem_prod hR (Metric.ball_mem_nhds z hδ.1)
    · exact (prod_mono hRV ((Metric.ball_subset_ball hδ.2.le).trans hεW)).trans hVW
  · rintro _ ⟨q, r, a, b, T, ho, hT, rfl⟩
    let R := baseRectangle q.val r a b
    let μ := fun j => lowerEmpirical (d := d) (N j) (τ j) (ρ j)
    have hmass : Tendsto (fun j => μ j (R ×ˢ univ)) atTop (𝓝 (residuePositionLaw R)) := by
      simpa only [μ, lowerEmpirical_base _ _ _ R (baseRectangle_measurable _ _ _ _)] using
        baseRectangle_tendsto r a b N hN
    rw [ProbabilityMeasure.prod_prod]
    apply rectangle_tendsto μ ν R (residuePositionLaw R) hmass _ ho.measurableSet hT
    intro l
    by_cases hl : l = 0
    · subst l
      simp only [circleCharacter_zero, integral_const, probReal_univ, one_smul]
      have hh := NNReal.continuous_coe.continuousAt.tendsto.comp hmass
      have hMass (j : ℕ) :
          (rectangleMarginal (μ j) R).toMeasure.real univ = μ j (R ×ˢ univ) := by
        rw [FiniteMeasure.measureReal_eq_coe_coeFn, rectangleMarginal_apply _ _ MeasurableSet.univ]
      simpa only [hMass, Complex.real_smul, mul_one, Function.comp_def] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp hh
    · rw [show (∫ z, circleCharacter l z ∂(ν : Measure _)) = 0 from angleLaw_integral l hl, smul_zero]
      simpa only [μ, R, prefix_character_integral] using
        characterSum_tendsto ρ r a b hN hd hs hτ hl

private def polynomialOnCircle (d : Positive) (z : Fin (d : ℕ) → Circle) (h : ℤ) : Circle :=
  ∏ a, z a ^ (h ^ a.val)

private theorem polynomialOnCircle_exp (d : Positive) (θ : Fin (d : ℕ) → ℝ) (h : ℤ) :
    polynomialOnCircle d (fun a => Circle.exp (θ a)) h =
      Circle.exp (∑ a, θ a * (h : ℝ) ^ a.val) := by
  apply Subtype.ext
  change Circle.coeHom (polynomialOnCircle d (fun a => Circle.exp (θ a)) h) = _
  rw [polynomialOnCircle, map_prod]
  change circleCharacter (fun a : Fin (d : ℕ) => h ^ a.val) (fun a => Circle.exp (θ a)) = _
  rw [circleCharacter_exp, Circle.coe_exp]
  apply congrArg (fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I))
  apply Finset.sum_congr rfl
  intro a _
  push_cast
  exact mul_comm _ _

private def taylorRemainder (d : Positive) (t x : ℝ) (h : ℤ) : ℝ :=
  t * Real.log (x + h) -
    (t * Real.log x + ∑ a ∈ Finset.range (d : ℕ),
      positiveCoefficient (a + 1) t x * (h : ℝ) ^ (a + 1))

private theorem lowerProduct_at_nat {m : ℕ} {d : Fin m → Positive}
    (N : Positive) (τ : Fin m → ℝ) (ρ : Fin m → Circle)
    (i : Fin m) {n : ℕ} (hn : 0 < n) (h : ℤ) :
    polynomialOnCircle (d i) (fun a => relativeAngles N τ ρ n ⟨i, a⟩) h =
      ρ i * Circle.exp (τ i * Real.log n +
        ∑ a ∈ Finset.range ((d i : ℕ) - 1),
          positiveCoefficient (a + 1) (τ i) n * (h : ℝ) ^ (a + 1)) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hN : 0 < ((N : ℕ) : ℝ) := by exact_mod_cast N.property
  have hlog : Real.log (N : ℕ) + Real.log ((n : ℝ) / (N : ℕ)) = Real.log n := by
    rw [Real.log_div hn'.ne' hN.ne']; ring
  have hmul : ((N : ℕ) : ℝ) * ((n : ℝ) / (N : ℕ)) = (n : ℝ) := by field_simp
  unfold polynomialOnCircle
  have hD : (d i : ℕ) = ((d i : ℕ) - 1) + 1 := (Nat.sub_add_cancel (d i).property).symm
  -- Use the first degree separately, then evaluate the remaining finite product.
  let D := (d i : ℕ)
  let z (a : ℕ) : Circle :=
    if a = 0 then ρ i * Circle.exp (τ i * Real.log n)
    else Circle.exp (positiveCoefficient a (τ i) n)
  have hz (a : Fin D) : relativeAngles N τ ρ n ⟨i, a⟩ = z a.val := by
    by_cases ha : a.val = 0
    · simp only [relativeAngles, relativeAngle, z, ha, ite_true, mul_assoc,
        ← Circle.exp_add, ← mul_add, hlog]
    · simp [relativeAngles, relativeAngle, z, ha, hmul]
  simp_rw [hz]
  rw [Fin.prod_univ_eq_prod_range (fun a => z a ^ (h ^ a))]
  change (∏ a ∈ Finset.range D, z a ^ (h ^ a)) = _
  rw [show D = D - 1 + 1 from hD, Finset.prod_range_succ']
  have hθ (a : ℕ) :
      z (a + 1) ^ (h ^ (a + 1)) =
        Circle.exp (positiveCoefficient (a + 1) (τ i) n * (h : ℝ) ^ (a + 1)) := by
    dsimp only [z]
    rw [ite_eq_right (Nat.succ_ne_zero _), ← Circle.exp_intCast_mul]
    push_cast
    rw [mul_comm]
  simp_rw [hθ, pow_zero, zpow_one, z, ite_true]
  have hsum (f : ℕ → ℝ) (k : ℕ) :
      (∏ a ∈ Finset.range k, Circle.exp (f a)) = Circle.exp (∑ a ∈ Finset.range k, f a) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.prod_range_succ, Finset.sum_range_succ, ih, Circle.exp_add]
  rw [hsum]
  rw [Circle.exp_add]
  ac_rfl

private theorem leadingCoefficient_at_nat {d : Positive} {N : Positive} {n : ℕ}
    (t : ℝ) :
    PolynomialSpec.leadingPhaseCoefficient d (t / ((N : ℕ) : ℝ) ^ (d : ℕ))
      ((n : ℝ) / (N : ℕ)) = positiveCoefficient (d : ℕ) t n := by
  have hN : 0 < ((N : ℕ) : ℝ) := by exact_mod_cast N.property
  by_cases hn : n = 0
  · subst n
    have hd : (d : ℕ) ≠ 0 := d.property.ne'
    simp [PolynomialSpec.leadingPhaseCoefficient, positiveCoefficient, zero_pow hd]
  · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have hd : ((d : ℕ) : ℝ) ≠ 0 := by exact_mod_cast d.property.ne'
    unfold PolynomialSpec.leadingPhaseCoefficient positiveCoefficient
    rw [div_pow]
    field_simp

private def atInfinity {E : Type*} (f : ℕ → E) (v : E) : WithTop ℕ → E :=
  WithTop.recTopCoe v f

@[simp] private theorem atInfinity_coe {E : Type*} (f : ℕ → E) (v : E) (j : ℕ) :
    atInfinity f v (j : WithTop ℕ) = f j := rfl

private theorem eventually_atInfinity {E : Type*} {p : E → Prop} {f : ℕ → E} {v : E}
    (ht : p v) (hf : ∀ᶠ j in atTop, p (f j)) :
    ∀ᶠ j : WithTop ℕ in 𝓝 ⊤, p (atInfinity f v j) := by
  obtain ⟨J, hJ⟩ := eventually_atTop.mp hf
  filter_upwards [isOpen_Ioi.mem_nhds (WithTop.coe_lt_top J)] with j hj
  induction j using WithTop.recTopCoe with
  | top => exact ht
  | coe j =>
    exact hJ j (WithTop.coe_lt_coe.mp hj).le

private theorem continuousAt_atInfinity {E : Type*} [TopologicalSpace E] {f : ℕ → E} {v : E}
    (h : Tendsto f atTop (𝓝 v)) : ContinuousAt (atInfinity f v) ⊤ := by
  apply tendsto_def.mpr
  intro s hs
  exact eventually_atInfinity (mem_of_mem_nhds hs) (h hs)

private def offset (N : ℕ → Positive) (h : ℤ) : WithTop ℕ → ℝ :=
  atInfinity (fun j => (h : ℝ) / (N j : ℕ)) 0

private theorem continuousAt_offset (N : ℕ → Positive)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) (h : ℤ) :
    ContinuousAt (offset N h) ⊤ := by
  apply continuousAt_atInfinity
  have H := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN :
    Tendsto (fun j => ((N j : ℕ) : ℝ)) atTop atTop)
  simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using H.const_mul (h : ℝ)

private def remainderAt (d : Positive) (N : ℕ → Positive) (τ : ℕ → ℝ) (h : ℤ) :
    WithTop ℕ → ℝ → ℝ :=
  atInfinity (fun j u => taylorRemainder d (τ j) ((N j : ℕ) * u) h) (fun _ => 0)

private theorem continuousAt_remainderAt (d : Positive) (N : ℕ → Positive) (τ : ℕ → ℝ)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) {β u : ℝ} (hu : 0 < u)
    (hτ : Tendsto (fun j => τ j / ((N j : ℕ) : ℝ) ^ (d : ℕ)) atTop (𝓝 β))
    (h : ℤ) :
    ContinuousAt (fun x : WithTop ℕ × ℝ => remainderAt d N τ h x.1 x.2) (⊤, u) := by
  let ε := u / 2
  let C := |β| + 1
  have hε : 0 < ε := by positivity
  have hC : 0 ≤ C := by positivity
  have hNr : Tendsto (fun j => ((N j : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  have hlarge : ∀ᶠ j in atTop, 2 * |(h : ℝ)| ≤ ε * (N j : ℕ) :=
    (hNr.const_mul_atTop hε).eventually_ge_atTop _
  have hτC : ∀ᶠ j in atTop, |τ j| ≤ C * ((N j : ℕ) : ℝ) ^ (d : ℕ) := by
    filter_upwards [hτ.abs.eventually_lt_const (lt_add_one |β|)] with j hj
    have hp : 0 < ((N j : ℕ) : ℝ) ^ (d : ℕ) :=
      pow_pos (by exact_mod_cast (N j).property) _
    rw [abs_div, abs_of_pos hp] at hj
    exact ((div_lt_iff₀ hp).mp hj).le
  change Tendsto _ (𝓝 (⊤, u)) (𝓝 0)
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  let B := 2 * C * |(h : ℝ)| ^ ((d : ℕ) + 1) / ε ^ ((d : ℕ) + 1)
  have hB : Tendsto (fun j => B / (N j : ℕ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, Function.comp_def, mul_zero] using
      (tendsto_inv_atTop_zero.comp hNr).const_mul B
  have hbulk : ∀ᶠ j in atTop, ∀ v ≥ ε, |taylorRemainder d (τ j) ((N j : ℕ) * v) h| < δ := by
    filter_upwards [hlarge, hτC, hB.eventually_lt_const hδ] with j hj hjC hjB v hv
    have hpos : (0 : ℝ) < (N j : ℕ) := by exact_mod_cast (N j).property
    apply lt_of_le_of_lt _ hjB
    exact scaledLogTaylorBound d.val hε hpos
      (by rw [mul_comm ε]; gcongr) hj hC hjC
  rw [nhds_prod_eq]
  filter_upwards [Filter.prod_mem_prod (eventually_atInfinity
      (p := fun f : ℝ → ℝ => ∀ v ≥ ε, |f v| < δ)
      (v := fun _ => 0) (by simp [hδ]) hbulk)
      (Ici_mem_nhds (show ε < u by dsimp [ε]; linarith))] with x hx
  simpa only [dist_zero_right, Real.norm_eq_abs, remainderAt] using hx.1 x.2 hx.2

local instance : MeasurableSpace (WithTop ℕ) := borel _
local instance : BorelSpace (WithTop ℕ) := ⟨rfl⟩

private abbrev LowerInput {m : ℕ} (d : Fin m → Positive) :=
  (ProfiniteInt × ℝ) × (LowerIndex d → Circle)

private def evaluate {b m : ℕ} (N : ℕ → Positive) (d : Fin m → Positive)
    (β : Fin m → ℝ) (τ : ℕ → Fin m → ℝ) (t : Fin b → ℝ)
    (c : ℕ → Fin b → Circle) (η : Fin b → Circle)
    (x : WithTop ℕ × LowerInput d) : ProfiniteInt × ℝ × Path (Fin b ⊕ Fin m → Circle) :=
  let j := x.1
  let u := x.2.1.2
  (x.2.1.1, u, fun h i =>
    if j ≠ ⊤ ∧ u + offset N h j ≤ 0 then 1 else
      Sum.elim
        (fun k => atInfinity (fun j => c j k * twist (t k) (N j : ℕ)) (η k) j *
          Circle.exp (t k * Real.log (u + offset N h j)))
        (fun k => polynomialOnCircle (d k) (fun a => x.2.2 ⟨k, a⟩) h *
          Circle.exp (PolynomialSpec.leadingPhaseCoefficient (d k)
            (atInfinity (fun j => τ j k / ((N j : ℕ) : ℝ) ^ (d k : ℕ)) (β k) j) u *
              (h : ℝ) ^ (d k : ℕ) + remainderAt (d k) N (fun j => τ j k) h j u)) i)

private theorem continuousAt_evaluate {b m : ℕ} (N : ℕ → Positive) (d : Fin m → Positive)
    (β : Fin m → ℝ) (τ : ℕ → Fin m → ℝ) (t : Fin b → ℝ)
    (c : ℕ → Fin b → Circle) (η : Fin b → Circle)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (ht : ∀ k, PolynomialSpec.HasPolynomialScale (d k) (β k) N (fun j => τ j k))
    (hc : ∀ k, Tendsto (fun j => c j k * twist (t k) (N j : ℕ)) atTop (𝓝 (η k)))
    (y : LowerInput d) (hu : 0 < y.1.2) :
    ContinuousAt (evaluate N d β τ t c η) (⊤, y) := by
  refine continuousAt_snd.fst.fst.prodMk (continuousAt_snd.fst.snd.prodMk ?_)
  rw [continuousAt_pi]
  intro h
  rw [continuousAt_pi]
  intro i
  let x : WithTop ℕ × LowerInput d := (⊤, y)
  have hJ : ContinuousAt (fun z : WithTop ℕ × LowerInput d => z.1) x := continuousAt_fst
  have hU : ContinuousAt (fun z : WithTop ℕ × LowerInput d => z.2.1.2) x :=
    continuousAt_snd.fst.snd
  have hOff : ContinuousAt (fun z : WithTop ℕ × LowerInput d => z.2.1.2 + offset N h z.1) x :=
    hU.add ((continuousAt_offset N hN h).comp_of_eq hJ rfl)
  have hPos : ∀ᶠ z in 𝓝 x, 0 < z.2.1.2 + offset N h z.1 := by
    exact hOff.eventually (lt_mem_nhds (by simpa [x, offset, atInfinity] using hu))
  have hchange :
      (fun z : WithTop ℕ × LowerInput d => (evaluate N d β τ t c η z).2.2 h i) =ᶠ[𝓝 x]
        (fun z => Sum.elim
          (fun k => atInfinity (fun j => c j k * twist (t k) (N j : ℕ)) (η k) z.1 *
            Circle.exp (t k * Real.log (z.2.1.2 + offset N h z.1)))
          (fun k => polynomialOnCircle (d k) (fun a => z.2.2 ⟨k, a⟩) h *
            Circle.exp (PolynomialSpec.leadingPhaseCoefficient (d k)
              (atInfinity (fun j => τ j k / ((N j : ℕ) : ℝ) ^ (d k : ℕ)) (β k) z.1) z.2.1.2 *
                (h : ℝ) ^ (d k : ℕ) + remainderAt (d k) N (fun j => τ j k) h z.1 z.2.1.2)) i) := by
    filter_upwards [hPos] with z hz
    simp [evaluate, not_le.mpr hz]
  apply ContinuousAt.congr _ hchange.symm
  cases i with
  | inl k =>
    apply ((continuousAt_atInfinity (hc k)).comp_of_eq hJ rfl).mul
    apply Circle.exp.continuous.continuousAt.comp
    exact continuousAt_const.mul ((Real.continuousAt_log
      (by simpa [x, offset, atInfinity] using hu.ne')).comp hOff)
  | inr k =>
    apply ContinuousAt.mul
    · unfold polynomialOnCircle
      exact (continuous_finsetProd _ fun a _ =>
        ((continuous_apply (⟨k, a⟩ : LowerIndex d)).comp continuous_snd.snd).zpow (h ^ a.val)).continuousAt
    · apply Circle.exp.continuous.continuousAt.comp
      apply ContinuousAt.add
      · refine (ContinuousAt.div (continuousAt_const.mul
          ((continuousAt_atInfinity (ht k).2).comp_of_eq hJ rfl))
          (continuousAt_const.mul (hU.pow _)) ?_).mul continuousAt_const
        have hk : ((d k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (d k).property.ne'
        exact mul_ne_zero hk (pow_ne_zero _ hu.ne')
      · exact (continuousAt_remainderAt (d k) N (fun j => τ j k) hN hu (ht k).2 h).comp_of_eq
          (hJ.prodMk hU) rfl

private theorem measurable_evaluate {b m : ℕ} (N : ℕ → Positive) (d : Fin m → Positive)
    (β : Fin m → ℝ) (τ : ℕ → Fin m → ℝ) (t : Fin b → ℝ)
    (c : ℕ → Fin b → Circle) (η : Fin b → Circle) :
    Measurable (evaluate N d β τ t c η) := by
  apply measurable_from_prod_countable_right
  intro j
  refine measurable_fst.fst.prodMk (measurable_fst.snd.prodMk ?_)
  apply Measurable.of_eval
  intro h
  apply Measurable.of_eval
  intro i
  have hU : Measurable (fun z : LowerInput d => z.1.2) := measurable_fst.snd
  have hrem (k : Fin m) : Measurable (remainderAt (d k) N (fun j => τ j k) h j) := by
    induction j using WithTop.recTopCoe with
    | top => exact measurable_const
    | coe j =>
      simp only [remainderAt, atInfinity, WithTop.recTopCoe_coe, taylorRemainder, positiveCoefficient]
      fun_prop
  change Measurable (fun z : LowerInput d => if j ≠ ⊤ ∧ z.1.2 + offset N h j ≤ 0
    then 1 else _)
  have hj : MeasurableSet {z : LowerInput d | j ≠ ⊤} := by
    by_cases he : j = ⊤ <;> simp [he]
  refine Measurable.ite (hj.inter
    (measurableSet_le (hU.add_const _) measurable_const)) measurable_const ?_
  cases i <;> simp only [Sum.elim_inl, Sum.elim_inr]
  case inl k =>
    exact measurable_const.mul (Circle.exp.continuous.measurable.comp
      (measurable_const.mul (Real.measurable_log.comp (hU.add_const _))))
  case inr k =>
    refine Measurable.mul ?_ (Circle.exp.continuous.measurable.comp
      (?_ : Measurable (fun z : LowerInput d => _ + remainderAt (d k) N (fun j => τ j k) h j z.1.2)))
    · unfold polynomialOnCircle
      exact (continuous_finsetProd _ fun a _ =>
        ((continuous_apply (⟨k, a⟩ : LowerIndex d)).comp continuous_snd).zpow (h ^ a.val)).measurable
    · refine Measurable.add (Measurable.mul ?_ measurable_const) ((hrem k).comp hU)
      unfold PolynomialSpec.leadingPhaseCoefficient
      exact measurable_const.div (measurable_const.mul (hU.pow_const _))

private theorem twist_eq_exp (t : ℝ) (n : ℕ) : twist t n = Circle.exp (t * Real.log n) := rfl

set_option backward.isDefEq.respectTransparency.types false in
private theorem evaluate_at_nat {b m : ℕ} (N : ℕ → Positive) (d : Fin m → Positive)
    (β : Fin m → ℝ) (τ : ℕ → Fin m → ℝ) (t : Fin b → ℝ)
    (c : ℕ → Fin b → Circle) (η : Fin b → Circle) (ρ : ℕ → Fin m → Circle)
    (j n : ℕ) (hn : 0 < n) :
    evaluate N d β τ t c η ((j : WithTop ℕ),
      (basePoint (N j) n, relativeAngles (N j) (τ j) (ρ j) n)) =
      ((n : ProfiniteInt), (n : ℝ) / (N j : ℕ),
        ShiftLimits.ProcessSpec.shiftedRow (row t (τ j) (c j) (ρ j)) n) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext h i
  have hN : 0 < ((N j : ℕ) : ℝ) := by exact_mod_cast (N j).property
  have hsum : (n : ℝ) / (N j : ℕ) + (h : ℝ) / (N j : ℕ) =
      ((n : ℝ) + h) / (N j : ℕ) := by rw [add_div]
  have hmul : ((N j : ℕ) : ℝ) * ((n : ℝ) / (N j : ℕ)) = (n : ℝ) := by field_simp
  simp only [evaluate, basePoint, offset, atInfinity_coe, hsum,
    ShiftLimits.ProcessSpec.shiftedRow, JointTaylorSpec.row, ShiftSpec.extend]
  by_cases hh : 0 < (n : ℤ) + h
  · have hh' : 0 < (n : ℝ) + h := by exact_mod_cast hh
    have hdiv : 0 < ((n : ℝ) + h) / (N j : ℕ) := div_pos hh' hN
    have hcast : (((n : ℤ) + h).toNat : ℝ) = (n : ℝ) + h := by
      exact_mod_cast Int.toNat_of_nonneg hh.le
    have hguard : ¬ ((j : WithTop ℕ) ≠ ⊤ ∧ ((n : ℝ) + h) / (N j : ℕ) ≤ 0) :=
      fun e => (not_le.mpr hdiv) e.2
    rw [ite_eq_right hguard, dite_eq_left hh]
    cases i with
    | inl k =>
      simp only [Sum.elim_inl, twist_eq_exp]
      rw [mul_assoc, ← Circle.exp_add, ← mul_add, Real.log_div hh'.ne' hN.ne']
      congr 2
      change _ = t k * Real.log (((n : ℤ) + h).toNat : ℝ)
      rw [hcast]
      ring
    | inr k =>
      simp only [Sum.elim_inr, twist_eq_exp, remainderAt, atInfinity_coe, hmul,
        leadingCoefficient_at_nat]
      rw [lowerProduct_at_nat _ _ _ _ hn, mul_assoc, ← Circle.exp_add]
      unfold taylorRemainder
      have hd : (d k : ℕ) = ((d k : ℕ) - 1) + 1 := (Nat.sub_add_cancel (d k).property).symm
      congr 2
      change _ = τ j k * Real.log (((n : ℤ) + h).toNat : ℝ)
      rw [hcast]
      let term (a : ℕ) := positiveCoefficient (a + 1) (τ j k) n * (h : ℝ) ^ (a + 1)
      have hsum' :
          (∑ a ∈ Finset.range (d k : ℕ), term a) =
            (∑ a ∈ Finset.range ((d k : ℕ) - 1), term a) +
              positiveCoefficient (d k : ℕ) (τ j k) n * (h : ℝ) ^ (d k : ℕ) := by
        calc
          _ = ∑ a ∈ Finset.range (((d k : ℕ) - 1) + 1), term a :=
            congrArg (fun D => ∑ a ∈ Finset.range D, term a) hd
          _ = _ := by
            rw [Finset.sum_range_succ]
            change _ + positiveCoefficient ((d k : ℕ) - 1 + 1) (τ j k) n *
              (h : ℝ) ^ ((d k : ℕ) - 1 + 1) = _
            rw [← hd]
      rw [hsum']
      abel

  · have hh' : (n : ℝ) + h ≤ 0 := by exact_mod_cast (not_lt.mp hh)
    have hdiv := div_nonpos_of_nonpos_of_nonneg hh' hN.le
    have hguard : (j : WithTop ℕ) ≠ ⊤ ∧ ((n : ℝ) + h) / (N j : ℕ) ≤ 0 :=
      ⟨WithTop.coe_ne_top, hdiv⟩
    rw [ite_eq_left hguard, dite_eq_right hh]
    rfl

private theorem positivity_of_position :
    ∀ᵐ u ∂positionMeasure, 0 < u := by
  have hI : ∀ᵐ u ∂positionMeasure, u ∈ Icc (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Icc
  have h0 : ∀ᵐ u ∂positionMeasure, u ≠ 0 := by
    rw [ae_iff]
    simp [positionMeasure]
  filter_upwards [hI, h0] with u hu hne
  exact lt_of_le_of_ne hu.1 hne.symm

private theorem positivity_of_input {m : ℕ} (d : Fin m → Positive) :
    ∀ᵐ y ∂(residuePositionLaw.prod (angleLaw (A := LowerIndex d))).toMeasure, 0 < y.1.2 := by
  have hBase : ∀ᵐ y ∂residuePositionLaw.toMeasure, 0 < y.2 := by
    let : IsProbabilityMeasure positionMeasure := ⟨by simp [positionMeasure]⟩
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_snd)).2
    exact Eventually.of_forall fun _ => positivity_of_position
  rw [ProbabilityMeasure.toMeasure_prod, Measure.ae_prod_iff_ae_ae
    (measurableSet_lt measurable_const measurable_fst.snd)]
  exact hBase.mono fun _ hy => Eventually.of_forall fun _ => hy

/-- Continuous mapping at almost every point of the limiting law. -/
private theorem tendsto_map_of_ae_continuous {E F : Type*}
    [MeasurableSpace E] [TopologicalSpace E] [OpensMeasurableSpace E] [HasOuterApproxClosed E]
    [MeasurableSpace F] [TopologicalSpace F] [OpensMeasurableSpace F]
    {μs : ℕ → ProbabilityMeasure E} {μ : ProbabilityMeasure E}
    (hμ : Tendsto μs atTop (𝓝 μ)) {f : E → F} (hf : Measurable f)
    (hcont : ∀ᵐ x ∂(μ : Measure E), ContinuousAt f x) :
    Tendsto (fun j => (μs j).map f) atTop (𝓝 (μ.map f)) := by
  apply tendsto_of_forall_isOpen_le_liminf'
  intro U hU
  let V := interior (f ⁻¹' U)
  have hV : V =ᵐ[(μ : Measure E)] f ⁻¹' U := by
    filter_upwards [hcont] with x hx
    exact propext ⟨fun hi => interior_subset hi, fun hu =>
      mem_interior_iff_mem_nhds.mpr (hx (hU.mem_nhds hu))⟩
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hf hU.measurableSet, ← hV.measure_eq]
  refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ isOpen_interior).trans ?_
  refine liminf_le_liminf ?_ (by isBoundedDefault) (by isBoundedDefault)
  filter_upwards with j
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hf hU.measurableSet]
  exact measure_mono interior_subset

open private probability_map_comp from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling

private theorem dirac_prod_eq_map {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (x : E) (μ : ProbabilityMeasure F) :
    (diracProba x).prod μ = μ.map (Prod.mk x) := by
  apply Subtype.ext
  change (Measure.dirac x).prod (μ : Measure F) = _
  exact Measure.dirac_prod x

private theorem pathLaw_limit_eq {b m : ℕ} (N : ℕ → Positive) (d : Fin m → Positive)
    (β : Fin m → ℝ) (τ : ℕ → Fin m → ℝ) (t : Fin b → ℝ)
    (c : ℕ → Fin b → Circle) (η : Fin b → Circle) :
    ((diracProba (⊤ : WithTop ℕ)).prod (residuePositionLaw.prod angleLaw)).map
      (evaluate N d β τ t c η) = limitLaw d β t η := by
  let f : LowerIndex d → ℝ → Circle := fun _ => Circle.exp
  let F : (LowerIndex d → ℝ) → LowerIndex d → Circle := fun θ i => f i (θ i)
  have hF : Measurable F := Measurable.of_eval fun i =>
    Circle.exp.continuous.measurable.comp (measurable_pi_apply i)
  let g := Prod.map (id : ProfiniteInt × ℝ → ProfiniteInt × ℝ) F
  have hg : Measurable g := measurable_id.prodMap hF
  have he : residuePositionLaw.prod angleLaw = (inputLaw d).map g := by
    have h := residuePositionLaw.map_prod_map
      (⟨Measure.pi (fun _ : LowerIndex d => (PolynomialSpec.uniformAngle : Measure ℝ)),
        inferInstance⟩ : ProbabilityMeasure (LowerIndex d → ℝ))
      measurable_id hF
    have hi : residuePositionLaw.map id = residuePositionLaw := by
      apply Subtype.ext
      simp [ProbabilityMeasure.toMeasure_map]
    rw [hi] at h
    exact h
  rw [dirac_prod_eq_map, he, probability_map_comp _ hg measurable_prodMk_left,
    probability_map_comp _ (measurable_prodMk_left.comp hg) (measurable_evaluate N d β τ t c η)]
  unfold limitLaw
  congr 1
  funext x
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext h i
  cases i with
  | inl k =>
    simp [evaluate, g, F, f, offset, atInfinity, PolynomialSpec.fixedPhasePath]
  | inr k =>
    simp only [evaluate, Function.comp_apply, ne_self_iff_false, false_and, ite_false,
      Sum.elim_inr, remainderAt, atInfinity, WithTop.recTopCoe_top, add_zero,
      PolynomialSpec.polynomialPhasePath]
    dsimp [g, F, f]
    rw [polynomialOnCircle_exp, ← Circle.exp_add]

private theorem pathLaw_empirical_eq {b m : ℕ} (N : ℕ → Positive) (d : Fin m → Positive)
    (β : Fin m → ℝ) (τ : ℕ → Fin m → ℝ) (t : Fin b → ℝ)
    (c : ℕ → Fin b → Circle) (η : Fin b → Circle) (ρ : ℕ → Fin m → Circle) (j : ℕ) :
    ((diracProba (j : WithTop ℕ)).prod (lowerEmpirical (N j) (τ j) (ρ j))).map
      (evaluate N d β τ t c η) =
    markedEmpiricalLaw (row t (τ j) (c j) (ρ j)) (N j) := by
  rw [dirac_prod_eq_map, lowerEmpirical, probability_map_comp _ (measurable_of_countable _)
    measurable_prodMk_left, probability_map_comp _ (measurable_of_countable _)
    (measurable_evaluate N d β τ t c η)]
  apply Subtype.ext
  simp only [markedEmpiricalLaw]
  apply Measure.map_congr
  have hn : ∀ᵐ n ∂(uniformPrefix (N j) : Measure ℕ), n ∈ Icc 1 (N j : ℕ) := by
    change ∀ᵐ n ∂ProbabilityTheory.uniformOn (Icc 1 (N j : ℕ)), n ∈ Icc 1 (N j : ℕ)
    rw [ProbabilityTheory.uniformOn, ProbabilityTheory.cond]
    exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _
  filter_upwards [hn] with n hn
  exact evaluate_at_nat N d β τ t c η ρ j n (zero_lt_one.trans_le hn.1)

/-- Joint Taylor limit with the actual starting residue and a common position. -/
theorem _root_.ComplexShiftLimits.jointTaylor : JointTaylorSpec.jointTaylorStatement := by
  intro b m D N d β τ t c η ρ hN hd ht hs hc
  refine ⟨hN, ?_⟩
  have hd' : ∀ i, (d i : ℕ) ≤ D + 1 := fun i => (hd i).trans (Nat.le_succ D)
  have hs' : IsSeparated (D + 1) d N τ := by
    intro a ha l hl hz
    by_cases hh : a < D
    · exact hs a hh l hl hz
    · exact (hl (funext fun i => hz i ((hd i).trans (not_lt.mp hh)))).elim
  let μ : ProbabilityMeasure (LowerInput d) := ResidueSamplingSpec.residuePositionLaw.prod angleLaw
  let μs := fun j => lowerEmpirical (d := d) (N j) (τ j) (ρ j)
  let f := evaluate N d β τ t c η
  have hμ : Tendsto μs atTop (𝓝 μ) := lowerEmpirical_tendsto ρ hN hd' hs' ht
  have hdirac : Tendsto (fun j : ℕ => diracProba (j : WithTop ℕ)) atTop
      (𝓝 (diracProba (⊤ : WithTop ℕ))) :=
    continuous_diracProba.continuousAt.tendsto.comp WithTop.tendsto_coe_atTop
  have hprod : Tendsto (fun j : ℕ => (diracProba (j : WithTop ℕ)).prod (μs j)) atTop
      (𝓝 ((diracProba (⊤ : WithTop ℕ)).prod μ)) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hdirac.prodMk_nhds hμ)
  have hcont : ∀ᵐ x ∂(((diracProba (⊤ : WithTop ℕ)).prod μ) : Measure _), ContinuousAt f x := by
    rw [dirac_prod_eq_map, ProbabilityMeasure.toMeasure_map]
    have hgood :
        ∀ᵐ x ∂Measure.map (Prod.mk (⊤ : WithTop ℕ)) μ.toMeasure,
          x.1 = ⊤ ∧ 0 < x.2.1.2 := by
      have hmeas : MeasurableSet
          {x : WithTop ℕ × LowerInput d | x.1 = ⊤ ∧ 0 < x.2.1.2} :=
        (measurableSet_eq_fun measurable_fst measurable_const).inter
          (measurableSet_lt measurable_const measurable_snd.fst.snd)
      exact (ae_map_iff measurable_prodMk_left.aemeasurable hmeas).2
        ((positivity_of_input d).mono fun y hy => ⟨rfl, hy⟩)
    filter_upwards [hgood] with x hx
    obtain ⟨j, y⟩ := x
    obtain ⟨rfl, hy⟩ := hx
    exact continuousAt_evaluate N d β τ t c η hN ht hc y hy
  have h := tendsto_map_of_ae_continuous hprod (measurable_evaluate N d β τ t c η) hcont
  simpa only [μs, μ, pathLaw_empirical_eq, pathLaw_limit_eq] using h

end
end ComplexShiftLimits.JointTaylor
