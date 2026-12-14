import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.MiddleGluingScalar
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ScalarGluing
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.RationalOps
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

open Filter
open scoped BigOperators Matrix

namespace LocalUniformity.MiddleGluingScalar

noncomputable section

abbrev Approximable := MiddleGluingScalarSpec.Approximable
abbrev ProjectedGridData := MiddleGluingScalarSpec.ProjectedGridData
abbrev ProjectedGridData.higher := MiddleGluingScalarSpec.ProjectedGridData.higher
abbrev ProjectedGridData.Valid := MiddleGluingScalarSpec.ProjectedGridData.Valid
abbrev ProjectedRecovery := MiddleGluingScalarSpec.ProjectedRecovery

/-- Lemma 5.1 applied uniformly to each member of an array. The bad coordinate
selector permits the array size to vary along the filter. -/
private theorem scalarEstimateForArray
    (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (c d A : ℝ)
    (hc : 0 < c) (hcd : c ≤ d) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧
      ∀ {ι : Type} (l : Filter ι) (t h P V : ι → ℝ) (S : ι → Finset ℕ)
        (I : ι → Type*) (α : (x : ι) → I x → ℝ),
        QuantSpec.GrowthRegime l t h P →
        (∀ᶠ x in l, c * (h x * P x ^ j) ≤ V x ∧ V x ≤ d * (h x * P x ^ j)) →
        (∀ᶠ x in l, P x / Real.exp (t x ^ A) ≤ ((S x).card : ℝ) ∧
          ∀ p ∈ S x, P x ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * P x ∧
            ∀ a : I x, Approximable i (Real.exp (t x ^ A)) (V x / P x)
              ((p : ℝ) ^ i * α x a)) →
        ∀ᶠ x in l, ∀ a : I x, Approximable i (Real.exp (t x ^ B)) (V x) (α x a) := by
  classical
  obtain ⟨B, hB, scalar⟩ := ScalarGluing.scalarEstimate i j hi hj c d A hc hcd hA
  refine ⟨B, hB, ?_⟩
  intro ι l t h P V S I α growth hV hS
  let bad (x : ι) := ∃ a : I x, ¬ Approximable i (Real.exp (t x ^ B)) (V x) (α x a)
  let β (x : ι) : ℝ := if hx : bad x then α x hx.choose else 0
  have hs : ∀ᶠ x in l, P x / Real.exp (t x ^ A) ≤ ((S x).card : ℝ) ∧
      ∀ p ∈ S x, P x ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * P x ∧
        Approximable i (Real.exp (t x ^ A)) (V x / P x) ((p : ℝ) ^ i * β x) := by
    filter_upwards [hS, growth.1.eventually_ge_atTop 0, growth.2.1, hV] with x hx ht hp hlen
    have hposP : 0 < P x := zero_lt_one.trans hp.2
    have hposh : 0 < h x := zero_lt_one.trans hp.1
    have hposV : 0 < V x := (mul_pos hc (mul_pos hposh (pow_pos hposP _))).trans_le hlen.1
    refine ⟨hx.1, fun p hp => ⟨(hx.2 p hp).1, (hx.2 p hp).2.1, ?_⟩⟩
    by_cases hb : bad x
    · simpa only [β, dite_eq_left hb] using (hx.2 p hp).2.2 hb.choose
    · simp only [β, dite_eq_right hb, mul_zero]
      refine ⟨0, 1, Nat.one_pos, ?_, ?_⟩
      · simpa using Real.one_le_exp (Real.rpow_nonneg ht A)
      · simp only [Int.cast_zero, Nat.cast_one, zero_div, sub_zero, abs_zero]
        positivity
  have result := scalar l t h P V β S growth hV hs
  filter_upwards [result] with x hx a
  by_contra ha
  have hb : bad x := ⟨a, ha⟩
  exact hb.choose_spec (by
    simpa only [β, dite_eq_left hb, Approximable, MiddleGluingScalarSpec.Approximable] using hx)

private theorem Approximable.mono {i : ℕ} {L Q Q' x : ℝ}
    (hL : 0 ≤ L) (hQ : Q ≤ Q') (h : Approximable i Q L x) :
    Approximable i Q' L x := by
  obtain ⟨m, q, hq, hden, herr⟩ := h
  exact ⟨m, q, hq, hden.trans hQ, herr.trans (div_le_div_of_nonneg_right hQ (pow_nonneg hL _))⟩

private theorem Approximable.neg {i : ℕ} {L Q x : ℝ} (h : Approximable i Q L x) :
    Approximable i Q L (-x) := by
  obtain ⟨m, q, hq, hden, herr⟩ := h
  refine ⟨-m, q, hq, hden, ?_⟩
  rw [Int.cast_neg, neg_div, show -x - -((m : ℝ) / q) = -(x - (m : ℝ) / q) by ring,
    abs_neg]
  exact herr

private theorem Approximable.add {i : ℕ} {L Q R x y : ℝ} (hL : 0 ≤ L)
    (hx : Approximable i Q L x) (hy : Approximable i R L y) :
    Approximable i (max (Q * R) (Q + R)) L (x + y) := by
  obtain ⟨m, q, hq, hqQ, herr⟩ := hx
  obtain ⟨n, r, hr, hrR, herr'⟩ := hy
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast hq
  have hr0 : 0 < (r : ℝ) := by exact_mod_cast hr
  refine ⟨m * (r : ℤ) + n * (q : ℤ), q * r, Nat.mul_pos hq hr, ?_, ?_⟩
  · rw [Nat.cast_mul]
    exact (mul_le_mul hqQ hrR hr0.le (hq0.le.trans hqQ)).trans (le_max_left _ _)
  · have hf : ((m * (r : ℤ) + n * (q : ℤ) : ℤ) : ℝ) / (q * r : ℕ) =
        (m : ℝ) / q + (n : ℝ) / r := by
      push_cast
      field_simp
    rw [hf, show x + y - ((m : ℝ) / q + (n : ℝ) / r) =
      (x - (m : ℝ) / q) + (y - (n : ℝ) / r) by abel]
    calc
      _ ≤ |x - (m : ℝ) / q| + |y - (n : ℝ) / r| := abs_add_le _ _
      _ ≤ Q / L ^ i + R / L ^ i := add_le_add herr herr'
      _ ≤ _ := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (le_max_right _ _) (pow_nonneg hL _)

/-- At degree zero, rounding suffices and there is no scale loss. -/
private theorem approximable_constant (a Q V : ℝ) (hQ : 1 ≤ Q) :
    Approximable 0 Q V a := by
  refine ⟨⌊a⌋, 1, Nat.one_pos, by simpa using hQ, ?_⟩
  have hl := Int.floor_le a
  have hh := Int.lt_floor_add_one a
  simp only [Nat.cast_one, div_one, pow_zero]
  rw [abs_of_nonneg (sub_nonneg.2 hl)]
  linarith

/-- An already approximated coefficient of degree `v` contributes with
controlled error to every lower degree `i` under affine grid substitution.
The multiplier `w` is integral, so the same denominator works. -/
private theorem approximable_affine_term {i v p r w : ℕ} (hiv : i ≤ v)
    {P V Q a : ℝ} (hP : 0 < P) (hPV : P ≤ V)
    (hp : (p : ℝ) ≤ 2 * P) (hr : r ≤ p) (ha : Approximable v Q V a) :
    Approximable i (max Q ((w : ℝ) * 2 ^ v * Q)) (V / P)
      ((w : ℝ) * (p : ℝ) ^ i * (r : ℝ) ^ (v - i) * a) := by
  obtain ⟨m, q, hq, hqQ, herr⟩ := ha
  let M : ℤ := (w : ℤ) * (p : ℤ) ^ i * (r : ℤ) ^ (v - i)
  refine ⟨M * m, q, hq, hqQ.trans (le_max_left _ _), ?_⟩
  have hV := hP.trans_le hPV
  have hH : 0 < V / P := div_pos hV hP
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hM : (M : ℝ) = (w : ℝ) * (p : ℝ) ^ i * (r : ℝ) ^ (v - i) := by
    simp [M]
  have hm : 0 ≤ (M : ℝ) := by rw [hM]; positivity
  have hs : 0 ≤ Q / V ^ v := (abs_nonneg _).trans herr
  rw [Int.cast_mul, mul_div_assoc, ← hM, ← mul_sub, abs_mul, abs_of_nonneg hm]
  apply (le_div_iff₀ (pow_pos hH _)).2
  have hp' : (p : ℝ) * (V / P) ≤ 2 * V := by
    calc
      _ ≤ (2 * P) * (V / P) := mul_le_mul_of_nonneg_right hp hH.le
      _ = 2 * V := by field_simp
  have hr' : (r : ℝ) ≤ 2 * V := by
    have hrp : (r : ℝ) ≤ (p : ℝ) := by exact_mod_cast hr
    linarith
  have hpowp := pow_le_pow_left₀ (show 0 ≤ (p : ℝ) * (V / P) by positivity) hp' i
  have hpowr := pow_le_pow_left₀ (Nat.cast_nonneg r) hr' (v - i)
  calc
    (M : ℝ) * |a - (m : ℝ) / q| * (V / P) ^ i =
        (w : ℝ) * (((p : ℝ) * (V / P)) ^ i * (r : ℝ) ^ (v - i)) * |a - (m : ℝ) / q| := by
      rw [hM, mul_pow]
      ring
    _ ≤ (w : ℝ) * ((2 * V) ^ i * (2 * V) ^ (v - i)) * (Q / V ^ v) := by
      apply mul_le_mul _ herr (abs_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hpowp hpowr (by positivity) (by positivity)) (Nat.cast_nonneg w)
    _ = (w : ℝ) * 2 ^ v * Q := by
      rw [← pow_add, Nat.add_sub_of_le hiv, mul_pow]
      field_simp
    _ ≤ _ := le_max_right _ _

/-- A rational number of small denominator inside the open gap around zero
is zero. The numerator is allowed to be arbitrarily large. -/
theorem eq_zero_of_small_rational {x Q L : ℝ} {i : ℕ}
    (hi : 1 ≤ i) (hQ : 0 < Q) (hL : 1 ≤ L) (hgap : Q * Q < L)
    (hsmall : |x| ≤ Q / L ^ i)
    (hrat : ∃ (a : ℤ) (q : ℕ), 0 < q ∧ (q : ℝ) ≤ Q ∧ (q : ℝ) * x = (a : ℝ)) :
    x = 0 := by
  obtain ⟨a, q, hq, hqQ, hax⟩ := hrat
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hpower : L ≤ L ^ i := by
    simpa using (pow_le_pow_right₀ hL hi : L ^ (1 : ℕ) ≤ L ^ i)
  have hbound : |(a : ℝ)| < 1 := calc
    |(a : ℝ)| = (q : ℝ) * |x| := by rw [← hax, abs_mul, abs_of_pos hq']
    _ ≤ Q * (Q / L ^ i) :=
      mul_le_mul hqQ hsmall (abs_nonneg _) hQ.le
    _ < 1 := by
      rw [← mul_div_assoc, div_lt_one (pow_pos (zero_lt_one.trans_le hL) _)]
      exact hgap.trans_le hpower
  have ha : |a| < 1 := by exact_mod_cast hbound
  have hz : a = 0 := abs_eq_zero.mp (le_antisymm (by omega) (abs_nonneg _))
  simpa [hz, hq'.ne'] using hax

/-- A single denominator for a varying finite array of individually
approximable real coefficients at a common scale. -/
theorem commonApproximation {I : Type} [Fintype I] (Q L : ℝ) (n : I → ℕ)
    (a : I → ℝ) (hQ : 1 ≤ Q)
    (h : ∀ s, Approximable (n s) Q L (a s)) :
    ∃ (q : ℕ) (z : I → ℤ), 0 < q ∧ (q : ℝ) ≤ Q ^ Fintype.card I ∧
      ∀ s, |a s - (z s : ℝ) / q| ≤ Q / L ^ n s := by
  classical
  choose m b hb hbQ herr using h
  let f (s : I) : ℚ := (m s : ℚ) / b s
  have hden : ∀ s, (f s).den ≤ ⌊Q⌋₊ := by
    intro s
    have hf : (f s).den ≤ b s := by
      apply Nat.le_of_dvd (hb s)
      exact Int.natCast_dvd_natCast.mp (by
        simpa [f, Rat.divInt_eq_div] using Rat.den_dvd (m s) (b s : ℤ))
    exact hf.trans (Nat.le_floor (hbQ s))
  have hfloor : 1 ≤ ⌊Q⌋₊ := Nat.le_floor (by simpa using hQ)
  obtain ⟨q, hqQ, hq, hrep⟩ := RationalOps.commonDenominator f ⌊Q⌋₊ hfloor hden
  choose z hz using hrep
  refine ⟨q, z, hq, ?_, ?_⟩
  · calc
      (q : ℝ) ≤ (⌊Q⌋₊ : ℝ) ^ Fintype.card I := by exact_mod_cast hqQ
      _ ≤ Q ^ Fintype.card I :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (zero_le_one.trans hQ)) _
  · intro s
    have heq : ((f s : ℚ) : ℝ) = (z s : ℝ) / q := by exact_mod_cast hz s
    rw [← heq]
    simpa [f] using herr s

/-- A single denominator of the matrix and a single denominator of the
input suffice to clear every output coordinate. -/
theorem matrixPreservesCommonDenominators {I J : Type} [Fintype J]
    (A : Matrix I J ℚ) (q r : ℕ) (hq : 0 < q)
    (hA : ∀ i j, ∃ z : ℤ, A i j = (z : ℚ) / q)
    (x : J → ℝ) (hx : ∀ j, ∃ z : ℤ, (r : ℝ) * x j = (z : ℝ)) :
    ∀ i, ∃ z : ℤ, ((q * r : ℕ) : ℝ) * ((A.map (Rat.castHom ℝ)) *ᵥ x) i = (z : ℝ) := by
  classical
  intro i
  choose a ha using hA i
  choose b hb using hx
  refine ⟨∑ j, a j * b j, ?_⟩
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  simp only [Nat.cast_mul, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.cast_sum, Int.cast_mul,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hh : ((A i j : ℚ) : ℝ) = (a j : ℝ) / q := by exact_mod_cast ha j
  change (q : ℝ) * (r : ℝ) * (((A i j : ℚ) : ℝ) * x j) = (a j : ℝ) * (b j : ℝ)
  rw [hh, ← hb]
  field_simp

private theorem Approximable.sum {I : Type*} (s : Finset I) {i : ℕ} {L Q : ℝ}
    (hL : 0 ≤ L) (hQ : 1 ≤ Q) (a : I → ℝ)
    (ha : ∀ j ∈ s, Approximable i Q L (a j)) :
    Approximable i ((2 * Q) ^ (s.card + 1)) L (∑ j ∈ s, a j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty, Nat.zero_add, pow_one, Finset.sum_empty]
    refine ⟨0, 1, Nat.one_pos, ?_, ?_⟩
    · norm_cast
      linarith
    · simp only [Int.cast_zero, zero_div, sub_zero, abs_zero]
      positivity
  | @insert j s hj ih =>
    rw [Finset.card_insert_of_notMem hj, Finset.sum_insert hj]
    have ha' := ih (fun w hw => ha w (Finset.mem_insert_of_mem hw))
    have hpow : 1 ≤ (2 * Q) ^ (s.card + 1) := one_le_pow₀ (by linarith)
    have hpos : 0 ≤ (2 * Q) ^ (s.card + 1) := zero_le_one.trans hpow
    apply Approximable.mono hL _ ((ha j (Finset.mem_insert_self j s)).add hL ha')
    conv_rhs => rw [pow_succ]
    apply max_le
    · nlinarith [mul_nonneg (show 0 ≤ Q by linarith) hpos]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hQ) (sub_nonneg.mpr hpow)]

private theorem matrixApproximable {I J : Type} [Fintype I] [Fintype J]
    (A : Matrix I J ℚ) (M : ℕ) (hM : 1 ≤ M) (hA : RationalOpsSpec.MatrixBounded M A)
    {i : ℕ} {L Q : ℝ} (hL : 0 < L) (hQ : 1 ≤ Q) (x : J → ℝ)
    (hx : ∀ j, Approximable i Q L (x j)) (a : I) :
    Approximable i
      (max ((M : ℝ) ^ (Fintype.card I * Fintype.card J) * Q ^ Fintype.card J)
        ((Fintype.card J : ℝ) * M * Q)) L
      (((A.map (Rat.castHom ℝ)).mulVecLin x) a) := by
  obtain ⟨r, z, hr, hrr, he⟩ := commonApproximation Q L (fun _ => i) x hQ hx
  obtain ⟨q, hqB, hq, hrepr⟩ := RationalOps.commonDenominator
    (fun ij : I × J => A ij.1 ij.2) M hM (fun ij => (le_max_right _ _).trans (hA ij.1 ij.2))
  rw [Fintype.card_prod] at hqB
  let y (j : J) := (z j : ℝ) / r
  let T := (A.map (Rat.castHom ℝ)).mulVecLin
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hy (j : J) : (r : ℝ) * y j = (z j : ℝ) := by
    change (r : ℝ) * ((z j : ℝ) / r) = _
    field_simp
  obtain ⟨c, hc⟩ := matrixPreservesCommonDenominators A q r hq
    (fun i j => hrepr (i, j)) y (fun j => ⟨z j, hy j⟩) a
  have hqr : 0 < q * r := Nat.mul_pos hq hr
  have hqr' : 0 < ((q * r : ℕ) : ℝ) := by exact_mod_cast hqr
  have hcy : T y a = (c : ℝ) / (q * r : ℕ) := by
    apply (eq_div_iff hqr'.ne').2
    simpa [T, mul_comm] using hc
  refine ⟨c, q * r, hqr, ?_, ?_⟩
  · rw [Nat.cast_mul]
    exact (mul_le_mul (by exact_mod_cast hqB) hrr hr'.le (by positivity)).trans (le_max_left _ _)
  · rw [← hcy, ← Pi.sub_apply, ← map_sub]
    have hb : ‖x - y‖ ≤ Q / L ^ i := (pi_norm_le_iff_of_nonneg (by positivity)).2
      fun j => he j
    calc
      |T (x - y) a| ≤ ‖T (x - y)‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (T (x - y)) a
      _ ≤ (Fintype.card J : ℝ) * M * ‖x - y‖ := RationalOps.realSize A M hA (x - y)
      _ ≤ (Fintype.card J : ℝ) * M * (Q / L ^ i) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ ≤ _ := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Absorb a fixed power and a fixed factor into the temperature exponent. -/
private theorem fixedPowerBudget (A K : ℝ) (hA : 0 ≤ A) (n : ℕ) {x : ℝ}
    (hx : max 1 (K * (n : ℝ) + n) ≤ x) (hK : 1 ≤ K) :
    (K * Real.exp (x ^ A)) ^ n ≤ Real.exp (x ^ (A + 1)) := by
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hpow : 1 ≤ x ^ A := Real.one_le_rpow hx1 hA
  have hKe : K ≤ Real.exp K := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp K)
  calc
    _ ≤ (Real.exp K * Real.exp (x ^ A)) ^ n :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hKe (by positivity)) _
    _ = Real.exp ((K + x ^ A) * n) := by rw [← Real.exp_add, mul_comm (K + x ^ A), Real.exp_nat_mul]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      rw [Real.rpow_add_one hx0.ne']
      have hp : (K + x ^ A) ≤ (K + 1) * x ^ A := by nlinarith [mul_nonneg (sub_nonneg.mpr hK) (sub_nonneg.mpr hpow)]
      calc
        _ ≤ ((K + 1) * x ^ A) * n := mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _)
        _ = x ^ A * (K * (n : ℝ) + n) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hx) (by positivity)

/-- The contribution of higher degrees can be removed before one application
of Lemma 5.1. The same set of grids is used for every coordinate. -/
private theorem recoverProjectedDegree (i k j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j)
    (c d A B : ℝ) (hc : 0 < c) (hcd : c ≤ d) (hA : 0 < A) (_hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} (l : Filter ι) (t h P V : ι → ℝ)
      (S : ι → Finset ℕ) (r : ι → ℕ → ℕ) (I : ι → Type*)
      (α : (x : ι) → I x → ℝ) (β : (x : ι) → ℕ → I x → ℝ),
      QuantSpec.GrowthRegime l t h P →
      (∀ᶠ x in l, c * (h x * P x ^ j) ≤ V x ∧ V x ≤ d * (h x * P x ^ j)) →
      (∀ᶠ x in l, P x ≤ V x ∧
        P x / Real.exp (t x ^ A) ≤ ((S x).card : ℝ) ∧
        ∀ p ∈ S x, P x ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * P x ∧ r x p ≤ p ∧
          ∀ a : I x, Approximable i (Real.exp (t x ^ A)) (V x / P x)
            ((p : ℝ) ^ i * α x a +
              ∑ v ∈ Finset.Ioc i k,
                (v.choose i : ℝ) * (p : ℝ) ^ i * (r x p : ℝ) ^ (v - i) * β x v a)) →
      (∀ᶠ x in l, ∀ v ∈ Finset.Ioc i k, ∀ a : I x,
        Approximable v (Real.exp (t x ^ B)) (V x) (β x v a)) →
      ∀ᶠ x in l, ∀ a : I x, Approximable i (Real.exp (t x ^ C)) (V x) (α x a) := by
  let E := max A B + 1
  let F := E + 1
  have hE : 0 < E := by dsimp [E]; linarith [le_max_left A B]
  have hF : 0 < F := by dsimp [F]; linarith
  obtain ⟨C, hC, scalar⟩ := scalarEstimateForArray i j hi hj c d F hc hcd hF
  refine ⟨C, hC, ?_⟩
  intro ι l t h P V S r I α β hg hV hgrid hhigher
  apply scalar l t h P V S I α hg hV
  let K : ℝ := 4 ^ k
  have hK : 1 ≤ K := one_le_pow₀ (by norm_num)
  filter_upwards [hgrid, hhigher, hg.2.1,
    hg.1.eventually_ge_atTop (max (K + 1) (3 * (k + 2 : ℕ)))] with x hx hhigh hpos ht
  have htK : K + 1 ≤ t x := (le_max_left _ _).trans ht
  have ht1 : 1 ≤ t x := by linarith
  have ht0 : 0 ≤ t x := zero_le_one.trans ht1
  have hP0 : 0 < P x := zero_lt_one.trans hpos.2
  have hH0 : 0 ≤ V x / P x := div_nonneg (hP0.le.trans hx.1) hP0.le
  have hQ (D : ℝ) (hD : D ≤ max A B) :
      K * Real.exp (t x ^ D) ≤ Real.exp (t x ^ E) := by
    have hb := fixedPowerBudget (max A B) K (hA.le.trans (le_max_left _ _)) 1
      (x := t x) (by simp only [Nat.cast_one, mul_one]; exact max_le ht1 htK) hK
    simp only [pow_one] at hb
    exact (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le ht1 hD))
      (zero_le_one.trans hK)).trans hb
  have hAE : Real.exp (t x ^ A) ≤ Real.exp (t x ^ E) :=
    (le_mul_of_one_le_left (Real.exp_nonneg _) hK).trans (hQ A (le_max_left _ _))
  have hBE : Real.exp (t x ^ B) ≤ Real.exp (t x ^ E) :=
    (le_mul_of_one_le_left (Real.exp_nonneg _) hK).trans (hQ B (le_max_right _ _))
  have hEE : (2 * Real.exp (t x ^ E)) ^ (k + 2) ≤ Real.exp (t x ^ F) := by
    apply fixedPowerBudget E 2 hE.le (k + 2) _ (by norm_num)
    apply max_le ht1
    have hb := (le_max_right (K + 1) (3 * (k + 2 : ℕ))).trans ht
    push_cast at hb ⊢
    linarith
  have hEF : Real.exp (t x ^ E) ≤ Real.exp (t x ^ F) :=
    Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le ht1 (by dsimp [F]; linarith))
  refine ⟨(div_le_div_of_nonneg_left hP0.le (Real.exp_pos _) (hAE.trans hEF)).trans hx.2.1, ?_⟩
  intro p hp
  obtain ⟨hp1, hp2, hr, hbody⟩ := hx.2.2 p hp
  refine ⟨hp1, hp2, fun a => ?_⟩
  let f (v : ℕ) :=
    (v.choose i : ℝ) * (p : ℝ) ^ i * (r x p : ℝ) ^ (v - i) * β x v a
  let Q := Real.exp (t x ^ E)
  have hQ1 : 1 ≤ Q := Real.one_le_exp (Real.rpow_nonneg ht0 _)
  have hterm (v : ℕ) (hv : v ∈ Finset.Ioc i k) :
      Approximable i Q (V x / P x) (f v) := by
    have hv' := Finset.mem_Ioc.mp hv
    apply Approximable.mono hH0 _
      (approximable_affine_term (w := v.choose i) hv'.1.le hP0 hx.1 hp2 hr (hhigh v hv a))
    apply max_le hBE
    have hvk : (2 : ℝ) ^ v ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hv'.2
    have hvc : (v.choose i : ℝ) ≤ (2 : ℝ) ^ v := by exact_mod_cast Nat.choose_le_two_pow v i
    have hm : (v.choose i : ℝ) * 2 ^ v ≤ K := by
      calc
        _ ≤ (2 : ℝ) ^ k * 2 ^ k := mul_le_mul (hvc.trans hvk) hvk (by positivity) (by positivity)
        _ = K := by dsimp [K]; rw [← mul_pow]; norm_num
    exact (mul_le_mul_of_nonneg_right hm (Real.exp_nonneg _)).trans (hQ B (le_max_right _ _))
  let R := (2 * Q) ^ ((Finset.Ioc i k).card + 1)
  have hR1 : 1 ≤ R := one_le_pow₀ (by linarith)
  have hQR : max (Q * R) (Q + R) ≤ Real.exp (t x ^ F) := by
    calc
      _ ≤ (2 * Q) * R := by
        apply max_le
        · gcongr; linarith
        · nlinarith [mul_nonneg (sub_nonneg.mpr hQ1) (sub_nonneg.mpr hR1)]
      _ ≤ (2 * Q) ^ (k + 2) := by
        change (2 * Q) * (2 * Q) ^ ((Finset.Ioc i k).card + 1) ≤ _
        rw [mul_comm, ← pow_succ]
        apply pow_le_pow_right₀ (by linarith)
        simp only [Nat.card_Ioc]
        omega
      _ ≤ _ := hEE
  have H := ((hbody a).mono hH0 hAE).add hH0 (Approximable.sum _ hH0 hQ1 f hterm).neg
  have he : ((p : ℝ) ^ i * α x a + ∑ v ∈ Finset.Ioc i k, f v) +
      -(∑ v ∈ Finset.Ioc i k, f v) = (p : ℝ) ^ i * α x a := by abel
  rw [he] at H
  exact H.mono hH0 hQR

private theorem exponentialPower {t A B Q : ℝ} {n : ℕ} (ht : 0 < t)
    (hQ0 : 0 ≤ Q) (hQ : Q ≤ Real.exp (t ^ A)) (hn : (n : ℝ) ≤ t ^ B) :
    Q ^ n ≤ Real.exp (t ^ (A + B)) := by
  calc
    _ ≤ Real.exp (t ^ A) ^ n := pow_le_pow_left₀ hQ0 hQ _
    _ = Real.exp ((n : ℝ) * t ^ A) := (Real.exp_nat_mul _ _).symm
    _ ≤ _ := by
      rw [Real.exp_le_exp, Real.rpow_add ht, mul_comm (t ^ A)]
      exact mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg ht.le _)

/-- The height and dimension bounds suffice for transporting a coefficient
approximation through a rational linear map on ambient coordinates. -/
private theorem matrixApproximationBudget {d i M : ℕ} {t A B L : ℝ}
    (ht : 2 ≤ t) (hA : 0 < A) (_hB : 0 < B) (hL : 0 < L)
    (hd : (d : ℝ) ≤ t ^ A) (hM : 1 ≤ M) (hMq : (M : ℝ) ≤ Real.exp (t ^ A))
    (U : Matrix (Fin d) (Fin d) ℚ) (hU : RationalOpsSpec.MatrixBounded M U)
    (a : Fin d → ℝ) (ha : ∀ j, Approximable i (Real.exp (t ^ B)) L (a j)) :
    ∀ j, Approximable i (Real.exp (t ^ (3 * max A B + 2))) L
      (((U.map (Rat.castHom ℝ)).mulVecLin a) j) := by
  intro j
  let E := max A B
  have hEA : A ≤ E := le_max_left _ _
  have hEB : B ≤ E := le_max_right _ _
  have hE : 0 ≤ E := hA.le.trans hEA
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have he : 1 ≤ t ^ E := Real.one_le_rpow ht1 hE
  have he0 : 0 ≤ t ^ E := zero_le_one.trans he
  have haE : Real.exp (t ^ A) ≤ Real.exp (t ^ E) :=
    Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le ht1 hEA)
  have hbE : Real.exp (t ^ B) ≤ Real.exp (t ^ E) :=
    Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le ht1 hEB)
  have hdE := hd.trans (Real.rpow_le_rpow_of_exponent_le ht1 hEA)
  have hd2 : ((d * d : ℕ) : ℝ) ≤ t ^ (E + E) := by
    rw [Nat.cast_mul, Real.rpow_add ht0]
    exact mul_le_mul hdE hdE (by positivity) he0
  have hdenM := exponentialPower ht0 (Nat.cast_nonneg M) (hMq.trans haE) hd2
  have hdenQ := exponentialPower ht0 (Real.exp_nonneg (t ^ B)) hbE hdE
  have hbnd : max
      ((M : ℝ) ^ (d * d) * Real.exp (t ^ B) ^ d)
      ((d : ℝ) * M * Real.exp (t ^ B)) ≤
      Real.exp (t ^ (3 * E + 2)) := by
    have hfour : 4 ≤ t ^ (2 : ℝ) := by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; nlinarith
    have hthree : 1 ≤ t ^ (3 * E) := Real.one_le_rpow ht1 (by positivity)
    have hlarge : 3 * t ^ (3 * E) ≤ t ^ (3 * E + 2) := by
      rw [Real.rpow_add ht0]
      nlinarith [mul_nonneg (show 0 ≤ t ^ (3 * E) by positivity) (sub_nonneg.mpr hfour)]
    apply max_le
    · calc
        _ ≤ Real.exp (t ^ (E + (E + E))) * Real.exp (t ^ (E + E)) :=
          mul_le_mul hdenM hdenQ (by positivity) (by positivity)
        _ ≤ _ := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          rw [show E + (E + E) = 3 * E by ring]
          have hl := Real.rpow_le_rpow_of_exponent_le ht1 (show E + E ≤ 3 * E by linarith)
          linarith
    · have hdexp : (d : ℝ) ≤ Real.exp (t ^ E) :=
        hdE.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
      calc
        _ ≤ Real.exp (t ^ E) * Real.exp (t ^ E) * Real.exp (t ^ E) :=
          mul_le_mul (mul_le_mul hdexp (hMq.trans haE) (Nat.cast_nonneg _) (by positivity))
            hbE (by positivity) (by positivity)
        _ ≤ _ := by
          rw [← Real.exp_add, ← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have hle := Real.rpow_le_rpow_of_exponent_le ht1 (show E ≤ 3 * E by linarith)
          linarith
  apply Approximable.mono hL.le _ (matrixApproximable U M hM hU hL
    (Real.one_le_exp (Real.rpow_nonneg ht0.le B)) a ha j)
  simpa [E] using hbnd

/-- Descend through all degrees, using a fresh scalar estimate on the original
set of grids at each positive degree. -/
theorem recoverAllProjectedDegrees (k j : ℕ) (hj : 1 ≤ j) (c d A : ℝ)
    (hc : 0 < c) (hcd : c ≤ d) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ProjectedRecovery k j (k + 1) c d A C := by
  have recov (m : ℕ) : ∃ C : ℝ, 0 < C ∧ ProjectedRecovery k j m c d A C := by
    induction m with
    | zero =>
        refine ⟨A, hA, ?_⟩
        intro ι l t h P V data hg hV hh
        exact Eventually.of_forall (fun x i hk hi => False.elim (by omega))
    | succ m ih =>
        obtain ⟨B, hB, hrec⟩ := ih
        by_cases hm : m < k
        · let i := k - m
          have hi : 1 ≤ i := by dsimp [i]; omega
          have hik : i ≤ k := Nat.sub_le _ _
          let E := 3 * max A B + 2
          have hE : 0 < E := by dsimp [E]; linarith [le_max_left A B]
          obtain ⟨C, hC, hone⟩ := recoverProjectedDegree i k j hi hj c d A E hc hcd hA hE
          refine ⟨max B C, hB.trans_le (le_max_left _ _), ?_⟩
          intro ι l t h P V data hg hV hvalid
          have hprev := hrec l t h P V data hg hV hvalid
          have ho := hone l t h P V (fun x => (data x).labels) (fun x => (data x).residue)
            (fun x => Fin (data x).dim) (fun x => (data x).coefficient i)
            (fun x => (data x).higher i) hg hV ?_ ?_
          · filter_upwards [ho, hprev, hg.1.eventually_ge_atTop 1, hvalid, hg.2.1]
              with x hthis hprev ht hv hpos
            have hVL : 0 ≤ V x := (zero_le_one.trans hpos.2.le).trans hv.1
            intro v hvk hv a
            by_cases hvi : v = i
            · subst v
              exact (hthis a).mono hVL
                (Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le ht (le_max_right _ _)))
            · exact Approximable.mono hVL
                (Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le ht (le_max_left _ _)))
                (hprev v hvk (by dsimp [i] at hvi; omega) a)
          · filter_upwards [hvalid] with x hv
            rcases hv with ⟨hPV, _, _, _, _, hs, hp⟩
            exact ⟨hPV, hs, fun p hp' => by
              obtain ⟨hp1, hp2, hr, hx⟩ := hp p hp'
              exact ⟨hp1, hp2, hr, hx i hi hik⟩⟩
          · filter_upwards [hvalid, hprev, hg.1.eventually_ge_atTop 2, hg.2.1]
              with x hv hprev ht hpos
            rcases hv with ⟨hPV, hd, hM, hMq, hU, _, _⟩
            intro v hv
            obtain ⟨hiv, hvk⟩ := Finset.mem_Ioc.mp hv
            exact matrixApproximationBudget ht hA hB ((zero_lt_one.trans hpos.2).trans_le hPV)
              hd hM hMq ((data x).transition i) (hU i) ((data x).coefficient v)
              (hprev v hvk (by dsimp [i] at hiv; omega))
        · refine ⟨B, hB, ?_⟩
          intro ι l t h P V data hg hV hvalid
          filter_upwards [hrec l t h P V data hg hV hvalid, hg.1.eventually_ge_atTop 0]
            with x hprev ht
          intro v hvk _ a
          by_cases hv : v = 0
          · subst v
            exact approximable_constant _ _ _ (Real.one_le_exp (Real.rpow_nonneg ht B))
          · exact hprev v hvk (by omega) a
  exact recov (k + 1)

/-- Clear the denominators for the entire array after descent. -/
theorem recoverProjectedCommonDenominator :
    MiddleGluingScalarSpec.recoverProjectedCommonDenominatorStatement := by
  intro k j hj c d A hc hcd hA
  obtain ⟨B, hB, recover⟩ := recoverAllProjectedDegrees k j hj c d A hc hcd hA
  let C := B + (A + 1)
  have hBC : B ≤ C := by dsimp [C]; linarith
  refine ⟨C, hB.trans_le hBC, ?_⟩
  intro ι l t h P V data growth scale valid
  filter_upwards [recover l t h P V data growth scale valid, valid,
    growth.1.eventually_ge_atTop (max 1 (k + 1 : ℕ)), growth.2.1] with x hrec hvalid ht hpos
  have ht1 : 1 ≤ t x := (le_max_left _ _).trans ht
  have htk : (↑(k + 1 : ℕ) : ℝ) ≤ t x := (le_max_right _ _).trans ht
  have ht0 : 0 < t x := zero_lt_one.trans_le ht1
  let I := Fin (k + 1) × Fin (data x).dim
  let Q := Real.exp (t x ^ B)
  have hQ : 1 ≤ Q := Real.one_le_exp (Real.rpow_nonneg ht0.le _)
  have happrox (s : I) :
      Approximable s.1.val Q (V x) ((data x).coefficient s.1.val s.2) :=
    hrec s.1.val (Nat.le_of_lt_succ s.1.isLt) (by omega) s.2
  obtain ⟨q, z, hq, hden, herr⟩ :=
    commonApproximation Q (V x) (fun s : I => s.1.val)
      (fun s => (data x).coefficient s.1.val s.2) hQ happrox
  have hcard : (Fintype.card I : ℝ) ≤ t x ^ (A + 1) := by
    dsimp [I]
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul,
      Real.rpow_add_one ht0.ne']
    rw [mul_comm (t x ^ A)]
    exact mul_le_mul htk hvalid.2.1 (Nat.cast_nonneg _) ht0.le
  refine ⟨q, fun i a => z (i, a), hq, hden.trans (exponentialPower ht0
    (Real.exp_nonneg _) le_rfl hcard), ?_⟩
  intro i a
  exact (herr (i, a)).trans (div_le_div_of_nonneg_right
    (Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le ht1 hBC))
    (pow_nonneg ((zero_le_one.trans hpos.2.le).trans hvalid.1) _))

end

end LocalUniformity.MiddleGluingScalar
