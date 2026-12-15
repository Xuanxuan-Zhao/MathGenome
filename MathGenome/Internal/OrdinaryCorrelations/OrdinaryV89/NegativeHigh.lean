import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.NegativeHigh
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.PeriodicDerivative
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter Finset Complex
open scoped Topology

namespace OrdinaryV89.NegativeHigh

open Specs.OrdinaryV89.FirstDifference

noncomputable section

private def spectral (σ v : ℝ) : ℂ := (σ : ℂ) - (v : ℂ) * I

@[simp] private lemma spectral_re (σ v : ℝ) : (spectral σ v).re = σ := by
  simp [spectral, mul_re]

@[simp] private lemma spectral_im (σ v : ℝ) : (spectral σ v).im = -v := by
  simp [spectral, mul_im]

private lemma spectral_norm_le {σ v : ℝ} (hσ : 0 ≤ σ) :
    ‖spectral σ v‖ ≤ σ + |v| := by
  simpa [spectral, norm_mul, abs_of_nonneg hσ] using
    (norm_sub_le (σ : ℂ) ((v : ℂ) * I))

private lemma coefficient_norm {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ZMod q) :
    ‖χ n ^ 2‖ ≤ 1 := by
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)

private lemma weighted_term (c : ℕ → ℂ) (σ v : ℝ) {n : ℕ} (hn : 0 < n) :
    LSeries.term c (spectral σ v) n =
      (↑((n : ℝ) ^ (-σ)) : ℂ) * (c n * phase (v * Real.log n)) := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  rw [LSeries.term_of_ne_zero hn.ne', div_eq_mul_inv, ← cpow_neg, ← ofReal_natCast,
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr hp.ne'), ← ofReal_log hp.le, phase,
    Real.rpow_def_of_pos hp, ofReal_exp]
  rw [show (↑(Real.log (n : ℝ)) : ℂ) * -spectral σ v =
      ↑(Real.log (n : ℝ) * -σ) + (↑(v * Real.log (n : ℝ)) : ℂ) * I by
        simp only [spectral, ofReal_mul, ofReal_neg]
        ring, Complex.exp_add]
  ring

private lemma initial_sum (c : ℕ → ℂ) (hc : ∀ n, ‖c n‖ ≤ 1)
    {σ v : ℝ} (hσ : 1 ≤ σ) (N : ℕ) :
    ‖∑ n ∈ Icc 1 N, LSeries.term c (spectral σ v) n‖ ≤ 1 + Real.log N := by
  refine (norm_sum_le _ _).trans (le_trans (b := ∑ n ∈ Icc 1 N, (n : ℝ)⁻¹) (sum_le_sum fun n hn ↦ ?_) ?_)
  · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
    have hp : (0 : ℝ) < n := zero_lt_one.trans_le hn'
    rw [LSeries.norm_term_eq, ite_eq_right (Nat.ne_of_gt (Nat.zero_lt_one.trans_le (mem_Icc.mp hn).1)), spectral_re]
    calc
      ‖c n‖ / (n : ℝ) ^ σ ≤ 1 / (n : ℝ) ^ σ := by
        gcongr
        exact hc n
      _ ≤ (n : ℝ)⁻¹ := by
        rw [← one_div]
        apply one_div_le_one_div_of_le (by positivity)
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn' hσ
  · have h := harmonic_le_one_add_log N
    rw [harmonic_eq_sum_Icc, Rat.cast_sum] at h
    simpa only [Rat.cast_inv, Rat.cast_natCast] using h

private lemma weight_variation {σ : ℝ} (hσ : 0 ≤ σ) (p q : ℤ)
    (hp : 0 < p) (hpq : p ≤ q) :
    ∑ n ∈ Ico p q, ‖(↑(((n + 1 : ℤ) : ℝ) ^ (-σ)) : ℂ) -
      ↑((n : ℝ) ^ (-σ))‖ = (p : ℝ) ^ (-σ) - (q : ℝ) ^ (-σ) := by
  let f : ℤ → ℝ := fun n => (n : ℝ) ^ (-σ)
  have htel : ∀ k : ℕ, ∑ n ∈ Ico p (p + k), (f n - f (n + 1)) =
      f p - f (p + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, ← add_assoc, ← sum_Ico_add_eq_sum_Ico_add_one (by omega), ih]
      ring
  have he : p + ((q-p).toNat : ℤ) = q := by omega
  have ht := htel (q-p).toNat
  rw [he] at ht
  refine Eq.trans (sum_congr rfl ?_) ht

  intro n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hp.trans_le (mem_Ico.mp hn).1
  have hmono : (((n + 1 : ℤ) : ℝ) ^ (-σ)) ≤ (n : ℝ) ^ (-σ) :=
    Real.rpow_le_rpow_of_nonpos hn' (by push_cast; linarith) (neg_nonpos.mpr hσ)
  rw [← ofReal_sub, norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hmono)]
  dsimp [f]
  ring

open Classical in
/-- Apply the weighted derivative estimate on one dyadic block. -/
private lemma dyadic_block {B α δ K : ℝ}
    (hbound : ∀ (Y v : ℝ) (r : ℕ) (ξ w : ℤ → ℂ) (J : Set ℝ) (S V : ℝ),
        0 < r → (r : ℝ) ≤ Y ^ (1 / 2 : ℝ) →
        Y ^ α ≤ |v| → |v| ≤ Y ^ B →
        Function.Periodic ξ (r : ℤ) → (∀ n, ‖ξ n‖ ≤ 1) →
        Convex ℝ J → J ⊆ Set.Icc (Y / 2) (3 * Y) →
        0 ≤ S → 0 ≤ V → (∀ n : ℤ, (n : ℝ) ∈ J → ‖w n‖ ≤ S) →
        (∀ p q : ℤ, (p : ℝ) ∈ J → (q : ℝ) ∈ J →
          ∑ n ∈ Ico p q, ‖w (n + 1) - w n‖ ≤ V) →
        ‖∑ᶠ n : ℤ, if (n : ℝ) ∈ J then
          w n * (ξ n * phase (v * Real.log n)) else 0‖
          ≤ (S + V) * (K * Y ^ (1 - δ)))
    {r : ℕ} (hr : 0 < r) (ξ : ℤ → ℂ)
    (hper : Function.Periodic ξ (r : ℤ)) (hξ : ∀ n, ‖ξ n‖ ≤ 1)
    {N : ℕ} (hN : 1 ≤ N) {σ v : ℝ} (hσ : 1 ≤ σ)
    (hrN : (r : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ))
    (hl : (N : ℝ) ^ α ≤ |v|) (hu : |v| ≤ (N : ℝ) ^ B) :
    ‖∑ n ∈ Ioc N (2*N), LSeries.term (fun n => ξ (n : ℤ)) (spectral σ v) n‖
      ≤ 2 * K * (N : ℝ) ^ (-δ) := by
  classical
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  let w : ℤ → ℂ := fun n => ↑((n : ℝ) ^ (-σ))
  let J := Set.Ioc (N : ℝ) (2 * N)
  have hsub : J ⊆ Set.Icc ((N : ℝ) / 2) (3 * N) := by
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hweight : ∀ n : ℤ, (n : ℝ) ∈ J → (n : ℝ) ^ (-σ) ≤ (N : ℝ) ^ (-1 : ℝ) := by
    intro n hn
    calc
      _ ≤ (N : ℝ) ^ (-σ) :=
        Real.rpow_le_rpow_of_nonpos hNp hn.1.le (by linarith)
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hNr (by linarith)
  have hs : ∀ n : ℤ, (n : ℝ) ∈ J → ‖w n‖ ≤ (N : ℝ) ^ (-1 : ℝ) := by
    intro n hn
    have hn' : (0 : ℝ) < n := hNp.trans hn.1
    simpa [w, abs_of_nonneg (Real.rpow_nonneg hn'.le _)] using hweight n hn
  have hv : ∀ p q : ℤ, (p : ℝ) ∈ J → (q : ℝ) ∈ J →
      ∑ n ∈ Ico p q, ‖w (n + 1) - w n‖ ≤ (N : ℝ) ^ (-1 : ℝ) := by
    intro p q hp hq
    by_cases hpq : p ≤ q
    · have hp' : (0 : ℤ) < p := by exact_mod_cast hNp.trans hp.1
      dsimp [w]
      rw [weight_variation (by linarith) p q hp' hpq]
      exact (sub_le_self _ (Real.rpow_nonneg (hNp.trans hq.1).le _)).trans (hweight p hp)
    · simp [Ico_eq_empty_of_le (le_of_not_ge hpq), Real.rpow_nonneg hNp.le]
  have h := hbound N v r ξ w J _ _ hr hrN hl hu hper hξ
    (convex_Ioc _ _) hsub (Real.rpow_nonneg hNp.le _) (Real.rpow_nonneg hNp.le _) hs hv
  let e : ℕ ↪ ℤ := ⟨Nat.cast, Nat.cast_injective⟩
  have he (n : ℤ) : n ∈ (Ioc N (2*N)).map e ↔ (n : ℝ) ∈ J := by
    rw [Finset.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      change (N : ℝ) < ((a : ℤ) : ℝ) ∧ ((a : ℤ) : ℝ) ≤ 2 * N
      exact ⟨by exact_mod_cast (mem_Ioc.mp ha).1, by exact_mod_cast (mem_Ioc.mp ha).2⟩
    · intro hn
      have h' : (0 : ℤ) ≤ n := by exact_mod_cast (hNp.trans hn.1).le
      refine ⟨n.toNat, mem_Ioc.mpr ⟨?_, ?_⟩, Int.toNat_of_nonneg h'⟩
      · have ha := hn.1
        rwa [← Int.toNat_of_nonneg h', Int.cast_natCast, Nat.cast_lt] at ha
      · have ha := hn.2
        rwa [← Int.toNat_of_nonneg h', Int.cast_natCast, ← Nat.cast_ofNat (R := ℝ),
          ← Nat.cast_mul, Nat.cast_le] at ha
  rw [finsum_eq_sum_of_support_subset (s := (Ioc N (2*N)).map e)] at h
  · rw [sum_map] at h
    have heq : (∑ n ∈ Ioc N (2*N), @ite ℂ ((e n : ℝ) ∈ J)
          (Classical.propDecidable _) (w (e n) * (ξ (e n) * phase (v * Real.log (e n : ℝ)))) 0) =
        ∑ n ∈ Ioc N (2*N), LSeries.term (fun n => ξ (n : ℤ)) (spectral σ v) n := by
      apply sum_congr rfl
      intro n hn
      have hmem : (e n : ℝ) ∈ J := (he (e n)).mp (mem_map.mpr ⟨n, hn, rfl⟩)
      rw [ite_eq_left hmem,
        weighted_term _ _ _ ((Nat.zero_le N).trans_lt (mem_Ioc.mp hn).1)]
      simp [w, e, Function.Embedding.coeFn_mk]
    rw [heq] at h
    convert h using 1
    rw [← two_mul, show (2 * (N : ℝ) ^ (-1 : ℝ)) * (K * (N : ℝ) ^ (1 - δ)) =
      (2*K) * ((N : ℝ) ^ (-1 : ℝ) * (N : ℝ) ^ (1 - δ)) by ring,
      ← Real.rpow_add hNp]
    ring_nf
  · intro n hn
    by_contra hnot
    exact hn (ite_eq_right (mt (he n).mpr hnot))

private def periodMean (q : ℕ) (c : ℕ → ℂ) : ℂ :=
  (∑ n ∈ range q, c n) / q

private lemma norm_periodMean {q : ℕ} (hq : 0 < q) (c : ℕ → ℂ)
    (hc : ∀ n, ‖c n‖ ≤ 1) : ‖periodMean q c‖ ≤ 1 := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  rw [periodMean, norm_div, Complex.norm_natCast, div_le_iff₀ hqr, one_mul]
  exact (norm_sum_le _ _).trans (by simpa using (sum_le_sum (s := range q) fun n _ => hc n))

/-- The mean is exact on complete periods. The incomplete period and rounding
of the real endpoint contribute at most two periods and one term. -/
private lemma periodic_discrepancy {q : ℕ} (hq : 0 < q) (c : ℕ → ℂ)
    (hc : ∀ n, ‖c n‖ ≤ 1) (hper : Function.Periodic c q)
    {x : ℝ} (hx : 0 ≤ x) :
    ‖(∑ n ∈ Icc 0 ⌊x⌋₊, c n) - periodMean q c * (x : ℂ)‖ ≤ 2*q + 1 := by
  let m := periodMean q c
  let d := fun n => c n - m
  have hd (n : ℕ) : ‖d n‖ ≤ 2 := (norm_sub_le _ _).trans (by
    linarith [hc n, norm_periodMean hq c hc])
  have hdper : Function.Periodic d q := fun n => by simp [d, hper n]
  have hmean : ∑ n ∈ range q, d n = 0 := by
    simp only [d, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, m, periodMean]
    rw [mul_div_cancel₀ _ (by exact_mod_cast hq.ne'), sub_self]
  have hblock (j : ℕ) : ∑ n ∈ range (j*q), d n = 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_mul, sum_range_add, ih, zero_add]
      convert hmean using 1
      exact sum_congr rfl fun n _ => by simpa only [Nat.cast_id, add_comm (j*q)] using (hdper.nat_mul j n)
  have hshort (k : ℕ) : ‖∑ n ∈ range k, d n‖ ≤ 2*q := by
    have he := Nat.div_add_mod k q
    conv_lhs => rw [← he, mul_comm q (k/q), sum_range_add, hblock, zero_add]
    rw [sum_congr rfl (fun n _ => hdper.nat_mul (k/q) n |> fun h => by simpa [add_comm] using h)]
    exact (norm_sum_le _ _).trans (by
      calc
        _ ≤ ∑ _ ∈ range (k % q), (2 : ℝ) := sum_le_sum fun n _ => hd n
        _ ≤ _ := by
          simp only [sum_const, card_range, nsmul_eq_mul]
          have hh : (↑(k % q) : ℝ) ≤ q := by exact_mod_cast (Nat.mod_lt k hq).le
          linarith)
  let k := ⌊x⌋₊ + 1
  have hcast : (x : ℝ) ≤ k ∧ (k : ℝ) ≤ x + 1 := by
    dsimp [k]
    push_cast
    exact ⟨(Nat.lt_floor_add_one x).le, by linarith [Nat.floor_le hx]⟩
  have hdiff : ‖(k : ℂ) - (x : ℂ)‖ ≤ 1 := by
    rw [← ofReal_natCast, ← ofReal_sub, norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hcast.1)]
    linarith [hcast.2]
  rw [show Icc 0 ⌊x⌋₊ = range k by ext n; simp [k]]
  rw [show (∑ n ∈ range k, c n) - m * (x : ℂ) =
      (∑ n ∈ range k, d n) + m * ((k : ℂ)-(x : ℂ)) by
    simp [d, sum_sub_distrib, nsmul_eq_mul]
    ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  exact add_le_add (hshort k) (by nlinarith [mul_le_mul_of_nonneg_left hdiff (norm_nonneg (periodMean q c)), norm_periodMean hq c hc])

open MeasureTheory in
/-- Abel summation above the squared frequency. Integrate the linear mean
term explicitly and bound the discrepancy using an integrable derivative. -/
private lemma tail_sum {q : ℕ} (hq : 0 < q) (c : ℕ → ℂ)
    (hc : ∀ n, ‖c n‖ ≤ 1) (hper : Function.Periodic c q)
    {σ v : ℝ} (hσ : 1 < σ) (hσ₂ : σ ≤ 2) (hv : 1 ≤ |v|)
    {N M : ℕ} (hNM : N ≤ M) (hNv : |v| ^ 2 ≤ (N : ℝ)) :
    ‖∑ n ∈ Ioc N M, LSeries.term c (spectral σ v) n‖ ≤ 2 + 5 * (2*q + 1) := by
  let a := -spectral σ v
  let f : ℝ → ℂ := fun x => (x : ℂ) ^ a
  let μ := periodMean q c
  let S : ℝ → ℂ := fun x => ∑ n ∈ Icc 0 ⌊x⌋₊, c n
  let E : ℝ → ℂ := fun x => S x - μ * (x : ℂ)
  let D : ℝ := 2*q + 1
  let J := Set.Ioc (N : ℝ) (M : ℝ)
  have hN : (1 : ℝ) ≤ N := by nlinarith
  have hNp : (0 : ℝ) < N := zero_lt_one.trans_le hN
  have hNM' : (N : ℝ) ≤ M := by exact_mod_cast hNM
  have ha : a.re < -1 := by simpa only [a, neg_re, spectral_re, neg_lt_neg_iff] using hσ
  have ha₀ : a ≠ 0 := by intro h; rw [h, zero_re] at ha; linarith
  have ha₁ : a ≠ -1 := by intro h; rw [h, neg_re, one_re] at ha; linarith
  have hnorma : ‖a‖ ≤ σ + |v| := by
    simpa only [a, norm_neg] using spectral_norm_le (show 0 ≤ σ by linarith)
  have haD : ‖a‖ ≤ 3 * (N : ℝ) := by
    nlinarith
  have hμ : ‖μ‖ ≤ 1 := norm_periodMean hq c hc
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hE {x : ℝ} (hx : 0 ≤ x) : ‖E x‖ ≤ D := periodic_discrepancy hq c hc hper hx
  have hder {x : ℝ} (hx : 0 < x) : HasDerivAt f (a * (x : ℂ) ^ (a-1)) x :=
    hasDerivAt_ofReal_cpow_const hx.ne' ha₀
  have hderEq {x : ℝ} (hx : 0 < x) : deriv f x = a * (x : ℂ) ^ (a-1) := (hder hx).deriv
  have hf {x : ℝ} (hx : 1 ≤ x) : ‖f x‖ ≤ 1 := by
    dsimp only [f]
    rw [norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le hx)]
    exact Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith)
  have hboundary {x : ℝ} (hx : 1 ≤ x) : ‖f x * E x‖ ≤ D := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hf hx) (norm_nonneg _)).trans
      (by simpa using hE (zero_le_one.trans hx))
  have hdiff : ∀ x ∈ Set.Icc (N : ℝ) M, DifferentiableAt ℝ f x :=
    fun x hx => (hder (hNp.trans_le hx.1)).differentiableAt
  have hin : IntegrableOn (deriv f) (Set.Icc (N : ℝ) M) := by
    apply ContinuousOn.integrableOn_Icc
    apply ContinuousOn.congr (continuousOn_const.mul ?_)
      (fun x hx => hderEq (hNp.trans_le hx.1))
    exact fun x hx => (continuousAt_ofReal_cpow_const x _
      (Or.inr (hNp.trans_le hx.1).ne')).continuousWithinAt
  have hS : IntegrableOn (fun x => deriv f x * S x) J :=
    (integrableOn_mul_sum_Icc c hNp.le hin).mono_set Set.Ioc_subset_Icc_self
  have hm : IntegrableOn (fun x => deriv f x * (μ * (x : ℂ))) J := by
    apply IntegrableOn.mono_set _ Set.Ioc_subset_Icc_self
    apply ContinuousOn.integrableOn_Icc
    apply ContinuousOn.mul _ (continuousOn_const.mul Complex.continuous_ofReal.continuousOn)
    apply ContinuousOn.congr (continuousOn_const.mul ?_)
      (fun x hx => hderEq (hNp.trans_le hx.1))
    exact fun x hx => (continuousAt_ofReal_cpow_const x _
      (Or.inr (hNp.trans_le hx.1).ne')).continuousWithinAt
  have hsplit : (∫ x in J, deriv f x * E x) =
      (∫ x in J, deriv f x * S x) - (a*μ) * (∫ x in J, f x) := by
    simp only [E, mul_sub, integral_sub hS hm]
    congr 1
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := J) measurableSet_Ioc] with x hx
    have hp : 0 < x := hNp.trans hx.1
    have hpow : (x : ℂ) ^ (a-1) * (x : ℂ) = f x := by
      calc
        _ = (x : ℂ) ^ (a-1) * (x : ℂ) ^ (1 : ℂ) := by rw [Complex.cpow_one]
        _ = _ := by rw [← Complex.cpow_add _ _ (ofReal_ne_zero.mpr hp.ne'), sub_add_cancel]
    rw [hderEq hp]
    calc _ = (a*μ) * ((x : ℂ) ^ (a-1) * (x : ℂ)) := by ring
         _ = _ := by rw [hpow]
  have hdom : IntegrableOn (fun x : ℝ => x ^ (-2 : ℝ)) (Set.Ioi (N : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hNp
  have hiE : ‖∫ x in J, deriv f x * E x‖ ≤ 3 * D := by
    calc
      _ ≤ ∫ x in J, (‖a‖ * D) * x ^ (-2 : ℝ) := by
        apply norm_integral_le_of_norm_le
          ((hdom.mono_set (fun x hx => hx.1 : J ⊆ Set.Ioi (N : ℝ))).const_mul _)
        filter_upwards [ae_restrict_mem (μ := volume) (s := J) measurableSet_Ioc] with x hx
        have hx1 : 1 ≤ x := hN.trans hx.1.le
        rw [norm_mul, hderEq (zero_lt_one.trans_le hx1), norm_mul,
          norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le hx1), sub_re, one_re]
        have hh := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : a.re - 1 ≤ -2)
        calc
          ‖a‖ * x ^ (a.re - 1) * ‖E x‖ ≤ ‖a‖ * x ^ (-2 : ℝ) * D := by
            gcongr
            exact hE (zero_le_one.trans hx1)
          _ = _ := by ring
      _ ≤ (‖a‖ * D) * (1 / (N : ℝ)) := by
        rw [integral_const_mul]
        gcongr
        calc
          (∫ x in J, x ^ (-2 : ℝ)) ≤ ∫ x in Set.Ioi (N : ℝ), x ^ (-2 : ℝ) := by
            refine setIntegral_mono_set hdom ?_ (ae_of_all _ fun x hx => hx.1)
            filter_upwards [ae_restrict_mem (μ := volume) (s := Set.Ioi (N : ℝ)) measurableSet_Ioi]
              with x hx
            exact Real.rpow_nonneg (hNp.trans hx).le _
          _ = _ := by
            rw [integral_Ioi_rpow_of_lt (by norm_num) hNp]
            norm_num
            rw [Real.rpow_neg_one]
      _ ≤ _ := by
        rw [← mul_div_assoc, div_le_iff₀ hNp]
        nlinarith [mul_le_mul_of_nonneg_right haD hD]
  have hprim : (∫ x in J, f x) =
      ((↑(M : ℝ) : ℂ) ^ (a+1) - (↑(N : ℝ) : ℂ) ^ (a+1)) / (a+1) := by
    rw [← intervalIntegral.integral_of_le hNM']
    exact integral_cpow (Or.inr ⟨ha₁, by simp [Set.uIcc_of_le hNM', hNp.not_ge]⟩)
  have hconst : ‖μ * (∫ x in J, f x)‖ ≤ 2 := by
    have hden : 1 ≤ ‖a+1‖ := hv.trans (by
      simpa [a] using Complex.abs_im_le_norm (a+1))
    have hpow {x : ℝ} (hx : 1 ≤ x) : ‖(x : ℂ) ^ (a+1)‖ ≤ 1 := by
      rw [norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le hx), add_re, one_re]
      exact Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith)
    rw [hprim, norm_mul, norm_div]
    calc
      _ ≤ 1 * (2 / ‖a+1‖) := by
        gcongr
        exact (norm_sub_le _ _).trans (by linarith [hpow hN, hpow (hN.trans hNM')])
      _ ≤ _ := by rw [one_mul, div_le_iff₀ (zero_lt_one.trans_le hden)]; linarith
  have hform : (∑ n ∈ Ioc N M, LSeries.term c (spectral σ v) n) =
      (f M * E M - f N * E N) - (∫ x in J, deriv f x * E x) +
        μ * (∫ x in J, f x) := by
    have hab := sum_mul_eq_sub_sub_integral_mul' c hNM hdiff hin
    have hsum : (∑ n ∈ Ioc N M, LSeries.term c (spectral σ v) n) =
        ∑ n ∈ Ioc N M, f n * c n := by
      apply sum_congr rfl
      intro n hn
      have hn0 : n ≠ 0 := Nat.ne_of_gt ((Nat.zero_le N).trans_lt (mem_Ioc.mp hn).1)
      rw [LSeries.term_of_ne_zero hn0, div_eq_mul_inv, ← cpow_neg]
      simp [f, a, mul_comm]
    rw [hsum, hab, hsplit]
    have hSM : S M = ∑ k ∈ Icc 0 M, c k := by simp [S]
    have hSN : S N = ∑ k ∈ Icc 0 N, c k := by simp [S]
    rw [← hSM, ← hSN]
    change f M * S M - f N * S N - (∫ x in J, deriv f x * S x) = _
    have hrel {x : ℝ} (hx : 0 < x) : (x : ℂ) ^ (a+1) = f x * (x : ℂ) := by
      dsimp only [f]
      rw [Complex.cpow_add _ _ (ofReal_ne_zero.mpr hx.ne'), Complex.cpow_one]
    unfold E
    rw [hprim, hrel hNp, hrel (hNp.trans_le hNM')]
    field_simp [show a + 1 ≠ 0 by intro h; apply ha₁; linear_combination h]
    ring
  rw [hform]
  have hleft := (norm_sub_le (f M * E M) (f N * E N)).trans
    (add_le_add (hboundary (hN.trans hNM')) (hboundary hN))
  have hmain := (norm_sub_le _ (∫ x in J, deriv f x * E x)).trans (add_le_add hleft hiE)
  have := (norm_add_le _ _).trans (add_le_add hmain hconst)
  dsimp only [D] at this
  linarith

private def dyadicExponent (u b : ℝ) : ℕ := ⌈b * Real.log u / Real.log 2⌉₊

private lemma dyadic_le_iff {u b : ℝ} (hu : 0 < u) (j : ℕ) :
    u ^ b ≤ (2 : ℝ) ^ j ↔ b * Real.log u / Real.log 2 ≤ (j : ℝ) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_le_iff₀ h2, ← Real.log_rpow hu, ← Real.log_pow]
  exact (Real.log_le_log_iff (Real.rpow_pos_of_pos hu _) (by positivity)).symm

private lemma dyadic_lo {u b : ℝ} (hu : 0 < u) :
    u ^ b ≤ (2 : ℝ) ^ dyadicExponent u b :=
  (dyadic_le_iff hu _).mpr (Nat.le_ceil _)

private lemma dyadic_log_hi {u b : ℝ} (hu : 1 ≤ u) (hb : 0 ≤ b) :
    Real.log ((2 : ℝ) ^ dyadicExponent u b) ≤ b * Real.log u + Real.log 2 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.log_pow]
  have h := (Nat.ceil_lt_add_one (div_nonneg (mul_nonneg hb (Real.log_nonneg hu)) h2.le)).le
  have hh := mul_le_mul_of_nonneg_right h h2.le
  dsimp only [dyadicExponent]
  convert hh using 1
  field_simp

private lemma dyadic_sum (F : ℕ → ℂ) {a b : ℕ} (hab : a ≤ b) :
    (∑ j ∈ Ico a b, ∑ n ∈ Ioc (2^j) (2*(2^j)), F n) =
      ∑ n ∈ Ioc (2^a) (2^b), F n := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [sum_Ico_succ_top hab, ih]
    simp_rw [← pow_succ' (2 : ℕ)]
    exact sum_Ioc_consecutive F (Nat.pow_le_pow_right (by decide) hab)
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))

/-- For fixed period and cutoff exponent, the full series is bounded by
the logarithmic contribution from the initial terms plus a constant. -/
private lemma dirichlet_series_bound {q : ℕ} (hq : 0 < q) (ξ : ℤ → ℂ)
    (hξ : ∀ n, ‖ξ n‖ ≤ 1) (hper : Function.Periodic ξ (q : ℤ))
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) :
    ∃ C : ℝ, ∀ {σ v : ℝ}, 1 < σ → σ ≤ 2 → 1 ≤ |v| →
      (q : ℝ)^2 ≤ |v| ^ ε →
      ‖LSeries (fun n => ξ (n : ℤ)) (spectral σ v)‖ ≤ ε * Real.log |v| + C := by
  have hB : (1 : ℝ) ≤ 1 / ε := (le_div_iff₀ hε).2 (by linarith)
  obtain ⟨δ, K, hδ, hK, hbound⟩ :=
    OrdinaryV89.PeriodicDerivative.weightedPeriodicDerivativeEstimate
      (1/ε) (1/3) hB (by norm_num) (by norm_num)
  let R := (2 : ℝ) ^ (-δ)
  have hR₀ : 0 ≤ R := Real.rpow_nonneg (by norm_num) _
  have hR₁ : R < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hδ)
  refine ⟨1 + Real.log 2 + 2*K*(1-R)⁻¹ + (2 + 5*(2*q+1)), ?_⟩
  intro σ v hσ hσ₂ hv hqv
  let u := |v|
  have hu : 0 < u := zero_lt_one.trans_le hv
  let a := dyadicExponent u ε
  let b := dyadicExponent u 2
  have hab : a ≤ b := by
    apply Nat.ceil_mono
    apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.log_nonneg hv)
  let c : ℕ → ℂ := fun n => ξ (n : ℤ)
  let F := LSeries.term c (spectral σ v)
  have hcp : Function.Periodic c q := fun n => by simpa [c] using hper (n : ℤ)
  have hcn : ∀ n, ‖c n‖ ≤ 1 := fun n => hξ n
  have htend : Tendsto (fun M : ℕ => ∑ n ∈ Icc 1 M, F n) atTop
      (𝓝 (LSeries c (spectral σ v))) := by
    have hs := LSeriesSummable_of_bounded_of_one_lt_re (f := c) (fun n _ => hcn n)
      (show 1 < (spectral σ v).re by simpa only [spectral_re] using hσ)
    have ht := (Summable.hasSum hs).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    refine ht.congr (fun M => ?_)
    change (∑ n ∈ range (M+1), F n) = ∑ n ∈ Icc 1 M, F n
    rw [show range (M+1) = Icc 0 M by ext n; simp,
      ← sum_Ioc_add_eq_sum_Icc (Nat.zero_le M),
      show Ioc 0 M = Icc 1 M by ext n; simp [Nat.succ_le_iff]]
    simp [F]
  -- Round both cutoffs up to powers of two.
  have hstart : ‖∑ n ∈ Icc 1 (2^a), F n‖ ≤ 1 + ε * Real.log u + Real.log 2 := by
    refine (initial_sum c hcn hσ.le (2^a)).trans ?_
    push_cast
    linarith [dyadic_log_hi hv hε.le]
  have hmid : ‖∑ n ∈ Ioc (2^a) (2^b), F n‖ ≤ 2*K*(1-R)⁻¹ := by
    rw [← dyadic_sum F hab]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ j ∈ Ico a b, 2*K*R^j := by
        apply sum_le_sum
        intro j hj
        let Y : ℝ := (2 : ℝ) ^ j
        have hY : 1 ≤ Y := one_le_pow₀ (by norm_num)
        have hlow : u ^ ε ≤ Y := (dyadic_lo hu).trans
          (pow_le_pow_right₀ (by norm_num) (mem_Ico.mp hj).1)
        have hhigh : Y ≤ u ^ (2:ℝ) := le_of_not_ge fun h =>
          (not_le_of_gt (Nat.lt_ceil.mp (mem_Ico.mp hj).2)) ((dyadic_le_iff hu j).mp h)
        have hqY : (q : ℝ) ≤ Y ^ (1/2:ℝ) := by
          calc
            _ = (((q : ℝ)^2) ^ (1/2:ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
              norm_num
            _ ≤ _ := Real.rpow_le_rpow (by positivity) (hqv.trans hlow) (by norm_num)
        have hl : Y ^ (1/3:ℝ) ≤ u := by
          calc
            _ ≤ (u ^ (2:ℝ)) ^ (1/3:ℝ) := Real.rpow_le_rpow
              (zero_le_one.trans hY) hhigh (by norm_num)
            _ ≤ u := by
              rw [← Real.rpow_mul hu.le]
              simpa using Real.rpow_le_rpow_of_exponent_le hv (show (2:ℝ)*(1/3) ≤ 1 by norm_num)
        have hh : u ≤ Y ^ (1/ε) := by
          calc
            u = (u ^ ε) ^ (1/ε) := by
              rw [← Real.rpow_mul hu.le, mul_one_div_cancel hε.ne', Real.rpow_one]
            _ ≤ _ := Real.rpow_le_rpow (by positivity) hlow (by positivity)
        have h := dyadic_block hbound hq ξ hper hξ
          (one_le_pow₀ (by decide) : 1 ≤ (2:ℕ)^j) hσ.le
          (by simpa using hqY) (by simpa using hl) (by simpa using hh)
        convert h using 1
        push_cast
        dsimp only [R]
        have hhpow : ((2 : ℝ) ^ (-δ)) ^ j = ((2 : ℝ) ^ j) ^ (-δ) := by
          calc
            _ = ((2 : ℝ) ^ (-δ)) ^ (j : ℝ) := (Real.rpow_natCast _ _).symm
            _ = (2 : ℝ) ^ (-δ * (j : ℝ)) := (Real.rpow_mul (by norm_num) _ _).symm
            _ = (2 : ℝ) ^ ((j : ℝ) * -δ) := by rw [mul_comm]
            _ = ((2 : ℝ) ^ (j : ℝ)) ^ (-δ) := Real.rpow_mul (by norm_num) _ _
            _ = _ := by rw [Real.rpow_natCast]
        rw [hhpow]
      _ ≤ _ := by
        rw [← mul_sum, ← tsum_geometric_of_lt_one hR₀ hR₁]
        gcongr
        exact (summable_geometric_of_lt_one hR₀ hR₁).sum_le_tsum _ fun n _ => pow_nonneg hR₀ n
  refine le_of_tendsto htend.norm ?_
  filter_upwards [eventually_ge_atTop ((2:ℕ)^b)] with M hM
  have hs₁ : 1 ≤ (2:ℕ)^a := one_le_pow₀ (by decide)
  have hs₂ : (2:ℕ)^a ≤ (2:ℕ)^b := Nat.pow_le_pow_right (by decide) hab
  have hsum : (∑ n ∈ Icc 1 M, F n) =
      (∑ n ∈ Icc 1 (2^a), F n) + (∑ n ∈ Ioc (2^a) (2^b), F n) +
        (∑ n ∈ Ioc (2^b) M, F n) := by
    have hzero (k : ℕ) : Icc 1 k = Ioc 0 k := by ext n; simp [Nat.succ_le_iff]
    simp_rw [hzero]
    rw [add_assoc, sum_Ioc_consecutive F hs₂ hM,
      sum_Ioc_consecutive F (Nat.zero_le _) (hs₂.trans hM)]
  have htail := tail_sum hq c hcn hcp hσ hσ₂ hv hM (by
    push_cast
    simpa only [Real.rpow_two] using (dyadic_lo (b := 2) hu))
  rw [hsum]
  have h := (norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add hstart hmid)) htail)
  dsimp only [u] at h
  linarith

/-- The high-frequency estimate for the squared-character series in Theorem 25.3. -/
theorem negativeHighEstimate : Specs.OrdinaryV89.NegativeHigh.NegativeHighEstimate := by
  intro q _ χ A hA ι l X t hX ht hheight
  let ξ : ℤ → ℂ := fun n => χ (n : ZMod q) ^ 2
  have hper : Function.Periodic ξ (q : ℤ) := by
    intro n
    simp only [ξ, Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero]
  have hnorm : ∀ n, ‖ξ n‖ ≤ 1 := fun n => coefficient_norm χ n
  have hL : Tendsto (fun i => Real.log (X i)) l atTop := Real.tendsto_log_atTop.comp hX
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hc : (fun n : ℕ => characterSequence χ n ^ 2) = (fun n : ℕ => ξ (n : ℤ)) := by
    funext n
    simp [ξ, characterSequence, LocalUniformity.characterSequence]
  rw [hc]
  change Tendsto (fun i => ‖LSeries (fun n : ℕ => ξ (n : ℤ))
    (spectral (1 + 1 / Real.log (X i)) (2 * t i))‖ / Real.log (X i)) l (𝓝 0)
  apply tendsto_order.mpr
  constructor
  · intro x hx
    filter_upwards [hL.eventually_ge_atTop 1] with i hi
    exact hx.trans_le (div_nonneg (norm_nonneg _) (zero_le_one.trans hi))
  · intro η hη
    let ε := min (1/2 : ℝ) (η / (2*A))
    have hε : 0 < ε := lt_min (by norm_num) (by positivity)
    have hε₁ : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hεA : ε * A ≤ η/2 := by
      have h := (le_div_iff₀ (show 0 < 2*A by positivity)).mp
        (min_le_right (1/2 : ℝ) (η/(2*A)))
      dsimp only [ε]
      linarith
    obtain ⟨C, hC⟩ := dirichlet_series_bound hq ξ hnorm hper hε hε₁
    have hsmall : ∀ᶠ i in l, (ε * Real.log 2 + C) / Real.log (X i) < η/2 :=
      (tendsto_order.mp (hL.const_div_atTop (ε * Real.log 2 + C))).2 _ (by positivity)
    have hqv := ((tendsto_rpow_atTop hε).comp ht).eventually_ge_atTop ((q : ℝ)^2)
    filter_upwards [hsmall, hqv, ht.eventually_ge_atTop 1, hL.eventually_ge_atTop 1,
      hX.eventually_ge_atTop 1, hheight] with i hi hqi hvi hLi hXi hti
    have hLp : 0 < Real.log (X i) := zero_lt_one.trans_le hLi
    have hσ : 1 < 1 + 1 / Real.log (X i) := lt_add_of_pos_right _ (by positivity)
    have hσ₂ : 1 + 1 / Real.log (X i) ≤ 2 := by
      have := (div_le_iff₀ hLp).mpr (show 1 ≤ 1 * Real.log (X i) by simpa using hLi)
      linarith
    have htpos : 0 < |t i| := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hvi
      linarith
    have hlog : Real.log |2 * t i| ≤ Real.log 2 + A * Real.log (X i) := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
        Real.log_mul (by norm_num) htpos.ne', ← Real.log_rpow (zero_lt_one.trans_le hXi)]
      exact add_le_add le_rfl (Real.log_le_log htpos hti)
    have h := hC hσ hσ₂ hvi hqi
    calc
      _ ≤ (ε * Real.log |2 * t i| + C) / Real.log (X i) :=
        div_le_div_of_nonneg_right h hLp.le
      _ ≤ (ε * (Real.log 2 + A * Real.log (X i)) + C) / Real.log (X i) := by
        gcongr
      _ = ε * A + (ε * Real.log 2 + C) / Real.log (X i) := by
        field_simp
        ring
      _ < η := by linarith

end
end OrdinaryV89.NegativeHigh
