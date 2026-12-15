import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineLimconv
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineOpenCube
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineDivisorTail
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineLogRegroup
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApLp
import Mathlib.Analysis.Convex.Mul
import Mathlib.Algebra.Order.Floor.Div
import Batteries.Tactic.OpenPrivate

open Filter
open scoped BigOperators Topology

namespace OrdinaryV89.AffineLimconv

open AffineConvolutionsSpec (oddPart reverseCoefficient unitPhase)

open private unitPhase_bounded oddPart_bounded from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineOpenCube
open private reciprocalSum reciprocalSum_mono reciprocalSum_translate_pow_two
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineDivisorTail

noncomputable section

private def starts (R x : ℝ) : Finset ℕ := Finset.Ioc ⌊x⌋₊ ⌊R * x⌋₊

private def mean (R x : ℝ) (f : ℕ → ℝ) : ℝ :=
  ∑ n ∈ starts R x, ((n : ℝ)⁻¹ / log R) * f n

private theorem mean_eq (R x : ℝ) (f : ℕ → ℝ) :
    mean R x f = (∑ n ∈ starts R x, f n / (n : ℝ)) / log R := by
  simp only [mean, div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_congr rfl fun n _ => by ring

private theorem log_pos {R : ℝ} (hR : 2 ≤ R) : 0 < log R :=
  Real.log_pos (by linarith)

private theorem weight_nonneg {R : ℝ} (hR : 2 ≤ R) (n : ℕ) :
    0 ≤ (n : ℝ)⁻¹ / log R :=
  div_nonneg (by positivity) (log_pos hR).le

private theorem mean_nonneg {R x : ℝ} (hR : 2 ≤ R) {f : ℕ → ℝ}
    (hf : ∀ n, 0 ≤ f n) : 0 ≤ mean R x f :=
  Finset.sum_nonneg fun n _ => mul_nonneg (weight_nonneg hR n) (hf n)

private theorem mean_mono {R x : ℝ} (hR : 2 ≤ R) {f g : ℕ → ℝ}
    (h : ∀ n ∈ starts R x, f n ≤ g n) : mean R x f ≤ mean R x g :=
  Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (h n hn) (weight_nonneg hR n)

private theorem mean_const_mul (R x c : ℝ) (f : ℕ → ℝ) :
    mean R x (fun n => c * f n) = c * mean R x f := by
  simp only [mean, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ => by ring

private theorem mean_add (R x : ℝ) (f g : ℕ → ℝ) :
    mean R x (fun n => f n + g n) = mean R x f + mean R x g := by
  simp only [mean, mul_add, Finset.sum_add_distrib]

private theorem mean_sum {ι : Type*} (R x : ℝ) (S : Finset ι) (f : ι → ℕ → ℝ) :
    mean R x (fun n => ∑ i ∈ S, f i n) = ∑ i ∈ S, mean R x (f i) := by
  simp only [mean, Finset.mul_sum]
  exact Finset.sum_comm

private theorem cube_mean (s m : ℕ) (b : ArithmeticSequence) (x R : ℝ) :
    mean R x (A s m b) = logCubeAverage s m b x R := mean_eq R x _

private theorem mass_tendsto {R : ℝ} (hR : 2 ≤ R) :
    Tendsto (fun x => mean R x (fun _ => 1)) atTop (𝓝 1) := by
  simpa only [mean_eq, starts, one_div] using harmonic_window R hR

private theorem mass_bounds {R : ℝ} (hR : 2 ≤ R) :
    ∀ᶠ x in atTop, 0 < mean R x (fun _ => 1) ∧ mean R x (fun _ => 1) ≤ 2 :=
  ((mass_tendsto hR).eventually_const_lt zero_lt_one).and
    (((mass_tendsto hR).eventually_lt_const (by norm_num : (1 : ℝ) < 2)).mono
      (fun _ h => h.le))

/-- Apply Jensen after dividing the actual harmonic weights by their total mass. -/
private theorem mean_pow_le {R x : ℝ} (hR : 2 ≤ R) {p : ℕ} (hp : 0 < p)
    {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (h₀ : 0 < mean R x (fun _ => 1)) (h₂ : mean R x (fun _ => 1) ≤ 2) :
    mean R x f ^ p ≤ (2 : ℝ) ^ (p - 1) * mean R x (fun n => f n ^ p) := by
  let W := mean R x (fun _ => 1)
  let w (n : ℕ) := (n : ℝ)⁻¹ / log R
  have hsum (a : ℕ → ℝ) :
      (∑ n ∈ starts R x, w n / W * a n) = mean R x a / W := by
    simp only [mean, div_eq_mul_inv, Finset.sum_mul, w]
    exact Finset.sum_congr rfl fun n _ => by ring
  have hnorm : ∑ n ∈ starts R x, w n / W = 1 := by
    simpa only [mul_one, W, div_self h₀.ne'] using hsum (fun _ => 1)
  have h := (ApLp.finiteJensen (t := starts R x) (x := f) (convexOn_pow p)
    (fun n _ => div_nonneg (weight_nonneg hR n) h₀.le) hnorm (fun n _ => hf n)).2
  simp only [smul_eq_mul] at h
  rw [hsum, hsum, div_pow] at h
  have h' := (div_le_iff₀ (pow_pos h₀ p)).mp h
  have he : W ^ p = W ^ (p - 1) * W := by
    conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ]
  have hw₀ : W ≠ 0 := h₀.ne'
  rw [he, show (mean R x (fun i => f i ^ p)) / W * (W ^ (p - 1) * W) =
    W ^ (p - 1) * mean R x (fun i => f i ^ p) by field_simp] at h'
  exact h'.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ h₀.le h₂ _) (mean_nonneg hR fun n => pow_nonneg (hf n) _))

private theorem A_bounds {s m : ℕ} (hs : 0 < s) {b : ArithmeticSequence}
    (hb : OneBounded b) (n : ℕ) : 0 ≤ A s m b n ∧ A s m b n ≤ 1 :=
  AffineCubeCs.intervalGowers_bounds (blockInterval m) _ hs
    (fun i _ => zeroExtend_mem_K b hb ((n : ℤ) + i))

private theorem cube_mean_bounded {s m : ℕ} (hs : 0 < s) {b : ArithmeticSequence}
    (hb : OneBounded b) {R : ℝ} (hR : 2 ≤ R) :
    IsBoundedUnder (· ≤ ·) atTop (fun x => logCubeAverage s m b x R) := by
  refine isBoundedUnder_of_eventually_le (a := 2) ?_
  filter_upwards [mass_bounds hR] with x hx
  rw [← cube_mean]
  exact (mean_mono hR fun n _ => (A_bounds hs hb n).2).trans hx.2

private theorem Q_nonneg {s m : ℕ} (hs : 0 < s) {b : ArithmeticSequence}
    (hb : OneBounded b) {R : ℝ} (hR : 2 ≤ R) : 0 ≤ Q s m b R :=
  le_limsup_of_frequently_le
    (Eventually.of_forall (fun x => (cube_mean s m b x R) ▸
      mean_nonneg hR (fun n => (A_bounds hs hb n).1))).frequently
    (cube_mean_bounded hs hb hR)

private theorem ceil_nat_div (n d : ℕ) (hd : 0 < d) :
    ⌈(n : ℝ) / (d : ℝ)⌉₊ = (n + (d - 1)) / d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  apply eq_of_forall_ge_iff
  intro k
  rw [Nat.ceil_le, div_le_iff₀ hd']
  have he : (n + (d - 1)) / d = n ⌈/⌉ d := by
    rw [Nat.ceilDiv_eq_add_pred_div, Nat.add_sub_assoc (by omega : 1 ≤ d)]
  rw [he, ceilDiv_le_iff_le_mul hd]
  exact_mod_cast (show n ≤ k * d ↔ n ≤ d * k by rw [mul_comm k d])

private theorem row_average_eventually {s m : ℕ} (hs : 0 < s) (hm : 0 < m)
    {b : ArithmeticSequence} (hb : OneBounded b) {R : ℝ} (hR : 2 ≤ R)
    {d : ℕ} (hd : 0 < d) (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in atTop, mean R x (fun n => A s m b ((n + (d - 1)) / d + j * m)) ≤
      Q s m b R + ε := by
  let a (n : ℕ) : ℂ := (A s m b n : ℂ)
  have ha : OneBounded a := fun n _ => by
    rw [show a n = (A s m b n : ℂ) from rfl, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (A_bounds hs hb n).1]
    exact (A_bounds hs hb n).2
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have herr :
      Tendsto (fun x : ℝ =>
        mean R x (fun n => A s m b ((n + (d - 1)) / d + j * m)) -
          logCubeAverage s m b (x / (d : ℝ)) R) atTop (𝓝 0) := by
    have h := (Complex.continuous_re.tendsto 0).comp (affine_log_regroup a ha d m j hd hm R hR)
    have h' := h.div_const (log R)
    simp only [Complex.zero_re, zero_div] at h'
    refine h'.congr' (Eventually.of_forall fun x => ?_)
    simp only [Function.comp_apply, Complex.sub_re, Complex.re_sum, a, ← Complex.ofReal_natCast,
      ← Complex.ofReal_div, Complex.ofReal_re, ceil_nat_div _ _ hd, mean_eq, starts,
      logCubeAverage, sub_div]
    rw [mul_div_assoc]
  have hbase := (eventually_lt_add_pos_of_limsup_le
    (cube_mean_bounded (m := m) hs hb hR)
    (show limsup (fun x => logCubeAverage s m b x R) atTop ≤ Q s m b R from le_rfl)
    (show 0 < ε / 2 by positivity))
  have hbase' := ((tendsto_div_const_atTop_of_pos hd').mpr tendsto_id).eventually hbase
  filter_upwards [herr.eventually_lt_const (show 0 < ε / 2 by positivity), hbase'] with x hx hy
  change logCubeAverage s m b (x / (d : ℝ)) R < Q s m b R + ε / 2 at hy
  linarith

private theorem tail_average_eventually (g : ArithmeticSequence)
    (hg : Summable (fun d : ℕ => ‖g d‖ / (d : ℝ))) {D : ℕ} (hD : 0 < D)
    (i : ℕ) {R : ℝ} (hR : 2 ≤ R) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in atTop, mean R x (fun n => absoluteDivisorTail g D (n + i)) ≤
      (6 / log 2) * (∑' d : ℕ, if D < d then ‖g d‖ / (d : ℝ) else 0) + ε := by
  let F := absoluteDivisorTail g D
  let T := ∑' d : ℕ, if D < d then ‖g d‖ / (d : ℝ) else 0
  have hF (n : ℕ) : 0 ≤ F n := Finset.sum_nonneg fun d _ => norm_nonneg (g d)
  have hT : 0 ≤ T := tsum_nonneg fun d => by split <;> positivity
  have hprefix (y : ℝ) (hy : 0 ≤ y) : (∑ n ∈ prefixIndices y, F n) ≤ y * T := by
    obtain ⟨he, hle⟩ := sum_absoluteDivisorTail g hg D hD y hy
    exact he.le.trans hle
  have hR₀ : R ≠ 0 := by linarith
  have he (x : ℝ) : (logAverage (R * x) R (fun n => (F (n + i) : ℂ))).re =
      mean R x (fun n => F (n + i)) := by
    rw [logAverage_mul x R hR₀, mean_eq]
    rfl
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt R (by norm_num : (1 : ℝ) < 2)
  have hbdd : IsBoundedUnder (· ≤ ·) atTop
      (fun x : ℝ => (logAverage (R * x) R (fun n => (F (n + i) : ℂ))).re) := by
    refine isBoundedUnder_of_eventually_le (a := (k : ℝ) * (3 * T) / log R) ?_
    filter_upwards [eventually_ge_atTop (max 1 (i : ℝ))] with x hx
    have hx₀ : 0 < x := zero_lt_one.trans_le ((le_max_left _ _).trans hx)
    have hxi : (i : ℝ) ≤ x := (le_max_right _ _).trans hx
    rw [he, mean_eq]
    change reciprocalSum (fun n => F (n + i)) x (R * x) / log R ≤ _
    apply div_le_div_of_nonneg_right _ (log_pos hR).le
    exact (reciprocalSum_mono _ (fun n => hF _) (mul_le_mul_of_nonneg_right hk.le hx₀.le)).trans
      (reciprocalSum_translate_pow_two F hF T hT hprefix i hx₀ hxi k)
  have h := eventually_lt_add_pos_of_limsup_le hbdd
    (limsup_logAverage_absoluteDivisorTail g hg D hD i R hR) hε
  filter_upwards [h] with x hx
  exact (he x ▸ hx).le

private theorem row_weight {D m d : ℕ} (hm : 0 < m) (hd : 0 < d) (hdD : d ≤ D) :
    (m : ℝ) * (d : ℝ) / ((D.factorial * m : ℕ) : ℝ) *
      ((D.factorial * m) / (m * d) : ℕ) = 1 := by
  obtain ⟨k, hk⟩ := Nat.dvd_factorial hd hdD
  have he : D.factorial * m = (m * d) * k := by rw [hk]; ac_rfl
  have hk₀ : 0 < k := by
    by_contra! hn
    have : k = 0 := by omega
    simp [this, (Nat.factorial_pos _).ne'] at hk
  rw [he, Nat.mul_div_cancel_left _ (Nat.mul_pos hm hd)]
  push_cast
  field_simp

private theorem pow_limsup_le {f : ℝ → ℝ} {B : ℝ} {p : ℕ} (hp : 0 < p) (hB : 0 ≤ B)
    (hf : ∀ x, 0 ≤ f x) (hQ : 0 ≤ limsup f atTop)
    (h : ∀ᶠ x in atTop, f x ^ p ≤ B) : limsup f atTop ^ p ≤ B := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have hle := limsup_le_of_le (isCoboundedUnder_le_of_le atTop (x := 0) hf)
    (h.mono fun x hx => (Real.le_rpow_inv_iff_of_pos (hf x) hB hp').mpr
      (by rwa [Real.rpow_natCast]))
  simpa only [Real.rpow_natCast] using (Real.le_rpow_inv_iff_of_pos hQ hB hp').mp hle

/-- Average the two base-vertex estimates, using the same log cube
limsup for every regrouped row. -/
theorem affine_limconv : AffineLimconvSpec.affineLimconvStatement := by
  intro s hs
  obtain ⟨C₁, hC₁, hopen⟩ := AffineOpenCube.open_cube_le s hs
  obtain ⟨C₂, hC₂, hrow⟩ := AffineOpenCube.open_row_le s hs
  let p : ℕ := 2 ^ s
  let J : ℝ := (2 : ℝ) ^ (p - 1)
  let r : ℝ := (p : ℝ)⁻¹
  let K : ℝ := (J * C₂) ^ r
  let L : ℝ := 6 / log 2
  have hp : 0 < p := by positivity
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have hr : 0 < r := inv_pos.mpr hp'
  have hJ : 0 < J := by positivity
  have hK : 0 < K := Real.rpow_pos_of_pos (mul_pos hJ hC₂) _
  have hL : 0 < L := div_pos (by norm_num) (log_pos le_rfl)
  refine ⟨J * C₁ * (K + L), by positivity, ?_⟩
  intro b hb hmul hg D m hD hm R hR
  dsimp only
  let M := D.factorial * m
  let g := reverseCoefficient b
  let v := unitPhase b
  let q := Q s m b R
  let T := ∑' d : ℕ, if D < d then ‖g d‖ / (d : ℝ) else 0
  let S := Finset.Icc 1 D
  let c (d : ℕ) := ‖g d‖ / (d : ℝ)
  let B (d n : ℕ) := A s (M / d) (oddPart b) ((n + (d - 1)) / d)
  let F (i n : ℕ) := absoluteDivisorTail g D (n + i)
  let a (d j n : ℕ) := A s m b ((n + (d - 1)) / d + j * m)
  have hM : 0 < M := Nat.mul_pos (Nat.factorial_pos _) hm
  have hv := unitPhase_bounded b
  have hs₀ : 0 < s := by omega
  have hq : 0 ≤ q := Q_nonneg hs₀ hb hR
  have hT : 0 ≤ T := tsum_nonneg fun d => by split <;> positivity
  have hc (d : ℕ) : 0 ≤ c d := by dsimp [c]; positivity
  have hB (d n : ℕ) : 0 ≤ B d n :=
    (A_bounds hs₀ (oddPart_bounded hb) _).1
  let bound (ε : ℝ) := J * C₁ * ((∑ d ∈ S, c d) * (K * (q + ε) ^ r) + (L * T + ε))
  have hbound (ε : ℝ) (hε : 0 < ε) : Q s M v R ^ p ≤ bound ε := by
    have hj : ∀ᶠ x in atTop, ∀ d ∈ S, ∀ j ∈ Finset.range (M / (m * d)),
        mean R x (a d j) ≤ q + ε := by
      apply (eventually_all_finset S).mpr
      intro d hd
      apply (eventually_all_finset _).mpr
      intro j _
      exact row_average_eventually hs₀ hm hb hR (Finset.mem_Icc.mp hd).1 j hε
    have hi : ∀ᶠ x in atTop, ∀ i ∈ Finset.range M, mean R x (F i) ≤ L * T + ε :=
      (eventually_all_finset _).mpr fun i _ => tail_average_eventually g hg hD i hR hε
    apply pow_limsup_le hp (by dsimp [bound]; positivity)
      (fun x => (cube_mean s M v x R) ▸ mean_nonneg hR (fun n => (A_bounds hs₀ hv n).1))
      (Q_nonneg hs₀ hv hR)
    filter_upwards [mass_bounds hR, hj, hi] with x hx hxj hxi
    have hn (n : ℕ) (hn : n ∈ starts R x) : 0 < n :=
      (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hn).1
    have hrowMean (d : ℕ) (hd : d ∈ S) : mean R x (B d) ≤ K * (q + ε) ^ r := by
      obtain ⟨hd₀, hdD⟩ := Finset.mem_Icc.mp hd
      let c' := (m : ℝ) * (d : ℝ) / (M : ℝ)
      let jobs := Finset.range (M / (m * d))
      have hc' : 0 ≤ c' := by positivity
      have hrow' : mean R x (fun n => B d n ^ p) ≤ C₂ * (q + ε) := by
        calc
          _ ≤ mean R x (fun n => C₂ * (c' * ∑ j ∈ jobs, a d j n)) :=
            mean_mono hR fun n hmem => hrow D m n d hD hm (hn n hmem) hd₀ hdD b hb
          _ = C₂ * (c' * ∑ j ∈ jobs, mean R x (a d j)) := by
            rw [mean_const_mul, mean_const_mul, mean_sum]
          _ ≤ C₂ * (c' * ∑ _j ∈ jobs, (q + ε)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (hxj d hd)) hc') hC₂.le
          _ = C₂ * (q + ε) := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, jobs]
            rw [← mul_assoc c', show c' * ((M / (m * d) : ℕ) : ℝ) = 1 from
              row_weight hm hd₀ hdD, one_mul]
      have hpow := (mean_pow_le hR hp (hB d) hx.1 hx.2).trans
        (mul_le_mul_of_nonneg_left hrow' hJ.le)
      have hprod : 0 ≤ J * C₂ * (q + ε) := by positivity
      rw [← mul_assoc] at hpow
      have hroot := (Real.le_rpow_inv_iff_of_pos (mean_nonneg hR (hB d)) hprod hp').mpr
        (by rwa [Real.rpow_natCast])
      simpa only [r, Real.mul_rpow (mul_pos hJ hC₂).le (add_nonneg hq hε.le)] using hroot
    have hopenMean :
        mean R x (fun n => A s M v n ^ p) ≤
          C₁ * ((∑ d ∈ S, c d) * (K * (q + ε) ^ r) + (L * T + ε)) := by
      calc
        _ ≤ mean R x (fun n =>
            C₁ * ((∑ d ∈ S, c d * B d n) + (1 / (M : ℝ)) * ∑ i ∈ Finset.range M, F i n)) :=
          mean_mono hR fun n hmem => hopen D m n hD hm (hn n hmem) b hb hmul
        _ = C₁ * ((∑ d ∈ S, c d * mean R x (B d)) +
              (1 / (M : ℝ)) * ∑ i ∈ Finset.range M, mean R x (F i)) := by
          rw [mean_const_mul, mean_add, mean_const_mul, mean_sum, mean_sum]
          congr 2
          exact Finset.sum_congr rfl fun d _ => mean_const_mul R x (c d) (B d)
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ hC₁.le
          apply add_le_add
          · rw [Finset.sum_mul]
            exact Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (hrowMean d hd) (hc d)
          · calc
              _ ≤ (1 / (M : ℝ)) * ∑ _i ∈ Finset.range M, (L * T + ε) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum hxi) (by positivity)
              _ = _ := by
                simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
                rw [one_div_mul_cancel (by positivity : (M : ℝ) ≠ 0), one_mul]
    rw [← cube_mean]
    exact (mean_pow_le hR hp (fun n => (A_bounds hs₀ hv n).1) hx.1 hx.2).trans
      ((mul_le_mul_of_nonneg_left hopenMean hJ.le).trans_eq (by dsimp [bound]; ring))
  have hlim : Q s M v R ^ p ≤ bound 0 := by
    have ht : Tendsto bound (𝓝[>] (0 : ℝ)) (𝓝 (bound 0)) :=
      (show Continuous bound by
        dsimp [bound]
        exact continuous_const.mul ((continuous_const.mul (continuous_const.mul
          ((Real.continuous_rpow_const hr.le).comp (continuous_const.add continuous_id)))).add
            (continuous_const.add continuous_id))).continuousWithinAt
    exact ge_of_tendsto ht (eventually_mem_nhdsWithin.mono fun ε hε => hbound ε hε)
  have hr_eq : r = ((2 : ℝ) ^ s)⁻¹ := by simp [r, p]
  rw [← hr_eq]
  change Q s M v R ^ p ≤ J * C₁ * (K + L) * ((∑ d ∈ S, c d) * q ^ r + T)
  apply hlim.trans
  simp only [bound, add_zero]
  rw [mul_assoc (J * C₁)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hJ.le hC₁.le)
  have hsum : 0 ≤ ∑ d ∈ S, c d := Finset.sum_nonneg fun d _ => hc d
  have hqr : 0 ≤ q ^ r := Real.rpow_nonneg hq _
  calc
    _ = K * ((∑ d ∈ S, c d) * q ^ r) + L * T := by ring
    _ ≤ (K + L) * ((∑ d ∈ S, c d) * q ^ r) + (K + L) * T :=
      add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hL.le) (mul_nonneg hsum hqr))
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK.le) hT)
    _ = _ := by ring

end
end OrdinaryV89.AffineLimconv
