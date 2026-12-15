import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApSeries
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApComplexLimits
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Data.Nat.Factorization.PrimePow

open Filter Finset

namespace OrdinaryV89.ApSeries

theorem logOneAddEstimate : Specs.OrdinaryV89.ApSeries.logOneAddEstimate := by
  intro z hz
  have h : ‖z‖ < 1 := hz.trans_lt (by norm_num)
  have hinv : (1 - ‖z‖)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
    linarith
  calc
    _ ≤ ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ / 2 := Complex.norm_log_one_add_sub_self_le h
    _ ≤ ‖z‖ ^ 2 * 2 / 2 := by gcongr
    _ = _ := by ring

private lemma tailNorm_lt {X : Type*} [TopologicalSpace X]
    {U K : Set X} {u : ℕ → X → ℂ}
    (hu : Specs.OrdinaryV89.ApSeries.CompactAbsoluteConvergence U u)
    (hKU : K ⊆ U) (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ z ∈ K, (∑' j, ‖u (j + m) z‖) < ε := by
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hu.2 K hKU hK) ε hε] with m hm z hz
  have ht := (hu.1 z (hKU hz)).sum_add_tsum_nat_add m
  have hn : 0 ≤ ∑' j, ‖u (j + m) z‖ := tsum_nonneg (fun _ => norm_nonneg _)
  simpa only [Real.dist_eq, ← ht, add_sub_cancel_left, abs_of_nonneg hn] using hm z hz

private lemma normLogTail_le {v : ℕ → ℂ} (hv : Summable (fun j => ‖v j‖))
    (hsmall : ∀ j, ‖v j‖ ≤ 1 / 2) :
    ‖∑' j, Complex.log (1 + v j)‖ ≤ (3 / 2) * ∑' j, ‖v j‖ := by
  have h := hv.mul_left (3 / 2 : ℝ)
  have hg (j : ℕ) := Complex.norm_log_one_add_half_le_self (hsmall j)
  have hs := Summable.of_nonneg_of_le (fun j => norm_nonneg (Complex.log (1 + v j))) hg h
  exact (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hg h).trans (hv.tsum_mul_left (3 / 2)).le)

theorem tailProducts : Specs.OrdinaryV89.ApSeries.tailProducts := by
  intro X _ U u hu K hKU hK
  obtain ⟨N, hN⟩ := eventually_atTop.mp (tailNorm_lt hu hKU hK (show (0 : ℝ) < 1 / 2 by norm_num))
  -- The estimates below use the same cutoff for every point of the compact set.
  refine ⟨N, fun m hm => ?_⟩
  have hs (m : ℕ) (z : X) (hz : z ∈ K) : Summable (fun j => ‖u (j + m) z‖) :=
    (summable_nat_add_iff m).2 (hu.1 z (hKU hz))
  have hsmall (r : ℕ) (hr : N ≤ r) (z : X) (hz : z ∈ K) (j : ℕ) :
      ‖u (j + r) z‖ ≤ 1 / 2 :=
    ((hs r z hz).le_tsum j (fun i _ => norm_nonneg _)).trans (hN r hr z hz).le
  let L (r : ℕ) (z : X) := ∑' j, Complex.log (1 + u (j + r) z)
  have hlog (r : ℕ) (hr : N ≤ r) (z : X) (hz : z ∈ K) :
      ‖L r z‖ ≤ (3 / 2) * ∑' j, ‖u (j + r) z‖ :=
    normLogTail_le (hs r z hz) (hsmall r hr z hz)
  have hls (z : X) (hz : z ∈ K) :
      Summable (fun j => Complex.log (1 + u (j + m) z)) :=
    Complex.summable_log_one_add_of_summable (hs m z hz).of_norm
  have hone (z : X) (hz : z ∈ K) (j : ℕ) : 1 + u (j + m) z ≠ 0 := by
    intro he
    have he' : u (j + m) z = -1 := by linear_combination he
    have hh := hsmall m hm z hz j
    rw [he', norm_neg, norm_one] at hh
    norm_num at hh
  have hbound (z : X) (hz : z ∈ K) : ‖L m z‖ ≤ 1 := by
    have h := hlog m hm z hz
    have h' := hN m hm z hz
    linarith
  refine ⟨?_, fun z hz => ⟨hsmall m hm z hz, Complex.hasProd_of_hasSum_log (hone z hz)
    (hls z hz).hasSum, Complex.exp_ne_zero _, ?_⟩⟩
  · have hconv : TendstoUniformlyOn
        (fun n z => ∑ j ∈ range n, Complex.log (1 + u (j + m) z)) (L m) atTop K := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨R, hR⟩ := eventually_atTop.mp
        (tailNorm_lt hu hKU hK (show 0 < ε / 2 by positivity))
      filter_upwards [eventually_ge_atTop R] with n hn z hz
      have he := (hls z hz).sum_add_tsum_nat_add n
      simp only [Nat.add_assoc] at he
      change (∑ j ∈ range n, Complex.log (1 + u (j + m) z)) + L (n + m) z = L m z at he
      -- The shifted logarithmic remainder is controlled by the shifted absolute sum.
      have hb := hlog (n + m) (by omega) z hz
      have hr := hR (n + m) (by omega) z hz
      rw [dist_eq_norm, ← he, add_sub_cancel_left]
      linarith
    have hbdd : BddAbove (Set.image (fun z => (L m z).re) K) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      exact (Complex.re_le_norm _).trans (hbound z hz)
    refine hconv.comp_cexp hbdd |>.congr ?_
    filter_upwards with n z hz
    simp [Complex.exp_sum, fun j => Complex.exp_log (hone z hz j)]
  · calc
      _ ≤ 2 * ‖L m z‖ := Complex.norm_exp_sub_one_le (hbound z hz)
      _ ≤ 2 * ((3 / 2) * ∑' j, ‖u (j + m) z‖) := mul_le_mul_of_nonneg_left (hlog m hm z hz) (by norm_num)
      _ = _ := by ring

theorem fullProducts : Specs.OrdinaryV89.ApSeries.fullProducts := by
  intro X _ U u hu hcts
  refine ⟨fun K hKU hK => ?_, fun z hz => ?_⟩
  · obtain ⟨N, hN⟩ := tailProducts X U u hu K hKU hK
    obtain ⟨hconv, hpoint⟩ := hN N le_rfl
    let P (z : X) := ∏ j ∈ range N, (1 + u j z)
    let E (z : X) := Complex.exp (∑' j, Complex.log (1 + u (j + N) z))
    have hfull (z : X) (hz : z ∈ K) : (∏' j, (1 + u j z)) = P z * E z :=
      (hpoint z hz).2.1.prod_range_mul.tprod_eq
    have hc : ContinuousOn P K :=
      continuousOn_finsetProd _ fun j _ => continuousOn_const.add ((hcts j).mono hKU)
    obtain ⟨B, hB⟩ := hK.bddAbove_image hc.norm
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hpos : 0 < max B 1 := lt_of_lt_of_le one_pos (le_max_right B 1)
    obtain ⟨R, hR⟩ := eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp hconv (ε / max B 1) (div_pos hε hpos))
    filter_upwards [eventually_ge_atTop (N + R)] with n hn z hz
    have hsplit : (∏ j ∈ range n, (1 + u j z)) =
        P z * ∏ j ∈ range (n - N), (1 + u (j + N) z) := by
      conv_lhs => rw [show n = N + (n - N) by omega]
      simpa only [Nat.add_comm N] using prod_range_add (fun j => 1 + u j z) N (n - N)
    have hb : ‖P z‖ ≤ max B 1 := (hB ⟨z, hz, rfl⟩).trans (le_max_left B 1)
    have hr := hR (n - N) (by omega) z hz
    rw [dist_eq_norm, hfull z hz, hsplit, ← mul_sub, norm_mul]
    calc
      _ ≤ max B 1 * ‖E z - ∏ j ∈ range (n - N), (1 + u (j + N) z)‖ :=
        mul_le_mul_of_nonneg_right hb (norm_nonneg _)
      _ < ε := by
        rw [mul_comm, ← lt_div_iff₀ hpos]
        simpa only [dist_eq_norm, E] using hr
  · refine ⟨fun h => ?_, tprod_of_exists_eq_zero⟩
    by_contra! hn
    exact tprod_one_add_ne_zero_of_summable hn (hu.1 z hz) h

theorem termwiseDifferentiation : Specs.OrdinaryV89.ApSeries.termwiseDifferentiation :=
  OrdinaryV89.ApComplexLimits.termwiseDifferentiation

private lemma summable_prime_powers {f : ArithmeticFunction ℂ}
    (hf : Summable (fun n : ℕ => ‖f n‖)) :
    Summable (fun pk : Nat.Primes × ℕ => ‖f (pk.1.val ^ (pk.2 + 1))‖) := by
  refine (hf.comp_injective (Subtype.val_injective.comp Nat.Primes.prodNatEquiv.injective)).congr ?_
  rintro ⟨p, k⟩
  simp [Function.comp_def]

theorem eulerProduct : Specs.OrdinaryV89.ApSeries.eulerProduct := by
  intro f hf hsum
  have hp (p : Nat.Primes) : Summable (fun k : ℕ => ‖f (p.val ^ k)‖) :=
    hsum.comp_injective (Nat.pow_right_injective p.prop.one_lt)
  have hlocal := ((summable_prod_of_nonneg (fun pk : Nat.Primes × ℕ =>
    norm_nonneg (f (pk.1.val ^ (pk.2 + 1))))).mp (summable_prime_powers hsum)).2
  refine ⟨hsum.of_norm.hasSum, hp, ?_, hf.eulerProduct_hasProd hsum⟩
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) hlocal
  have hs := (summable_nat_add_iff 1).2 (hp p)
  rw [(hp p).of_norm.tsum_eq_zero_add, pow_zero, hf.1, add_sub_cancel_left]
  exact norm_tsum_le_tsum_norm hs

theorem summableOfPrimePowers : Specs.OrdinaryV89.ApSeries.summableOfPrimePowers := by
  intro f hf hsum
  let A (p : ℕ) := ∑' k : ℕ, ‖f (p ^ (k + 1))‖
  have hA (p : ℕ) : 0 ≤ A p := tsum_nonneg (fun _ => norm_nonneg _)
  obtain ⟨hloc, hglob⟩ :=
    (summable_prod_of_nonneg (fun pk : Nat.Primes × ℕ =>
      norm_nonneg (f (pk.1.val ^ (pk.2 + 1))))).mp hsum
  have hpow {p : ℕ} (hp : p.Prime) : Summable (fun k : ℕ => ‖f (p ^ k)‖) :=
    (summable_nat_add_iff 1).1 (hloc ⟨p, hp⟩)
  have hlocal {p : ℕ} (hp : p.Prime) : (∑' k : ℕ, ‖f (p ^ k)‖) = 1 + A p := by
    rw [(hpow hp).tsum_eq_zero_add, pow_zero, hf.1, norm_one]
  refine summable_of_sum_range_le (c := Real.exp (∑' p : Nat.Primes, A p.val))
    (fun _ => norm_nonneg _) fun n => ?_
  let S := n.smoothNumbers
  obtain ⟨_, heq⟩ := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    (f := fun k => ‖f k‖) (by simp [hf.1])
    (fun {a b} hab => by rw [hf.2 hab, norm_mul])
    (fun hp => by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hpow hp) n
  have hs' : Summable (fun k : S => ‖f k‖) := heq.summable
  have hfilter : ∑ k ∈ (range n).filter (· ∈ S), ‖f k‖ = ∑ k ∈ range n, ‖f k‖ := by
    refine sum_subset (filter_subset _ _) ?_
    intro k hk hkn
    by_cases hzero : k = 0
    · simp [hzero]
    · exact (hkn (mem_filter.mpr ⟨hk, Nat.mem_smoothNumbers_of_lt
        (Nat.pos_of_ne_zero hzero) (mem_range.mp hk)⟩)).elim
  calc
    ∑ k ∈ range n, ‖f k‖ = ∑ k ∈ (range n).subtype (· ∈ S), ‖f k‖ := by
      rw [sum_subtype_eq_sum_filter (f := fun k : ℕ => ‖f k‖), hfilter]
    _ ≤ ∑' k : S, ‖f k‖ := hs'.sum_le_tsum _ (fun _ _ => norm_nonneg _)
    _ = ∏ p ∈ n.primesBelow, ∑' k : ℕ, ‖f (p ^ k)‖ := heq.tsum_eq
    _ = ∏ p ∈ n.primesBelow, (1 + A p) :=
      prod_congr rfl fun p hp => hlocal (Nat.prime_of_mem_primesBelow hp)
    _ ≤ Real.exp (∑ p ∈ n.primesBelow, A p) := Real.prod_one_add_le_exp_sum _ hA
    _ ≤ Real.exp (∑' p : Nat.Primes, A p.val) := by
      apply Real.exp_le_exp.mpr
      have hb : Summable (fun p : Nat.Primes => A p.val) := hglob
      let primes : Finset Nat.Primes := n.primesBelow.subtype Nat.Prime
      have hc : (∑ p ∈ primes, A p.val) ≤ ∑' p : Nat.Primes, A p.val :=
        Summable.sum_le_tsum (L := SummationFilter.unconditional Nat.Primes)
          primes (fun p _ => hA p.val) hb
      have he : (∑ p ∈ primes, A p.val) = ∑ p ∈ n.primesBelow, A p :=
        sum_subtype_of_mem A (fun _ hp => Nat.prime_of_mem_primesBelow hp)
      exact he ▸ hc

theorem geometricEulerProduct : Specs.OrdinaryV89.ApSeries.geometricEulerProduct := by
  intro f hf
  refine ⟨fun p => ?_, EulerProduct.eulerProduct_completely_multiplicative_hasProd hf⟩
  have hp : ‖f p.val‖ < 1 := hf.of_norm.norm_lt_one (f := f.toMonoidHom) p.prop.one_lt
  exact ⟨hp, by simpa only [map_pow] using hasSum_geometric_of_norm_lt_one hp⟩

end OrdinaryV89.ApSeries
