import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpWeight
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.PrimeEstimates
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Congruences
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Bands
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Bounds
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Box
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.MeasureTheory.Function.Floor

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.PrimeEstimates
open Filter Asymptotics
open scoped BigOperators Topology

namespace LocalUniformity.SpWeight

noncomputable section

open SpWeightSpec SpecdefSpec
open SpScaleSpec (L)


private theorem mass_difference {x y : ℝ} (hxy : x ≤ y) :
    harmonicMass (completePrimeBand x y) =
      (∑ p ∈ primesUpTo y, (p : ℝ)⁻¹) - ∑ p ∈ primesUpTo x, (p : ℝ)⁻¹ := by
  classical
  have hsub : primesUpTo x ⊆ primesUpTo y := by
    intro p hp
    obtain ⟨hprime, hle⟩ := (mem_primesUpTo x p).mp hp
    exact (mem_primesUpTo y p).mpr ⟨hprime, hle.trans hxy⟩
  have heq : completePrimeBand x y = primesUpTo y \ primesUpTo x := by
    ext p
    simp only [completePrimeBand, Finset.mem_filter, Finset.mem_sdiff]
    rw [mem_primesUpTo y p, mem_primesUpTo x p, not_and, not_le]
    tauto
  rw [heq]
  simpa only [harmonicMass, one_div, add_sub_cancel_right] using
    congrArg (fun z : ℝ => z - ∑ p ∈ primesUpTo x, (p : ℝ)⁻¹)
      (Finset.sum_sdiff (f := fun p : ℕ => (p : ℝ)⁻¹) hsub)

theorem harmonicMass_conditional (hm : PrimeEstimatesSpec.reciprocalMertensStatement) :
    harmonicMassStatement := by
  intro b B hb hB
  have hB₀ := hb.trans hB
  obtain ⟨M, C, hC, hM⟩ := hm
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop
  have hlo : Tendsto (fun X => L X ^ b) atTop atTop :=
    (tendsto_rpow_atTop hb).comp hL
  have hhi : Tendsto (fun X => L X ^ B) atTop atTop :=
    (tendsto_rpow_atTop hB₀).comp hL
  refine IsBigO.of_bound (C / B + C / b) ?_
  filter_upwards [hL.eventually_gt_atTop 1, hlo.eventually_ge_atTop 2,
    hhi.eventually_ge_atTop 2] with X hX hx hy
  have hLp : 0 < L X := by linarith
  have hlog : 0 < Real.log (L X) := Real.log_pos hX
  have hlogs :
      Real.log (Real.log (L X ^ B)) - Real.log (Real.log (L X ^ b)) =
        Real.log (B / b) := by
    rw [Real.log_rpow hLp, Real.log_rpow hLp,
      Real.log_mul hB₀.ne' hlog.ne', Real.log_mul hb.ne' hlog.ne',
      Real.log_div hB₀.ne' hb.ne']
    ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlog)]
  change |harmonicMass (completePrimeBand (L X ^ b) (L X ^ B)) -
    Real.log (B / b)| ≤ (C / B + C / b) * (Real.log (L X))⁻¹
  rw [mass_difference (Real.rpow_le_rpow_of_exponent_le hX.le hB.le),
    ← hlogs]
  calc
    _ ≤ |(∑ p ∈ primesUpTo (L X ^ B), (p : ℝ)⁻¹) -
          Real.log (Real.log (L X ^ B)) - M| +
        |(∑ p ∈ primesUpTo (L X ^ b), (p : ℝ)⁻¹) -
          Real.log (Real.log (L X ^ b)) - M| := by
      let e := fun c : ℝ =>
        (∑ p ∈ primesUpTo (L X ^ c), (p : ℝ)⁻¹) - Real.log (Real.log (L X ^ c)) - M
      change |(∑ p ∈ primesUpTo (L X ^ B), (p : ℝ)⁻¹) -
        (∑ p ∈ primesUpTo (L X ^ b), (p : ℝ)⁻¹) -
        (Real.log (Real.log (L X ^ B)) - Real.log (Real.log (L X ^ b)))| ≤ |e B| + |e b|
      rw [show (∑ p ∈ primesUpTo (L X ^ B), (p : ℝ)⁻¹) -
        (∑ p ∈ primesUpTo (L X ^ b), (p : ℝ)⁻¹) -
        (Real.log (Real.log (L X ^ B)) - Real.log (Real.log (L X ^ b))) = e B - e b by
          dsimp [e]; ring]
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (e B) (-e b)
    _ ≤ C / Real.log (L X ^ B) + C / Real.log (L X ^ b) :=
      add_le_add (hM _ hy) (hM _ hx)
    _ = _ := by
      rw [Real.log_rpow hLp, Real.log_rpow hLp]
      simp only [div_eq_mul_inv, mul_inv_rev, add_mul]
      ring

private theorem log_rpow_eventually_le {ι : Type*} {l : Filter ι} {X : ι → ℝ}
    (hX : Tendsto X l atTop) (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, L (X i) ^ K ≤ X i ^ ε := by
  by_cases hK : 0 < K
  · have ho := (isLittleO_log_rpow_rpow_atTop K hε).comp_tendsto hX
    filter_upwards [(ho.def (c := 1) zero_lt_one), hX.eventually_ge_atTop 1,
      (Real.tendsto_log_atTop.comp hX).eventually_ge_atTop 1] with i hi hxi hli
    change ‖L (X i) ^ K‖ ≤ 1 * ‖X i ^ ε‖ at hi
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (show 0 ≤ L (X i) by
      exact zero_le_one.trans hli) K), abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hxi) ε),
      one_mul] using hi
  · filter_upwards [hX.eventually_ge_atTop 1,
      (Real.tendsto_log_atTop.comp hX).eventually_ge_atTop 1] with i hxi hli
    exact (Real.rpow_le_one_of_one_le_of_nonpos hli (le_of_not_gt hK)).trans
      (Real.one_le_rpow hxi hε.le)

private theorem log_rpow_div_length_eventually_le {ι : Type*} {l : Filter ι} {X H : ι → ℝ}
    (hX : Tendsto X l atTop) (hH : SpScaleSpec.IsLogarithmicScale l X H)
    (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, 0 < H i ∧ L (X i) ^ K / H i ≤ X i ^ (-1 + ε) := by
  obtain ⟨C, _, hC⟩ := hH
  filter_upwards [hX.eventually_gt_atTop 0,
    (Real.tendsto_log_atTop.comp hX).eventually_gt_atTop 0, hC,
    log_rpow_eventually_le hX (K + C) hε] with i hxi hli hhi hpower
  change 0 < L (X i) at hli
  have hlower : X i * L (X i) ^ (-C) ≤ H i :=
    (le_div_iff₀ hxi).mp hhi.1 |>.trans_eq' (mul_comm _ _)
  have hpos : 0 < X i * L (X i) ^ (-C) := by positivity
  refine ⟨hpos.trans_le hlower, ?_⟩
  calc
    L (X i) ^ K / H i ≤ L (X i) ^ K / (X i * L (X i) ^ (-C)) :=
      div_le_div_of_nonneg_left (by positivity) hpos hlower
    _ = L (X i) ^ (K + C) / X i := by
      rw [Real.rpow_add hli, Real.rpow_neg hli.le]
      field_simp
    _ ≤ X i ^ ε / X i := div_le_div_of_nonneg_right hpower hxi.le
    _ = X i ^ (-1 + ε) := by
      rw [show -1 + ε = ε - 1 by ring, Real.rpow_sub hxi, Real.rpow_one]

theorem tupleMean_conditional.{w} : tupleMeanStatement.{w} := by
  classical
  intro ι l X J r d a hX hJ hd ε hε
  obtain ⟨K, _, hK⟩ := hd
  refine IsBigO.of_bound 1 ?_
  filter_upwards [hX.eventually_gt_atTop 0,
    (Real.tendsto_log_atTop.comp hX).eventually_gt_atTop 0, hK,
    log_rpow_div_length_eventually_le hX hJ (K * r) hε] with i hxi hli hdi hi
  change 0 < L (X i) at hli
  have hprod : (∏ j, (d i j : ℝ)) ≤ L (X i) ^ (K * r) := by
    calc
      _ ≤ ∏ _ : Fin r, L (X i) ^ K :=
        Finset.prod_le_prod₀ (fun j _ => Nat.cast_nonneg (d i j)) (fun j _ => (hdi j).2)
      _ = _ := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.rpow_mul hli.le,
          Real.rpow_natCast]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hxi _), one_mul]
  exact (Congruences.divisorMean Finset.univ (d i) (a i) (J i) (fun j _ => (hdi j).1)
    hi.1).trans <| (div_le_div_of_nonneg_right hprod hi.1.le).trans hi.2

/-- The normalized contribution from one draw of a positive divisor. -/
private def divisorTerm (d n : ℕ) : ℝ :=
  if d ∣ n then (d : ℝ) else 0

private theorem divisorTerm_mean (J : ShortInterval) (hJ : 0 < J.length)
    (hleft : 0 ≤ J.v) {d : ℕ} (hd : 0 < d) :
    |(∑ n ∈ J.integers, divisorTerm d n.toNat) / J.length - 1| ≤ d / J.length := by
  classical
  have h := Congruences.divisorMean ({()} : Finset Unit) (fun _ => d) (fun _ => 0) J
    (fun _ _ => hd) hJ
  have hcast : (d : ℝ) ≠ 0 := by positivity
  simp only [Finset.prod_singleton, Finset.lcm_singleton, normalize_eq,
    CongruenceSpec.Compatible, Int.ModEq.refl, implies_true, ↓reduceIte, div_self hcast,
    CongruenceSpec.divisorWeight, add_zero] at h
  convert h using 3
  congr 1
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' : 0 < (n : ℝ) := hleft.trans_lt ((mem_integers J n).1 hn).1
  have hnz : 0 ≤ n := by exact_mod_cast hn'.le
  simp only [divisorTerm, ← Int.natCast_dvd_natCast, Int.toNat_of_nonneg hnz]

/-- A probability mixture of divisor tests whose prime factors are in the indicated band. -/
private def DivisorMixture (S : Finset ℕ) (M : ℝ) (W : ℕ → ℝ) : Prop :=
  ∃ (A : Type) (t : Finset A) (ν : A → ℝ) (d : A → ℕ),
    IsProbabilityWeight t ν ∧
    (∀ x ∈ t, 0 < d x ∧ (d x : ℝ) ≤ M ∧ ∀ p, p.Prime → p ∣ d x → p ∈ S) ∧
    ∀ n, W n = ∑ x ∈ t, ν x * divisorTerm (d x) n

private theorem mixture_one {M : ℝ} (hM : 1 ≤ M) :
    DivisorMixture ∅ M (fun _ => 1) := by
  refine ⟨Unit, {()}, fun _ => 1, fun _ => 1, ⟨by simp, by simp⟩, ?_, ?_⟩
  · intro x hx
    exact ⟨Nat.one_pos, by simpa using hM, fun p hp hpd => (hp.not_dvd_one hpd).elim⟩
  · simp [divisorTerm]

private theorem mixture_primeDraw {S : Finset ℕ} {ν : ℕ → ℝ} {M : ℝ}
    (hν : IsProbabilityWeight S ν)
    (hS : ∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ M) (s : ℕ) :
    DivisorMixture S (M ^ s) (primeDrawWeight S ν s) := by
  classical
  refine ⟨Fin s → ℕ, Fintype.piFinset (fun _ => S), fun ps => ∏ i, ν (ps i),
    fun ps => ∏ i, ps i, ⟨?_, ?_⟩, ?_, fun _ => rfl⟩
  · intro ps hps
    exact Finset.prod_nonneg fun i _ => hν.1 _ (Fintype.mem_piFinset.mp hps i)
  · rw [← Finset.prod_univ_sum]
    simp [hν.2]
  · intro ps hps
    have hmem := Fintype.mem_piFinset.mp hps
    refine ⟨Finset.prod_pos (fun i _ => (hS _ (hmem i)).1.pos), ?_, ?_⟩
    · push_cast
      simpa using Finset.prod_le_prod₀ (s := Finset.univ)
        (fun i _ => Nat.cast_nonneg (ps i)) (g := fun _ => M) (fun i _ => (hS _ (hmem i)).2)
    · intro p hp hd
      obtain ⟨i, _, hi⟩ := (hp.prime.dvd_finsetProd_iff ps).mp hd
      exact (Nat.prime_dvd_prime_iff_eq hp (hS _ (hmem i)).1).mp hi ▸ hmem i

private theorem DivisorMixture.mul {S T : Finset ℕ} {M N : ℝ} {U V : ℕ → ℝ}
    (hU : DivisorMixture S M U) (hV : DivisorMixture T N V) (hst : Disjoint S T) :
    DivisorMixture (S ∪ T) (M * N) (fun n => U n * V n) := by
  classical
  obtain ⟨A, F, μ, d, hμ, hd, hU⟩ := hU
  obtain ⟨B, G, ν, e, hν, he, hV⟩ := hV
  refine ⟨A × B, F ×ˢ G, fun z => μ z.1 * ν z.2, fun z => d z.1 * e z.2, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro z hz
    obtain ⟨hz₁, hz₂⟩ := Finset.mem_product.mp hz
    exact mul_nonneg (hμ.1 _ hz₁) (hν.1 _ hz₂)
  · rw [Finset.sum_product]
    simp only [← Finset.mul_sum, hν.2, mul_one, hμ.2]
  · intro z hz
    obtain ⟨hz₁, hz₂⟩ := Finset.mem_product.mp hz
    obtain ⟨hdp, hdM, hds⟩ := hd _ hz₁
    obtain ⟨hep, heN, het⟩ := he _ hz₂
    refine ⟨Nat.mul_pos hdp hep, ?_, ?_⟩
    · exact_mod_cast mul_le_mul hdM heN (Nat.cast_nonneg (e z.2)) (le_trans (Nat.cast_nonneg _) hdM)
    · intro p hp hdz
      rcases hp.dvd_mul.mp hdz with h | h
      · exact Finset.mem_union_left _ (hds _ hp h)
      · exact Finset.mem_union_right _ (het _ hp h)
  · intro n
    dsimp only
    rw [hU, hV, Finset.sum_mul, Finset.sum_product]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hc : Nat.Coprime (d x) (e y) := by
      by_contra h
      obtain ⟨p, hp, hpd, hpe⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      exact Finset.disjoint_left.mp hst ((hd x hx).2.2 p hp hpd) ((he y hy).2.2 p hp hpe)
    have hterm : divisorTerm (d x * e y) n = divisorTerm (d x) n * divisorTerm (e y) n := by
      have hiff : d x * e y ∣ n ↔ d x ∣ n ∧ e y ∣ n :=
        ⟨fun h => ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩,
          fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
      simp only [divisorTerm, hiff, Nat.cast_mul]
      split_ifs <;> simp_all
    rw [hterm]
    ring

private theorem DivisorMixture.mean {S : Finset ℕ} {M : ℝ} {W : ℕ → ℝ}
    (hW : DivisorMixture S M W) (J : ShortInterval) (hJ : 0 < J.length) (hleft : 0 ≤ J.v) :
    |weightMoment J W 1 - 1| ≤ M / J.length := by
  classical
  obtain ⟨A, t, ν, d, hν, hd, hw⟩ := hW
  have hn (n : ℤ) (h : n ∈ J.integers) : 0 < n := by
    have h' : 0 < (n : ℝ) := hleft.trans_lt ((mem_integers J n).mp h).1
    exact_mod_cast h'
  have hmean :
      weightMoment J W 1 =
        ∑ x ∈ t, ν x * ((∑ n ∈ J.integers, divisorTerm (d x) n.toNat) / J.length) := by
    unfold weightMoment
    simp only [pow_one]
    calc
      _ = (∑ n ∈ J.integers, ∑ x ∈ t, ν x * divisorTerm (d x) n.toNat) / J.length := by
        congr 1
        exact Finset.sum_congr rfl fun n hn' => by rw [intervalWeight, ite_eq_left (hn n hn'), hw]
      _ = _ := by
        rw [Finset.sum_comm, Finset.sum_div]
        exact Finset.sum_congr rfl fun x _ => by rw [← Finset.mul_sum, mul_div_assoc]
  rw [hmean, ← hν.2, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ x ∈ t, |ν x * ((∑ n ∈ J.integers, divisorTerm (d x) n.toNat) / J.length) - ν x| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ t, ν x * (M / J.length) := by
      refine Finset.sum_le_sum fun x hx => ?_
      rw [show ν x * ((∑ n ∈ J.integers, divisorTerm (d x) n.toNat) / J.length) - ν x =
        ν x * ((∑ n ∈ J.integers, divisorTerm (d x) n.toNat) / J.length - 1) by ring,
        abs_mul, abs_of_nonneg (hν.1 x hx)]
      exact mul_le_mul_of_nonneg_left ((divisorTerm_mean J hJ hleft (hd x hx).1).trans
        (div_le_div_of_nonneg_right (hd x hx).2.1 hJ.le)) (hν.1 x hx)
    _ = _ := by rw [← Finset.sum_mul, hν.2, one_mul]

private theorem band_mass_tendsto (hM : harmonicMassStatement) {b B : ℝ}
    (hb : 0 < b) (hB : b < B) :
    Tendsto (fun X => harmonicMass (logPrimeBand X b B)) atTop (𝓝 (Real.log (B / b))) := by
  have hden : Tendsto (fun X => Real.log (L X)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have herr := (hM b B hb hB).trans_tendsto hden.inv_tendsto_atTop
  simpa only [sub_add_cancel, zero_add] using herr.add_const (Real.log (B / b))

private theorem eventually_band_mass_positive (hM : harmonicMassStatement)
    {ι : Type*} {l : Filter ι} {X : ι → ℝ} (hX : Tendsto X l atTop)
    {b B : ℝ} (hb : 0 < b) (hB : b < B) :
    ∀ᶠ i in l, 0 < harmonicMass (logPrimeBand (X i) b B) :=
  ((band_mass_tendsto hM hb hB).comp hX).eventually
    (Ioi_mem_nhds (Real.log_pos ((lt_div_iff₀ hb).mpr (by simpa using hB))))

private theorem mixture_harmonicBand (X b B K : ℝ) (hL : 1 ≤ L X) (hBK : B ≤ K)
    (hM : 0 < harmonicMass (logPrimeBand X b B)) :
    DivisorMixture (logPrimeBand X b B) (L X ^ K) (logPrimeBandWeight X b B) := by
  let S := logPrimeBand X b B
  have hnonempty : S.Nonempty := by
    by_contra h
    change 0 < harmonicMass S at hM
    rw [Finset.not_nonempty_iff_eq_empty.mp h] at hM
    simp [harmonicMass] at hM
  have hsupport (p : ℕ) (hp : p ∈ S) : p.Prime ∧ (p : ℝ) ≤ L X ^ K := by
    obtain ⟨hp', _, hpB⟩ := (mem_completePrimeBand _ _ _).mp hp
    exact ⟨hp', hpB.trans (Real.rpow_le_rpow_of_exponent_le hL hBK)⟩
  have hprime (p : ℕ) (hp : p ∈ S) := (hsupport p hp).1
  have heq : logPrimeBandWeight X b B = primeDrawWeight S (harmonicLaw S) 1 :=
    funext fun n => bandWeight_eq_primeDrawWeight S n hnonempty hprime
  rw [heq]
  simpa only [pow_one] using
    mixture_primeDraw (harmonicLaw_isProbabilityWeight S hnonempty hprime) hsupport 1

private theorem mixture_product {α : Type*} [DecidableEq α] (t : Finset α)
    (S : α → Finset ℕ) (W : α → ℕ → ℝ) (M : ℝ)
    (h : ∀ k ∈ t, DivisorMixture (S k) M (W k))
    (hdisj : (t : Set α).PairwiseDisjoint S) :
    DivisorMixture (t.biUnion S) (M ^ t.card) (fun n => ∏ k ∈ t, W k n) := by
  induction t using Finset.induction_on with
  | empty => simpa using mixture_one (M := 1) (by simp)
  | @insert k t hk ih =>
    have hsub := Finset.subset_insert k t
    have hrest := ih (fun i hi => h i (hsub hi)) (hdisj.subset hsub)
    have hdis : Disjoint (S k) (t.biUnion S) := by
      rw [Finset.disjoint_left]
      intro p hp hpt
      obtain ⟨j, hj, hpj⟩ := Finset.mem_biUnion.mp hpt
      exact Finset.disjoint_left.mp
        (hdisj (Finset.mem_insert_self k t) (hsub hj) (fun he => hk (he ▸ hj))) hp hpj
    simpa [hk, Finset.biUnion_insert, Finset.prod_insert, pow_succ'] using
      (h k (Finset.mem_insert_self k t)).mul hrest hdis

private def factorBand (X P b B : ℝ) (second : Option (ℝ × ℝ)) (k : Fin 3) : Finset ℕ :=
  if k = 0 then dyadicPrimeBand P
  else if k = 1 then logPrimeBand X b B
  else match second with
    | none => ∅
    | some (b', B') => logPrimeBand X b' B'

private theorem factorBands_disjoint {X P b B : ℝ} {second : Option (ℝ × ℝ)}
    (hL : 1 ≤ L X) (hP : 2 * P ≤ L X) (hb : 1 ≤ b) (hB : b ≤ B)
    (hs : ∀ q ∈ second, B ≤ q.1) :
    Pairwise (fun i j => Disjoint (factorBand X P b B second i) (factorBand X P b B second j)) := by
  have hlow : L X ≤ L X ^ b := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL hb
  have hdy (p : ℕ) (hp : p ∈ dyadicPrimeBand P) : (p : ℝ) ≤ L X :=
    ((mem_primesUpTo _ _).mp (Finset.mem_filter.mp hp).1).2.trans hP
  have hband (c d : ℝ) (p : ℕ) (hp : p ∈ logPrimeBand X c d) :
      L X ^ c < (p : ℝ) ∧ (p : ℝ) ≤ L X ^ d :=
    (mem_completePrimeBand _ _ _).mp hp |>.2
  have h₀₁ : Disjoint (factorBand X P b B second 0) (factorBand X P b B second 1) := by
    simp only [factorBand, ↓reduceIte]
    exact Finset.disjoint_left.mpr fun p hp hq => ((hband _ _ _ hq).1.not_ge)
      ((hdy _ hp).trans hlow)
  have hlast (i : Fin 3) (hupper : ∀ p ∈ factorBand X P b B second i, (p : ℝ) ≤ L X ^ B) :
      Disjoint (factorBand X P b B second i) (factorBand X P b B second 2) := by
    cases second with
    | none => simp [factorBand]
    | some q =>
      have hq : B ≤ q.1 := hs q (by simp)
      refine Finset.disjoint_left.mpr fun p hp hp' => ?_
      have hp'' : p ∈ logPrimeBand X q.1 q.2 := by simpa [factorBand] using hp'
      exact (hband _ _ _ hp'').1.not_ge
        ((hupper p hp).trans (Real.rpow_le_rpow_of_exponent_le hL hq))
  have h₀₂ : Disjoint (factorBand X P b B second 0) (factorBand X P b B second 2) :=
    hlast 0 fun p hp =>
      ((hdy p (by simpa [factorBand] using hp)).trans hlow).trans
        (Real.rpow_le_rpow_of_exponent_le hL hB)
  have h₁₂ : Disjoint (factorBand X P b B second 1) (factorBand X P b B second 2) :=
    hlast 1 fun p hp => (hband _ _ p (by simpa [factorBand] using hp)).2
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | exact (hij rfl).elim
    | exact h₀₁
    | exact h₀₁.symm
    | exact h₀₂
    | exact h₀₂.symm
    | exact h₁₂
    | exact h₁₂.symm

private theorem eventually_subproduct_mixture (hm : PrimeEstimatesSpec.reciprocalMertensStatement)
    {ι : Type*} {l : Filter ι} {X P : ι → ℝ} {ν : ι → ℕ → ℝ}
    {a b B : ℝ} {s : ℕ} {second : Option (ℝ × ℝ)}
    (hX : Tendsto X l atTop) (hdata : IsTerminalWeightData l a b B s second X P ν)
    (k : Finset (Fin 3)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ i in l, ∃ S : Finset ℕ,
      DivisorMixture S (L (X i) ^ D) (subproduct k (X i) (P i) (ν i) s b B second) ∧
      ∀ p ∈ S, L (X i) ^ a ≤ (p : ℝ) := by
  classical
  obtain ⟨ha, ha', hb, hB, hs, hsecond, hP, _⟩ := hdata
  let K := max (max 1 B) (second.elim 0 Prod.snd)
  have hK₁ : 1 ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hKB : B ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hmass := harmonicMass_conditional hm
  have hLb : Tendsto (fun i => L (X i)) l atTop := Real.tendsto_log_atTop.comp hX
  have hbig : Tendsto (fun i => L (X i) ^ (1 - 1 / 10 : ℝ)) l atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 - 1 / 10)).comp hLb
  have h2 : ∀ᶠ i in l, ∀ q ∈ second, 0 < harmonicMass (logPrimeBand (X i) q.1 q.2) := by
    cases second with
    | none => simp
    | some q =>
      obtain ⟨hq₁, hq₂⟩ := hsecond
      have hq : 0 < q.1 := zero_lt_one.trans (hb.trans (hB.trans hq₁))
      filter_upwards [eventually_band_mass_positive hmass hX hq hq₂] with i hi
      simpa using hi
  have hbs : ∀ q ∈ second, B ≤ q.1 := by
    intro q hq
    cases second with
    | none => simp at hq
    | some q' =>
      simp only [Option.mem_def, Option.some.injEq] at hq
      subst q'
      exact hsecond.1.le
  refine ⟨K * s * k.card, by positivity, ?_⟩
  filter_upwards [hLb.eventually_ge_atTop 1, hbig.eventually_ge_atTop 2, hP,
    eventually_band_mass_positive hmass hX (zero_lt_one.trans hb) hB, h2]
    with i hLi hlarge hPi hmain hother
  have h2P : 2 * P i ≤ L (X i) := by
    calc
      _ ≤ (L (X i) ^ (1 - 1 / 10 : ℝ)) * (L (X i) ^ (1 / 10 : ℝ)) :=
        mul_le_mul hlarge hPi.2.1 ((Real.rpow_nonneg (zero_le_one.trans hLi) _).trans hPi.1)
          (Real.rpow_nonneg (zero_le_one.trans hLi) _)
      _ = _ := by rw [← Real.rpow_add (zero_lt_one.trans_le hLi)]; norm_num
  have hLpos := zero_lt_one.trans_le hLi
  have hbound : ∀ t : Fin 3, DivisorMixture (factorBand (X i) (P i) b B second t)
      ((L (X i) ^ K) ^ s) (weightFactor (X i) (P i) (ν i) s b B second t) := by
    have hbase : 1 ≤ L (X i) ^ K := Real.one_le_rpow hLi (zero_le_one.trans hK₁)
    have hdyad : ∀ p ∈ dyadicPrimeBand (P i), p.Prime ∧ (p : ℝ) ≤ L (X i) ^ K := by
      intro p hp
      obtain ⟨hp', hpend⟩ := (mem_primesUpTo _ _).mp (Finset.mem_filter.mp hp).1
      exact ⟨hp', hpend.trans (h2P.trans (by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hLi hK₁))⟩
    have liftBound {S : Finset ℕ} {W : ℕ → ℝ}
        (h : DivisorMixture S (L (X i) ^ K) W) :
        DivisorMixture S ((L (X i) ^ K) ^ s) W := by
      obtain ⟨A, t, μ, d, hp, hd, hw⟩ := h
      refine ⟨A, t, μ, d, hp, fun x hx => ?_, hw⟩
      obtain ⟨hdp, hdK, hdS⟩ := hd x hx
      exact ⟨hdp, hdK.trans (by simpa only [pow_one] using pow_le_pow_right₀ hbase hs), hdS⟩
    intro t
    fin_cases t
    · change DivisorMixture (factorBand _ _ _ _ _ 0) _ (weightFactor _ _ _ _ _ _ _ 0)
      rw [show weightFactor (X i) (P i) (ν i) s b B second 0 =
          initialWeight (P i) (ν i) s from funext fun n => by simp [SpWeightSpec.weightFactor]]
      simpa [factorBand, initialWeight] using mixture_primeDraw hPi.2.2 hdyad s
    · change DivisorMixture (factorBand _ _ _ _ _ 1) _ (weightFactor _ _ _ _ _ _ _ 1)
      rw [show weightFactor (X i) (P i) (ν i) s b B second 1 =
          logPrimeBandWeight (X i) b B from funext fun n => by simp [SpWeightSpec.weightFactor]]
      simpa [factorBand] using liftBound (mixture_harmonicBand _ _ _ _ hLi hKB hmain)
    · change DivisorMixture (factorBand _ _ _ _ _ 2) _ (weightFactor _ _ _ _ _ _ _ 2)
      cases second with
      | none =>
        rw [show weightFactor (X i) (P i) (ν i) s b B none 2 =
          (fun _ => 1) from funext fun n => by simp [SpWeightSpec.weightFactor]]
        simpa [factorBand] using mixture_one (M := (L (X i) ^ K) ^ s) (one_le_pow₀ hbase)
      | some q =>
        have hqK : q.2 ≤ K := le_max_right _ _
        rw [show weightFactor (X i) (P i) (ν i) s b B (some q) 2 =
          logPrimeBandWeight (X i) q.1 q.2 from funext fun n => by simp [SpWeightSpec.weightFactor]]
        simpa [factorBand] using
          liftBound (mixture_harmonicBand _ _ _ _ hLi hqK (hother q (by simp)))
  have hd := factorBands_disjoint hLi h2P hb.le hB.le hbs
  have hmix := mixture_product k _ _ _ (fun t _ => hbound t) (fun _ _ _ _ hne => hd hne)
  have heq : ((L (X i) ^ K) ^ s) ^ k.card = L (X i) ^ (K * s * k.card) := by
    simp only [Real.rpow_mul hLpos.le, Real.rpow_natCast]
  rw [heq] at hmix
  refine ⟨_, hmix, ?_⟩
  intro p hp
  obtain ⟨t, _, hpt⟩ := Finset.mem_biUnion.mp hp
  have hat : a ≤ b := by linarith
  have hba : ∀ q ∈ second, a ≤ q.1 := fun q hq => hat.trans (hB.le.trans (hbs q hq))
  fin_cases t
  · change p ∈ factorBand _ _ _ _ _ 0 at hpt
    have hmem : p ∈ dyadicPrimeBand (P i) := by simpa [factorBand] using hpt
    exact hPi.1.trans (Finset.mem_filter.mp hmem).2
  · change p ∈ factorBand _ _ _ _ _ 1 at hpt
    have hmem : p ∈ logPrimeBand (X i) b B := by simpa [factorBand] using hpt
    exact (Real.rpow_le_rpow_of_exponent_le hLi hat).trans
      ((mem_completePrimeBand _ _ p).mp hmem).2.1.le
  · change p ∈ factorBand _ _ _ _ _ 2 at hpt
    cases second with
    | none => simp [factorBand] at hpt
    | some q =>
      have hmem : p ∈ logPrimeBand (X i) q.1 q.2 := by simpa [factorBand] using hpt
      exact (Real.rpow_le_rpow_of_exponent_le hLi (hba q (by simp))).trans
        ((mem_completePrimeBand _ _ p).mp hmem).2.1.le

theorem longMean_conditional.{w} (hm : PrimeEstimatesSpec.reciprocalMertensStatement) :
    longMeanStatement.{w} := by
  intro ι l X P ν a b B s second J hX hdata hJ k ε hε
  obtain ⟨D, _, hmix⟩ := eventually_subproduct_mixture hm hX hdata k
  refine IsBigO.of_bound 1 ?_
  filter_upwards [hX.eventually_gt_atTop 0, hmix, hJ.2,
    log_rpow_div_length_eventually_le hX hJ.1 D hε] with i hxi hwi hleft hlen
  obtain ⟨S, hwi, _⟩ := hwi
  simpa only [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hxi _), one_mul] using
    (hwi.mean (J i) hlen.1 hleft).trans hlen.2

private def primeCount (S : Finset ℕ) (n : ℕ) : ℕ :=
  (S.filter fun p => p ∣ n).card

private theorem pow_le_choose_bound (m n : ℕ) :
    (n : ℝ) ^ m ≤ ((2 * m + 1 : ℝ) ^ m + 2 ^ m * m.factorial) *
      (1 + (n.choose m : ℝ)) := by
  let C : ℝ := (2 * m + 1) ^ m + 2 ^ m * m.factorial
  have hC : 0 ≤ C := by positivity
  by_cases hn : 2 * m ≤ n
  · have hdouble : (n : ℝ) ≤ 2 * ((n + 1 - m : ℕ) : ℝ) := by
      exact_mod_cast (show n ≤ 2 * (n + 1 - m) by omega)
    have hf : 0 < (m.factorial : ℝ) := by exact_mod_cast m.factorial_pos
    have hc := (div_le_iff₀' hf).mp (Nat.pow_le_choose (α := ℝ) m n)
    calc
      _ ≤ (2 * ((n + 1 - m : ℕ) : ℝ)) ^ m :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hdouble _
      _ ≤ (2 : ℝ) ^ m * ((m.factorial : ℝ) * (n.choose m : ℝ)) := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left hc (by positivity)
      _ ≤ C * (1 + (n.choose m : ℝ)) := by
        rw [← mul_assoc]
        exact mul_le_mul (le_add_of_nonneg_left (by positivity))
          (le_add_of_nonneg_left zero_le_one) (Nat.cast_nonneg _) hC
  · have hsmall : (n : ℝ) ≤ 2 * m + 1 := by
      exact_mod_cast (show n ≤ 2 * m + 1 by omega)
    calc
      _ ≤ (2 * m + 1 : ℝ) ^ m := pow_le_pow_left₀ (Nat.cast_nonneg _) hsmall _
      _ ≤ C := le_add_of_nonneg_right (by positivity)
      _ ≤ _ := le_mul_of_one_le_right hC (le_add_of_nonneg_right (Nat.cast_nonneg _))

private theorem primeDrawWeight_le_count {S T : Finset ℕ} {ν : ℕ → ℝ}
    (hST : S ⊆ T) (hν : ∀ p ∈ S, 0 ≤ ν p) {Q : ℝ} (hQ : 0 ≤ Q)
    (hcap : ∀ p ∈ S, (p : ℝ) * ν p ≤ Q) (s n : ℕ) :
    primeDrawWeight S ν s n ≤ (Q * (primeCount T n : ℝ)) ^ s := by
  classical
  unfold primeDrawWeight weightedAverage
  simp only [smul_eq_mul]
  calc
    _ ≤ ∑ ps ∈ Fintype.piFinset (fun _ : Fin s => S),
        ∏ i, (if ps i ∣ n then Q else 0) := by
      refine Finset.sum_le_sum fun ps hps => ?_
      have hp : ∀ i, ps i ∈ S := Fintype.mem_piFinset.mp hps
      by_cases hdiv : (∏ i, ps i) ∣ n
      · rw [ite_eq_left hdiv, Nat.cast_prod, ← Finset.prod_mul_distrib]
        exact Finset.prod_le_prod₀ (fun i _ => mul_nonneg (hν _ (hp i)) (Nat.cast_nonneg _))
          fun i _ => by
            rw [ite_eq_left ((Finset.dvd_prod_of_mem ps (Finset.mem_univ i)).trans hdiv), mul_comm]
            exact hcap _ (hp i)
      · rw [ite_eq_right hdiv, mul_zero]
        exact Finset.prod_nonneg fun _ _ => by split_ifs <;> positivity
    _ = (Q * (primeCount S n : ℝ)) ^ s := by
      rw [← Finset.prod_univ_sum (fun _ : Fin s => S) (fun _ p => if p ∣ n then Q else 0)]
      simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, primeCount, mul_comm Q]
    _ ≤ _ := by
      have hcard : primeCount S n ≤ primeCount T n :=
        Finset.card_le_card (Finset.filter_subset_filter _ hST)
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) hQ) _

private theorem primeDrawWeight_nonneg {S : Finset ℕ} {ν : ℕ → ℝ}
    (hν : ∀ p ∈ S, 0 ≤ ν p) (s n : ℕ) : 0 ≤ primeDrawWeight S ν s n := by
  unfold primeDrawWeight weightedAverage
  refine Finset.sum_nonneg fun ps hp => ?_
  rw [smul_eq_mul]
  refine mul_nonneg (Finset.prod_nonneg fun i _ => hν _ (Fintype.mem_piFinset.mp hp i)) ?_
  dsimp only
  split_ifs <;> positivity

private theorem prod_primes_dvd_iff {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) (n : ℕ) :
    (∏ p ∈ T, p) ∣ n ↔ ∀ p ∈ T, p ∣ n := by
  refine ⟨fun h p hp => (Finset.dvd_prod_of_mem id hp).trans h, ?_⟩
  intro h
  rw [← Int.natCast_dvd_natCast, Nat.cast_prod]
  exact Finset.prod_dvd_of_coprime
    (fun p hp q hq hne => ((Nat.coprime_primes (hT p hp) (hT q hq)).mpr hne).isCoprime)
    (fun p hp => Int.natCast_dvd_natCast.mpr (h p hp))

private theorem choose_primeCount_eq (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (m n : ℕ) :
    (primeCount S n).choose m =
      ∑ T ∈ S.powersetCard m, if (∏ p ∈ T, p) ∣ n then 1 else 0 := by
  classical
  let A := S.filter fun p => p ∣ n
  have heq : A.powersetCard m =
      (S.powersetCard m).filter (fun T => (∏ p ∈ T, p) ∣ n) := by
    ext T
    constructor
    · intro hT
      obtain ⟨hTA, hcard⟩ := Finset.mem_powersetCard.mp hT
      have hTS : T ⊆ S := hTA.trans (Finset.filter_subset _ _)
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hTS, hcard⟩, ?_⟩
      exact (prod_primes_dvd_iff (fun p hp => hS p (hTS hp)) n).mpr
        (fun p hp => (Finset.mem_filter.mp (hTA hp)).2)
    · intro hT
      obtain ⟨hmem, hd⟩ := Finset.mem_filter.mp hT
      obtain ⟨hTS, hcard⟩ := Finset.mem_powersetCard.mp hmem
      exact Finset.mem_powersetCard.mpr ⟨fun p hp => Finset.mem_filter.mpr
        ⟨hTS hp, (prod_primes_dvd_iff (fun p hp' => hS p (hTS hp')) n).mp hd p hp⟩, hcard⟩
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, ← heq, Finset.card_powersetCard]
  rfl

private theorem indicator_mean_le (J : ShortInterval) (hJ : 0 < J.length)
    (hleft : 0 ≤ J.v) {d : ℕ} (hd : 0 < d) :
    (∑ n ∈ J.integers, if d ∣ n.toNat then (1 : ℝ) else 0) / J.length ≤
      (d : ℝ)⁻¹ + J.length⁻¹ := by
  have hdR : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have h := (abs_le.mp (divisorTerm_mean J hJ hleft hd)).2
  have heq : (∑ n ∈ J.integers, divisorTerm d n.toNat) =
      (d : ℝ) * ∑ n ∈ J.integers, if d ∣ n.toNat then (1 : ℝ) else 0 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by simp [divisorTerm, mul_ite]
  rw [heq, mul_div_assoc, sub_le_iff_le_add] at h
  apply le_of_mul_le_mul_left _ hdR
  rw [mul_add, mul_inv_cancel₀ hdR.ne', ← div_eq_mul_inv, add_comm]
  exact h

private theorem choose_count_mean_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (J : ShortInterval) (hJ : 0 < J.length) (hleft : 0 ≤ J.v) (m : ℕ) :
    (∑ n ∈ J.integers, ((primeCount S n.toNat).choose m : ℝ)) / J.length ≤
      Real.exp (harmonicMass S) + (S.card : ℝ) ^ m / J.length := by
  classical
  simp_rw [choose_primeCount_eq S hS, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [Finset.sum_comm, Finset.sum_div]
  have hinv :
      ∑ T ∈ S.powersetCard m, ((∏ p ∈ T, p : ℕ) : ℝ)⁻¹ ≤ Real.exp (harmonicMass S) := by
    calc
      _ ≤ ∑ T ∈ S.powerset, ((∏ p ∈ T, p : ℕ) : ℝ)⁻¹ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
        exact fun T hT => Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hT).1
      _ = ∏ p ∈ S, (1 + (p : ℝ)⁻¹) := by
        simp_rw [Nat.cast_prod, ← Finset.prod_inv_distrib, Finset.prod_one_add]
      _ ≤ Real.exp (harmonicMass S) := by
        unfold harmonicMass
        rw [Real.exp_sum]
        simp only [one_div]
        exact Finset.prod_le_prod₀ (fun p _ => by positivity)
          (fun p _ => Real.add_one_le_exp _ |>.trans_eq' (add_comm _ _))
  calc
    _ ≤ ∑ T ∈ S.powersetCard m, (((∏ p ∈ T, p : ℕ) : ℝ)⁻¹ + J.length⁻¹) := by
      refine Finset.sum_le_sum fun T hT => indicator_mean_le J hJ hleft ?_
      exact Finset.prod_pos fun p hp => (hS p ((Finset.mem_powersetCard.mp hT).1 hp)).pos
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard]
      exact add_le_add hinv (by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow S.card m)
          (inv_nonneg.mpr hJ.le))

private theorem exp_mass_le (hm : PrimeEstimatesSpec.reciprocalMertensStatement) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, max 2 (Real.exp 1) ≤ R →
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ R) →
    Real.exp (harmonicMass S) ≤ C * Real.log R := by
  obtain ⟨B, C, hC, hM⟩ := hm
  refine ⟨Real.exp (C + B), Real.exp_pos _, ?_⟩
  intro R hR S hS
  have hlog : 1 ≤ Real.log R := by
    have h := (Real.log_le_log_iff (Real.exp_pos 1) ((Real.exp_pos 1).trans_le
      ((le_max_right _ _).trans hR))).mpr ((le_max_right _ _).trans hR)
    rwa [Real.log_exp] at h
  have hlogpos := zero_lt_one.trans_le hlog
  have hs : S ⊆ primesUpTo R := fun p hp => (mem_primesUpTo R p).mpr (hS p hp)
  have hsum : harmonicMass S ≤ ∑ p ∈ primesUpTo R, (p : ℝ)⁻¹ := by
    simp only [harmonicMass, one_div]
    exact Finset.sum_le_sum_of_subset_of_nonneg hs fun p _ _ => by positivity
  have he := (abs_le.mp (hM R ((le_max_left _ _).trans hR))).2
  have hdiv : C / Real.log R ≤ C := (div_le_iff₀ hlogpos).mpr (le_mul_of_one_le_right hC hlog)
  calc
    _ ≤ Real.exp (Real.log (Real.log R) + (C + B)) := by
      apply Real.exp_le_exp.mpr
      linarith
    _ = _ := by rw [Real.exp_add, Real.exp_log hlogpos, mul_comm]

private theorem count_card_le {R : ℝ} (hR : 0 ≤ R) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ R) : (S.card : ℝ) ≤ R := by
  have hsub : S ⊆ Finset.Icc 1 ⌊R⌋₊ := fun p hp =>
    Finset.mem_Icc.mpr ⟨(hS p hp).1.pos, (Nat.le_floor_iff hR).mpr (hS p hp).2⟩
  calc
    (S.card : ℝ) ≤ ((Finset.Icc 1 ⌊R⌋₊).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    _ = (⌊R⌋₊ : ℝ) := by simp [Nat.card_Icc]
    _ ≤ R := Nat.floor_le hR

private theorem finite_moment_bound (J : ShortInterval) (hJ : 0 < J.length) (hleft : 0 ≤ J.v)
    {r : ℕ} (S : Fin r → Finset ℕ) (ν : Fin r → ℕ → ℝ) (s : Fin r → ℕ) (m : ℕ)
    {Q : ℝ} (hQ : 0 ≤ Q) (hν : ∀ k, ∀ p ∈ S k, 0 ≤ ν k p)
    (hcap : ∀ k, ∀ p ∈ S k, (p : ℝ) * ν k p ≤ Q)
    (hprime : ∀ k, ∀ p ∈ S k, p.Prime) :
    let T := Finset.univ.biUnion S
    let d := (∑ k, s k) * m
    0 ≤ weightMoment J (fun n => ∏ k, primeDrawWeight (S k) (ν k) (s k) n) m ∧
    weightMoment J (fun n => ∏ k, primeDrawWeight (S k) (ν k) (s k) n) m ≤
      Q ^ d * ((2 * d + 1 : ℝ) ^ d + 2 ^ d * d.factorial) *
      (1 + J.length⁻¹ + Real.exp (harmonicMass T) + (T.card : ℝ) ^ d / J.length) := by
  classical
  dsimp only
  let T := Finset.univ.biUnion S
  let d := (∑ k, s k) * m
  let C : ℝ := (2 * d + 1) ^ d + 2 ^ d * d.factorial
  have hC : 0 ≤ C := by positivity
  have ht (p : ℕ) (hp : p ∈ T) : p.Prime := by
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hp
    exact hprime k p hk
  have hT (k : Fin r) : S k ⊆ T :=
    fun p hp => Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hp⟩
  have hn (n : ℤ) (hn : n ∈ J.integers) : 0 < n := by
    have h' : 0 < (n : ℝ) := hleft.trans_lt ((mem_integers J n).mp hn).1
    exact_mod_cast h'
  have hnonneg n : 0 ≤ ∏ k, primeDrawWeight (S k) (ν k) (s k) n :=
    Finset.prod_nonneg fun k _ => primeDrawWeight_nonneg (hν k) _ _
  have hpoint (n : ℤ) (hmem : n ∈ J.integers) :
      intervalWeight (fun n => ∏ k, primeDrawWeight (S k) (ν k) (s k) n) n ^ m ≤
      Q ^ d * C * (1 + ((primeCount T n.toNat).choose d : ℝ)) := by
    rw [intervalWeight, ite_eq_left (hn n hmem)]
    have hb : (∏ k, primeDrawWeight (S k) (ν k) (s k) n.toNat) ≤
        (Q * (primeCount T n.toNat : ℝ)) ^ (∑ k, s k) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_le_prod₀ (fun k _ => primeDrawWeight_nonneg (hν k) _ _)
        (fun k _ => primeDrawWeight_le_count (hT k) (hν k) hQ (hcap k) _ _)
    calc
      _ ≤ ((Q * (primeCount T n.toNat : ℝ)) ^ (∑ k, s k)) ^ m :=
        pow_le_pow_left₀ (hnonneg _) hb _
      _ = Q ^ d * (primeCount T n.toNat : ℝ) ^ d := by rw [← pow_mul, mul_pow]
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (pow_le_choose_bound d _) (pow_nonneg hQ _)
  have hone := indicator_mean_le J hJ hleft (d := 1) Nat.one_pos
  simp only [one_dvd, ↓reduceIte, Nat.cast_one, inv_one] at hone
  have hchoose := choose_count_mean_le T ht J hJ hleft d
  constructor
  · refine div_nonneg (Finset.sum_nonneg fun n hn' => pow_nonneg ?_ _) hJ.le
    rw [intervalWeight, ite_eq_left (hn n hn')]
    exact hnonneg _
  · change _ ≤ Q ^ d * C *
      (1 + J.length⁻¹ + Real.exp (harmonicMass T) + (T.card : ℝ) ^ d / J.length)
    calc
      _ ≤ (∑ n ∈ J.integers, Q ^ d * C * (1 + ((primeCount T n.toNat).choose d : ℝ))) /
          J.length :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum hpoint) hJ.le
      _ = Q ^ d * C * ((∑ _ ∈ J.integers, (1 : ℝ)) / J.length +
          (∑ n ∈ J.integers, ((primeCount T n.toNat).choose d : ℝ)) / J.length) := by
        rw [← Finset.mul_sum, mul_div_assoc, Finset.sum_add_distrib, add_div]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (pow_nonneg hQ _) hC)
        linarith

theorem generalMoments_conditional.{w} (hm : PrimeEstimatesSpec.reciprocalMertensStatement) :
    generalMomentsStatement.{w} := by
  classical
  intro ι l X J r S ν s hX hJ hsupport hcap m hmpos ε hε
  obtain ⟨K₀, _, hK₀⟩ := hsupport
  let K := max 1 K₀
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  let d := (∑ k, s k) * m
  let D : ℝ := (2 * d + 1) ^ d + 2 ^ d * d.factorial
  have hD : 0 ≤ D := by positivity
  let δ := ε / (2 * (d + 1 : ℝ))
  have hδ : 0 < δ := by positivity
  have hδd : δ * d ≤ ε / 2 := by
    dsimp [δ]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2 * ((d : ℝ) + 1))]
    nlinarith
  obtain ⟨C, hC, hCbound⟩ := hcap δ hδ
  obtain ⟨E, hE, hEbound⟩ := exp_mass_le hm
  have ht : Tendsto (fun i => L (X i)) l atTop := Real.tendsto_log_atTop.comp hX
  have hcut := (tendsto_rpow_atTop hK).comp ht
  have hlog := (isLittleO_log_rpow_atTop (half_pos hε)).comp_tendsto ht
  refine IsBigO.of_bound (C ^ d * D * (3 + E * K)) ?_
  filter_upwards [hX.eventually_gt_atTop 0, ht.eventually_ge_atTop 1,
    hcut.eventually_ge_atTop (max 2 (Real.exp 1)), hK₀, hCbound, hJ.2,
    hlog.def (c := 1) zero_lt_one,
    log_rpow_div_length_eventually_le hX hJ.1 (K * d) (by norm_num : (0 : ℝ) < 1)]
    with i hxi hLi hcuti hs hci hleft hlogi hlen
  have hLpos := zero_lt_one.trans_le hLi
  let T := Finset.univ.biUnion (S i)
  have hT (p : ℕ) (hp : p ∈ T) : p.Prime ∧ (p : ℝ) ≤ L (X i) ^ K := by
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨hp', hbound⟩ := (hs k).2 p hk
    exact ⟨hp', hbound.trans (Real.rpow_le_rpow_of_exponent_le hLi (le_max_right _ _))⟩
  have hcard : (T.card : ℝ) ≤ L (X i) ^ K := count_card_le (by positivity) hT
  have hpowcard : (T.card : ℝ) ^ d ≤ L (X i) ^ (K * d) := by
    rw [Real.rpow_mul hLpos.le, Real.rpow_natCast]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hcard _
  have herr : L (X i) ^ (K * d) / (J i).length ≤ 1 := by
    simpa only [neg_add_cancel, Real.rpow_zero] using hlen.2
  have hconst : (J i).length⁻¹ ≤ 1 := by
    rw [← one_div]
    exact (div_le_div_of_nonneg_right (Real.one_le_rpow hLi (by positivity)) hlen.1.le).trans herr
  have hmass := hEbound _ hcuti T hT
  change Real.exp (harmonicMass T) ≤ E * Real.log (L (X i) ^ K) at hmass
  rw [Real.log_rpow hLpos] at hmass
  have hlog' : Real.log (L (X i)) ≤ L (X i) ^ (ε / 2) := by
    change ‖Real.log (L (X i))‖ ≤ 1 * ‖L (X i) ^ (ε / 2)‖ at hlogi
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hLi),
      abs_of_pos (Real.rpow_pos_of_pos hLpos _), one_mul] using hlogi
  have hmain : 1 + (J i).length⁻¹ + Real.exp (harmonicMass T) +
      (T.card : ℝ) ^ d / (J i).length ≤ (3 + E * K) * L (X i) ^ (ε / 2) := by
    have hterm := (div_le_div_of_nonneg_right hpowcard hlen.1.le).trans herr
    have h₃ := mul_le_mul_of_nonneg_left (Real.one_le_rpow hLi (half_pos hε).le)
      (show (0 : ℝ) ≤ 3 by norm_num)
    have hElog := mul_le_mul_of_nonneg_left hlog' (mul_nonneg hE.le hK.le)
    rw [mul_one] at h₃
    rw [add_mul]
    linarith [hmass]
  have hQ : 0 ≤ C * L (X i) ^ δ := by positivity
  have hquant := finite_moment_bound (J i) hlen.1 hleft (S i) (ν i) s m hQ
    (fun k => (hs k).1.1) hci (fun k p hp => ((hs k).2 p hp).1)
  change 0 ≤ weightMoment _ _ _ ∧ weightMoment _ _ _ ≤
    (C * L (X i) ^ δ) ^ d * D * (1 + (J i).length⁻¹ + Real.exp (harmonicMass T) +
      (T.card : ℝ) ^ d / (J i).length) at hquant
  rw [Real.norm_eq_abs, abs_of_nonneg hquant.1, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hLpos _)]
  refine hquant.2.trans ?_
  calc
    _ ≤ (C * L (X i) ^ δ) ^ d * D * ((3 + E * K) * L (X i) ^ (ε / 2)) :=
      mul_le_mul_of_nonneg_left hmain (mul_nonneg (pow_nonneg hQ _) hD)
    _ = (C ^ d * D * (3 + E * K)) * L (X i) ^ (δ * d + ε / 2) := by
      rw [mul_pow, Real.rpow_add hLpos, Real.rpow_mul hLpos.le δ d, Real.rpow_natCast]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hLi (by linarith))
      (by positivity)

private theorem harmonic_law_eventually (hm : harmonicMassStatement)
    {ι : Type*} {l : Filter ι} {X : ι → ℝ} (hX : Tendsto X l atTop)
    {b B : ℝ} (hb : 0 < b) (hB : b < B) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ i in l,
      let S := logPrimeBand (X i) b B
      IsProbabilityWeight S (harmonicLaw S) ∧
      (∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ L (X i) ^ B ∧
        (p : ℝ) * harmonicLaw S p ≤ A) ∧
      logPrimeBandWeight (X i) b B = primeDrawWeight S (harmonicLaw S) 1 := by
  let M := Real.log (B / b)
  have hM : 0 < M := Real.log_pos ((lt_div_iff₀ hb).mpr (by simpa using hB))
  refine ⟨(M / 2)⁻¹, inv_pos.mpr (half_pos hM), ?_⟩
  have hlimit := (band_mass_tendsto hm hb hB).comp hX
  filter_upwards [hlimit.eventually_const_le (show M / 2 < M by linarith)] with i hi
  change M / 2 ≤ harmonicMass (logPrimeBand (X i) b B) at hi
  let S := logPrimeBand (X i) b B
  have hn : S.Nonempty := by
    by_contra h
    change M / 2 ≤ harmonicMass S at hi
    rw [Finset.not_nonempty_iff_eq_empty.mp h] at hi
    simp only [harmonicMass, Finset.sum_empty] at hi
    linarith
  have hp (p : ℕ) (h : p ∈ S) := (mem_completePrimeBand _ _ p).mp h
  have hprime (p : ℕ) (h : p ∈ S) := (hp p h).1
  refine ⟨harmonicLaw_isProbabilityWeight S hn hprime, ?_,
    funext fun n => bandWeight_eq_primeDrawWeight S n hn hprime⟩
  intro p hpS
  refine ⟨hprime p hpS, (hp p hpS).2.2, ?_⟩
  have hpR : 0 < (p : ℝ) := Nat.cast_pos.mpr (hprime p hpS).pos
  have heq : (p : ℝ) * harmonicLaw S p = (harmonicMass S)⁻¹ := by
    rw [harmonicLaw, one_div, mul_inv_rev, ← mul_assoc, mul_right_comm,
      mul_inv_cancel₀ hpR.ne', one_mul]
  rw [heq]
  exact inv_anti₀ (half_pos hM) hi

private theorem primeDrawWeight_zero (S : Finset ℕ) (ν : ℕ → ℝ) (n : ℕ) :
    primeDrawWeight S ν 0 n = 1 := by
  classical
  simp only [primeDrawWeight, weightedAverage, smul_eq_mul, Finset.univ_eq_empty,
    Finset.prod_empty, one_dvd, Nat.cast_one, ↓reduceIte, mul_one, Finset.sum_const,
    nsmul_eq_mul, Fintype.card_piFinset, Nat.cast_one]

theorem longMoments_conditional.{w} (hm : PrimeEstimatesSpec.reciprocalMertensStatement) :
    longMomentsStatement.{w} := by
  classical
  intro ι l X P ν a b B s second J hX hdata hJ k m hmp
  obtain ⟨_, _, hb, hB, hs, hsecond, hP, hcap⟩ := hdata
  let q := second.getD (B + 1, B + 2)
  have hq : B < q.1 ∧ q.1 < q.2 := by
    cases second with
    | none => simp [q]
    | some z => exact hsecond
  let K := max (max 1 B) q.2
  have hK : 1 ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  let S := fun i (j : Fin 3) =>
    if j = 0 then dyadicPrimeBand (P i)
    else if j = 1 then logPrimeBand (X i) b B
    else logPrimeBand (X i) q.1 q.2
  let μ := fun i (j : Fin 3) =>
    if j = 0 then ν i else harmonicLaw (S i j)
  let e := fun (j : Fin 3) =>
    if j ∈ k then if j = 0 then s else if j = 1 ∨ second.isSome then 1 else 0 else 0
  obtain ⟨A, hA, ha⟩ := harmonic_law_eventually (harmonicMass_conditional hm) hX
    (zero_lt_one.trans hb) hB
  obtain ⟨A', hA', ha'⟩ := harmonic_law_eventually (harmonicMass_conditional hm) hX
    (zero_lt_one.trans (hb.trans (hB.trans hq.1))) hq.2
  have ht : Tendsto (fun i => L (X i)) l atTop := Real.tendsto_log_atTop.comp hX
  have hbig := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 - 1 / 10)).comp ht
  have hsupp : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ i in l, ∀ j,
      IsProbabilityWeight (S i j) (μ i j) ∧
      ∀ p ∈ S i j, p.Prime ∧ (p : ℝ) ≤ L (X i) ^ K := by
    refine ⟨K, zero_le_one.trans hK, ?_⟩
    filter_upwards [hP, ht.eventually_ge_atTop 1, hbig.eventually_ge_atTop 2, ha, ha']
      with i hp hL hmax h₁ h₂
    have h2P : 2 * P i ≤ L (X i) := by
      have hPpos : 0 ≤ P i := (Real.rpow_nonneg (zero_le_one.trans hL) _).trans hp.1
      calc
        _ ≤ L (X i) ^ (1 - 1 / 10 : ℝ) * L (X i) ^ (1 / 10 : ℝ) :=
          mul_le_mul hmax hp.2.1 hPpos (Real.rpow_nonneg (zero_le_one.trans hL) _)
        _ = _ := by rw [← Real.rpow_add (zero_lt_one.trans_le hL)]; norm_num
    have h₀ (p : ℕ) (hp' : p ∈ dyadicPrimeBand (P i)) : p.Prime ∧ (p : ℝ) ≤ L (X i)^K := by
      obtain ⟨hprime, hp'⟩ := (mem_primesUpTo _ _).mp (Finset.mem_filter.mp hp').1
      have hLK : L (X i) ≤ L (X i) ^ K := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL hK
      exact ⟨hprime, (hp'.trans h2P).trans hLK⟩
    intro j
    fin_cases j
    · exact ⟨hp.2.2, h₀⟩
    · exact ⟨h₁.1, fun p hp' => ⟨(h₁.2.1 p hp').1, (h₁.2.1 p hp').2.1.trans
        (Real.rpow_le_rpow_of_exponent_le hL ((le_max_right _ _).trans (le_max_left _ _)))⟩⟩
    · exact ⟨h₂.1, fun p hp' => ⟨(h₂.2.1 p hp').1, (h₂.2.1 p hp').2.1.trans
        (Real.rpow_le_rpow_of_exponent_le hL (le_max_right _ _))⟩⟩
  have hbound : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l,
      ∀ j, ∀ p ∈ S i j, (p : ℝ) * μ i j p ≤ C * L (X i) ^ ε := by
    intro ε hε
    obtain ⟨C, hC, hCbound⟩ := hcap ε hε
    let C' := max C (max A A')
    have hC' := hC.trans_le (le_max_left C (max A A'))
    refine ⟨C', hC', ?_⟩
    filter_upwards [hCbound, ha, ha', ht.eventually_ge_atTop 1] with i h₀ h₁ h₂ hL
    have hpow := Real.one_le_rpow hL hε.le
    intro j
    fin_cases j
    · exact fun p hp => (h₀ p hp).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · exact fun p hp => ((h₁.2.1 p hp).2.2.trans ((le_max_left _ _).trans (le_max_right _ _))).trans
        (le_mul_of_one_le_right hC'.le hpow)
    · exact fun p hp => ((h₂.2.1 p hp).2.2.trans ((le_max_right _ _).trans (le_max_right _ _))).trans
        (le_mul_of_one_le_right hC'.le hpow)
  have heq : ∀ᶠ i in l, ∀ n,
      subproduct k (X i) (P i) (ν i) s b B second n =
        ∏ j, primeDrawWeight (S i j) (μ i j) (e j) n := by
    filter_upwards [ha, ha'] with i h₁ h₂
    intro n
    unfold subproduct
    conv_lhs => rw [show k = Finset.univ.filter (· ∈ k) by ext; simp, Finset.prod_filter]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : j ∈ k
    · rw [ite_eq_left (by simpa using hj)]
      fin_cases j
      · change (0 : Fin 3) ∈ k at hj
        simp [S, μ, e, hj, SpWeightSpec.weightFactor, initialWeight]
      · change (1 : Fin 3) ∈ k at hj
        simpa [S, μ, e, hj, SpWeightSpec.weightFactor] using congrFun h₁.2.2 n
      · change (2 : Fin 3) ∈ k at hj
        cases second with
        | none => simp [S, μ, e, hj, SpWeightSpec.weightFactor, primeDrawWeight_zero]
        | some z => simpa [S, μ, e, q, hj, SpWeightSpec.weightFactor] using congrFun h₂.2.2 n
    · rw [ite_eq_right (by simpa using hj)]
      simp [e, hj, primeDrawWeight_zero]
  intro ε hε
  exact ((generalMoments_conditional hm l X J 3 S μ e hX hJ hsupp hbound m hmp) ε hε).congr'
    (heq.mono fun i hi => congrArg (fun W => weightMoment (J i) W m) (funext hi).symm)
    (EventuallyEq.rfl)

private theorem compatible_of_pairwise_coprime {α : Type*} (t : Finset α)
    (d : α → ℕ) (b : α → ℤ) (hc : (t : Set α).Pairwise (fun i j => (d i).Coprime (d j))) :
    CongruenceSpec.Compatible t d b := by
  intro i hi j hj
  by_cases h : i = j
  · subst j
    exact Int.ModEq.refl _
  · have hg : (d i).gcd (d j) = 1 := hc hi hj h
    simp [hg, Int.ModEq]

private theorem common_prime_le_divisor_ratio {α : Type*} {t : Finset α} {d : α → ℕ}
    (hd : ∀ i ∈ t, 0 < d i) {i j : α} (hi : i ∈ t) (hj : j ∈ t) (hne : i ≠ j)
    {p : ℕ} (hpi : p ∣ d i) (hpj : p ∣ d j) :
    (p : ℝ) ≤ (∏ i ∈ t, (d i : ℝ)) / ((t.lcm d : ℕ) : ℝ) := by
  classical
  let T := t.erase i
  have hjT : j ∈ T := Finset.mem_erase.mpr ⟨hne.symm, hj⟩
  obtain ⟨e, he⟩ := hpi
  have hlcm : t.lcm d ∣ e * ∏ k ∈ T, d k := by
    refine Finset.lcm_dvd fun k hk => ?_
    by_cases h : k = i
    · subst k
      rw [he, mul_comm p]
      exact mul_dvd_mul_left e (hpj.trans (Finset.dvd_prod_of_mem d hjT))
    · exact (Finset.dvd_prod_of_mem d (Finset.mem_erase.mpr ⟨h, hk⟩)).trans (dvd_mul_left _ _)
  have hD : 0 < e * ∏ k ∈ T, d k := by
    have he' : 0 < e := Nat.pos_of_ne_zero (fun h => by simpa [h, he] using hd i hi)
    exact Nat.mul_pos he' (Finset.prod_pos fun k hk => hd k (Finset.mem_of_mem_erase hk))
  have hle := Nat.le_of_dvd hD hlcm
  have hL : 0 < ((t.lcm d : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun k hk => (hd k hk).ne'))
  refine (le_div_iff₀ hL).mpr ?_
  rw [← Nat.cast_prod, ← Finset.mul_prod_erase t d hi, he]
  push_cast
  calc
    _ ≤ (p : ℝ) * (e * ∏ k ∈ T, (d k : ℝ)) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hle) (Nat.cast_nonneg _)
    _ = _ := by ring

private theorem shift_card_bound {j : ℕ} (I : ShortInterval) (hI : 0 < I.integers.card)
    {u v : CubeVertex (j + 1)} {i : Fin (j + 1)} (hi : i ∈ u) (hi' : i ∉ v)
    (p : ℕ) (hp : 0 < p) :
    let N := I.integers.card
    let T := (CubeSpec.intervalCubes (j + 1) I).filter (fun c =>
      Int.ModEq (p : ℤ) (CubeSpec.position c.1 c.2 u) (CubeSpec.position c.1 c.2 v))
    (T.card : ℝ) ≤ (N : ℝ) * (2 * N + 1) ^ j * (2 * N / (p : ℝ) + 2) := by
  classical
  dsimp only
  let N := I.integers.card
  let T := (CubeSpec.intervalCubes (j + 1) I).filter (fun c =>
    Int.ModEq (p : ℤ) (CubeSpec.position c.1 c.2 u) (CubeSpec.position c.1 c.2 v))
  let H := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let Q := Finset.Icc (-(N : ℤ) / (p : ℤ)) ((N : ℤ) / (p : ℤ))
  let A := I.integers ×ˢ ((Fintype.piFinset fun _ : Fin j => H) ×ˢ Q)
  let f (c : ℤ × (Fin (j + 1) → ℤ)) := (c.1, (fun k => c.2 (i.succAbove k), c.2 i / (p : ℤ)))
  have hpz : 0 < (p : ℤ) := by exact_mod_cast hp
  have hpR : 0 < (p : ℝ) := Nat.cast_pos.mpr hp
  have hcastN : (N : ℤ) = ⌊I.v + I.length⌋ - ⌊I.v⌋ := by
    have hfloor : ⌊I.v⌋ ≤ ⌊I.v + I.length⌋ := by
      obtain ⟨n, hn⟩ := Finset.card_pos.mp hI
      simp only [ShortInterval.integers, Finset.mem_Ioc] at hn
      omega
    exact Int.card_Ioc_of_le _ _ hfloor
  have hbound (c : ℤ × (Fin (j + 1) → ℤ)) (hc : c ∈ T) :
      c.1 ∈ I.integers ∧ ∀ k, c.2 k ∈ H := by
    have hc' := Cube.mem_intervalCubes.mp (Finset.mem_filter.mp hc).1
    have hbase : c.1 ∈ I.integers := by simpa [CubeSpec.position] using hc' ∅
    refine ⟨hbase, fun k => ?_⟩
    have hi : c.1 + c.2 k ∈ I.integers := by simpa [CubeSpec.position] using hc' {k}
    simp only [ShortInterval.integers, Finset.mem_Ioc] at hbase hi
    simp only [H, Finset.mem_Icc, hcastN]
    omega
  have hinj : (T : Set _).InjOn f := by
    intro x hx y hy hxy
    have hbase : x.1 = y.1 := congrArg (Prod.fst : ℤ × ((Fin j → ℤ) × ℤ) → ℤ) hxy
    have hdiv : x.2 i / (p : ℤ) = y.2 i / (p : ℤ) := congrArg (fun c : ℤ × ((Fin j → ℤ) × ℤ) => c.2.2) hxy
    have hrest (k : Fin (j + 1)) (hk : k ≠ i) : x.2 k = y.2 k := by
      obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hk
      exact congrArg (fun c : ℤ × ((Fin j → ℤ) × ℤ) => c.2.1 t) hxy
    have hw : ∑ k ∈ u.erase i, x.2 k = ∑ k ∈ u.erase i, y.2 k :=
      Finset.sum_congr rfl fun k hk => hrest k (Finset.ne_of_mem_erase hk)
    have hv : ∑ k ∈ v, x.2 k = ∑ k ∈ v, y.2 k :=
      Finset.sum_congr rfl fun k hk => hrest k (fun h => hi' (h ▸ hk))
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    unfold CubeSpec.position at hx' hy'
    rw [hbase, hv, ← Finset.add_sum_erase u _ hi, hw] at hx'
    rw [← Finset.add_sum_erase u _ hi] at hy'
    have hmod := hx'.trans hy'.symm
    have hmod' : Int.ModEq (p : ℤ) (x.2 i) (y.2 i) := by
      exact Int.ModEq.add_right_cancel' _ (Int.ModEq.add_left_cancel' _ hmod)
    exact Prod.ext hbase (funext fun k => by
      by_cases hk : k = i
      · subst k
        exact Int.ext_ediv_modEq hdiv hmod'
      · exact hrest k hk)
  have hcard : T.card ≤ A.card := by
    refine Finset.card_le_card_of_injOn f (fun c hc => ?_) hinj
    obtain ⟨hbase, hh⟩ := hbound c hc
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (hh i)
    exact Finset.mem_product.mpr ⟨hbase, Finset.mem_product.mpr
      ⟨Fintype.mem_piFinset.mpr fun k => hh _, Finset.mem_Icc.mpr
        ⟨Int.ediv_le_ediv hpz hlo, Int.ediv_le_ediv hpz hhi⟩⟩⟩
  have hH : (H.card : ℝ) = 2 * N + 1 := by
    have h := Int.card_Icc_of_le (a := -(N : ℤ)) (b := N) (by omega)
    have h' : (H.card : ℝ) = (N : ℝ) + 1 - (-(N : ℝ)) := by exact_mod_cast h
    linarith
  have hQ : (Q.card : ℝ) ≤ 2 * N / (p : ℝ) + 2 := by
    have ha : -(N : ℤ) / (p : ℤ) ≤ (N : ℤ) / (p : ℤ) := Int.ediv_le_ediv hpz (by omega)
    have hc := Int.card_Icc_of_le (-(N : ℤ) / (p : ℤ)) ((N : ℤ) / (p : ℤ)) (by omega)
    have hc' : (Q.card : ℝ) = (((N : ℤ) / (p : ℤ) : ℤ) : ℝ) + 1 -
        (((-(N : ℤ)) / (p : ℤ) : ℤ) : ℝ) := by exact_mod_cast hc
    have hup : (((N : ℤ) / (p : ℤ) : ℤ) : ℝ) ≤ (N : ℝ) / (p : ℝ) := by
      rw [le_div_iff₀ hpR]
      exact_mod_cast (Int.ediv_mul_le (N : ℤ) hpz.ne')
    have hlow : -(N : ℝ) / (p : ℝ) - 1 ≤ (((-(N : ℤ)) / (p : ℤ) : ℤ) : ℝ) := by
      rw [sub_le_iff_le_add, div_le_iff₀ hpR]
      exact_mod_cast ((Int.ediv_lt_iff_lt_mul hpz).mp (lt_add_one _)).le
    rw [hc', mul_div_assoc]
    rw [neg_div] at hlow
    linarith
  change (T.card : ℝ) ≤ (N : ℝ) * (2 * N + 1) ^ j * (2 * N / (p : ℝ) + 2)
  calc
    _ ≤ (A.card : ℝ) := Nat.cast_le.mpr hcard
    _ = (N : ℝ) * ((H.card : ℝ) ^ j * (Q.card : ℝ)) := by
      simp only [A, Finset.card_product, Fintype.card_piFinset_const, Nat.cast_mul, Nat.cast_pow, N]
    _ ≤ _ := by
      rw [hH, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hQ (by positivity)

private theorem cube_collision_fraction {j : ℕ} (I : ShortInterval) (hI : 0 < I.integers.card)
    {u v : CubeVertex (j + 1)} (huv : u ≠ v) (p : ℕ) (hp : 0 < p) :
    let N := I.integers.card
    let C := CubeSpec.intervalCubes (j + 1) I
    let T := C.filter (fun c =>
      Int.ModEq (p : ℤ) (CubeSpec.position c.1 c.2 u) (CubeSpec.position c.1 c.2 v))
    (T.card : ℝ) / C.card ≤
      ((j + 2 : ℝ) ^ (j + 2) * (2 * (3 : ℝ) ^ j)) * ((p : ℝ)⁻¹ + (N : ℝ)⁻¹) := by
  classical
  dsimp only
  let N := I.integers.card
  let C := CubeSpec.intervalCubes (j + 1) I
  have hcount :
      (((C.filter fun c => Int.ModEq (p : ℤ) (CubeSpec.position c.1 c.2 u)
        (CubeSpec.position c.1 c.2 v)).card : ℕ) : ℝ) ≤
        (N : ℝ) * (2 * N + 1) ^ j * (2 * N / (p : ℝ) + 2) := by
    by_cases huv' : u ⊆ v
    · obtain ⟨i, hiv, hiu⟩ : ∃ i, i ∈ v ∧ i ∉ u := by
        simpa only [Finset.subset_iff, not_forall, not_imp, exists_prop] using
          (show ¬ v ⊆ u from fun h => huv (Finset.Subset.antisymm huv' h))
      simpa only [Int.modEq_comm (a := CubeSpec.position _ _ v)] using
        shift_card_bound I hI hiv hiu p hp
    · obtain ⟨i, hiu, hiv⟩ : ∃ i, i ∈ u ∧ i ∉ v := by
        simpa only [Finset.subset_iff, not_forall, not_imp, exists_prop] using huv'
      exact shift_card_bound I hI hiu hiv p hp
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr hI
  have hN1 : 1 ≤ (N : ℝ) := by exact_mod_cast hI
  have hpR : 0 < (p : ℝ) := Nat.cast_pos.mpr hp
  have hC : 0 < C.card := by
    have hlo := (Cube.intervalCube_count (j + 1) I hI).1
    by_contra! hz
    have hzero : C.card = 0 := by omega
    change N ^ (j + 2) ≤ (j + 2) ^ (j + 2) * C.card at hlo
    rw [hzero, mul_zero] at hlo
    exact (Nat.not_lt_of_ge hlo) (pow_pos hI _)
  have hCR : 0 < (C.card : ℝ) := Nat.cast_pos.mpr hC
  have hlo : (N : ℝ) ^ (j + 2) ≤ (j + 2 : ℝ) ^ (j + 2) * (C.card : ℝ) := by
    exact_mod_cast (Cube.intervalCube_count (j + 1) I hI).1
  apply (div_le_iff₀ hCR).mpr
  refine hcount.trans ?_
  calc
    _ ≤ (N : ℝ) * (3 * N) ^ j * (2 * N / (p : ℝ) + 2) := by
      gcongr
      linarith
    _ = (N : ℝ) ^ (j + 2) * (2 * (3 : ℝ) ^ j * ((p : ℝ)⁻¹ + (N : ℝ)⁻¹)) := by
      rw [mul_pow, pow_add]
      field_simp
    _ ≤ ((j + 2 : ℝ) ^ (j + 2) * (C.card : ℝ)) *
        (2 * (3 : ℝ) ^ j * ((p : ℝ)⁻¹ + (N : ℝ)⁻¹)) :=
      mul_le_mul_of_nonneg_right hlo (by positivity)
    _ = _ := by ring

private def crtCoefficient {α : Type*} (t : Finset α) (d : α → ℕ) (b : α → ℤ) : ℝ := by
  classical
  exact if CongruenceSpec.Compatible t d b then
    (∏ i ∈ t, (d i : ℝ)) / ((t.lcm d : ℕ) : ℝ) else 0

private theorem cube_crt_main_bound {j : ℕ} (I : ShortInterval) (hI : 0 < I.integers.card)
    (t : Finset (CubeVertex (j + 1))) (d : CubeVertex (j + 1) → ℕ)
    (hd : ∀ i ∈ t, 0 < d i) {R : ℝ} (hR : 0 < R)
    (hlarge : ∀ i ∈ t, ∀ p : ℕ, p.Prime → p ∣ d i → R ≤ (p : ℝ)) :
    let C := CubeSpec.intervalCubes (j + 1) I
    let M := (∏ i ∈ t, (d i : ℝ)) / ((t.lcm d : ℕ) : ℝ)
    |(∑ c ∈ C, crtCoefficient t d (CubeSpec.position c.1 c.2)) / (C.card : ℝ) - 1| ≤
      (((j + 2 : ℝ) ^ (j + 2) * (2 * (3 : ℝ) ^ j)) + 1) *
        (R⁻¹ + (I.integers.card : ℝ)⁻¹) * M := by
  classical
  dsimp only
  let C := CubeSpec.intervalCubes (j + 1) I
  let M : ℝ := (∏ i ∈ t, (d i : ℝ)) / ((t.lcm d : ℕ) : ℝ)
  let A : ℝ := (j + 2 : ℝ) ^ (j + 2) * (2 * (3 : ℝ) ^ j)
  let N := I.integers.card
  have hM : 0 ≤ M := by unfold M; positivity
  have hA : 0 ≤ A := by unfold A; positivity
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hI
  have hC : 0 < (C.card : ℝ) := by
    have h := (Cube.intervalCube_count (j + 1) I hI).1
    have hC' : 0 < C.card := by
      by_contra! hz
      have he : C.card = 0 := by omega
      change N ^ (j + 2) ≤ (j + 2) ^ (j + 2) * C.card at h
      rw [he, mul_zero] at h
      exact (Nat.not_lt_of_ge h) (pow_pos hI _)
    exact Nat.cast_pos.mpr hC'
  by_cases hc : (t : Set (CubeVertex (j + 1))).Pairwise (fun u v => (d u).Coprime (d v))
  · have hlcm := Finset.lcm_eq_prod hc
    have hM1 : M = 1 := by
      unfold M
      rw [hlcm, Nat.cast_prod, div_self]
      exact ne_of_gt (Finset.prod_pos fun i hi => Nat.cast_pos.mpr (hd i hi))
    change |(∑ c ∈ C, crtCoefficient t d (CubeSpec.position c.1 c.2)) / C.card - 1| ≤ _
    simp only [crtCoefficient, compatible_of_pairwise_coprime t d _ hc, ↓reduceIte, ← show
      M = (∏ i ∈ t, (d i : ℝ)) / ((t.lcm d : ℕ) : ℝ) from rfl, hM1, Finset.sum_const,
      nsmul_eq_mul, mul_one, div_self hC.ne', sub_self, abs_zero]
    positivity
  · unfold Set.Pairwise at hc
    push Not at hc
    obtain ⟨u, hu, v, hv, huv, hnc⟩ := hc
    obtain ⟨p, pp, hpu, hpv⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have hpR := hlarge u hu p pp hpu
    have hpM : (p : ℝ) ≤ M := common_prime_le_divisor_ratio hd hu hv huv hpu hpv
    let T := C.filter fun c =>
      CongruenceSpec.Compatible t d (fun ω => CubeSpec.position c.1 c.2 ω)
    let T' := C.filter fun c =>
      Int.ModEq (p : ℤ) (CubeSpec.position c.1 c.2 u) (CubeSpec.position c.1 c.2 v)
    have hsub : T ⊆ T' := by
      intro c h
      obtain ⟨hc, h'⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨hc, (h' u hu v hv).of_dvd
        (Int.natCast_dvd_natCast.mpr (Nat.dvd_gcd hpu hpv))⟩
    have hfrac : (T.card : ℝ) / C.card ≤ A * (R⁻¹ + (N : ℝ)⁻¹) :=
      ((div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) hC.le).trans
        (cube_collision_fraction I hI huv p pp.pos)).trans
        (mul_le_mul_of_nonneg_left (add_le_add_left (inv_anti₀ hR hpR) _) hA)
    have hunit : 1 ≤ R⁻¹ * M := by
      rw [← div_eq_inv_mul, le_div_iff₀ hR, one_mul]
      exact hpR.trans hpM
    unfold crtCoefficient
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_div_right_comm]
    change |(T.card : ℝ) / (C.card : ℝ) * M - 1| ≤ (A + 1) * (R⁻¹ + (N : ℝ)⁻¹) * M
    calc
      _ ≤ (T.card : ℝ) / C.card * M + 1 := by
        simpa only [sub_eq_add_neg, abs_neg, abs_one, abs_of_nonneg
          (mul_nonneg (by positivity : 0 ≤ (T.card : ℝ) / C.card) hM)] using
          abs_add_le ((T.card : ℝ) / C.card * M) (-1)
      _ ≤ A * (R⁻¹ + (N : ℝ)⁻¹) * M + R⁻¹ * M :=
        add_le_add (mul_le_mul_of_nonneg_right hfrac hM) hunit
      _ ≤ _ := by
        rw [add_mul, add_mul, one_mul]
        exact add_le_add_right (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (inv_nonneg.mpr hn.le)) hM) _

private def longAverage (J : ShortInterval) (f : ℤ → ℝ) : ℝ :=
  (∑ n ∈ J.integers, f n) / J.length

private theorem longAverage_sum {α : Type*} (J : ShortInterval) (t : Finset α)
    (f : α → ℤ → ℝ) :
    longAverage J (fun n => ∑ x ∈ t, f x n) = ∑ x ∈ t, longAverage J (f x) := by
  unfold longAverage
  rw [Finset.sum_comm, Finset.sum_div]

private theorem longAverage_mul (J : ShortInterval) (a : ℝ) (f : ℤ → ℝ) :
    longAverage J (fun n => a * f n) = a * longAverage J f := by
  simp only [longAverage, ← Finset.mul_sum, mul_div_assoc]

private theorem divisorMean_error {α : Type*} (t : Finset α) (d : α → ℕ)
    (b : α → ℤ) (J : ShortInterval) (hd : ∀ i ∈ t, 0 < d i) (hJ : 0 < J.length) :
    |longAverage J (CongruenceSpec.divisorWeight t d b) - crtCoefficient t d b| ≤
      (∏ i ∈ t, (d i : ℝ)) / J.length :=
  Congruences.divisorMean t d b J hd hJ

private theorem divisorWeight_eq_terms {α : Type*} (t : Finset α) (d : α → ℕ)
    (b : α → ℤ) (n : ℤ) (hn : ∀ i ∈ t, 0 < n + b i) :
    CongruenceSpec.divisorWeight t d b n = ∏ i ∈ t, divisorTerm (d i) (n + b i).toNat := by
  unfold CongruenceSpec.divisorWeight
  refine Finset.prod_congr rfl fun i hi => ?_
  simp only [divisorTerm, ← Int.natCast_dvd_natCast, Int.toNat_of_nonneg (hn i hi).le]

private theorem crtCoefficient_zero {α : Type*} (t : Finset α) (d : α → ℕ) :
    crtCoefficient t d (fun _ => 0) = (∏ i ∈ t, (d i : ℝ)) / ((t.lcm d : ℕ) : ℝ) := by
  classical
  unfold crtCoefficient
  exact ite_eq_left (fun _ _ _ _ => Int.ModEq.refl _)

private theorem prod_mixture_expansion {A α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset A) (μ : A → ℝ) (hμ : IsProbabilityWeight S μ) (t : Finset α)
    (f : α → A → ℝ) :
    (∏ i ∈ t, ∑ x ∈ S, μ x * f i x) =
      ∑ w ∈ Fintype.piFinset (fun _ : α => S), (∏ i, μ (w i)) * (∏ i ∈ t, f i (w i)) := by
  classical
  let g := fun i x => if i ∈ t then f i x else 1
  have ht : Finset.univ.filter (· ∈ t) = t := by ext; simp
  calc
    _ = ∏ i, ∑ x ∈ S, μ x * g i x := by
      conv_lhs => rw [← ht, Finset.prod_filter]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ t <;> simp [g, hi, hμ.2]
    _ = ∑ w ∈ Fintype.piFinset (fun _ : α => S), ∏ i, μ (w i) * g i (w i) :=
      Finset.prod_univ_sum _ _
    _ = _ := by
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.prod_mul_distrib]
      congr 1
      rw [← ht, Finset.prod_filter]

private theorem mixture_shift_average {A α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset A) (μ : A → ℝ) (hμ : IsProbabilityWeight S μ) (d : A → ℕ)
    {W : ℕ → ℝ} (hW : ∀ n, W n = ∑ x ∈ S, μ x * divisorTerm (d x) n)
    (t : Finset α) (b : α → ℤ) (J : ShortInterval)
    (hb : ∀ n ∈ J.integers, ∀ i ∈ t, 0 < n + b i) :
    longAverage J (fun n => ∏ i ∈ t, W (n + b i).toNat) =
      ∑ w ∈ Fintype.piFinset (fun _ : α => S), (∏ i, μ (w i)) *
        longAverage J (CongruenceSpec.divisorWeight t (d ∘ w) b) := by
  classical
  calc
    _ = longAverage J (fun n =>
        ∑ w ∈ Fintype.piFinset (fun _ : α => S), (∏ i, μ (w i)) *
          CongruenceSpec.divisorWeight t (d ∘ w) b n) := by
      unfold longAverage
      congr 1
      refine Finset.sum_congr rfl fun n hn => ?_
      simp_rw [hW, divisorWeight_eq_terms t _ _ _ (hb n hn)]
      exact prod_mixture_expansion S μ hμ t (fun i x => divisorTerm (d x) (n + b i).toNat)
    _ = _ := by rw [longAverage_sum]; simp only [longAverage_mul]

private theorem probability_average_error {A : Type*} (T : Finset A) (μ : A → ℝ)
    (hμ : IsProbabilityWeight T μ) (f g : A → ℝ) (E : ℝ)
    (h : ∀ x ∈ T, |f x - g x| ≤ E) :
    |(∑ x ∈ T, μ x * f x) - ∑ x ∈ T, μ x * g x| ≤ E := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ x ∈ T, |μ x * f x - μ x * g x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ T, μ x * E := by
      refine Finset.sum_le_sum fun x hx => ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg (hμ.1 x hx)]
      exact mul_le_mul_of_nonneg_left (h x hx) (hμ.1 x hx)
    _ = _ := by rw [← Finset.sum_mul, hμ.2, one_mul]

private theorem mixture_shift_crt_error {A α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset A) (μ : A → ℝ) (hμ : IsProbabilityWeight S μ) (d : A → ℕ)
    {W : ℕ → ℝ} (hW : ∀ n, W n = ∑ x ∈ S, μ x * divisorTerm (d x) n)
    (t : Finset α) (b : α → ℤ) (J : ShortInterval) (hJ : 0 < J.length)
    (hb : ∀ n ∈ J.integers, ∀ i ∈ t, 0 < n + b i)
    {M : ℝ} (hd : ∀ x ∈ S, 0 < d x ∧ (d x : ℝ) ≤ M) :
    |longAverage J (fun n => ∏ i ∈ t, W (n + b i).toNat) -
      ∑ w ∈ Fintype.piFinset (fun _ : α => S), (∏ i, μ (w i)) *
        crtCoefficient t (d ∘ w) b| ≤ M ^ t.card / J.length := by
  classical
  rw [mixture_shift_average S μ hμ d hW t b J hb]
  apply probability_average_error
  · refine ⟨fun w hw => Finset.prod_nonneg fun i _ =>
      hμ.1 _ (Fintype.mem_piFinset.mp hw i), ?_⟩
    rw [← Finset.prod_univ_sum]
    simp [hμ.2]
  · intro w hw
    exact (divisorMean_error t (d ∘ w) b J (fun i _ => (hd _ (Fintype.mem_piFinset.mp hw i)).1)
      hJ).trans (div_le_div_of_nonneg_right
        (by
          rw [← Finset.prod_const]
          exact Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ =>
            (hd _ (Fintype.mem_piFinset.mp hw i)).2)) hJ.le)

private def uniformAverage {α : Type*} (T : Finset α) (f : α → ℝ) : ℝ :=
  (∑ i ∈ T, f i) / T.card

private theorem uniformAverage_pure {α : Type*} {T : Finset α} (hT : 0 < T.card) (c : ℝ) :
    uniformAverage T (fun _ => c) = c := by
  have ht : (T.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hT).ne'
  simp only [uniformAverage, Finset.sum_const, nsmul_eq_mul]
  field_simp

private theorem uniformAverage_sum {α β : Type*} (T : Finset α) (S : Finset β) (f : α → β → ℝ) :
    uniformAverage T (fun i => ∑ j ∈ S, f i j) = ∑ j ∈ S, uniformAverage T (fun i => f i j) := by
  unfold uniformAverage
  rw [Finset.sum_comm, Finset.sum_div]

private theorem uniformAverage_mul {α : Type*} (T : Finset α) (a : ℝ) (f : α → ℝ) :
    uniformAverage T (fun i => a * f i) = a * uniformAverage T f := by
  simp only [uniformAverage, ← Finset.mul_sum, mul_div_assoc]

private theorem uniformAverage_error {α : Type*} (T : Finset α) (hT : 0 < T.card)
    (f g : α → ℝ) (E : ℝ) (h : ∀ i ∈ T, |f i - g i| ≤ E) :
    |uniformAverage T f - uniformAverage T g| ≤ E := by
  have hT' : 0 < (T.card : ℝ) := Nat.cast_pos.mpr hT
  unfold uniformAverage
  rw [← sub_div, abs_div, abs_of_pos hT', ← Finset.sum_sub_distrib]
  calc
    _ ≤ (∑ i ∈ T, |f i - g i|) / T.card :=
      div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hT'.le
    _ ≤ uniformAverage T (fun _ => E) := div_le_div_of_nonneg_right (Finset.sum_le_sum h) hT'.le
    _ = _ := uniformAverage_pure hT E

private theorem cube_count_pos {j : ℕ} {I : ShortInterval} (hI : 0 < I.integers.card) :
    0 < (CubeSpec.intervalCubes j I).card := by
  have h := (Cube.intervalCube_count j I hI).1
  by_contra! hz
  rw [Nat.eq_zero_of_le_zero hz, mul_zero] at h
  exact (Nat.not_lt_of_ge h) (pow_pos hI _)

private theorem cube_mixture_correlation {j : ℕ} (I J : ShortInterval)
    (hI : 0 < I.integers.card) (hJ : 0 < J.length)
    (hleft : -1 ≤ I.v) (hleft' : 0 ≤ J.v)
    (t : Finset (CubeVertex (j + 1))) {S : Finset ℕ} {W : ℕ → ℝ}
    {M R : ℝ} (hW : DivisorMixture S M W) (hR : 0 < R)
    (hlarge : ∀ p ∈ S, R ≤ (p : ℝ)) :
    let C := CubeSpec.intervalCubes (j + 1) I
    let A := (j + 2 : ℝ) ^ (j + 2) * (2 * (3 : ℝ) ^ j) + 1
    let ε := M ^ t.card / J.length
    |uniformAverage C (fun c => longAverage J
        (fun n => ∏ ω ∈ t, W (n + CubeSpec.position c.1 c.2 ω).toNat)) - 1| ≤
      ε + A * (R⁻¹ + (I.integers.card : ℝ)⁻¹) *
        (longAverage J (fun n => W n.toNat ^ t.card) + ε) := by
  classical
  dsimp only
  obtain ⟨A, T, μ, d, hμ, hd, hW⟩ := hW
  let C := CubeSpec.intervalCubes (j + 1) I
  let err := M ^ t.card / J.length
  let cost := ((j + 2 : ℝ) ^ (j + 2) * (2 * (3 : ℝ) ^ j) + 1) *
    (R⁻¹ + (I.integers.card : ℝ)⁻¹)
  let F := Fintype.piFinset fun _ : CubeVertex (j + 1) => T
  let ν := fun w : CubeVertex (j + 1) → A => ∏ i, μ (w i)
  let coeff := fun b => ∑ w ∈ F, ν w * crtCoefficient t (d ∘ w) b
  let shift := fun (b : CubeVertex (j + 1) → ℤ) => longAverage J (fun n => ∏ i ∈ t, W (n + b i).toNat)
  let offsets := fun c : ℤ × (Fin (j + 1) → ℤ) => CubeSpec.position c.1 c.2
  have hC : 0 < C.card := cube_count_pos hI
  have hcost : 0 ≤ cost := by unfold cost; positivity
  have hprob : IsProbabilityWeight F ν := by
    refine ⟨fun w hw => Finset.prod_nonneg fun i _ => hμ.1 _ (Fintype.mem_piFinset.mp hw i), ?_⟩
    dsimp [F, ν]
    rw [← Finset.prod_univ_sum]
    simp [hμ.2]
  have hN (n : ℤ) (hn : n ∈ J.integers) : 0 < n := by
    exact_mod_cast hleft'.trans_lt ((mem_integers J n).mp hn).1
  have hshift : ∀ c ∈ C, |shift (offsets c) - coeff (offsets c)| ≤ err := by
    intro c hc
    refine mixture_shift_crt_error T μ hμ d hW t _ J hJ (fun n hn i _ => ?_) (fun x hx => ⟨(hd x hx).1, (hd x hx).2.1⟩)
    have hq : offsets c i ∈ I.integers := Cube.mem_intervalCubes.mp hc i
    have hq' : (-1 : ℤ) < offsets c i := by
      exact_mod_cast hleft.trans_lt ((mem_integers I (offsets c i)).mp hq).1
    have hn' := hN n hn
    omega
  have hunshift : coeff (fun _ => 0) ≤ longAverage J (fun n => W n.toNat ^ t.card) + err := by
    have h := (abs_le.mp (mixture_shift_crt_error T μ hμ d hW t (fun _ => 0) J hJ
      (fun n hn _ _ => by simpa only [add_zero] using hN n hn) (fun x hx => ⟨(hd x hx).1, (hd x hx).2.1⟩))).1
    simp only [add_zero, Finset.prod_const] at h
    change -err ≤ longAverage J (fun n => W n.toNat ^ t.card) - coeff (fun _ => 0) at h
    linarith
  have hmain : |uniformAverage C (fun c => coeff (offsets c)) - 1| ≤ cost * coeff (fun _ => 0) := by
    dsimp only [coeff]
    rw [uniformAverage_sum, ← hprob.2, ← Finset.sum_sub_distrib]
    simp only [uniformAverage_mul]
    simp_rw [show ∀ x y : ℝ, x * y - x = x * (y - 1) by intros; ring]
    calc
      _ ≤ ∑ w ∈ F, |ν w * (uniformAverage C (fun c => crtCoefficient t (d ∘ w) (offsets c)) - 1)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ w ∈ F, ν w * (cost * crtCoefficient t (d ∘ w) (fun _ => 0)) := by
        refine Finset.sum_le_sum fun w hw => ?_
        rw [abs_mul, abs_of_nonneg (hprob.1 w hw), crtCoefficient_zero]
        apply mul_le_mul_of_nonneg_left _ (hprob.1 w hw)
        exact cube_crt_main_bound I hI t (d ∘ w)
          (fun i _ => (hd _ (Fintype.mem_piFinset.mp hw i)).1) hR
          (fun i _ p hp hpd => hlarge p ((hd _ (Fintype.mem_piFinset.mp hw i)).2.2 p hp hpd))
      _ = cost * (∑ w ∈ F, ν w * crtCoefficient t (d ∘ w) (fun _ => 0)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
  have herr := uniformAverage_error C hC _ _ err hshift
  change |uniformAverage C (fun c => shift (offsets c)) - 1| ≤
    err + cost * (longAverage J (fun n => W n.toNat ^ t.card) + err)
  exact (abs_sub_le _ (uniformAverage C (fun c => coeff (offsets c))) _).trans
    (add_le_add herr (hmain.trans (mul_le_mul_of_nonneg_left hunshift hcost)))

private theorem centeredGowers_eq_average {j : ℕ} (hj : 0 < j) (I : ShortInterval)
    (W : ℕ → ℝ) :
    centeredGowers W j I.v I.length =
      uniformAverage (CubeSpec.intervalCubes j I) (fun c =>
        ∏ ω : CubeVertex j, (intervalWeight W (CubeSpec.position c.1 c.2 ω) - 1)) := by
  classical
  let f : ℤ → ℂ := fun n => ((intervalWeight W n - 1 : ℝ) : ℂ)
  obtain ⟨_, hpos⟩ := Box.intervalCube_nonneg (j := j) I f hj
  have hpow : (2 : ℝ) ^ j ≠ 0 := by positivity
  unfold centeredGowers CubeSpec.intervalGowers
  change ((CubeSpec.intervalCubeMean (j := j) I (fun _ => f)).re ^ ((2 ^ j : ℝ)⁻¹)) ^
    (2 ^ j : ℕ) = _
  rw [← Real.rpow_natCast, ← Real.rpow_mul hpos, Nat.cast_pow, Nat.cast_ofNat,
    inv_mul_cancel₀ hpow, Real.rpow_one]
  have hprod (x : ℤ) (h : Fin j → ℤ) :
      CubeSpec.cornerProduct (fun _ => f) x h =
        ((∏ ω : CubeVertex j, (intervalWeight W (CubeSpec.position x h ω) - 1) : ℝ) : ℂ) := by
    simp only [CubeSpec.cornerProduct, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun ω _ => ?_
    simp [CubeSpec.conjugateAt, f, conjugate]
  simp only [CubeSpec.intervalCubeMean, finiteAverage, Finset.expect_eq_sum_div_card, hprod]
  unfold uniformAverage
  norm_cast

private theorem centeredGowers_nonneg (W : ℕ → ℝ) {j : ℕ} (hj : 0 < j) (x ell : ℝ) :
    0 ≤ centeredGowers W j x ell := by
  unfold centeredGowers CubeSpec.intervalGowers
  exact pow_nonneg (Real.rpow_nonneg
    (Box.intervalCube_nonneg ⟨x, ell⟩ _ hj).2 _) _

private theorem cube_signs_sum {α : Type*} [DecidableEq α] (t : Finset α) (ht : t.Nonempty) :
    (∑ q ∈ t.powerset, (-1 : ℝ) ^ (t \ q).card) = 0 := by
  have h0 : (∏ _ ∈ t, ((1 : ℝ) + -1)) = 0 := by
    obtain ⟨x, hx⟩ := ht
    exact Finset.prod_eq_zero hx (by norm_num)
  rw [Finset.prod_add] at h0
  simpa only [Finset.prod_const_one, Finset.prod_const, one_mul] using h0

private theorem centered_product_expansion {α : Type*} [DecidableEq α] (t : Finset α)
    (f : α → ℝ) :
    (∏ i ∈ t, (f i - 1)) =
      ∑ q ∈ t.powerset, ((-1 : ℝ) ^ (t \ q).card) * (∏ i ∈ q, f i) := by
  simp only [sub_eq_add_neg]
  rw [Finset.prod_add]
  simp only [Finset.prod_const, mul_comm]

private theorem centeredGowers_eq_of_integers {j : ℕ} {I I' : ShortInterval}
    (h : I.integers = I'.integers) (W : ℕ → ℝ) :
    centeredGowers W j I.v I.length = centeredGowers W j I'.v I'.length := by
  have hC : CubeSpec.intervalCubes j I = CubeSpec.intervalCubes j I' := by
    ext c
    obtain ⟨x, h'⟩ := c
    rw [Cube.mem_intervalCubes, Cube.mem_intervalCubes, h]
  simp only [centeredGowers, CubeSpec.intervalGowers, CubeSpec.intervalCubeMean, hC]

private theorem centered_on_shifted_interval {j : ℕ} (hj : 0 < j) (I : ShortInterval)
    (hleft : -1 ≤ I.v) (W : ℕ → ℝ) (n : ℤ) (hn : 0 < n) :
    centeredGowers W j (I.v + n) I.length =
      uniformAverage (CubeSpec.intervalCubes j I) (fun c =>
        ∏ ω : CubeVertex j, (W (n + CubeSpec.position c.1 c.2 ω).toNat - 1)) := by
  classical
  let I' : ShortInterval := ⟨I.v + n, I.length⟩
  let T := CubeSpec.intervalCubes j I
  let T' := CubeSpec.intervalCubes j I'
  let e : (ℤ × (Fin j → ℤ)) ≃ (ℤ × (Fin j → ℤ)) :=
    Equiv.prodCongr (Equiv.addLeft n) (Equiv.refl _)
  have hmem (c : ℤ × (Fin j → ℤ)) : c ∈ T ↔ e c ∈ T' := by
    obtain ⟨x, h⟩ := c
    have eqPos (ω : CubeVertex j) :
        CubeSpec.position (n + x) h ω = n + CubeSpec.position x h ω := by
      simp only [CubeSpec.position, add_assoc]
    change (x, h) ∈ CubeSpec.intervalCubes j I ↔ (n + x, h) ∈ CubeSpec.intervalCubes j I'
    rw [Cube.mem_intervalCubes, Cube.mem_intervalCubes]
    simp only [eqPos]
    constructor <;> intro h' ω <;> have h'' := (mem_integers _ _).mp (h' ω) <;>
      apply (mem_integers _ _).mpr <;>
      simp only [ShortInterval.points, I', Set.mem_Ioc, Int.cast_add] at h'' ⊢ <;>
      constructor <;> linarith [h''.1, h''.2]
  have hmap : T.map e.toEmbedding = T' := by
    ext c
    rw [Finset.mem_map]
    exact ⟨fun ⟨a, ha, he⟩ => he ▸ (hmem a).mp ha,
      fun hc => ⟨e.symm c, (hmem _).mpr (by simpa using hc), e.apply_symm_apply c⟩⟩
  change centeredGowers W j I'.v I'.length = _
  rw [centeredGowers_eq_average hj I' W]
  change uniformAverage T' _ = uniformAverage T _
  unfold uniformAverage
  rw [← hmap, Finset.card_map, Finset.sum_map]
  congr 1
  refine Finset.sum_congr rfl fun c hc => Finset.prod_congr rfl fun ω _ => ?_
  have hz := (mem_integers I _).mp (Cube.mem_intervalCubes.mp hc ω)
  have hge : (-1 : ℤ) < CubeSpec.position c.1 c.2 ω := by exact_mod_cast hleft.trans_lt hz.1
  have hpos : 0 < n + CubeSpec.position c.1 c.2 ω := by omega
  change intervalWeight W (CubeSpec.position (n + c.1) c.2 ω) - 1 = _
  rw [show CubeSpec.position (n + c.1) c.2 ω = n + CubeSpec.position c.1 c.2 ω by
    simp [CubeSpec.position, add_assoc], intervalWeight, ite_eq_left hpos]


private theorem centered_discrete_mean_le {j : ℕ} (I J : ShortInterval)
    (hI : 0 < I.integers.card) (hJ : 0 < J.length)
    (hleft : -1 ≤ I.v) (hleft' : 0 ≤ J.v)
    {S : Finset ℕ} {W : ℕ → ℝ} {M R E B : ℝ} (hW : DivisorMixture S M W) (hR : 0 < R)
    (hlarge : ∀ p ∈ S, R ≤ (p : ℝ))
    (herr : ∀ m ≤ Fintype.card (CubeVertex (j + 1)), M ^ m / J.length ≤ E)
    (hmom : ∀ m ≤ Fintype.card (CubeVertex (j + 1)),
      longAverage J (fun n => W n.toNat ^ m) ≤ B) :
    |longAverage J (fun n => centeredGowers W (j + 1) (I.v + n) I.length)| ≤
      ((Finset.univ : Finset (CubeVertex (j + 1))).powerset.card : ℝ) *
      (E + ((j + 2 : ℝ) ^ (j + 2) * (2 * (3 : ℝ) ^ j) + 1) *
        (R⁻¹ + (I.integers.card : ℝ)⁻¹) * (B + E)) := by
  classical
  let T : Finset (CubeVertex (j + 1)) := Finset.univ
  let C := CubeSpec.intervalCubes (j + 1) I
  let k := ((j + 2 : ℝ) ^ (j + 2) * (2 * (3 : ℝ) ^ j) + 1) *
        (R⁻¹ + (I.integers.card : ℝ)⁻¹)
  have hk : 0 ≤ k := by unfold k; positivity
  have hC := cube_count_pos hI (j := j + 1)
  have hN (n : ℤ) (hn : n ∈ J.integers) : 0 < n := by
    exact_mod_cast hleft'.trans_lt ((mem_integers J n).mp hn).1
  have heq : longAverage J (fun n => centeredGowers W (j + 1) (I.v + n) I.length) =
      ∑ q ∈ T.powerset, (-1 : ℝ) ^ (T \ q).card *
        (uniformAverage C (fun c => longAverage J
          (fun n => ∏ ω ∈ q, W (n + CubeSpec.position c.1 c.2 ω).toNat)) - 1) := by
    have h1 : longAverage J (fun n => centeredGowers W (j + 1) (I.v + n) I.length) =
      longAverage J (fun n => uniformAverage C (fun c =>
        ∏ ω ∈ T, (W (n + CubeSpec.position c.1 c.2 ω).toNat - 1))) := by
      unfold longAverage
      congr 1
      exact Finset.sum_congr rfl fun n hn => centered_on_shifted_interval (by omega) I hleft W n (hN n hn)
    rw [h1]
    clear h1
    have hprod : T.Nonempty := ⟨∅, Finset.mem_univ _⟩
    simp_rw [centered_product_expansion T, uniformAverage_sum,
      uniformAverage_mul, longAverage_sum, longAverage_mul]
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, cube_signs_sum T hprod, sub_zero]
    refine Finset.sum_congr rfl fun q _ => congrArg _ ?_
    unfold longAverage uniformAverage
    simp only [← Finset.sum_div, div_div]
    rw [Finset.sum_comm, mul_comm (C.card : ℝ)]
  rw [heq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ q ∈ T.powerset, (E + k * (B + E)) := by
      refine Finset.sum_le_sum fun q hq => ?_
      have hcard : q.card ≤ Fintype.card (CubeVertex (j + 1)) := Finset.card_le_univ q
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact (cube_mixture_correlation I J hI hJ hleft hleft' q hW hR hlarge).trans
        (add_le_add (herr _ hcard) (mul_le_mul_of_nonneg_left
          (add_le_add (hmom _ hcard) (herr _ hcard)) hk))
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, T, k]

private def locationHull (J : ShortInterval) : ShortInterval :=
  ⟨(⌊J.v⌋ : ℤ), ((⌊J.v + J.length⌋ - ⌊J.v⌋ + 1 : ℤ) : ℝ)⟩

private theorem locationHull_integers (J : ShortInterval) :
    (locationHull J).integers = Finset.Ioc ⌊J.v⌋ (⌊J.v + J.length⌋ + 1) := by
  unfold locationHull ShortInterval.integers
  rw [Int.floor_intCast, ← Int.cast_add, Int.floor_intCast]
  congr 1
  omega

private theorem locationHull_bounds (J : ShortInterval) :
    J.length ≤ (locationHull J).length ∧ (locationHull J).length ≤ J.length + 2 := by
  simp only [locationHull, Int.cast_add, Int.cast_sub, Int.cast_one]
  constructor <;> linarith [Int.floor_le J.v, Int.lt_floor_add_one J.v,
    Int.floor_le (J.v + J.length), Int.lt_floor_add_one (J.v + J.length)]

private theorem locationHull_isLong {ι : Type*} {l : Filter ι} {X : ι → ℝ}
    {J : ι → ShortInterval} (hX : Tendsto X l atTop) (hJ : IsLongInterval l X J) :
    IsLongInterval l X (fun i => locationHull (J i)) := by
  obtain ⟨K, hK, hbound⟩ := hJ.1
  constructor
  · refine ⟨K + 1, by positivity, ?_⟩
    filter_upwards [hbound, hX.eventually_ge_atTop 2,
      (Real.tendsto_log_atTop.comp hX).eventually_ge_atTop 2] with i hi hx hL
    change 2 ≤ L (X i) at hL
    have hP : 0 < X i := by linarith
    have hLp : 0 < L (X i) := by linarith
    have h₁ : (J i).length ≤ (locationHull (J i)).length := (locationHull_bounds _).1
    have h₂ := (locationHull_bounds (J i)).2
    refine ⟨(Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans
      (hi.1.trans (div_le_div_of_nonneg_right h₁ hP.le)), ?_⟩
    calc
      _ ≤ ((J i).length + 2) / X i := div_le_div_of_nonneg_right h₂ hP.le
      _ ≤ L (X i) ^ K + 1 := by
        rw [add_div]
        exact add_le_add hi.2 ((div_le_iff₀ hP).mpr (by simpa using hx))
      _ ≤ L (X i) ^ (K + 1) := by
        rw [Real.rpow_add hLp, Real.rpow_one]
        have hp := Real.one_le_rpow (by linarith : 1 ≤ L (X i)) hK
        have hdouble := mul_le_mul_of_nonneg_left hL (show 0 ≤ L (X i) ^ K by positivity)
        linarith
  · exact hJ.2.mono fun i hi => by
      change 0 ≤ (((⌊(J i).v⌋ : ℤ) : ℝ))
      exact_mod_cast Int.floor_nonneg.mpr hi

open MeasureTheory

private theorem centeredGowers_measurable (W : ℕ → ℝ) (j : ℕ) (ell : ℝ) :
    Measurable (fun x => centeredGowers W j x ell) := by
  let f : ℤ × ℤ → ℝ := fun p => centeredGowers W j p.1 (p.2 - p.1)
  have h : Measurable (fun x : ℝ => (⌊x⌋, ⌊x + ell⌋)) :=
    Int.measurable_floor.prodMk (Int.measurable_floor.comp (measurable_id.add_const ell))
  convert (Measurable.of_discrete (f := f)).comp h using 1
  funext x
  apply centeredGowers_eq_of_integers (j := j) (I := ⟨x, ell⟩)
    (I' := ⟨(⌊x⌋ : ℤ), (⌊x + ell⌋ : ℤ) - (⌊x⌋ : ℤ)⟩) (W := W)
  simp [ShortInterval.integers, ← Int.cast_sub, ← Int.cast_add]

private theorem centeredGowers_floor_cases (W : ℕ → ℝ) (j : ℕ) (x ell : ℝ) :
    centeredGowers W j x ell = centeredGowers W j (⌊x⌋ : ℤ) (⌊ell⌋ : ℤ) ∨
    centeredGowers W j x ell = centeredGowers W j (⌊x⌋ : ℤ) ((⌊ell⌋ : ℤ) + 1 : ℤ) := by
  have hlo := Int.le_floor_add x ell
  have hhi := Int.le_floor_add_floor x ell
  have h : ⌊x + ell⌋ = ⌊x⌋ + ⌊ell⌋ ∨ ⌊x + ell⌋ = ⌊x⌋ + (⌊ell⌋ + 1) := by omega
  rcases h with h | h
  · left
    apply centeredGowers_eq_of_integers (I := ⟨x, ell⟩)
      (I' := ⟨(⌊x⌋ : ℤ), (⌊ell⌋ : ℤ)⟩) (W := W)
    simp [ShortInterval.integers, h, ← Int.cast_add]
  · right
    apply centeredGowers_eq_of_integers (I := ⟨x, ell⟩)
      (I' := ⟨(⌊x⌋ : ℤ), ((⌊ell⌋ : ℤ) + 1 : ℤ)⟩) (W := W)
    simp [ShortInterval.integers, h, ← Int.cast_add]

private theorem gowersLocationMean_le_discrete (W : ℕ → ℝ) {j : ℕ} (hj : 0 < j)
    (J : ShortInterval) (ell : ℝ) (hJ : 0 < J.length) :
    gowersLocationMean J ell W j ≤ ((locationHull J).length / J.length) *
      (longAverage (locationHull J) (fun n => centeredGowers W j (-1 + (n : ℝ)) (⌊ell⌋ : ℤ)) +
      longAverage (locationHull J) (fun n => centeredGowers W j (-1 + (n : ℝ)) ((⌊ell⌋ : ℤ) + 1 : ℤ))) := by
  classical
  let K := Set.Ioc J.v (J.v + J.length)
  let T := (locationHull J).integers
  let A := fun n : ℤ => centeredGowers W j (-1 + (n : ℝ)) (⌊ell⌋ : ℤ) +
    centeredGowers W j (-1 + (n : ℝ)) ((⌊ell⌋ : ℤ) + 1 : ℤ)
  let cell := fun n : ℤ => Set.Ico ((n : ℝ) - 1) (n : ℝ)
  let F := fun n => (cell n).indicator (fun _ => A n)
  let G := fun x => ∑ n ∈ T, F n x
  have hA n : 0 ≤ A n := add_nonneg (centeredGowers_nonneg W hj _ _) (centeredGowers_nonneg W hj _ _)
  have hF n x : 0 ≤ F n x := Set.indicator_nonneg (fun _ _ => hA n) _
  have hdom (x : ℝ) (hx : x ∈ K) : centeredGowers W j x ell ≤ G x := by
    let n := ⌊x⌋ + 1
    have hn : n ∈ T := by
      rw [show T = (locationHull J).integers by rfl, locationHull_integers, Finset.mem_Ioc]
      exact ⟨by dsimp [n]; have := Int.floor_mono hx.1.le; omega,
        add_le_add_left (Int.floor_mono hx.2) _⟩
    have hcell : x ∈ cell n := by
      change (n : ℝ) - 1 ≤ x ∧ x < (n : ℝ)
      simpa [n] using And.intro (Int.floor_le x) (Int.lt_floor_add_one x)
    have heq : -1 + (n : ℝ) = (⌊x⌋ : ℤ) := by simp [n]
    calc
      _ ≤ A n := by
        unfold A
        rw [heq]
        rcases centeredGowers_floor_cases W j x ell with he | he
        · rw [he]; exact le_add_of_nonneg_right (centeredGowers_nonneg W hj _ _)
        · rw [he]; exact le_add_of_nonneg_left (centeredGowers_nonneg W hj _ _)
      _ = F n x := by
        change A n = Set.indicator (cell n) (fun _ => A n) x
        rw [Set.indicator_of_mem hcell]
      _ ≤ G x := Finset.single_le_sum (fun k _ => hF k x) hn
  have hFi n : Integrable (F n) (volume : Measure ℝ) := by
    rw [show F n = (cell n).indicator (fun _ => A n) by rfl, integrable_indicator_iff measurableSet_Ico]
    exact integrableOn_const (by simp [Real.volume_Ico])
  have hGi : Integrable G (volume : Measure ℝ) :=
    integrable_finsetSum T (fun n _ => hFi n)
  have hdom' : ∀ᵐ x ∂(volume.restrict K), centeredGowers W j x ell ≤ G x :=
    (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall hdom)
  have hi : IntegrableOn (fun x => centeredGowers W j x ell) K volume :=
    (hGi.integrableOn : IntegrableOn G K volume).mono'
      (centeredGowers_measurable W j ell).aestronglyMeasurable <|
      hdom'.mono fun x h => (Real.norm_of_nonneg (centeredGowers_nonneg W hj _ _)).symm ▸ h
  have hGi_nonneg : 0 ≤ᵐ[(volume : Measure ℝ)] G :=
    Eventually.of_forall fun x => Finset.sum_nonneg fun n _ => hF n x
  have hsum :
      (∫ x in J.v..(J.v + J.length), centeredGowers W j x ell) ≤ ∑ n ∈ T, A n := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    calc
      _ ≤ ∫ x in K, G x := integral_mono_ae hi hGi.integrableOn hdom'
      _ ≤ ∫ x, G x := integral_mono_measure Measure.restrict_le_self hGi_nonneg hGi
      _ = _ := by
        rw [integral_finsetSum T (fun n _ => hFi n)]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [show F n = (cell n).indicator (fun _ => A n) by rfl, integral_indicator_const _ measurableSet_Ico,
          Real.volume_real_Ico_of_le (by show (n : ℝ) - 1 ≤ n; linarith), show (n : ℝ) - (n - 1) = 1 by ring,
          one_smul]
  unfold gowersLocationMean
  refine (div_le_div_of_nonneg_right hsum hJ.le).trans_eq ?_
  unfold longAverage A T
  rw [Finset.sum_add_distrib]
  have hlen := hJ.trans_le (locationHull_bounds J).1
  field_simp

private theorem longAverage_pow_eq_moment (J : ShortInterval) (hleft : 0 ≤ J.v)
    (W : ℕ → ℝ) (m : ℕ) :
    longAverage J (fun n => W n.toNat ^ m) = weightMoment J W m := by
  unfold longAverage weightMoment
  congr 1
  refine Finset.sum_congr rfl fun n hn => ?_
  have hpos : 0 < n := by exact_mod_cast hleft.trans_lt ((mem_integers J n).mp hn).1
  rw [intervalWeight, ite_eq_left hpos]

private theorem long_length_eventually_ge_two {ι : Type*} {l : Filter ι} {X : ι → ℝ}
    {J : ι → ShortInterval} (hX : Tendsto X l atTop) (hJ : IsLongInterval l X J) :
    ∀ᶠ i in l, 2 ≤ (J i).length := by
  filter_upwards [log_rpow_div_length_eventually_le hX hJ.1 0 (by norm_num : (0 : ℝ) < 1 / 2),
    hX.eventually_ge_atTop 4] with i hi hxi
  have hx : 0 < X i := by linarith
  have he : (1 : ℝ) / (J i).length ≤ (2 : ℝ)⁻¹ := by
    have h := hi.2
    rw [Real.rpow_zero, show (-1 + 1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg hx.le] at h
    refine h.trans (inv_anti₀ (by norm_num) ?_)
    have hp := Real.rpow_le_rpow (show (0 : ℝ) ≤ 4 by norm_num) hxi
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at hp
  exact inv_le_inv₀ hi.1 (by norm_num) |>.mp (by simpa only [one_div] using he)

private theorem interval_integer_length {N : ℤ} (hN : 0 ≤ N) :
    (((⟨-1, (N : ℝ)⟩ : ShortInterval).integers.card : ℕ) : ℤ) = N := by
  have h := Int.card_Ioc_of_le (-1 : ℤ) (N - 1) (by omega)
  have he : (-1 : ℝ) + (N : ℝ) = ((-1 + N : ℤ) : ℝ) := by push_cast; ring
  have hl : ⌊(-1 : ℝ)⌋ = -1 := by norm_num
  change ((Finset.Ioc ⌊(-1 : ℝ)⌋ ⌊(-1 : ℝ) + (N : ℝ)⌋).card : ℤ) = N
  rw [hl, he, Int.floor_intCast, show -1 + N = N - 1 by omega, h]
  omega

private theorem local_subproduct_bound (hm : PrimeEstimatesSpec.reciprocalMertensStatement)
    {ι : Type*} {l : Filter ι} {X P : ι → ℝ} {ν : ι → ℕ → ℝ}
    {a b B : ℝ} {s : ℕ} {second : Option (ℝ × ℝ)} {J : ι → ShortInterval}
    (hX : Tendsto X l atTop) (hdata : IsTerminalWeightData l a b B s second X P ν)
    (hJ : IsLongInterval l X J) (k : Finset (Fin 3)) (j : ℕ) {u : ℝ} (hu : 0 < u) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l, ∀ ell : ℝ, L (X i) ^ u ≤ ell →
      gowersLocationMean (J i) ell (subproduct k (X i) (P i) (ν i) s b B second) (j + 1) ≤
        C * L (X i) ^ (-(min a u / 2)) := by
  classical
  let c := min a u / 2
  have hc : 0 < c := half_pos (lt_min hdata.1 hu)
  have hca : c + c ≤ a := by
    have := min_le_left a u
    dsimp [c]
    linarith
  have hcu : c + c ≤ u := by
    have := min_le_right a u
    dsimp [c]
    linarith
  let W := fun i => subproduct k (X i) (P i) (ν i) s b B second
  let J' := fun i => locationHull (J i)
  have hJ' : IsLongInterval l X J' := locationHull_isLong hX hJ
  obtain ⟨D, hD, hmix⟩ := eventually_subproduct_mixture hm hX hdata k
  let d := Fintype.card (CubeVertex (j + 1))
  have hEach (m : Fin (d + 1)) :
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l,
        longAverage (J' i) (fun n => W i n.toNat ^ m.val) ≤ C * L (X i) ^ c := by
    by_cases hp : 0 < m.val
    · have hO := longMoments_conditional hm l X P ν a b B s second J' hX hdata hJ' k m.val hp c hc
      obtain ⟨C, hC, hbound⟩ := hO.exists_pos
      refine ⟨C, hC, ?_⟩
      filter_upwards [hbound.bound, hJ'.2,
        (Real.tendsto_log_atTop.comp hX).eventually_gt_atTop 0] with i hi hleft hLi
      change 0 < L (X i) at hLi
      rw [longAverage_pow_eq_moment _ hleft]
      exact (le_abs_self _).trans (by
        simpa only [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hLi _)] using hi)
    · have hm : m.val = 0 := by omega
      refine ⟨2, by norm_num, ?_⟩
      filter_upwards [long_length_eventually_ge_two hX hJ', hJ'.2,
        (Real.tendsto_log_atTop.comp hX).eventually_ge_atTop 1] with i hi hleft hLi
      have hj' : 0 < (J' i).length := by linarith
      have hb := indicator_mean_le (J' i) hj' hleft (d := 1) Nat.one_pos
      have hinv : (J' i).length⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      simp only [one_dvd, ↓reduceIte, Nat.cast_one, inv_one] at hb
      simp only [hm, pow_zero, longAverage]
      exact (hb.trans (by linarith)).trans (le_mul_of_one_le_right (by norm_num)
        (Real.one_le_rpow hLi hc.le))
  choose C hC hCbound using hEach
  let P₀ : ℝ := 1 + ∑ q, C q
  have hP₀ : 0 < P₀ := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun q _ => (hC q).le)
  let A : ℝ := (j + 2 : ℝ) ^ (j + 2) * (2 * (3 : ℝ) ^ j) + 1
  have hA : 0 < A := by positivity
  let G : ℝ := ((Finset.univ : Finset (CubeVertex (j + 1))).powerset.card : ℝ)
  have hG : 0 < G := by
    apply Nat.cast_pos.mpr
    exact Finset.card_pos.mpr ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  refine ⟨4 * G * (1 + A * 3 * (P₀ + 1)), by positivity, ?_⟩
  filter_upwards [hX.eventually_gt_atTop 0,
    (Real.tendsto_log_atTop.comp hX).eventually_ge_atTop 1, hmix,
    (eventually_all.mpr hCbound), long_length_eventually_ge_two hX hJ, hJ'.2,
    (tendsto_rpow_atTop hu).comp (Real.tendsto_log_atTop.comp hX) |>.eventually_ge_atTop 2,
    log_rpow_div_length_eventually_le hX hJ'.1 (D * d) (by norm_num : (0 : ℝ) < 1 / 2),
    log_rpow_eventually_le hX c (by norm_num : (0 : ℝ) < 1 / 2)]
    with i hxi hLi hwi hmoment hlong hleft hshort herror hsmall ell hell
  obtain ⟨S, hwi, hlarge⟩ := hwi
  change 2 ≤ L (X i) ^ u at hshort
  change 1 ≤ L (X i) at hLi
  have hLpos := zero_lt_one.trans_le hLi
  have hJpos : 0 < (J i).length := by linarith
  have hell2 := hshort.trans hell
  have hE : ∀ m ≤ d, (L (X i) ^ D) ^ m / (J' i).length ≤ L (X i) ^ (-c) := by
    intro m hm
    have hp : 1 ≤ L (X i) ^ D := Real.one_le_rpow hLi hD
    have he := herror.2
    rw [show (-1 + 1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg hxi.le] at he
    calc
      _ ≤ L (X i) ^ (D * d) / (J' i).length := by
        rw [Real.rpow_mul hLpos.le, Real.rpow_natCast]
        exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hp hm) herror.1.le
      _ ≤ (X i ^ (1 / 2 : ℝ))⁻¹ := he
      _ ≤ _ := by rw [Real.rpow_neg hLpos.le]; exact inv_anti₀ (by positivity) hsmall
  have hB : ∀ m ≤ d, longAverage (J' i) (fun n => W i n.toNat ^ m) ≤ P₀ * L (X i) ^ c := by
    intro m hm
    let q : Fin (d + 1) := ⟨m, by omega⟩
    have hq : C q ≤ P₀ := by
      exact (Finset.single_le_sum (fun x _ => (hC x).le) (Finset.mem_univ q)).trans
        (le_add_of_nonneg_left zero_le_one)
    exact (hmoment q).trans (mul_le_mul_of_nonneg_right hq (by positivity))
  have hB' : P₀ * L (X i) ^ c + L (X i) ^ (-c) ≤ (P₀ + 1) * L (X i) ^ c := by
    have hle : L (X i) ^ (-c) ≤ L (X i) ^ c :=
      Real.rpow_le_rpow_of_exponent_le hLi (by linarith)
    exact (add_le_add_right hle (P₀ * L (X i) ^ c)).trans_eq (by ring)
  have hp : L (X i) ^ (c + c) ≤ L (X i) ^ a := Real.rpow_le_rpow_of_exponent_le hLi hca
  have heach (N : ℤ) (hN : (ell / 2 : ℝ) ≤ (N : ℝ)) :
      longAverage (J' i) (fun n => centeredGowers (W i) (j + 1) (-1 + (n : ℝ)) (N : ℝ)) ≤
        G * (1 + A * 3 * (P₀ + 1)) * L (X i) ^ (-c) := by
    have hNpos : 0 < N := by exact_mod_cast (show 0 < (N : ℝ) by linarith)
    let I : ShortInterval := ⟨-1, (N : ℝ)⟩
    have hncard : (I.integers.card : ℤ) = N := interval_integer_length hNpos.le
    have hI : 0 < I.integers.card := by
      exact_mod_cast hncard.symm ▸ hNpos
    have hcnt : (I.integers.card : ℝ) = (N : ℝ) := by
      simpa only [Int.cast_natCast] using congrArg (fun n : ℤ => (n : ℝ)) hncard
    have hsinv : (I.integers.card : ℝ)⁻¹ ≤ 2 * L (X i) ^ (-(c + c)) := by
      rw [hcnt, Real.rpow_neg hLpos.le]
      have hpot : L (X i) ^ (c + c) ≤ 2 * (N : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le hLi hcu).trans (hell.trans (by linarith))
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      simpa using hpot
    have hpinv : (L (X i) ^ a)⁻¹ ≤ L (X i) ^ (-(c + c)) := by
      rw [Real.rpow_neg hLpos.le]
      exact inv_anti₀ (by positivity) hp
    have huv : (L (X i) ^ a)⁻¹ + (I.integers.card : ℝ)⁻¹ ≤
        3 * L (X i) ^ (-(c + c)) := by linarith
    have hfin := centered_discrete_mean_le I (J' i) hI herror.1 le_rfl hleft
      hwi (Real.rpow_pos_of_pos hLpos a) hlarge hE hB
    refine (le_abs_self _).trans (hfin.trans ?_)
    change G * (L (X i) ^ (-c) + A * ((L (X i) ^ a)⁻¹ + (I.integers.card : ℝ)⁻¹) *
      (P₀ * L (X i) ^ c + L (X i) ^ (-c))) ≤ _
    have hn₁ : 0 ≤ (L (X i) ^ a)⁻¹ + (I.integers.card : ℝ)⁻¹ := by positivity
    have hn₂ : 0 ≤ P₀ * L (X i) ^ c + L (X i) ^ (-c) := by positivity
    calc
      _ ≤ G * (L (X i) ^ (-c) + A * (3 * L (X i) ^ (-(c + c))) *
          ((P₀ + 1) * L (X i) ^ c)) :=
        mul_le_mul_of_nonneg_left (add_le_add_right
          (mul_le_mul (mul_le_mul_of_nonneg_left huv hA.le) hB' hn₂
            (mul_nonneg hA.le (mul_nonneg (by norm_num) (Real.rpow_nonneg hLpos.le _)))) _) hG.le
      _ = _ := by
        have hid : L (X i) ^ (-(c + c)) * L (X i) ^ c = L (X i) ^ (-c) := by
          rw [← Real.rpow_add hLpos]
          congr 1
          ring
        rw [show A * (3 * L (X i) ^ (-(c + c))) * ((P₀ + 1) * L (X i) ^ c) =
          (A * 3 * (P₀ + 1)) * (L (X i) ^ (-(c + c)) * L (X i) ^ c) by ring, hid]
        ring
  have hfloor : ell / 2 ≤ ((⌊ell⌋ : ℤ) : ℝ) := by linarith [Int.lt_floor_add_one ell]
  have hfloor' : ell / 2 ≤ ((⌊ell⌋ + 1 : ℤ) : ℝ) := by push_cast; linarith
  have hratio : (J' i).length / (J i).length ≤ 2 :=
    (div_le_iff₀ hJpos).mpr (by have h := (locationHull_bounds (J i)).2; dsimp [J']; linarith)
  refine (gowersLocationMean_le_discrete (W i) (by omega) (J i) ell hJpos).trans ?_
  have hsum := add_le_add (heach _ hfloor) (heach _ hfloor')
  have hnonneg (N : ℤ) : 0 ≤ longAverage (J' i)
      (fun n => centeredGowers (W i) (j + 1) (-1 + (n : ℝ)) (N : ℝ)) :=
    div_nonneg (Finset.sum_nonneg fun _ _ => centeredGowers_nonneg (W i) (by omega) _ _) herror.1.le
  exact (mul_le_mul hratio hsum (add_nonneg (hnonneg _) (hnonneg _)) (by norm_num)).trans_eq (by ring)

theorem localGowers_conditional.{w} (hm : PrimeEstimatesSpec.reciprocalMertensStatement) :
    localGowersStatement.{w} := by
  classical
  intro ι l X P ν a b B s second J hX hdata hJ j hj u v hu huv
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  obtain ⟨C, hC, hc⟩ := local_subproduct_bound hm hX hdata hJ Finset.univ j hu
  obtain ⟨C', hC', hc'⟩ := local_subproduct_bound hm hX hdata hJ ({0, 2} : Finset (Fin 3)) j hu
  refine ⟨min a u / 2, max C C', half_pos (lt_min hdata.1 hu), hC.trans_le (le_max_left _ _), ?_⟩
  have hW (i : ι) :
      subproduct Finset.univ (X i) (P i) (ν i) s b B second =
        terminalWeight (X i) (P i) (ν i) s b B second := by
    funext n
    cases second <;> simp [subproduct, Fin.prod_univ_three, SpWeightSpec.weightFactor,
      terminalWeight, intermediateWeight, mul_right_comm]
  have hW' (i : ι) :
      subproduct {0, 2} (X i) (P i) (ν i) s b B second =
        intermediateWeight (X i) (P i) (ν i) s second := by
    funext n
    cases second <;> simp [subproduct, SpWeightSpec.weightFactor, intermediateWeight]
  filter_upwards [hc, hc', (Real.tendsto_log_atTop.comp hX).eventually_gt_atTop 0]
    with i hi hi' hp ell hell _
  change 0 < L (X i) at hp
  simp only [hW] at hi
  simp only [hW'] at hi'
  exact ⟨(hi ell hell).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
    (hi' ell hell).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩

end

end LocalUniformity.SpWeight

universe v8_closure_6a5f09f08187d37b_u0
theorem _root_.«LocalUniformity».«SpWeight».«generalMoments» : _root_.«LocalUniformity».«SpWeightSpec».«generalMomentsStatement».{v8_closure_6a5f09f08187d37b_u0} :=
  @_root_.«LocalUniformity».«SpWeight».«generalMoments_conditional».{v8_closure_6a5f09f08187d37b_u0} (@_root_.«LocalUniformity».«PrimeEstimates».«reciprocalMertens»)
theorem _root_.«LocalUniformity».«SpWeight».«harmonicMass» : _root_.«LocalUniformity».«SpWeightSpec».«harmonicMassStatement» :=
  @_root_.«LocalUniformity».«SpWeight».«harmonicMass_conditional» (@_root_.«LocalUniformity».«PrimeEstimates».«reciprocalMertens»)
theorem _root_.«LocalUniformity».«SpWeight».«localGowers» : _root_.«LocalUniformity».«SpWeightSpec».«localGowersStatement».{v8_closure_6a5f09f08187d37b_u0} :=
  @_root_.«LocalUniformity».«SpWeight».«localGowers_conditional».{v8_closure_6a5f09f08187d37b_u0} (@_root_.«LocalUniformity».«PrimeEstimates».«reciprocalMertens»)
theorem _root_.«LocalUniformity».«SpWeight».«longMean» : _root_.«LocalUniformity».«SpWeightSpec».«longMeanStatement».{v8_closure_6a5f09f08187d37b_u0} :=
  @_root_.«LocalUniformity».«SpWeight».«longMean_conditional».{v8_closure_6a5f09f08187d37b_u0} (@_root_.«LocalUniformity».«PrimeEstimates».«reciprocalMertens»)
theorem _root_.«LocalUniformity».«SpWeight».«longMoments» : _root_.«LocalUniformity».«SpWeightSpec».«longMomentsStatement».{v8_closure_6a5f09f08187d37b_u0} :=
  @_root_.«LocalUniformity».«SpWeight».«longMoments_conditional».{v8_closure_6a5f09f08187d37b_u0} (@_root_.«LocalUniformity».«PrimeEstimates».«reciprocalMertens»)
theorem _root_.«LocalUniformity».«SpWeight».«tupleMean» : _root_.«LocalUniformity».«SpWeightSpec».«tupleMeanStatement».{v8_closure_6a5f09f08187d37b_u0} :=
  @_root_.«LocalUniformity».«SpWeight».«tupleMean_conditional».{v8_closure_6a5f09f08187d37b_u0}
