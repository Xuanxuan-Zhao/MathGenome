import MathGenome.Internal.LocalUniformity.LocalUniformity2026.PrimeBand
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.GoodScales
import Mathlib.NumberTheory.Harmonic.Bounds
import MathGenome.Internal.ElementaryNumberTheory.P203.Ch03.MertensReciprocal

namespace LocalUniformity.GoodScales

open Finset Filter
open scoped BigOperators Topology

noncomputable section

open Classical

private abbrev mass (t : ℕ) : ℝ := (primeBandCount (2 ^ t) : ℝ) / (2 : ℝ) ^ t

private lemma mass_nonneg (t : ℕ) : 0 ≤ mass t := by positivity

private lemma mem_mertens_primes {x : ℝ} {p : ℕ} :
    p ∈ P203Specs.PrimeProduct.primes x ↔ p.Prime ∧ (p : ℝ) ≤ x := by
  change p ∈ Nat.primesLE ⌊x⌋₊ ↔ _
  rw [Nat.mem_primesLE]
  exact ⟨fun ⟨h, hp⟩ => ⟨hp, (Nat.le_floor_iff' hp.ne_zero).mp h⟩,
    fun ⟨hp, h⟩ => ⟨(Nat.le_floor_iff' hp.ne_zero).mpr h, hp⟩⟩

open P203Specs.MertensReciprocal in
private lemma mertens_lower :
    ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x → Real.log (Real.log x) - K ≤ R x := by
  obtain ⟨B, C, hC, X, hX, h⟩ := P203.MertensReciprocal.mertensReciprocal
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C / Real.log 2 + |B| + |Real.log (Real.log X)|, fun x hx => ?_⟩
  have hxlog : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  by_cases hlarge : X ≤ x
  · have herr := (abs_le.mp (h x hlarge)).1
    have hdiv := div_le_div_of_nonneg_left hC hlog2 hxlog
    linarith [neg_abs_le B, abs_nonneg (Real.log (Real.log X))]
  · have hlogxX : Real.log x ≤ Real.log X :=
      Real.log_le_log (by linarith) (le_of_not_ge hlarge)
    have hloglog := Real.log_le_log (hlog2.trans_le hxlog) hlogxX
    have hR : 0 ≤ R x := sum_nonneg (fun _ _ => by positivity)
    linarith [le_abs_self (Real.log (Real.log X)),
      abs_nonneg B, div_nonneg hC hlog2.le]

private lemma split_dyadic_primes (t : ℕ) :
    P203Specs.PrimeProduct.primes ((2 : ℝ) ^ (t + 1)) =
      P203Specs.PrimeProduct.primes ((2 : ℝ) ^ t) ∪ primeBand (2 ^ t) := by
  ext p
  rw [mem_union, mem_mertens_primes, mem_mertens_primes, PrimeBand.mem_primes]
  have hcast : ((2 ^ t : ℕ) : ℝ) = (2 : ℝ) ^ t := by norm_cast
  have hcast' : ((2 * 2 ^ t : ℕ) : ℝ) = (2 : ℝ) ^ (t + 1) := by
    push_cast
    rw [pow_succ, mul_comm]
  rw [← hcast, ← hcast']
  norm_cast
  constructor
  · rintro ⟨hp, hu⟩
    exact (le_or_gt p (2 ^ t)).elim (fun hl => Or.inl ⟨hp, hl⟩)
      (fun hl => Or.inr ⟨hp, hl, hu⟩)
  · rintro (⟨hp, hl⟩ | ⟨hp, _, hu⟩)
    · exact ⟨hp, hl.trans (by omega)⟩
    · exact ⟨hp, hu⟩

private lemma dyadic_primes_disjoint (t : ℕ) :
    Disjoint (P203Specs.PrimeProduct.primes ((2 : ℝ) ^ t)) (primeBand (2 ^ t)) := by
  refine disjoint_left.mpr fun p hp hband => ?_
  have h₁ : p ≤ 2 ^ t := by exact_mod_cast (mem_mertens_primes.mp hp).2
  exact (not_lt_of_ge h₁) ((PrimeBand.mem_primes _ _).mp hband).2.1

private lemma primeBand_reciprocal_le (t : ℕ) :
    ∑ p ∈ primeBand (2 ^ t), 1 / (p : ℝ) ≤ mass t := by
  calc
    _ ≤ ∑ _p ∈ primeBand (2 ^ t), 1 / (2 : ℝ) ^ t := by
      apply sum_le_sum
      intro p hp
      have h := ((PrimeBand.mem_primes _ _).mp hp).2.1
      apply div_le_div_of_nonneg_left zero_le_one (by positivity)
      exact_mod_cast h.le
    _ = _ := by simp [primeBandCount, div_eq_mul_inv]

open P203Specs.MertensReciprocal in
private lemma prime_reciprocal_le_dyadic (T : ℕ) :
    R ((2 : ℝ) ^ (T + 1)) ≤ 1 / 2 + ∑ t ∈ Icc 1 T, mass t := by
  induction T with
  | zero =>
    have htwo : P203Specs.PrimeProduct.primes 2 = {2} := by
      change Nat.primesLE ⌊(2 : ℝ)⌋₊ = {2}
      rw [show ⌊(2 : ℝ)⌋₊ = 2 by norm_num]
      decide
    simp [R, htwo]
  | succ T ih =>
    have htop : Icc 1 (T + 1) = insert (T + 1) (Icc 1 T) := by
      ext t
      simp only [mem_Icc, mem_insert]
      omega
    rw [R, split_dyadic_primes, sum_union (dyadic_primes_disjoint _), htop,
      sum_insert (by simp), ← R]
    linarith [primeBand_reciprocal_le (T + 1)]

theorem dyadicPrimeMassLowerBound : GoodScalesSpec.dyadicPrimeMassLowerBound := by
  obtain ⟨K, hK⟩ := mertens_lower
  refine ⟨K + 1 / 2 - Real.log (Real.log 2), fun T hT => ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hT' : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hcut : (2 : ℝ) ≤ (2 : ℝ) ^ (T + 1) := by
    rw [pow_succ]
    have : (1 : ℝ) ≤ (2 : ℝ) ^ T := one_le_pow₀ (by norm_num)
    linarith
  have hlog :
      Real.log (Real.log ((2 : ℝ) ^ (T + 1))) =
        Real.log ((T : ℝ) + 1) + Real.log (Real.log 2) := by
    rw [Real.log_pow, Nat.cast_succ, Real.log_mul (by positivity) hlog2.ne']
  have hmono := Real.log_le_log hT' (show (T : ℝ) ≤ (T : ℝ) + 1 by linarith)
  have hlower := hK _ hcut
  rw [hlog] at hlower
  change _ ≤ ∑ t ∈ Icc 1 T, mass t
  linarith [prime_reciprocal_le_dyadic T]


private lemma dyadic_admissible_iff {t : ℕ} (ht : 1 ≤ t) :
    PrimeBandAdmissible (2 ^ t) ↔ 1 / (2 * (t : ℝ)) ≤ mass t := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hpow : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
  have htwo : 2 ≤ (2 : ℕ) ^ t := by
    calc
      2 = (2 : ℕ) ^ 1 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) ht
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrewrite :
      Real.log 2 * (2 : ℝ) ^ t / (2 * ((t : ℝ) * Real.log 2)) =
        (1 / (2 * (t : ℝ))) * (2 : ℝ) ^ t := by
    field_simp
  unfold PrimeBandAdmissible mass
  push_cast
  rw [Real.log_pow, hrewrite, and_iff_right htwo, le_div_iff₀ hpow]

theorem admissiblePrimeMassDiverges : GoodScalesSpec.admissiblePrimeMassDiverges := by
  obtain ⟨K, hK⟩ := dyadicPrimeMassLowerBound
  have hlog : Tendsto (fun T : ℕ => Real.log (T : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlower : Tendsto (fun T : ℕ => Real.log (T : ℝ) / 2 + (-(K + 1 / 2))) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (hlog.atTop_div_const (by norm_num))
  unfold GoodScalesSpec.admissiblePrimeMassDiverges
  refine tendsto_atTop_mono' _ ?_ hlower
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with T hT
  let good : ℕ → Prop := fun t => PrimeBandAdmissible (2 ^ t)
  have hsplit := sum_filter_add_sum_filter_not (Icc (1 : ℕ) T) good mass
  have hbad : ∑ t ∈ (Icc 1 T).filter (fun t => ¬good t), mass t ≤
      (1 + Real.log (T : ℝ)) / 2 := by
    calc
      _ ≤ ∑ t ∈ (Icc 1 T).filter (fun t => ¬good t), ((t : ℝ)⁻¹ / 2) := by
        apply sum_le_sum
        intro t ht
        obtain ⟨ht, hnot⟩ := mem_filter.mp ht
        have h := not_le.mp (mt (dyadic_admissible_iff (mem_Icc.mp ht).1).mpr hnot)
        convert h.le using 1; ring
      _ ≤ ∑ t ∈ Icc 1 T, ((t : ℝ)⁻¹ / 2) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
      _ = (harmonic T : ℝ) / 2 := by
        simp [harmonic_eq_sum_Icc, div_eq_mul_inv, sum_mul]
      _ ≤ _ := div_le_div_of_nonneg_right (harmonic_le_one_add_log T) (by norm_num)
  change _ ≤ ∑ t ∈ (Icc 1 T).filter good, mass t
  have htotal := hK T hT
  change _ ≤ ∑ t ∈ Icc 1 T, mass t at htotal
  linarith

private lemma exists_admissible_ratio_lt (I : ℕ → ℝ) (hI : ∀ t, 1 ≤ t → 0 ≤ I t)
    (hS : Summable (fun t : ℕ => I (t + 1) / (2 : ℝ) ^ (t + 1)))
    (N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ t : ℕ, N ≤ t ∧ 1 ≤ t ∧ PrimeBandAdmissible (2 ^ t) ∧
      I t / (primeBandCount (2 ^ t) : ℝ) < ε := by
  by_contra! h
  let cost : ℕ → ℝ := fun t => max 0 (I t / (2 : ℝ) ^ t) / ε
  have hcost_eq (t : ℕ) (ht : 1 ≤ t) : cost t = (I t / (2 : ℝ) ^ t) / ε := by
    have hterm : 0 ≤ I t / (2 : ℝ) ^ t := div_nonneg (hI t ht) (by positivity)
    simp [cost, hterm]
  have hcost (t : ℕ) : 0 ≤ cost t := div_nonneg (le_max_left _ _) hε.le
  have hcost_sum : Summable cost := by
    apply (summable_nat_add_iff 1).mp
    exact (hS.div_const _).congr (fun t => (hcost_eq (t + 1) (by omega)).symm)
  let bound := (∑ t ∈ range N, mass t) + ∑' t, cost t
  have hbound (T : ℕ) :
      ∑ t ∈ (Icc 1 T).filter (fun t => PrimeBandAdmissible (2 ^ t)), mass t ≤ bound := by
    let scales := (Icc 1 T).filter (fun t => PrimeBandAdmissible (2 ^ t))
    rw [← sum_filter_add_sum_filter_not scales (fun t => t < N) mass]
    apply add_le_add
    · exact sum_le_sum_of_subset_of_nonneg
        (fun t ht => mem_range.mpr (mem_filter.mp ht).2) (fun t _ _ => mass_nonneg t)
    · refine (sum_le_sum (fun t ht => ?_)).trans
        (hcost_sum.sum_le_tsum _ (fun t _ => hcost t))
      obtain ⟨ht, hN⟩ := mem_filter.mp ht
      obtain ⟨ht, hg⟩ := mem_filter.mp ht
      have ht := (mem_Icc.mp ht).1
      have hpos : 0 < (primeBandCount (2 ^ t) : ℝ) :=
        lt_of_lt_of_le (by positivity) ((dyadic_admissible_iff ht).mp hg)
        |> fun hm => (div_pos_iff_of_pos_right (by positivity : 0 < (2 : ℝ) ^ t)).mp hm
      have hratio := h t (le_of_not_gt hN) ht hg
      have hmul := (le_div_iff₀ hpos).mp hratio
      rw [hcost_eq t ht, le_div_iff₀ hε]
      simpa only [mass, mul_comm _ ε, mul_div_assoc] using
        div_le_div_of_nonneg_right hmul (by positivity : 0 ≤ (2 : ℝ) ^ t)
  have hdiv := admissiblePrimeMassDiverges
  unfold GoodScalesSpec.admissiblePrimeMassDiverges at hdiv
  obtain ⟨T, hT⟩ := (hdiv.eventually_ge_atTop (bound + 1)).exists
  linarith [hbound T]

theorem selectAdmissibleScales : GoodScalesSpec.selectAdmissibleScales := by
  intro I hI hS
  have hpick (n N : ℕ) :
      ∃ t : ℕ, N ≤ t ∧ 1 ≤ t ∧ PrimeBandAdmissible (2 ^ t) ∧
        I t / (primeBandCount (2 ^ t) : ℝ) < 1 / ((n : ℝ) + 1) :=
    exists_admissible_ratio_lt I hI hS N _ (by positivity)
  choose pick hpick using hpick
  let s : ℕ → ℕ := fun n => Nat.rec (pick 0 1) (fun k prev => pick (k + 1) (prev + 1)) n
  have hspec (n : ℕ) : 1 ≤ s n ∧ PrimeBandAdmissible (2 ^ s n) ∧
      I (s n) / (primeBandCount (2 ^ s n) : ℝ) < 1 / ((n : ℝ) + 1) := by
    cases n with
    | zero => exact (hpick 0 1).2
    | succ n => exact (hpick (n + 1) (s n + 1)).2
  refine ⟨s, strictMono_nat_of_lt_succ (fun n => ?_),
    fun n => ⟨(hspec n).1, (hspec n).2.1⟩, ?_⟩
  · exact (hpick (n + 1) (s n + 1)).1
  · apply squeeze_zero (g := fun n : ℕ => 1 / ((n : ℝ) + 1))
      (fun n => div_nonneg (hI _ (hspec n).1) (by positivity))
      (fun n => (hspec n).2.2.le)
    have hnat : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    convert (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hnat using 1
    funext n
    simp [one_div]

end
end LocalUniformity.GoodScales
