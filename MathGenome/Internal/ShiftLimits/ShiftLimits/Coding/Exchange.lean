import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Coding.Exchange
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingIterate
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory
open OrdinaryV89

namespace ShiftLimits.Coding.Exchange

open CodingModelSpec CodingObservableSpec CodingSeedSpec CodingDrawsSpec
  CodingPairDataSpec CodingIterateSpec CodingVersionsSpec

open private iterate_bound binomial_positive_part_bound eventually_walkLength_ge
  meanDilatedRisk_nonpos mean_risk_bounds
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingIterate

universe v

theorem gainLower : Specs.Coding.Exchange.GainLower :=
  CodingPairGain.gainLower

theorem pairExchange : Specs.Coding.Exchange.PairExchange.{v} := by
  obtain ⟨c, K, hc, hc₁, hK, move⟩ := CodingMove.move.{v}
  let p : Set.Icc (0 : ℝ) 1 := ⟨c, hc.le, hc₁.le⟩
  let τ : ℝ := c / 100
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτ₁ : τ ≤ 1 := by dsimp [τ]; linarith
  have hτ₂ : 2 * τ ≤ 1 := by dsimp [τ]; linarith
  refine ⟨p, K, K / τ, hc, hc₁, hK, div_pos hK hτ, ?_⟩
  intro Ω mΩ P O η s
  obtain ⟨Q, hQ, O', hV, hχ, hletter, hwalk⟩ := move O s
  refine ⟨Q, hQ, O', hV, hχ, hletter, ?_⟩
  have walk (C D : ℝ) (hD : 1 < D) (hCD : D + 20 < C) (ε : ℝ) (hε : 0 < ε) := by
    exact (hwalk C D hD hCD ε hε).and
      ((CodingBins.validDraws C D hD hCD).and (CodingBins.separatedPrimes C D hD hCD s.primes))
  constructor
  · intro C D hD hCD ε hε
    have hlog : Tendsto logHeight atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [walk C D hD hCD ε hε, hlog.eventually_ge_atTop 1,
      eventually_gt_atTop (0 : ℕ)] with H hdraw hL hH
    obtain ⟨hstep, ⟨hb, hp, hd, _⟩, hsep⟩ := hdraw
    have hpool : PoolReadable H C := fun q hq => by
      exact_mod_cast hsep.2.2 q (Finset.mem_union_left _ hq)
    have hθ : markProbability H D ∈ Set.Ioc 0 1 :=
      ⟨Real.rpow_pos_of_pos (zero_lt_one.trans_le hL) _, (CodingDraws.markProbability_mem_Icc hL hD).2⟩
    exact ⟨fun j hj => CodingExchange.meanBounds O' s.π₀ s.wIn H C D j hj hb hp hd hθ hpool,
      CodingExchange.meanAntitone O' s.π₀ s.wIn H C D hH hb hp hd hθ hpool, hstep⟩
  · change ∀ D C : ℝ, 8 / τ < D → D + 20 < C → _
    intro D C hD hCD ε hε
    have hD₁ : 1 < D := ((lt_div_iff₀ hτ).2 (by linarith : (1 : ℝ) * τ < 8)).trans hD
    let δ := τ * ε / 2
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hδε : δ ≤ ε := by
      have := mul_le_mul_of_nonneg_right hτ₁ hε.le
      dsimp [δ]
      linarith
    obtain ⟨N, hN⟩ := exists_nat_gt (max 1 δ⁻¹)
    filter_upwards [walk C D hD₁ hCD δ hδ, eventually_walkLength_ge (by linarith : 0 < C) N]
      with H hdraw hlength
    obtain ⟨hstep, ⟨hb, hp, _, _, _, hdLaw, hwLaw, hjLaw⟩, hsep⟩ := hdraw
    let := hdLaw
    let := hwLaw
    have : IsProbabilityMeasure (marksLaw H C D) := by unfold marksLaw; infer_instance
    let (j : ℕ) := hjLaw j
    have hpool : PoolReadable H C := fun q hq => by
      exact_mod_cast hsep.2.2 q (Finset.mem_union_left _ hq)
    let m := walkLength H C
    let n := m / 4
    have hm : m = 4 * n := by dsimp [m, n, walkLength]; omega
    change 4 * N ≤ m at hlength
    have hNpos : 0 < N := by
      exact_mod_cast (zero_lt_one.trans ((le_max_left _ _).trans_lt hN))
    have hm0 : 0 < m := by omega
    have hmR : 0 < (m : ℝ) := by exact_mod_cast hm0
    have hsmall : 1 ≤ δ * m := by
      have hNm : (N : ℝ) ≤ m := by exact_mod_cast (show N ≤ m by omega)
      rw [mul_comm δ]
      exact (div_le_iff₀ hδ).mp
        (by simpa only [one_div] using ((le_max_right 1 δ⁻¹).trans hN.le).trans hNm)
    let h := meanDilatedRisk O' s.π₀ s.wIn H C D
    have hstart (t : ℝ) : h (2 * n) t ≤ max t 0 := by
      by_cases ht : 0 ≤ t
      · rw [max_eq_left ht]
        exact (mean_risk_bounds O' s.π₀ s.wIn (2 * n) hb hp hpool t ht).1
      · have ht' := (lt_of_not_ge ht).le
        change meanDilatedRisk O' s.π₀ s.wIn H C D (2 * n) t ≤ max t 0
        rw [meanDilatedRisk_nonpos O' s.π₀ s.wIn H C D _ ht', max_eq_right ht']
    have ht : 2 * τ * (m : ℝ) ≤ m := mul_le_of_le_one_left hmR.le hτ₂
    have he : 0 ≤ K * Real.sqrt η + δ := by positivity
    have hiter := iterate_bound p he (fun k => h (2 * n + 2 * k)) n
      (fun k t ht => meanDilatedRisk_nonpos O' s.π₀ s.wIn H C D _ ht)
      (fun t _ => by simpa using hstart t)
      (fun k hk t ht ht' => by
        have hstep' := hstep (2 * n + 2 * k) (by omega) (by omega) t ht ht'
        rw [show 2 * n + 2 * (k + 1) = 2 * n + 2 * k + 2 by omega]
        simpa only [add_assoc] using hstep')
      n le_rfl (2 * τ * m) ht
    have hend : 2 * n + 2 * n = m := by omega
    rw [hend] at hiter
    let B := binomialPositivePart n p (2 * τ * m)
    have hB₁ : B ≤ 1 := by
      change binomialPositivePart n p (2 * (p.val / 100) * (m : ℝ)) ≤ 1
      rw [show (m : ℝ) = ((4 * n : ℕ) : ℝ) by exact_mod_cast hm]
      exact binomial_positive_part_bound p hc n (by omega)
    have hB : B ≤ δ * m := hB₁.trans hsmall
    have hnm : (n : ℝ) ≤ m := by exact_mod_cast (show n ≤ m by omega)
    have hiter' : h m (2 * τ * m) ≤ B + (K * Real.sqrt η + δ) * m := by
      calc
        _ ≤ B + n * (K * Real.sqrt η + δ) := hiter
        _ ≤ _ := by
          rw [mul_comm (K * Real.sqrt η + δ)]
          exact add_le_add_right (mul_le_mul_of_nonneg_right hnm he) B
    have hτm : 0 < τ * (m : ℝ) := mul_pos hτ hmR
    refine ⟨hm0, ?_, ⟨integral_nonneg (fun _ => le_max_right _ _), ?_⟩, ?_, ?_⟩
    · have hKle : K ≤ K / τ := (le_div_iff₀ hτ).mpr (mul_le_of_le_one_right hK.le hτ₁)
      exact hiter'.trans (add_le_add_right (mul_le_mul_of_nonneg_right
        (add_le_add (mul_le_mul_of_nonneg_right hKle (Real.sqrt_nonneg _)) hδε) hmR.le) _)
    · exact hB.trans (mul_le_mul_of_nonneg_right hδε hmR.le)
    · apply (le_div_iff₀ hτm).mpr
      have hr := (mean_risk_bounds (D := D) O' s.π₀ s.wIn m hb hp hpool (τ * m) hτm.le).2
      simpa only [h, mul_assoc, mul_left_comm, mul_comm] using hr
    · apply (div_le_iff₀ hτm).mpr
      calc
        _ ≤ δ * m + (K * Real.sqrt η + δ) * m :=
          hiter'.trans (add_le_add_left hB _)
        _ = (K / τ * Real.sqrt η + ε) * (τ * m) := by
          dsimp [δ]
          field_simp
          ring

end ShiftLimits.Coding.Exchange
