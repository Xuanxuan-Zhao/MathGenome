import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.ScoreDecoder
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.LocalizedCode
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.DivisorWeightLaws
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.ScoreDraws
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingWeighted
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory OrdinaryV89
open scoped Topology ENNReal

namespace ComplexShiftLimits.Companion.ScoreDecoder

open ScoreDecoderSpec CodingModelSpec CodingObservableSpec CodingSeedSpec
  CodingDrawsSpec CodingRiskSpec CodingScaleSpec

open private diagonal_seed_bounds restored_size restoreBlock from
  MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingWeighted

noncomputable section

universe v

private theorem scoreTail_toReal (H : ℕ) (C s : ℝ) (w : Marks H C) :
    (CodingScoresSpec.scoreTail H C w s).toReal =
      ∫ z, {z | s ≤ score H C w z}.indicator (fun _ => (1 : ℝ)) z ∂ProfiniteInt.haar := by
  have hpair : Measurable (fun z : ProfiniteInt => (w, z)) := measurable_prodMk_left
  have hscore : Measurable (fun z : ProfiniteInt => score H C w z) := by
    change Measurable ((fun x : Marks H C × ProfiniteInt => score H C x.1 x.2) ∘
      (fun z : ProfiniteInt => (w, z)))
    exact (CodingDraws.measurable_score H C).comp hpair
  rw [integral_indicator_const 1 (measurableSet_le measurable_const hscore), smul_eq_mul, mul_one]
  rfl

set_option maxHeartbeats 1000000 in
theorem decoder : ScoreDecoderSpec.decoderStatement.{v} := by
  classical
  obtain ⟨c, K, hc, hc₁, hK, localize⟩ := LocalizedCode.localized.{v}
  let τ := c / 100
  let D := 8 / τ + 1
  let C := D + 21
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hD : 8 / τ < D := by dsimp [D]; linarith
  have hD₁ : 1 < D := by dsimp [D]; linarith [div_pos (by norm_num : (0 : ℝ) < 8) hτ]
  have hCD : D + 20 < C := by dsimp [C]; linarith
  obtain ⟨κ, hκ, saving⟩ := CodingReport.entropySaving C D hD₁ hCD
  refine ⟨c, D, C, κ, hc, hc₁, hD, hCD, hκ, ?_⟩
  intro Ω mΩ P O η seed hηanti hη hseedPrime
  obtain ⟨Q, O', H, k, π, w₁, w, ξ, hQ, hH, hN, hgrowth, _, _, hcell,
    hlaw, _, hcutoffFun, hcutoff, hwξ, htail, hmean⟩ :=
    localize O seed hηanti hη hseedPrime D C hD hCD
  let A (n : ℕ) : Cell (Ω := Ω) :=
    ⟨Q n, O' n, H n, k n, C, τ * walkLength (H n) C, w n, ξ n, π n, w₁ n⟩
  let F (n : ℕ) := (seed n).primes
  let G (n : ℕ) := pool (H n) C ∪ auxiliaryPrimes (H n)
  have ht (n : ℕ) : 1 ≤ (A n).t.val := (hcell n).2.2.2.2.2.1
  have hceil (n : ℕ) : (H n : ℝ) * (A n).t.val ≤ (A n).N := Nat.le_ceil _
  have hHN (n : ℕ) : H n ≤ (A n).N :=
    Nat.cast_le.mp ((le_mul_of_one_le_right (Nat.cast_nonneg _) (ht n)).trans (hceil n))
  obtain ⟨hM₀, hsmall⟩ := diagonal_seed_bounds hH (fun n => (seed n).T₀_ge_one)
    (fun n => (seed n).M₀_ge_one) hgrowth
  have hpool : ∀ᶠ n in atTop, ∀ p ∈ G n, p.val ≤ H n := by
    filter_upwards [hH.eventually (ScoreDraws.separatedPrimes C D hD₁ hCD ∅)] with n hn
    exact hn.2.2
  have hdis (n : ℕ) : Disjoint (F n) (G n) := by
    refine Finset.disjoint_left.mpr fun p hp hq => ?_
    exact ((seed n).primes_le p hp).not_gt ((hcell n).2.1 p hq)
  have hvisible : ∀ᶠ n in atTop, (∀ p ∈ F n ∪ G n, (p.val : ℝ) ≤ H n) ∧
      CodingVersionsSpec.PoolReadable (H n) C := by
    filter_upwards [hpool, hsmall] with n hp hs
    refine ⟨fun p hp' => (Finset.mem_union.mp hp').elim
      (fun h => ((seed n).primes_le p h).trans hs.2.2.2.2)
      (fun h => Nat.cast_le.mpr (hp p h)), ?_⟩
    exact fun p h => Nat.cast_le.mpr (hp p (Finset.mem_union_left _ h))
  have hprimes (b : ℕ) : ∀ᶠ n in atTop, CodingWeightSpec.primesAbove ((A n).primes (seed n)) b := by
    filter_upwards [hseedPrime b, hH.eventually (ScoreDraws.primeRangesEscape C D ⟨hD₁, hCD⟩ b)]
      with n hF hG p hp
    exact (Finset.mem_union.mp hp).elim (hF p) (hG p)
  have hmass₀ : Tendsto (fun n => ∫ z, (seed n).wIn.toFun z ∂ProfiniteInt.haar) atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using tendsto_const_nhds.sub hη) tendsto_const_nhds
    · exact fun n => (seed n).cutoff_mass
    · exact fun n => (DivisorWeightLaws.weight_properties (seed n).π₀ (seed n).wIn).2.2.2.1
  have hmass : Tendsto (fun n => (A n).mass (seed n)) atTop (𝓝 1) := by
    have hp := hmass₀.mul hcutoff
    rw [mul_one] at hp
    refine hp.congr' ?_
    filter_upwards [hlaw] with n hn
    obtain ⟨prod, _, _, _, heq⟩ := DivisorWeightLaws.product (seed n).π₀ (π n)
      (seed n).wIn (w₁ n) (seed n).divisor_primes hn.1 (hdis n)
    change (∫ z, CodingWeightSpec.weight prod (CodingBoundsSpec.productCutoff (seed n).wIn (w₁ n)) z
      ∂ProfiniteInt.haar) = (∫ z, CodingWeightSpec.weight (seed n).π₀ (seed n).wIn z ∂ProfiniteInt.haar) *
        (∫ z, CodingWeightSpec.weight (π n) (w₁ n) z ∂ProfiniteInt.haar) at heq
    rw [(CodingBounds.integral_weight prod _).1,
      (CodingBounds.integral_weight (seed n).π₀ (seed n).wIn).1,
      (CodingBounds.integral_weight (π n) (w₁ n)).1] at heq
    exact heq.symm
  have herror : Tendsto (fun n => (A n).error (seed n)) atTop (𝓝 0) := by
    apply CodingDecode.diagonal Q O' H C τ w ξ (fun n => (A n).t) F G
      (fun n => (seed n).π₀) π (fun n => (seed n).wIn) w₁ hH _ hmean
    filter_upwards [hvisible, hlaw] with n hv hl
    exact ⟨ht n, (hwξ n).2, hv.2, (seed n).divisor_primes, hl.1, hdis n, hv.1,
      fun a ha => ⟨(hl.2.2.1 a ha).1, (hl.2.2.1 a ha).2.1⟩⟩
  let hac (n : ℕ) := CodingModel.prefix_absolutelyContinuous (Q n).toPrefixData (A n).t
  have hreport : ∀ᶠ n in atTop,
      Measurable[(Q n).toPrefixData.lowPrimeInformation (A n).N]
        (CodingReportSpec.addresses (Q n) (H n) (A n).N C (w n) (A n).s) ∧
      Measurable[(Q n).toPrefixData.completedSpace] (A n).report ∧
      (A n).entropy (hac n) ≤
        (3 * ((A n).N : ℝ) + 1) * Real.log (2 + ((Set.range O.V).ncard : ℝ)) *
          Real.exp (-6 * ((walkLength (H n) C : ℝ) * logLogHeight (H n))) := by
    filter_upwards [hpool, htail] with n hpn htn
    obtain ⟨ha, hm, he⟩ := CodingReport.report (O' n) (H n) (A n).N C (w n) (A n).s (A n).t
      (hac n) (fun p hp => (hpn p (Finset.mem_union_left _ hp)).trans (hHN n))
    change (A n).entropy (hac n) ≤ _ at he
    rw [(hQ n).2.1] at he
    refine ⟨ha, hm, he.trans (mul_le_mul_of_nonneg_left ?_ ?_)⟩
    · rw [scoreTail_toReal]
      simpa only [A, mul_assoc] using htn
    · have hq : (0 : ℝ) ≤ ((Set.range O.V).ncard : ℝ) := Nat.cast_nonneg _
      exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
  have hsaving := saving H k (fun n => (seed n).M₀) (fun n => (A n).entropy (hac n))
    (Set.range O.V).ncard hH (fun n => (seed n).M₀_ge_one) hM₀
    (Eventually.of_forall fun n => (hcell n).2.2.2.2.2.2.2)
    (hreport.mono fun _ h => h.2.2)
  refine ⟨A, fun n => ⟨(hQ n).1, (hQ n).2.1, (hQ n).2.2.1, (hQ n).2.2.2,
    rfl, rfl, hcutoffFun n⟩, hH, hN, hprimes, hmass, herror, ?_⟩
  filter_upwards [hsmall, hvisible, hlaw, hreport, hsaving] with n hs hv hl hr he
  have hNpos : 0 < (A n).N := (Nat.cast_pos.mp hs.1).trans_le (hHN n)
  obtain ⟨hA, hsize⟩ := restored_size hs.1 hs.2.1 hs.2.2.1 (seed n).T₀.property (ht n)
    hs.2.2.2.1 (hceil n) (hcell n).2.2.2.2.2.2.2
  obtain ⟨prod, hprod, huse, hweight, _⟩ := DivisorWeightLaws.product (seed n).π₀ (π n)
    (seed n).wIn (w₁ n) (seed n).divisor_primes hl.1 (hdis n)
  obtain ⟨hbnd, hread, hpred⟩ := CodingDecode.decode (O' n) (H n) (A n).N C (w n)
    (ξ n) (A n).s (A n).t (hwξ n).2 (hHN n) hv.2 (hceil n)
  have hsupport (a : ℕ+) (ha : a ∈ (π n).mass.support) :
      (A n).t.val ≤ (a.val : ℝ) ∧ (a.val : ℝ) ≤
        (A n).t.val * Real.exp (1 / (2 * logLogHeight (H n))) :=
    ⟨(hl.2.2.1 a ha).1, (hl.2.2.1 a ha).2.1⟩
  obtain ⟨hum, heRisk, heSum, heNonneg, heUpper⟩ := CodingDecode.error (O' n) (H n) (A n).N C (w n)
    (ξ n) (A n).s (A n).t (Real.exp (1 / (2 * logLogHeight (H n)))) (seed n).π₀ (π n)
    (seed n).wIn (w₁ n) hNpos (hwξ n).2 hv.2 (hceil n) (seed n).divisor_primes hl.1
    (hdis n) hv.1 hsupport
  have hmeanEq := CodingDecode.cellMean (O' n) (seed n).π₀ (π n) (seed n).wIn
    (H n) C τ (k n) (w n) (ξ n) hl.2.1
  let M := (seed n).M₀ * Real.exp (2 * ((walkLength (H n) C : ℝ) * logLogHeight (H n)))
  let B := restoreBlock (hQ n).1 (H n) ⟨(A n).N, hNpos⟩ C (w n) (ξ n) (A n).s (A n).t
    (seed n).π₀ (π n) prod (seed n).wIn (w₁ n) M hprod huse hweight
    (seed n).T₀_ge_one (ht n) (seed n).support_range hsupport hA hsize
    (fun p hp => (Nat.cast_le.mp (hv.1 p hp)).trans (hHN n))
    (by simpa only [M, mul_assoc] using hl.2.2.2.2.1)
    (by
      change M ≤ ((A n).N : ℝ) ^ (1 / 8 : ℝ)
      simpa only [M, Cell.N, Cell.t, cellCutoff, A, mul_assoc] using hl.2.2.2.2.2.1)
    (fun z => by simpa only [M, Seed.rho, mul_assoc] using (hl.2.2.2.2.2.2 z).2.2.2)
    hr.2.1 ⟨hbnd, hread⟩
  refine ⟨hNpos, hac n, hl.2.1, (hwξ n).2, hr.1, hr.2.1, hr.2.2, hread,
    hpred, ?_, hum, heRisk, heSum, heNonneg, ?_, ?_⟩
  · dsimp only
    apply ae_all_iff.mpr
    intro i
    have hselected := CodingVersions.selectedVersions (O' n) (H n) C hv.2
      (w n) (ξ n) (A n).s (A n).t (hac n)
    have hshift := (CodingObservable.shift_preserves (Q n) (i.val : ℤ)).1 (A n).t
    filter_upwards [hpred, hshift.quasiMeasurePreserving.ae hselected] with y hy hz
    exact (hy i).1.trans (hz 0).1
  · rw [hmeanEq]
    exact heUpper
  · refine ⟨B.val, rfl, (hQ n).1.prefix_law _, hprod, rfl, rfl, fun _ => rfl, B.property.1,
      rfl, ⟨Fintype.equivFin _, rfl⟩, B.property.2.2.2 (hac n), B.property.2.1,
      B.property.2.2.1 O (hQ n).2.2.2, ?_⟩
    unfold CodingCodeSpec.entropySaving
    rw [B.property.2.2.2 (hac n)]
    exact he

end
end ComplexShiftLimits.Companion.ScoreDecoder
