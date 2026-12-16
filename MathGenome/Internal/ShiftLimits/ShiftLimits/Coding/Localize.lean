import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Coding.Localize
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingWeighted
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace ShiftLimits.Coding

open OrdinaryV89
open CodingModelSpec CodingDrawsSpec CodingSeedSpec CodingCellSpec CodingScoresSpec
open CodingWeightSpec (DivisorLaw weight)
open CodingDensitySpec (substantial IsConditional)
open LocalizeSpec

open private cell_divisor_law support_of_conditional diagonal_seed_bounds
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingWeighted

universe v

theorem localize : LocalizeStatement.{v} := by
  classical
  obtain ⟨c, hc, hc₁, selectCell⟩ := CodingCell.localize.{v}
  obtain ⟨K, hK, density⟩ := CodingDensity.density
  refine ⟨c, K, hc, hc₁, hK, ?_⟩
  intro τ D C hD hCD
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτ₈ : τ < 8 := by dsimp [τ]; linarith
  have hD₁ : 1 < D :=
    ((lt_div_iff₀ hτ).mpr (by simpa using hτ₈ : 1 * τ < 8)).trans hD
  have hDτ : 8 < D * τ := (div_lt_iff₀ hτ).mp hD
  obtain ⟨κ, hκ, saving⟩ := CodingReport.entropySaving C D hD₁ hCD
  refine ⟨κ, hκ, ?_⟩
  intro Ω _ P O η seed hηanti hη hseedPrime
  obtain ⟨Q, O', H, k, hQ, hH, hgrowth, hEndpoint, hCellRisk, hN, hCell⟩ :=
    selectCell O seed hηanti hη hseedPrime D C hD hCD
  let t (n : ℕ) := cellCutoff (H n) (k n)
  let N (n : ℕ) : ℕ := ⌈(H n : ℝ) * (t n).val⌉₊
  let F (n : ℕ) := (seed n).primes
  let G (n : ℕ) := pool (H n) C ∪ auxiliaryPrimes (H n)
  let μ (n : ℕ) := productLaw (H n) C
  let E (n : ℕ) := logCell (H n) (k n)
  let cell (n : ℕ) := Set.Ico ((k n : ℝ) / (2 * logLogHeight (H n)))
    (((k n : ℝ) + 1) / (2 * logLogHeight (H n)))
  have ht (n : ℕ) : 1 ≤ (t n).val := (hCell n).2.2.2.2.2.1
  have hceil (n : ℕ) : (H n : ℝ) * (t n).val ≤ (N n : ℝ) := Nat.le_ceil _
  have hHN (n : ℕ) : H n ≤ N n := Nat.cast_le.mp
    ((le_mul_of_one_le_right (Nat.cast_nonneg _) (ht n)).trans (hceil n))
  obtain ⟨hM₀, hsmall⟩ := diagonal_seed_bounds hH (fun n => (seed n).T₀_ge_one)
    (fun n => (seed n).M₀_ge_one) hgrowth
  have hμpos : ∀ᶠ n in atTop, μ n (E n) ≠ 0 := by
    filter_upwards [hsmall] with n hn hz
    have hL : 0 < logHeight (H n) := lt_of_lt_of_le (by norm_num) hn.2.1
    have hprob : ENNReal.ofReal ((logHeight (H n) ^ 2)⁻¹) ≤ μ n (E n) := (hCell n).2.2.2.1
    rw [hz] at hprob
    exact (not_le_of_gt (ENNReal.ofReal_pos.mpr (by positivity))) hprob
  have existsLaw : ∀ᶠ n in atTop, ∃ π : DivisorLaw,
      substantial (H n) C (cell n) ∧ IsConditional (H n) C (cell n) π ∧
      π.usesPrimes (G n) ∧ ∀ a : ℕ+, π.mass a = (cond (μ n) (E n) {a.val}).toReal := by
    filter_upwards [hH.eventually (cell_divisor_law hD₁ hCD)] with n hn
    exact hn (k n) (hCell n).2.2.1 (hCell n).2.2.2.1
  -- Values at the finitely many indices before the uniform density estimates apply.
  let π (n : ℕ) : DivisorLaw :=
    if h : ∃ π : DivisorLaw, substantial (H n) C (cell n) ∧ IsConditional (H n) C (cell n) π ∧
        π.usesPrimes (G n) ∧ ∀ a : ℕ+, π.mass a = (cond (μ n) (E n) {a.val}).toReal
    then h.choose else (seed n).π₀
  have law : ∀ᶠ n in atTop, substantial (H n) C (cell n) ∧
      IsConditional (H n) C (cell n) (π n) ∧ (π n).usesPrimes (G n) ∧
      ∀ a : ℕ+, (π n).mass a = (cond (μ n) (E n) {a.val}).toReal := by
    filter_upwards [existsLaw] with n hn
    simpa only [π, dite_eq_left hn] using hn.choose_spec
  have support : ∀ᶠ n in atTop, ∀ a ∈ (π n).mass.support,
      (t n).val ≤ (a.val : ℝ) ∧
        (a.val : ℝ) ≤ (t n).val * Real.exp (1 / (2 * logLogHeight (H n))) ∧
        (a.val : ℝ) ≤ (N n : ℝ) ^ (1 / 4 : ℝ) := by
    filter_upwards [law] with n hn
    exact support_of_conditional hn.2.2.2 (hCell n).2.2.2.2.2.2.2.2
  choose w₁ hw₁ using fun n => CodingDensity.cutoff (H n) C
  have hmass : Tendsto (fun n => ∫ z, (w₁ n).toFun z ∂ProfiniteInt.haar) atTop (𝓝 1) :=
    ((CodingDensity.cutoffLimit C D hD₁ hCD).comp hH).congr (fun n => by rw [hw₁ n]; rfl)
  obtain ⟨w, ξ, hwξ, htail, hfixed, _⟩ :=
    CodingJoint.chooseMarksWindow Q O' F (fun n => (seed n).π₀) (fun n => (seed n).wIn)
      H k C D τ hD₁ hCD hτ hDτ hH hμpos hCellRisk
  let s (n : ℕ) := τ * walkLength (H n) C
  have hmean : Tendsto (fun n => CodingDecodeSpec.dilatedMean (O' n) (H n) C
      (w n) (ξ n) (s n) (π n) (seed n).rho) atTop (𝓝 0) := by
    refine hfixed.congr' ?_
    filter_upwards [law] with n hn
    exact CodingDecode.cellMean (O' n) (seed n).π₀ (π n) (seed n).wIn (H n) C τ (k n)
      (w n) (ξ n) hn.2.2.2
  have poolSize : ∀ᶠ n in atTop, ∀ p ∈ G n, p.val ≤ H n := by
    filter_upwards [hH.eventually (CodingBins.separatedPrimes C D hD₁ hCD ∅)] with n hn
    exact hn.2.2
  have disjoint (n : ℕ) : Disjoint (F n) (G n) :=
    Finset.disjoint_left.mpr fun p hp hq => ((seed n).primes_le p hp).not_gt
      ((le_max_right 1 _).trans_lt ((hCell n).2.1 p hq))
  have visibility : ∀ᶠ n in atTop, (∀ p ∈ F n ∪ G n, (p.val : ℝ) ≤ H n) ∧
      CodingVersionsSpec.PoolReadable (H n) C := by
    filter_upwards [poolSize, hsmall] with n hp hs
    refine ⟨fun p hp' => (Finset.mem_union.mp hp').elim
      (fun h => ((seed n).primes_le p h).trans hs.2.2.2.2)
      (fun h => Nat.cast_le.mpr (hp p h)), ?_⟩
    exact fun p h => Nat.cast_le.mpr (hp p (Finset.mem_union_left _ h))
  have herr := CodingDecode.diagonal Q O' H C τ w ξ t F G
    (fun n => (seed n).π₀) π (fun n => (seed n).wIn) w₁ hH
    (by
      filter_upwards [visibility, law, support] with n hv hl ha
      exact ⟨ht n, (hwξ n).2, hv.2, (seed n).divisor_primes, hl.2.2.1, disjoint n, hv.1,
        fun a hap => ⟨(ha a hap).1, (ha a hap).2.1⟩⟩) hmean
  let hac (n : ℕ) := CodingModel.prefix_absolutelyContinuous (Q n).toPrefixData (t n)
  let entropy (n : ℕ) := reportEntropy (O' n) (H n) (k n) C (w n) (s n) (hac n)
  have report : ∀ᶠ n in atTop,
      Measurable[(Q n).toPrefixData.lowPrimeInformation (N n)]
        (CodingReportSpec.addresses (Q n) (H n) (N n) C (w n) (s n)) ∧
      Measurable[(Q n).toPrefixData.completedSpace]
        (CodingReportSpec.message (O' n) (H n) (N n) C (w n) (s n)) ∧
      entropy n ≤ (3 * (N n : ℝ) + 1) * Real.log (2 + ((Set.range O.V).ncard : ℝ)) *
        Real.exp (-6 * (walkLength (H n) C : ℝ) * logLogHeight (H n)) := by
    filter_upwards [poolSize, htail] with n hpn htn
    obtain ⟨haddr, hmsg, hent⟩ := CodingReport.report (O' n) (H n) (N n) C (w n) (s n) (t n) (hac n)
      (fun p hp => (hpn p (Finset.mem_union_left _ hp)).trans (hHN n))
    rw [(hQ n).2.1] at hent
    refine ⟨haddr, hmsg, hent.trans ?_⟩
    have hlog : 0 ≤ Real.log (2 + ((Set.range O.V).ncard : ℝ)) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (Set.range O.V).ncard])
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le htn)
      (mul_nonneg (by positivity) hlog)
  have hsave := saving H k (fun n => (seed n).M₀) entropy (Set.range O.V).ncard hH
    (fun n => (seed n).M₀_ge_one) hM₀
    (Eventually.of_forall fun n => (hCell n).2.2.2.2.2.2.2.1)
    (report.mono fun _ h => by simpa only [mul_assoc, N, t, cellCutoff] using h.2.2)
  refine ⟨Q, O', H, k, π, w₁, w, ξ, hQ, hH, hN, hgrowth, hEndpoint, hCellRisk,
    hmass, hmean, herr, ?_, hwξ, ?_⟩
  · intro ε hε
    filter_upwards [hH.eventually (density C D hD₁ hCD ε hε), law] with n hd hl
    exact (hd (cell n) hl.1 (π n) hl.2.1 1).2
  · filter_upwards [law, support, visibility, report, htail, hsave, hH.eventually_gt_atTop 0,
      hH.eventually (density C D hD₁ hCD 1 zero_lt_one),
      hH.eventually (CodingDensity.weightBound C D hD₁ hCD),
      CodingDensity.weightedBound_along hD₁ hCD hH hM₀]
      with n hl ha hv hr htn hsn hpos hd hweight hweighted
    obtain ⟨hM, hMN, hU⟩ := hweighted (cell n) hl.1 (π n) hl.2.1 (w₁ n) (hw₁ n)
      (N n) (seed n).M₀_ge_one (hHN n) (seed n).rho (seed n).weight_bounds
    obtain ⟨hB, hBmeas, hBpred⟩ := CodingDecode.decode (O' n) (H n) (N n) C
      (w n) (ξ n) (s n) (t n) (hwξ n).2 (hHN n) hv.2 (hceil n)
    have hErr := CodingDecode.error (O' n) (H n) (N n) C (w n) (ξ n) (s n) (t n)
      (Real.exp (1 / (2 * logLogHeight (H n)))) (seed n).π₀ (π n) (seed n).wIn (w₁ n)
      (hpos.trans_le (hHN n)) (hwξ n).2 hv.2 (hceil n)
      (seed n).divisor_primes hl.2.2.1 (disjoint n) hv.1
      (fun a hap => ⟨(ha a hap).1, (ha a hap).2.1⟩)
    obtain ⟨hℓ, hnew, hμ, hprob, _, _, hloglo, hloghi, _⟩ := hCell n
    refine ⟨hℓ, ht n, hloglo, hloghi, hμ, hprob, hl.2.2.2, hl.2.2.1, hnew, hv.1, ha,
      fun a => (hd (cell n) hl.1 (π n) hl.2.1 a).1,
      hw₁ n, hweight (cell n) hl.1 (π n) hl.2.1 (w₁ n) (hw₁ n),
      hM, hMN, hU, htn, hr.1, hr.2.1, ?_, hB, hBmeas,
      hBpred, hErr⟩
    intro _
    exact ⟨hr.2.2, by simpa only [mul_assoc, cellCutoff, entropy, s] using hsn⟩

end ShiftLimits.Coding
