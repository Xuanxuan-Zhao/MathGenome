import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PowerCuts
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Mertens
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ReadPhase
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Radial
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Zoom
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Finset
open scoped Topology BigOperators

namespace ComplexShiftLimits.PowerCuts

open ShiftSpec ApproximationSpec DecisionDataSpec ReadPhaseSpec PowerCutsSpec
open NoiseSpec (PartSize)

noncomputable section

private theorem natCast_tendsto {N : ℕ → Positive}
    (h : Tendsto (fun j => (N j : ℕ)) atTop atTop) :
    Tendsto (fun j => ((N j : ℕ) : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp h

private theorem shorter_tendsto {N M : ℕ → Positive} {a : PartSize}
    (h : IsPowerCut N M a) : Tendsto (fun j => (M j : ℕ)) atTop atTop := by
  have hlogN := Real.tendsto_log_atTop.comp (natCast_tendsto h.1)
  have hp : 0 < (a : ℝ) / 2 := half_pos a.property.1
  have hratio := h.2.2.eventually_const_lt (half_lt_self a.property.1)
  have hlogM : Tendsto (fun j => Real.log (M j : ℕ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (hlogN.const_mul_atTop hp)
    filter_upwards [hratio, hlogN.eventually_gt_atTop 0] with j hj hjN
    exact le_of_lt ((lt_div_iff₀ hjN).mp hj)
  have hexp := Real.tendsto_exp_atTop.comp hlogM
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [hexp.eventually_ge_atTop (k : ℝ)] with j hj
  change (k : ℝ) ≤ Real.exp (Real.log (M j : ℕ)) at hj
  rw [Real.exp_log (by exact_mod_cast (M j).pos)] at hj
  exact_mod_cast hj

private theorem primes_subset {m n : ℕ} (h : m ≤ n) :
    LocalUniformity.primesUpTo m ⊆ LocalUniformity.primesUpTo n := by
  simp only [LocalUniformity.primesUpTo, Nat.floor_natCast]
  exact filter_subset_filter _ (Icc_subset_Icc_right h)

private theorem reciprocalError_tendsto (N : ℕ → Positive)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    {c C : ℝ} (hC : ∀ x : ℝ, 3 ≤ x →
      |(∑ p ∈ LocalUniformity.primesUpTo x, 1 / (p : ℝ)) - Real.log (Real.log x) - c|
        ≤ C / Real.log x) :
    Tendsto (fun j => (∑ p ∈ LocalUniformity.primesUpTo (N j : ℕ), 1 / (p : ℝ)) -
      Real.log (Real.log (N j : ℕ)) - c) atTop (𝓝 0) := by
  have ht := (tendsto_const_nhds (x := C)).div_atTop
    (Real.tendsto_log_atTop.comp (natCast_tendsto hN))
  apply squeeze_zero_norm' _ ht
  filter_upwards [(natCast_tendsto hN).eventually_ge_atTop 3] with j hj
  rw [Real.norm_eq_abs]
  exact hC _ hj

private theorem reciprocalTail {N M : ℕ → Positive} {a : PartSize} (h : IsPowerCut N M a) :
    Tendsto (fun j => ∑ p ∈
      LocalUniformity.primesUpTo (N j : ℕ) \ LocalUniformity.primesUpTo (M j : ℕ),
      1 / (p : ℝ)) atTop (𝓝 (Real.log (1 / (a : ℝ)))) := by
  obtain ⟨c, C, _, hC⟩ := ComplexShiftLimits.reciprocalMertens
  let E (K : ℕ → Positive) (j : ℕ) :=
    (∑ p ∈ LocalUniformity.primesUpTo (K j : ℕ), 1 / (p : ℝ)) -
      Real.log (Real.log (K j : ℕ)) - c
  have hE : Tendsto (fun j => E N j - E M j) atTop (𝓝 0) := by
    simpa only [sub_self] using (reciprocalError_tendsto N h.1 hC).sub
      (reciprocalError_tendsto M (shorter_tendsto h) hC)
  have hlog := (Real.continuousAt_log (one_div_ne_zero (ne_of_gt a.property.1))).tendsto.comp
    ((tendsto_const_nhds (x := (1 : ℝ))).div h.2.2 (ne_of_gt a.property.1))
  refine (show Tendsto (fun j => E N j - E M j +
      Real.log (1 / (Real.log (M j : ℕ) / Real.log (N j : ℕ)))) atTop
      (𝓝 (Real.log (1 / (a : ℝ)))) by simpa using hE.add hlog).congr' ?_
  filter_upwards [(Real.tendsto_log_atTop.comp (natCast_tendsto h.1)).eventually_gt_atTop 0,
    (Real.tendsto_log_atTop.comp (natCast_tendsto (shorter_tendsto h))).eventually_gt_atTop 0]
    with j hn hm
  change 0 < Real.log (N j : ℕ) at hn
  change 0 < Real.log (M j : ℕ) at hm
  rw [sum_sdiff_eq_sub (f := fun p : ℕ => 1 / (p : ℝ))
    (primes_subset (m := (M j : ℕ)) (n := (N j : ℕ)) (h.2.1 j)), one_div_div,
    Real.log_div hn.ne' hm.ne']
  dsimp [E]
  ring

theorem primeTail_conditional : primeTailStatement := by
  intro N M a h
  exact (reciprocalTail h).const_mul 4

private theorem cut_subseq {N M : ℕ → Positive} {a : PartSize}
    (h : IsPowerCut N M a) {s : ℕ → ℕ} (hs : StrictMono s) :
    IsPowerCut (N ∘ s) (M ∘ s) a :=
  ⟨h.1.comp hs.tendsto_atTop, fun j => h.2.1 (s j), h.2.2.comp hs.tendsto_atTop⟩

private theorem delta_mono {m n : ℕ} (hmn : m ≤ n) (v w : Phase) :
    delta m v w ≤ delta n v w :=
  sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (Icc_subset_Icc_right hmn))
    (fun _ _ _ => by positivity)

private theorem delta_extension {m n : ℕ} (hmn : m ≤ n) (v w : Phase) :
    delta n v w ≤ delta m v w +
      4 * ∑ p ∈ LocalUniformity.primesUpTo n \ LocalUniformity.primesUpTo m, 1 / (p : ℝ) := by
  classical
  let P (k : ℕ) := LocalUniformity.primesUpTo k
  let F (p : ℕ) := ‖(v p : ℂ) - (w p : ℂ)‖ ^ 2 / (p : ℝ)
  have he (k : ℕ) : delta k v w = ∑ p ∈ P k, F p := by simp [ShiftLimits.Phase.delta, P, F, LocalUniformity.primesUpTo]
  rw [he n, he m, ← sum_sdiff (f := F) (primes_subset hmn), add_comm _ (∑ p ∈ P m, F p),
    add_le_add_iff_left, mul_sum]
  apply sum_le_sum
  intro p hp
  have hnorm : ‖(v p : ℂ) - (w p : ℂ)‖ ≤ 2 := by
    have hh := norm_sub_le (v p : ℂ) (w p : ℂ)
    simpa [one_add_one_eq_two] using hh
  dsimp [F]
  rw [mul_one_div]
  exact div_le_div_of_nonneg_right (by nlinarith [norm_nonneg ((v p : ℂ) - (w p : ℂ))]) (by positivity)

private theorem restrict_approx {N M : ℕ → Positive} {a : PartSize} {v : Phase}
    {χ : ResidueSpec.ModelCharacter} {t : ℕ → ℝ}
    (h : IsPowerCut N M a) (hA : IsFixedCharacterApproximation v N χ t) :
    IsFixedCharacterApproximation v M χ t := by
  obtain ⟨C, hC⟩ := hA.2
  let D := max C 0
  let K := (a : ℝ) / 2
  have hk : 0 < K := half_pos a.property.1
  refine ⟨shorter_tendsto h, max C (D / K), ?_⟩
  filter_upwards [hC, h.2.2.eventually_const_lt (half_lt_self a.property.1),
    (Real.tendsto_log_atTop.comp (natCast_tendsto h.1)).eventually_gt_atTop 0] with j hj hr hn
  change 0 < Real.log (N j : ℕ) at hn
  have hr' : K * Real.log (N j : ℕ) ≤ Real.log (M j : ℕ) :=
    (lt_div_iff₀ hn).mp hr |>.le
  refine ⟨(delta_mono (h.2.1 j) _ _).trans (hj.1.trans (le_max_left _ _)), hj.2.trans ?_⟩
  have hN : (1 : ℝ) ≤ (N j : ℕ) := by exact_mod_cast (N j).pos
  have hM : (1 : ℝ) ≤ (M j : ℕ) := by exact_mod_cast (M j).pos
  refine (Real.rpow_le_rpow_of_exponent_le hN (le_max_left C 0)).trans
    ((?_ : ((N j : ℕ) : ℝ) ^ D ≤ ((M j : ℕ) : ℝ) ^ (D / K)).trans
      (Real.rpow_le_rpow_of_exponent_le hM (le_max_right _ _)))
  rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hN), Real.rpow_def_of_pos (zero_lt_one.trans_le hM),
    Real.exp_le_exp]
  calc
    Real.log (N j : ℕ) * D = (K * Real.log (N j : ℕ)) * (D / K) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hr' (div_nonneg (le_max_right C 0) hk.le)

private theorem extend_approx {N M : ℕ → Positive} {a : PartSize} {v : Phase}
    {χ : ResidueSpec.ModelCharacter} {t : ℕ → ℝ}
    (h : IsPowerCut N M a) (hA : IsFixedCharacterApproximation v M χ t) :
    IsFixedCharacterApproximation v N χ t := by
  obtain ⟨C, hC⟩ := hA.2
  let L := 4 * Real.log (1 / (a : ℝ))
  let D := max (C + (L + 1)) (max C 0)
  have htail := ((reciprocalTail h).const_mul (4 : ℝ)).eventually_lt_const
    (show L < L + 1 by linarith)
  refine ⟨h.1, D, ?_⟩
  filter_upwards [hC, htail] with j hj htailj
  refine ⟨(delta_extension (h.2.1 j) _ _).trans
    ((add_le_add hj.1 htailj.le).trans (le_max_left _ _)), hj.2.trans ?_⟩
  have hM : (1 : ℝ) ≤ (M j : ℕ) := by exact_mod_cast (M j).pos
  have hN : (1 : ℝ) ≤ (N j : ℕ) := by exact_mod_cast (N j).pos
  exact (Real.rpow_le_rpow_of_exponent_le hM (le_max_left C 0)).trans
    ((Real.rpow_le_rpow (by positivity) (by exact_mod_cast h.2.1 j) (le_max_right C 0)).trans
      (Real.rpow_le_rpow_of_exponent_le hN (le_max_right _ _)))

theorem approximationSubgroup_conditional : approximationSubgroupStatement := by
  intro f N M a hd h s hs k
  have hd' := cut_subseq h hs
  obtain ⟨H, hH⟩ := ApproximationAlgebra.fixedCharacterPowersSubgroup f (N ∘ s) hd'.1
  obtain ⟨G, hG⟩ := signedDecidedPowers_subgroup f N hd
  have hp (b : Positive) : ((b : ℕ) : ℤ) ∈ H ↔ ((b : ℕ) : ℤ) ∈ G := by
    rw [hH, zpow_natCast]
    have he : b ∈ decidedPowers f N ↔ ((b : ℕ) : ℤ) ∈ G := by
      change b ∈ decidedPowers f N ↔ ((b : ℕ) : ℤ) ∈ (G : Set ℤ)
      rw [hG]
      constructor
      · intro hb
        exact Or.inr ⟨b, hb, Or.inl rfl⟩
      · rintro (hz | ⟨c, hc, he | he⟩)
        · have := b.pos
          omega
        · have : b = c := Subtype.ext (Int.ofNat_inj.mp he)
          exact this ▸ hc
        · have := b.pos
          have := c.pos
          omega
    rw [← he]
    constructor
    · intro hA
      rcases hd.2 b with hp | hn
      · exact hp
      · exact (hn s hs hA).elim
    · intro hb
      obtain ⟨χ, t, ht⟩ := (decidedPower_iff_hasFixedCharacterApproximation hd b).mp hb
      obtain ⟨C, hC⟩ := ht.2
      exact ⟨χ, t ∘ s, ht.1.comp hs.tendsto_atTop, C, hs.tendsto_atTop.eventually hC⟩
  have eq : H = G := by
    ext i
    cases i with
    | ofNat n =>
      cases n with
      | zero => exact iff_of_true H.zero_mem G.zero_mem
      | succ n => exact hp ⟨n + 1, Nat.succ_pos _⟩
    | negSucc n =>
      change -(↑(n + 1) : ℤ) ∈ H ↔ -(↑(n + 1) : ℤ) ∈ G
      rw [H.neg_mem_iff, G.neg_mem_iff]
      exact hp ⟨n + 1, Nat.succ_pos _⟩
  rw [← hG, ← eq]
  change _ ↔ k ∈ H
  rw [hH]
  constructor <;> rintro ⟨χ, t, ht⟩
  · exact ⟨χ, t, extend_approx hd' ht⟩
  · exact ⟨χ, t, restrict_approx hd' ht⟩

private theorem decisions_on_subsequence {f : Phase} {N M : ℕ → Positive} {a : PartSize}
    (hd : IsSimultaneousPowerDecision f N) (h : IsPowerCut N M a)
    {s : ℕ → ℕ} (hs : StrictMono s) (hm : IsSimultaneousPowerDecision f (M ∘ s)) :
    decidedPowers f (M ∘ s) = decidedPowers f N := by
  have ha (b : Positive) : HasFixedCharacterApproximation (f ^ (b : ℕ)) (M ∘ s) ↔
      HasFixedCharacterApproximation (f ^ (b : ℕ)) N := by
    constructor
    · intro hb
      rcases hd.2 b with hp | hn
      · exact (decidedPower_iff_hasFixedCharacterApproximation hd b).mp hp
      · obtain ⟨χ, t, ht⟩ := hb
        exact (hn s hs ⟨χ, t, extend_approx (cut_subseq h hs) ht⟩).elim
    · rintro ⟨χ, t, ht⟩
      obtain ⟨C, hC⟩ := (restrict_approx h ht).2
      exact ⟨χ, t ∘ s, (shorter_tendsto h).comp hs.tendsto_atTop, C, hs.tendsto_atTop.eventually hC⟩
  ext b
  exact (decidedPower_iff_hasFixedCharacterApproximation hm b).trans
    ((ha b).trans (decidedPower_iff_hasFixedCharacterApproximation hd b).symm)

private theorem tendsto_of_strictSubsequences {X : Type*} {x : ℕ → X} {L : Filter X}
    (h : ∀ s : ℕ → ℕ, StrictMono s →
      ∃ r : ℕ → ℕ, Tendsto (x ∘ s ∘ r) atTop L) : Tendsto x atTop L := by
  apply tendsto_of_subseq_tendsto
  intro s hs
  obtain ⟨r, _, hsr⟩ := strictMono_subseq_of_tendsto_atTop hs
  obtain ⟨q, hq⟩ := h (s ∘ r) hsr
  exact ⟨r ∘ q, hq⟩

open PhaseModelSpec in
theorem haarLimit_conditional : haarLimitStatement := by
  intro f N M a hd h he
  apply tendsto_of_strictSubsequences
  intro s hs
  obtain ⟨r, hr, hd'⟩ := extractSimultaneousPowerDecisions f (M ∘ s)
    ((shorter_tendsto h).comp hs.tendsto_atTop)
  have hempty := (decisions_on_subsequence hd h (hs.comp hr) hd').trans he
  exact ⟨r, (decidedPhaseLimit f _ hd').2 _ (Or.inl ⟨hempty, rfl⟩)⟩

open RadialSpec ResidueSpec

private theorem smallWeight_summable {B : Set Nat.Primes} {r : RadialLogWeights B}
    (h : AdmissibleRadial B r) :
    Summable (fun p : Nat.Primes => (smallRadialWeight B r p) ^ 2 / (p.val : ℝ)) := by
  classical
  let f (p : Nat.Primes) := (smallRadialWeight B r p) ^ 2 / (p.val : ℝ)
  apply (Function.Injective.summable_iff (g := fun p : {p : Nat.Primes // p ∉ B} => p.val)
    Subtype.val_injective (f := f) ?_).mp
  · refine h.2.of_nonneg_of_le (fun p => by dsimp [f]; positivity) (fun p => ?_)
    by_cases hp : |r p| ≤ 1
    · have hs : r p ^ 2 ≤ 1 := calc
        r p ^ 2 = |r p| ^ 2 := (sq_abs _).symm
        _ ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hp 2
      simp [f, RadialSpec.smallRadialWeight, p.property, hp, hs]
    · simp [f, RadialSpec.smallRadialWeight, p.property, hp]
      positivity
  · intro p hp
    have hbad : p ∈ B := by
      by_contra hn
      exact hp ⟨⟨p, hn⟩, rfl⟩
    simp [f, RadialSpec.smallRadialWeight, hbad]

private theorem mem_radialPrimes (p : Nat.Primes) (n : ℕ) :
    p ∈ primesThrough n ↔ p.val ≤ n := by simp [primesThrough]

private theorem radialPrimes_tendsto : Tendsto primesThrough atTop atTop := by
  apply tendsto_atTop.mpr
  intro s
  filter_upwards [eventually_ge_atTop (s.sup Subtype.val)] with n hn p hp
  exact (mem_radialPrimes p n).mpr ((Finset.le_sup (f := Subtype.val) hp).trans hn)

private theorem reciprocal_radialPrimes (n : ℕ) :
    (∑ p ∈ primesThrough n, 1 / (p.val : ℝ)) =
      ∑ p ∈ LocalUniformity.primesUpTo n, 1 / (p : ℝ) := by
  classical
  change (∑ p ∈ (Finset.range (n + 1)).subtype Nat.Prime,
    1 / ((p : {p // Nat.Prime p}).val : ℝ)) = _
  rw [sum_subtype_eq_sum_filter (fun p : ℕ => 1 / (p : ℝ))]
  congr 1
  ext p
  simp only [mem_filter, LocalUniformity.primesUpTo, Nat.floor_natCast, mem_range,
    Nat.lt_succ_iff, mem_Icc]
  exact ⟨fun ⟨h, hp⟩ => ⟨⟨hp.pos, h⟩, hp⟩, fun ⟨h, hp⟩ => ⟨h.2, hp⟩⟩

theorem radialCentre_conditional : radialCentreStatement := by
  intro N M a h B r hr
  let S (j : ℕ) := primesThrough (N j) \ primesThrough (M j)
  let w := smallRadialWeight B r
  let E (p : Nat.Primes) := w p ^ 2 / (p.val : ℝ)
  let R (p : Nat.Primes) := 1 / (p.val : ℝ)
  have hsub (j : ℕ) : primesThrough (M j) ⊆ primesThrough (N j) := fun p hp =>
    (mem_radialPrimes p _).mpr (((mem_radialPrimes p _).mp hp).trans (h.2.1 j))
  have hE : Tendsto (fun j => ∑ p ∈ S j, E p) atTop (𝓝 0) := by
    have hs := (smallWeight_summable hr).hasSum.comp radialPrimes_tendsto
    simpa only [S, E, w, Function.comp_apply, sum_sdiff_eq_sub (hsub _), sub_self] using
      (hs.comp h.1).sub (hs.comp (shorter_tendsto h))
  have hR : Tendsto (fun j => ∑ p ∈ S j, R p) atTop (𝓝 (Real.log (1 / (a : ℝ)))) := by
    refine (reciprocalTail h).congr fun j => ?_
    have hP := primes_subset (m := (M j : ℕ)) (n := (N j : ℕ)) (h.2.1 j)
    change _ = ∑ p ∈ primesThrough (N j) \ primesThrough (M j), 1 / (p.val : ℝ)
    rw [sum_sdiff_eq_sub (f := fun p : ℕ => 1 / (p : ℝ)) hP,
      sum_sdiff_eq_sub (hsub j), reciprocal_radialPrimes, reciprocal_radialPrimes]
  have hu : Tendsto (fun j => Real.sqrt ((∑ p ∈ S j, E p) * ∑ p ∈ S j, R p) * 2)
      atTop (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp (hE.mul hR)).mul_const 2
  apply squeeze_zero_norm' (Eventually.of_forall ?_) hu
  intro j
  rw [Real.norm_eq_abs, abs_sub_comm]
  change |(∑ p ∈ primesThrough (N j), w p * valuationMean p) -
    ∑ p ∈ primesThrough (M j), w p * valuationMean p| ≤ _
  rw [← sum_sdiff_eq_sub (hsub j)]
  change |∑ p ∈ S j, w p * valuationMean p| ≤ _
  let U (p : Nat.Primes) := |w p| / (p.val : ℝ)
  have hCS : (∑ p ∈ S j, U p) ^ 2 ≤ (∑ p ∈ S j, E p) * ∑ p ∈ S j, R p :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul (S j) (fun p _ => by dsimp [E]; positivity)
      (fun p _ => by dsimp [R]; positivity) (fun p _ => by
        dsimp [U, E, R]
        rw [div_pow, sq_abs, div_mul_div_comm, mul_one, pow_two (p.val : ℝ)])
  calc
    _ ≤ ∑ p ∈ S j, |w p * valuationMean p| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ S j, U p * 2 := by
      apply sum_le_sum
      intro p _
      have hp : (2 : ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
      have hm : 0 ≤ valuationMean p := by unfold valuationMean; exact one_div_nonneg.mpr (by linarith)
      rw [abs_mul, abs_of_nonneg hm]
      have hb : 1 / ((p.val : ℝ) - 1) ≤ 2 / (p.val : ℝ) := by
        apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
        linarith
      calc
        _ ≤ |w p| * (2 / (p.val : ℝ)) := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
        _ = U p * 2 := by dsimp [U]; ring
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right ((Real.le_sqrt (by
        exact sum_nonneg fun p _ => div_nonneg (abs_nonneg _) (by positivity))
        (by dsimp [E, R]; positivity)).mpr hCS) (by norm_num)

open NoiseDataSpec ZoomSpec MarkExtractionSpec PolynomialSpec PhaseModelSpec ProbabilityTheory
open scoped ENNReal
open ShiftLimits.BinIntensitySpec (WeakLimit)
open private primeMarkMeasure_lintegral squaredAngleMeasure_univ primeAngleEnergy_le from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MarkExtraction
open private posPhaseRotate rotatedPolynomial from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PoweredWord
open private prescribedMarks from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ReadPhase

private def cutoffScale (N M : Positive) (h : M ≤ N) (a : PartSize) : PartSize :=
  if hm : 1 < (M : ℕ) then
    ⟨Real.log (M : ℕ) / Real.log (N : ℕ), by
      have hn : 1 < (N : ℕ) := hm.trans_le h
      have hmp : (1 : ℝ) < (M : ℕ) := by exact_mod_cast hm
      have hnp : (1 : ℝ) < (N : ℕ) := by exact_mod_cast hn
      exact ⟨div_pos (Real.log_pos hmp) (Real.log_pos hnp),
        (div_le_one (Real.log_pos hnp)).mpr
          (Real.log_le_log (zero_lt_one.trans hmp) (by exact_mod_cast h))⟩⟩
  else a

private theorem primeMark_zoom (N M : Positive) (h : M ≤ N) (hm : 1 < (M : ℕ))
    (a : PartSize) (g : Phase) :
    ZoomSpec.zoomIntensity (cutoffScale N M h a) (primeMarkMeasure N g) = primeMarkMeasure M g := by
  classical
  let c := cutoffScale N M h a
  have hc : (c : ℝ) = Real.log (M : ℕ) / Real.log (N : ℕ) := by simp [c, cutoffScale, hm]
  let A (n : Positive) := (Finset.range ((n : ℕ) + 1)).filter Nat.Prime
  have hmem (n : Positive) (p : ℕ) : p ∈ A n ↔ p ≤ (n : ℕ) ∧ p.Prime := by
    simp [A]
  have hlogM : 0 < Real.log (M : ℕ) := Real.log_pos (by exact_mod_cast hm)
  have hlogN : 0 < Real.log (N : ℕ) := Real.log_pos (by exact_mod_cast hm.trans_le h)
  have hcut (p : ℕ) (hp : p.Prime) :
      primePartSize (N : ℕ) p ≤ (c : ℝ) ↔ p ≤ (M : ℕ) := by
    rw [hc]
    simp only [NoiseDataSpec.primePartSize]
    rw [div_le_div_iff_of_pos_right hlogN,
      Real.log_le_log_iff (by exact_mod_cast hp.pos) (by exact_mod_cast M.pos)]
    exact_mod_cast (Iff.rfl : p ≤ (M : ℕ) ↔ p ≤ (M : ℕ))
  have hs (p : ℕ) (hp : p.Prime) (hpM : p ≤ (M : ℕ)) :
      min 1 (primePartSize (N : ℕ) p / (c : ℝ)) = primePartSize (M : ℕ) p := by
    rw [min_eq_right ((div_le_one c.property.1).mpr ((hcut p hp).mpr hpM)),
      hc]
    simp only [NoiseDataSpec.primePartSize, div_div_div_cancel_right₀ hlogN.ne']
  apply Measure.ext
  intro E hE
  let F : MarkedPart → MarkedPart := fun z => (rescaleSize c z.1, z.2)
  have hF : Measurable F :=
    (((continuous_const.min ((continuous_subtype_val.comp continuous_fst).div_const
      (c : ℝ))).subtype_mk _).prodMk continuous_snd).measurable
  have hcutMeas : MeasurableSet {z : MarkedPart | (z.1 : ℝ) ≤ (c : ℝ)} :=
    measurableSet_le (measurable_subtype_coe.comp measurable_fst) measurable_const
  let EA : Set (ℝ × Angle) := (fun z : MarkedPart => ((z.1 : ℝ), z.2)) '' E
  have hEA (z : MarkedPart) : ((z.1 : ℝ), z.2) ∈ EA ↔ z ∈ E := by
    constructor
    · rintro ⟨y, hy, he⟩
      have he' : y = z := Prod.ext (Subtype.ext (congrArg (fun x : ℝ × Angle => x.1) he))
        (congrArg (fun x : ℝ × Angle => x.2) he)
      exact he' ▸ hy
    · exact fun hz => ⟨z, hz, rfl⟩
  let φ (x : ℝ) (θ : Angle) : ℝ≥0∞ := if (x, θ) ∈ EA then 1 else 0
  let ψ (x : ℝ) (θ : Angle) : ℝ≥0∞ :=
    if x ≤ (c : ℝ) then φ (min 1 (x / (c : ℝ))) θ else 0
  change ((primeMarkMeasure N g).restrict {z | (z.1 : ℝ) ≤ (c : ℝ)}).map F E = _
  rw [Measure.map_apply hF hE, Measure.restrict_apply (hF hE),
    ← lintegral_indicator_one ((hF hE).inter hcutMeas), ← lintegral_indicator_one hE]
  have hψ : ∀ z : MarkedPart, ((F ⁻¹' E) ∩ {z | (z.1 : ℝ) ≤ (c : ℝ)}).indicator
      (fun _ => (1 : ℝ≥0∞)) z = ψ z.1 z.2 := by
    intro z
    have he : (min 1 ((z.1 : ℝ) / (c : ℝ)), z.2) ∈ EA ↔ F z ∈ E := hEA (F z)
    simp [ψ, φ, Set.indicator, he, and_comm]
    split <;> simp_all
  have hφ : ∀ z : MarkedPart,
      E.indicator (fun _ => (1 : ℝ≥0∞)) z = φ z.1 z.2 := by
    intro z
    simp [Set.indicator, φ, hEA]
  rw [show ((F ⁻¹' E) ∩ {z | (z.1 : ℝ) ≤ (c : ℝ)}).indicator
      (1 : MarkedPart → ℝ≥0∞) = fun z => ψ z.1 z.2 from funext hψ,
    show E.indicator (1 : MarkedPart → ℝ≥0∞) = fun z => φ z.1 z.2 from funext hφ,
    primeMarkMeasure_lintegral N g ψ, primeMarkMeasure_lintegral M g φ]
  change (∑ p ∈ A N, ((p : ℝ≥0∞)⁻¹) * ψ (primePartSize N p) (NoiseDataSpec.principalAngle (g p))) =
    ∑ p ∈ A M, ((p : ℝ≥0∞)⁻¹) * φ (primePartSize M p) (NoiseDataSpec.principalAngle (g p))
  have heq : A M = (A N).filter (fun p => p ≤ (M : ℕ)) := by
    ext p
    simp only [hmem, mem_filter]
    exact ⟨fun ⟨hp, hpr⟩ => ⟨⟨hp.trans h, hpr⟩, hp⟩, fun ⟨⟨_, hpr⟩, hp⟩ => ⟨hp, hpr⟩⟩
  rw [heq, sum_filter (s := A N) (p := fun p => p ≤ (M : ℕ))]
  apply sum_congr rfl
  intro p hp
  have hpr := ((hmem _ _).mp hp).2
  by_cases hpM : p ≤ (M : ℕ)
  · simp [ψ, hpM, (hcut p hpr).mpr hpM, hs p hpr hpM]
  · simp [ψ, hpM, (hcut p hpr).not.mpr hpM]

private theorem finite_primeMarks (N : Positive) (g : Phase) :
    IsFiniteMeasure (primeMarkMeasure N g) := by
  constructor
  rw [← lintegral_one, primeMarkMeasure_lintegral N g (fun _ _ => 1)]
  simp only [mul_one]
  apply ENNReal.sum_lt_top.mpr
  intro p hp
  have hp' : p.Prime := (mem_filter.mp hp).2
  exact ENNReal.inv_lt_top.mpr (by exact_mod_cast hp'.pos)

private theorem zoomedMarks {N M : ℕ → Positive} {a : PartSize} {g : ℕ → Phase}
    {m : DecisionDataSpec.ResidualMarkData} (h : IsPowerCut N M a) (hm : IsResidualMarkData N g m) :
    (∀ ε > 0, WeakLimit (fun j => ambientStrip (primeMarkMeasure (M j) (g j)) ε)
      (ambientStrip (ZoomSpec.zoomIntensity a (DecisionDataSpec.ResidualMarkData.intensity m)) ε)) ∧
    WeakLimit (fun j => squaredAngleMeasure (primeMarkMeasure (M j) (g j)))
      (squaredAngleMeasure (ZoomSpec.zoomIntensity a (DecisionDataSpec.ResidualMarkData.intensity m)) + ((DecisionDataSpec.ResidualMarkData.jump m) : Measure Angle).map atZero) := by
  let aj (j : ℕ) := cutoffScale (N j) (M j) (h.2.1 j) a
  have hev := (shorter_tendsto h).eventually_gt_atTop 1
  have ha : Tendsto aj atTop (𝓝 a) := by
    apply tendsto_subtype_rng.mpr
    exact h.2.2.congr' (hev.mono fun j hj => by simp [aj, cutoffScale, hj])
  have heq : (fun j => ZoomSpec.zoomIntensity (aj j) (primeMarkMeasure (N j) (g j))) =ᶠ[atTop]
      (fun j => primeMarkMeasure (M j) (g j)) :=
    hev.mono fun j hj => primeMark_zoom _ _ (h.2.1 j) hj a _
  have hmark := prescribedMarks hm
  obtain ⟨hs, hE⟩ := zoomMarkLimits (fun j => primeMarkMeasure (N j) (g j)) (DecisionDataSpec.ResidualMarkData.intensity m) (DecisionDataSpec.ResidualMarkData.jump m) aj a
    hmark.1 ha (fun ε hε => ⟨fun j => by
      letI := finite_primeMarks (N j) (g j)
      unfold ambientStrip
      infer_instance, hmark.2.1 ε hε⟩) (fun j => by
      constructor
      rw [squaredAngleMeasure_univ]
      exact (primeAngleEnergy_le (N j) (g j)).trans_lt ENNReal.ofReal_lt_top) hmark.2.2.1
  constructor
  · intro ε hε φ
    exact (hs ε hε φ).congr' (heq.mono fun j hj =>
      congrArg (fun μ => ∫ x, φ x ∂ambientStrip μ ε) hj)
  · intro φ
    exact (hE φ).congr' (heq.mono fun j hj =>
      congrArg (fun μ => ∫ x, φ x ∂squaredAngleMeasure μ) hj)

private theorem rotatedNoise_map (γ : Circle) (J : ProbabilityMeasure Circle)
    (κ : Kernel PartSize Angle) [IsMarkovKernel κ] {Q : MarkedPartition → ℝ}
    (hQ : AEMeasurable Q (markedPartitionLaw 1 κ : Measure MarkedPartition)) :
    NoiseDataSpec.rotatedNoiseLaw γ J κ Q = (NoiseDataSpec.rotatedNoiseLaw 1 J κ Q).map (fun z => γ * z) := by
  let P := ((J : Measure Circle).prod (markedPartitionLaw 1 κ : Measure MarkedPartition))
  let F (z : Circle × MarkedPartition) := (1 : Circle) * z.1 * Circle.exp (Q z.2)
  have hF : AEMeasurable F P := by
    exact (measurable_fst.const_mul (1 : Circle)).aemeasurable.mul
      ((show Measurable Circle.exp by fun_prop).comp_aemeasurable
        (hQ.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))
  apply ProbabilityMeasure.toMeasure_injective
  simp only [NoiseDataSpec.rotatedNoiseLaw, ProbabilityMeasure.toMeasure_map]
  change Measure.map _ P = Measure.map (fun z : Circle => γ * z) (Measure.map F P)
  rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop : Measurable (fun z : Circle => γ * z)).aemeasurable hF]
  congr 1
  funext z
  simp [F, mul_assoc]

private theorem absorb_noiseRotation (χ : ResidueSpec.ModelCharacter) (w : Phase)
    (l : Positive) (v : ℝ) (ρ : ProbabilityMeasure Circle) (γ : Circle) :
    PhaseModelSpec.poweredPhaseMarkedLaw χ w (polynomialPhasePositionLaw l v) (ρ.map (fun z => γ * z)) =
      PhaseModelSpec.poweredPhaseMarkedLaw χ w (polynomialPhasePositionLaw l v) ρ := by
  let ν := polynomialPhasePositionLaw l v
  let V : Measure (ℝ × Path Circle) := ν
  let R (x : Path Circle) : Path Circle := fun i => γ * x i
  let H := ResidueSpec.residueHaar
  let I := (ShiftLimits.ProcessSpec.iid ρ : Measure (Path Circle))
  have hR : Measurable R := by unfold R; fun_prop
  have hP : Measurable (posPhaseRotate γ) := by unfold posPhaseRotate; fun_prop
  have hnum : Measurable fun z : Circle => γ * z := by fun_prop
  have hiid : (ShiftLimits.ProcessSpec.iid (ρ.map (fun z => γ * z)) : Measure (Path Circle)) =
      I.map R := by
    simp only [ShiftLimits.ProcessSpec.iid, ProbabilityMeasure.toMeasure_map]
    exact (Measure.infinitePi_map_pi _ (fun _ : ℤ => hnum)).symm
  let F (x : ResidueSpec.ProfiniteInt × ((ℝ × Path Circle) × Path Circle)) :=
    (x.1, x.2.1.1, poweredPhaseWord χ w x.1 x.2.1.2 x.2.2)
  have hF : Measurable F := measurablePoweredPhaseSample χ w
  have hν : V.map (posPhaseRotate γ) = V := by
    simpa only [ProbabilityMeasure.toMeasure_map] using
      congrArg ProbabilityMeasure.toMeasure (rotatedPolynomial l v γ)
  apply ProbabilityMeasure.toMeasure_injective
  simp only [PhaseModelSpec.poweredPhaseMarkedLaw, hiid]
  change Measure.map F (H.prod (V.prod (I.map R))) =
    Measure.map F (H.prod (V.prod I))
  have hleft : Measure.map (Prod.map id (Prod.map id R)) (H.prod (V.prod I)) =
      H.prod (V.prod (I.map R)) := by
    rw [← Measure.map_prod_map H (V.prod I)
      measurable_id (measurable_id.prodMap hR),
      ← Measure.map_prod_map V I measurable_id hR]
    simp only [Measure.map_id]
  have hright : Measure.map (Prod.map id (Prod.map (posPhaseRotate γ) id))
      (H.prod (V.prod I)) = H.prod (V.prod I) := by
    rw [← Measure.map_prod_map H (V.prod I)
      measurable_id (hP.prodMap measurable_id),
      ← Measure.map_prod_map V I hP measurable_id]
    simp only [Measure.map_id, hν]
  rw [← hleft, ← hright, Measure.map_map hF (measurable_id.prodMap (measurable_id.prodMap hR)),
    Measure.map_map hF (measurable_id.prodMap (hP.prodMap measurable_id))]
  congr 1
  funext x
  exact Prod.ext rfl (Prod.ext rfl (funext fun i => by
    simp [F, R, posPhaseRotate, PhaseModelSpec.poweredPhaseWord, mul_left_comm, mul_comm, mul_assoc]))

open private residuePhaseConvergence liftedResidueMoment residueMoment_power
  residueMoment_tendsto signedDecisions_dvd from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ReadPhase

private theorem liftShorterLimit {f : Phase} {N M : ℕ → Positive} {a : PartSize}
    (hd : IsSimultaneousPowerDecision f N) (h : IsPowerCut N M a)
    (hne : (decidedPowers f N).Nonempty) (μ : MarkedLaw Circle)
    (hpow : Tendsto (fun j => residuePhaseEmpirical (f ^ (firstDecidedPower f N hne : ℕ))
      (M j)) atTop (𝓝 (residuePhaseMarginal μ))) :
    Tendsto (fun j => residuePhaseEmpirical f (M j)) atTop
      (𝓝 (residuePhaseMarginal (liftMarkedPhase (firstDecidedPower f N hne) μ))) := by
  apply tendsto_of_strictSubsequences
  intro s hs
  obtain ⟨r, hr, hd'⟩ := extractSimultaneousPowerDecisions f (M ∘ s)
    ((shorter_tendsto h).comp hs.tendsto_atTop)
  have he := decisions_on_subsequence hd h (hs.comp hr) hd'
  let b := firstDecidedPower f N hne
  refine ⟨r, ?_⟩
  change Tendsto (fun j => residuePhaseEmpirical f (M (s (r j)))) atTop
    (𝓝 (residuePhaseMarginal (liftMarkedPhase b μ)))
  apply residuePhaseConvergence
  intro q z H e
  rw [liftedResidueMoment]
  split_ifs with he'
  · simp_rw [residueMoment_power f _ b q z H e he']
    exact residueMoment_tendsto (hpow.comp (hs.comp hr).tendsto_atTop) q z H _
  · push Not at he'
    obtain ⟨i, hi, hnd⟩ := he'
    refine offSubgroup f (M ∘ s ∘ r) hd' q z H e ⟨i, hi, fun hm => hnd
      ((signedDecisions_dvd hd hne _).mp ?_)⟩
    change DecisionDataSpec.decidedPowers f (M ∘ s ∘ r) =
      DecisionDataSpec.decidedPowers f N at he
    change e i ∈ DecisionDataSpec.signedDecidedPowers f (M ∘ s ∘ r) at hm
    change e i ∈ DecisionDataSpec.signedDecidedPowers f N
    unfold DecisionDataSpec.signedDecidedPowers at hm ⊢
    rwa [he] at hm

set_option maxHeartbeats 600000 in
theorem movingLimit_conditional : movingLimitStatement := by
  intro f N M a _ hd h hne χ freq w d β centre m b hdata l v hscale
  let g := movingResidual (f ^ (b : ℕ)) χ w freq
  obtain ⟨ha, _, _, hw, hrow, _, hm⟩ := hdata
  obtain ⟨hstrip, hE⟩ := zoomedMarks h hm
  have hi := zoomAdmissible (DecisionDataSpec.ResidualMarkData.intensity m) a hm.1
  obtain ⟨J, hJ, _⟩ := jumpLawExistsUnique (DecisionDataSpec.ResidualMarkData.jump m)
  obtain ⟨ρ, ⟨κ, hκ, Q, hdis, hQ, he⟩, _⟩ := zoomNoiseExistsUnique (DecisionDataSpec.ResidualMarkData.intensity m) a J hm.1
  letI := hκ
  refine ⟨J, ρ, hJ, ⟨κ, hκ, Q, hdis, hQ, he⟩, liftShorterLimit hd h hne _ ?_⟩
  apply tendsto_of_strictSubsequences
  intro s hs
  obtain ⟨γ, r, hr, hγ⟩ := SeqCompactSpace.tendsto_subseq
    (fun j => NoiseDataSpec.noiseRotation (primeMarkMeasure (M (s j)) (g (s j))))
  let σ := s ∘ r
  have hσ := (hs.comp hr).tendsto_atTop
  have haM := restrict_approx h ha
  obtain ⟨C, hC⟩ := haM.2
  have ha' : IsFixedCharacterApproximation (f ^ (b : ℕ)) (M ∘ σ) χ (freq ∘ σ) :=
    ⟨haM.1.comp hσ, C, hσ.eventually hC⟩
  obtain ⟨D, hD⟩ := hrow.2.2.2
  have hrow' : ShiftLimits.Phase.RowConditions (fun j => (M (σ j) : ℕ))
      (movingResidual (f ^ (b : ℕ)) χ w (freq ∘ σ)) :=
    ⟨fun j => (M (σ j)).pos, ha'.1, fun p hp => (hrow.2.2.1 p hp).comp hσ,
      D, fun j => (delta_mono (h.2.1 (σ j)) _ _).trans (hD (σ j))⟩
  have hmarks : MarkedLimitSpec.PrescribedMarkLimits
      (fun j => primeMarkMeasure (M (σ j)) (g (σ j)))
      (ZoomSpec.zoomIntensity a (DecisionDataSpec.ResidualMarkData.intensity m)) (DecisionDataSpec.ResidualMarkData.jump m) γ :=
    ⟨hi, fun ε hε φ => (hstrip ε hε φ).comp hσ, fun φ => (hE φ).comp hσ, hγ⟩
  have hpow := movingPoweredWordLimit (f ^ (b : ℕ)) (M ∘ σ) χ w (freq ∘ σ) l v ha'
    ⟨hscale.1.comp hσ, hscale.2.comp hσ⟩ hw hrow' (ZoomSpec.zoomIntensity a (DecisionDataSpec.ResidualMarkData.intensity m))
    (DecisionDataSpec.ResidualMarkData.jump m) γ hmarks κ Q J hdis hQ hJ
  rw [rotatedNoise_map γ J κ hQ.1.aemeasurable, ← he, absorb_noiseRotation] at hpow
  have hcont : Continuous ReadPhaseSpec.residuePhaseMarginal :=
    ProbabilityMeasure.continuous_map (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  have hp := hcont.continuousAt.tendsto.comp hpow.2
  refine ⟨r, ?_⟩
  change Tendsto (fun j => ReadPhaseSpec.residuePhaseMarginal
    (markedEmpiricalLaw (f ^ (b : ℕ)).circleExtend (M (s (r j))))) atTop
      (𝓝 (ReadPhaseSpec.residuePhaseMarginal
        (PhaseModelSpec.poweredPhaseMarkedLaw χ w (polynomialPhasePositionLaw l v) ρ)))
  rw [← phaseExtension (f ^ (b : ℕ))]
  exact hp

end
end ComplexShiftLimits.PowerCuts

theorem _root_.«ComplexShiftLimits».«PowerCuts».«approximationSubgroup» : _root_.«ComplexShiftLimits».«PowerCutsSpec».«approximationSubgroupStatement» :=
  @_root_.«ComplexShiftLimits».«PowerCuts».«approximationSubgroup_conditional»
theorem _root_.«ComplexShiftLimits».«PowerCuts».«haarLimit» : _root_.«ComplexShiftLimits».«PowerCutsSpec».«haarLimitStatement» :=
  @_root_.«ComplexShiftLimits».«PowerCuts».«haarLimit_conditional»
theorem _root_.«ComplexShiftLimits».«PowerCuts».«movingLimit» : _root_.«ComplexShiftLimits».«PowerCutsSpec».«movingLimitStatement» :=
  @_root_.«ComplexShiftLimits».«PowerCuts».«movingLimit_conditional»
theorem _root_.«ComplexShiftLimits».«PowerCuts».«primeTail» : _root_.«ComplexShiftLimits».«PowerCutsSpec».«primeTailStatement» :=
  @_root_.«ComplexShiftLimits».«PowerCuts».«primeTail_conditional»
theorem _root_.«ComplexShiftLimits».«PowerCuts».«radialCentre» : _root_.«ComplexShiftLimits».«PowerCutsSpec».«radialCentreStatement» :=
  @_root_.«ComplexShiftLimits».«PowerCuts».«radialCentre_conditional»
