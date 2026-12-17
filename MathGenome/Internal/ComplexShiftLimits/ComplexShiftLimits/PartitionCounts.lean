import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PartitionCounts
import MathGenome.Internal.ShiftLimits.ShiftLimits.Ranked.TruncatedLists
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.Tannery

open Filter MeasureTheory Set
open scoped Topology ENNReal BoundedContinuousFunction NNReal
open ShiftLimits.ListsSpec ShiftLimits.BinLawsSpec

namespace ComplexShiftLimits

open PartitionCountsSpec
noncomputable section

open private measurable_stickBinCounts tendsto_of_factorialMoments
  from MathGenome.Internal.ShiftLimits.ShiftLimits.Ranked.BinLaws
open private GoodList GoodList.retained_count meshBins meshBins_isBinning decode decode_dist
  from MathGenome.Internal.ShiftLimits.ShiftLimits.Ranked.TruncatedLists
open private lengthSequence_norm_eq_tsum_abs
  from MathGenome.Internal.ShiftLimits.ShiftLimits.Ranked.RankMeasurable

private abbrev CountBox (r M : ℕ) := Fin r → Fin (M + 1)
private abbrev entries {r M : ℕ} (x : CountBox r M) : Fin r → ℕ := fun i => x i

private theorem binCount_le {δ : ℝ} {r : ℕ} {B : Fin r → Set ℝ}
    (hδ : 0 < δ) (hB : IsBinning δ B) {a : LengthSequence} (ha : RankedPartition a)
    (j : Fin r) : stickBinCounts B a j ≤ ⌊1 / δ⌋₊ := by
  apply Nat.le_floor
  have hsub : {i | a i ∈ B j} ⊆ {i | δ < a i} := fun _ hi => (hB.1 j hi).1
  exact (Nat.cast_le.mpr (Set.ncard_le_ncard hsub
    (ShiftLimits.finite_lengthIndices_above (lp.memℓp a) hδ))).trans
      (GoodList.retained_count (show GoodList a from ha) hδ)

private theorem integral_counts {δ : ℝ} {r M : ℕ} {B : Fin r → Set ℝ}
    (hB : IsBinning δ B) (μ : FiniteMeasure LengthSequence)
    (hμ : ∀ᵐ a ∂(μ : Measure LengthSequence), ∀ i, stickBinCounts B a i ≤ M)
    (f : (Fin r → ℕ) → ℝ) :
    (∫ a, f (stickBinCounts B a) ∂(μ : Measure LengthSequence)) =
      ∑ x : CountBox r M, f (entries x) * countMass B (entries x) μ := by
  classical
  let E (x : CountBox r M) := {a : LengthSequence | stickBinCounts B a = entries x}
  have hE (x : CountBox r M) : MeasurableSet (E x) :=
    measurableSet_eq_fun (measurable_stickBinCounts hB) measurable_const
  let g (x : CountBox r M) := (E x).indicator fun _ => f (entries x)
  have hg (x : CountBox r M) : Integrable (g x) (μ : Measure LengthSequence) :=
    (integrable_const _).indicator (hE x)
  calc
    _ = ∫ a, ∑ x, g x a ∂(μ : Measure LengthSequence) := by
      apply integral_congr_ae
      filter_upwards [hμ] with a ha
      let x : CountBox r M := fun i => ⟨stickBinCounts B a i, Nat.lt_succ_of_le (ha i)⟩
      have hx : entries x = stickBinCounts B a := rfl
      rw [Finset.sum_eq_single x]
      · simp [g, E, hx]
      · intro y _ hy
        apply indicator_of_notMem
        intro hey
        apply hy
        funext i
        exact Fin.ext (congrFun (hey.symm.trans hx.symm) i)
      · simp
    _ = _ := by
      rw [integral_finsetSum _ (fun x _ => hg x)]
      apply Finset.sum_congr rfl
      intro x _
      rw [integral_indicator (hE x), setIntegral_const, smul_eq_mul, mul_comm]
      rfl

private theorem moment_eq_sum {δ : ℝ} (hδ : 0 < δ) {r : ℕ} {B : Fin r → Set ℝ}
    (hB : IsBinning δ B) (σ : FiniteMeasure LengthSequence)
    (hs : ∀ᵐ a ∂(σ : Measure LengthSequence), RankedPartition a) (k : Fin r → ℕ) :
    countMoment B k σ = ∑ x : CountBox r ⌊1 / δ⌋₊,
      (mixedFactorial k (entries x) : ℝ) * countMass B (entries x) σ :=
  integral_counts hB σ (hs.mono (fun _ ha j => binCount_le hδ hB ha j))
    (fun x => (mixedFactorial k x : ℝ))

private theorem countMass_eq_zero {δ : ℝ} (hδ : 0 < δ) {r : ℕ} {B : Fin r → Set ℝ}
    (hB : IsBinning δ B) (σ : FiniteMeasure LengthSequence)
    (hs : ∀ᵐ a ∂(σ : Measure LengthSequence), RankedPartition a)
    {x : Fin r → ℕ} (hx : ¬∀ j, x j ≤ ⌊1 / δ⌋₊) : countMass B x σ = 0 := by
  have hzero : ∀ᵐ a ∂(σ : Measure LengthSequence), stickBinCounts B a ≠ x := by
    filter_upwards [hs] with a ha
    exact fun he => hx (he ▸ fun j => binCount_le hδ hB ha j)
  have hnull : (σ : Measure LengthSequence) {a | stickBinCounts B a = x} = 0 := by
    simpa only [not_ne_iff] using (ae_iff.mp hzero)
  simp [countMass, measureReal_def, hnull]

theorem countConvergenceIffMoments : countConvergenceIffMomentsStatement := by
  intro μ ν hμ hν
  constructor
  · intro hc δ hδ hδ₁ r B hB k
    simp only [moment_eq_sum hδ hB _ (hμ _), moment_eq_sum hδ hB ν hν]
    exact tendsto_finsetSum _ fun x _ => tendsto_const_nhds.mul (hc δ hδ hδ₁ r B hB _)
  · intro hm δ hδ hδ₁ r B hB x
    by_cases hx : ∀ j, x j ≤ ⌊1 / δ⌋₊
    · let y : CountBox r ⌊1 / δ⌋₊ := fun j => ⟨x j, Nat.lt_succ_of_le (hx j)⟩
      have ht (k : CountBox r ⌊1 / δ⌋₊) := hm δ hδ hδ₁ r B hB (entries k)
      simp only [moment_eq_sum hδ hB _ (hμ _), moment_eq_sum hδ hB ν hν] at ht
      exact tendsto_of_factorialMoments (p := fun n y => countMass B (entries y) (μ n))
        (q := fun y => countMass B (entries y) ν) ht y
    · simpa only [countMass_eq_zero hδ hB _ (hμ _) hx, countMass_eq_zero hδ hB ν hν hx]
        using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))


private theorem tendsto_of_lipschitz_integrals {μ : ℕ → FiniteMeasure LengthSequence}
    {ν : FiniteMeasure LengthSequence}
    (h : ∀ f : LengthSequence →ᵇ ℝ, (∃ L, LipschitzWith L f) →
      Tendsto (fun n => ∫ a, f a ∂(μ n : Measure LengthSequence)) atTop
        (𝓝 (∫ a, f a ∂(ν : Measure LengthSequence)))) : Tendsto μ atTop (𝓝 ν) := by
  have hmReal : Tendsto (fun n => ((μ n).mass : ℝ)) atTop (𝓝 (ν.mass : ℝ)) := by
    have := h (BoundedContinuousFunction.const _ 1) ⟨0, LipschitzWith.const' _⟩
    simpa [integral_const, measureReal_def, ← FiniteMeasure.ennreal_mass] using this
  have hm : Tendsto (fun n => (μ n).mass) atTop (𝓝 ν.mass) :=
    NNReal.tendsto_coe.mp hmReal
  by_cases hν : ν = 0
  · subst ν
    exact FiniteMeasure.tendsto_zero_of_tendsto_zero_mass (by simpa using hm)
  · refine FiniteMeasure.tendsto_of_tendsto_normalize_testAgainstNN_of_tendsto_mass ?_ hm
    apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
    intro f ⟨C, hC⟩ ⟨L, hL⟩
    let g : LengthSequence →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨f, hL.continuous⟩ C hC
    have he (σ : FiniteMeasure LengthSequence) (hs : σ ≠ 0) :
        (∫ a, f a ∂(σ.normalize : Measure LengthSequence)) =
          (σ.mass : ℝ)⁻¹ * ∫ a, g a ∂(σ : Measure LengthSequence) := by
      rw [σ.toMeasure_normalize_eq_of_nonzero hs, integral_smul_nnreal_measure]
      simp [g, NNReal.smul_def, smul_eq_mul]
    have hn : ∀ᶠ n in atTop, μ n ≠ 0 :=
      (hm.eventually_ne (ν.mass_nonzero_iff.mpr hν)).mono fun n hn =>
        (FiniteMeasure.mass_nonzero_iff _).mp hn
    rw [he ν hν]
    refine ((hmReal.inv₀ ?_).mul (h g ⟨L, hL⟩)).congr' ?_
    · exact_mod_cast ν.mass_nonzero_iff.mpr hν
    · exact hn.mono (fun n hn => (he (μ n) hn).symm)

private theorem integral_map_truncate (μ : FiniteMeasure LengthSequence) (δ : ℝ)
    (f : LengthSequence →ᵇ ℝ) :
    (∫ a, f a ∂(μ.map (truncateLengths δ) : Measure LengthSequence)) =
      ∫ a, f (truncateLengths δ a) ∂(μ : Measure LengthSequence) :=
  integral_map (ShiftLimits.measurable_truncateLengths δ).aemeasurable
    f.continuous.measurable.aestronglyMeasurable

private theorem mass_tendsto_of_counts {μ : ℕ → FiniteMeasure LengthSequence}
    {ν : FiniteMeasure LengthSequence} (hc : CountsConverge μ ν) :
    Tendsto (fun n => (μ n : Measure LengthSequence).real univ) atTop
      (𝓝 ((ν : Measure LengthSequence).real univ)) := by
  let B : Fin 0 → Set ℝ := Fin.elim0
  have hB : IsBinning (1 / 2) B := ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  simpa [countMass, Subsingleton.elim (stickBinCounts B _) (Fin.elim0 : Fin 0 → ℕ)]
    using hc (1 / 2) (by norm_num) (by norm_num) 0 B hB Fin.elim0

private theorem truncatedIntegral_convergence {μ : ℕ → FiniteMeasure LengthSequence}
    {ν : FiniteMeasure LengthSequence}
    (hμ : ∀ n, ∀ᵐ a ∂(μ n : Measure LengthSequence), RankedPartition a)
    (hν : ∀ᵐ a ∂(ν : Measure LengthSequence), RankedPartition a)
    (hc : CountsConverge μ ν) {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1)
    (f : LengthSequence →ᵇ ℝ) {L : ℝ≥0} (hL : LipschitzWith L f) :
    Tendsto (fun n => ∫ a, f (truncateLengths δ a) ∂(μ n : Measure LengthSequence)) atTop
      (𝓝 (∫ a, f (truncateLengths δ a) ∂(ν : Measure LengthSequence))) := by
  have hmass := mass_tendsto_of_counts hc
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C := (ν : Measure LengthSequence).real univ + 1
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨r, hr⟩ := exists_nat_gt (max 1 ((L : ℝ) * ((1 - δ) / δ) * C / (ε / 3)))
  have hr₀ : 0 < r := by
    have hh := (le_max_left (1 : ℝ) _).trans_lt hr
    exact_mod_cast zero_lt_one.trans hh
  have hsmall : (L : ℝ) * (((1 - δ) / (r : ℝ)) / δ) * C < ε / 3 := by
    have hh := (le_max_right (1 : ℝ) _).trans_lt hr
    rw [div_lt_iff₀ (by positivity : 0 < ε / 3)] at hh
    calc
      _ = ((L : ℝ) * ((1 - δ) / δ) * C) / (r : ℝ) := by ring
      _ < _ := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  let B := meshBins δ r
  let g (x : Fin r → ℕ) := f (decode δ r x)
  have hB : IsBinning δ B := meshBins_isBinning hδ₁ hr₀
  have approx (σ : FiniteMeasure LengthSequence)
      (hs : ∀ᵐ a ∂(σ : Measure LengthSequence), RankedPartition a)
      (hsC : (σ : Measure LengthSequence).real univ ≤ C) :
      dist (∫ a, f (truncateLengths δ a) ∂(σ : Measure LengthSequence))
        (∫ a, g (stickBinCounts B a) ∂(σ : Measure LengthSequence)) < ε / 3 := by
    have hf : Integrable (fun a => f (truncateLengths δ a)) (σ : Measure LengthSequence) :=
      Integrable.of_bound (f.continuous.measurable.comp
        (ShiftLimits.measurable_truncateLengths δ)).aestronglyMeasurable ‖f‖
        (Eventually.of_forall fun _ => f.norm_coe_le_norm _)
    have hg : Integrable (fun a => g (stickBinCounts B a)) (σ : Measure LengthSequence) :=
      Integrable.of_bound ((measurable_of_countable g).comp
        (measurable_stickBinCounts hB)).aestronglyMeasurable ‖f‖
        (Eventually.of_forall fun _ => f.norm_coe_le_norm _)
    rw [dist_eq_norm, ← integral_sub hf hg]
    have hbound : ∀ᵐ a ∂(σ : Measure LengthSequence),
        ‖f (truncateLengths δ a) - g (stickBinCounts B a)‖ ≤
          (L : ℝ) * (((1 - δ) / (r : ℝ)) / δ) := by
      filter_upwards [hs] with a ha
      rw [← dist_eq_norm]
      exact (hL.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left
        (by simpa only [dist_eq_norm] using decode_dist hδ hδ₁ hr₀ (show GoodList a from ha))
        (by positivity))
    exact ((norm_integral_le_of_norm_le_const hbound).trans
      (mul_le_mul_of_nonneg_left hsC (by positivity [sub_pos.mpr hδ₁]))).trans_lt hsmall
  have hmid : Tendsto (fun n => ∫ a, g (stickBinCounts B a) ∂(μ n : Measure LengthSequence))
      atTop (𝓝 (∫ a, g (stickBinCounts B a) ∂(ν : Measure LengthSequence))) := by
    have he (σ : FiniteMeasure LengthSequence)
        (hs : ∀ᵐ a ∂(σ : Measure LengthSequence), RankedPartition a) :=
      integral_counts (M := ⌊1 / δ⌋₊) hB σ (hs.mono (fun a ha j => binCount_le hδ hB ha j)) g
    simp only [he _ (hμ _), he ν hν]
    exact tendsto_finsetSum _ fun x _ => tendsto_const_nhds.mul (hc δ hδ hδ₁ r B hB _)
  filter_upwards [(Metric.tendsto_nhds.mp hmid) (ε / 3) (by positivity),
    hmass.eventually_le_const (by dsimp [C]; linarith : (ν : Measure LengthSequence).real univ < C)]
    with n hn hCn
  have h₁ := approx (μ n) (hμ n) hCn
  have h₂ := approx ν hν (by dsimp [C]; linarith)
  apply (dist_triangle _ (∫ a, g (stickBinCounts B a) ∂(μ n : Measure LengthSequence)) _).trans_lt
  have htri := dist_triangle
    (∫ a, g (stickBinCounts B a) ∂(μ n : Measure LengthSequence))
    (∫ a, g (stickBinCounts B a) ∂(ν : Measure LengthSequence))
    (∫ a, f (truncateLengths δ a) ∂(ν : Measure LengthSequence))
  rw [dist_comm (∫ a, g (stickBinCounts B a) ∂(ν : Measure LengthSequence))] at htri
  linarith

theorem truncatedPartitionConvergence : truncatedPartitionConvergenceStatement := by
  intro μ ν hμ hν hc δ hδ hδ₁
  apply tendsto_of_lipschitz_integrals
  rintro f ⟨L, hL⟩
  simp only [integral_map_truncate]
  exact truncatedIntegral_convergence hμ hν hc hδ hδ₁ f hL


private def smallCut (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)

private theorem smallCut_pos (n : ℕ) : 0 < smallCut n := by unfold smallCut; positivity
private theorem smallCut_lt_one (n : ℕ) : smallCut n < 1 := by
  unfold smallCut
  have hn : 0 ≤ (n : ℝ) := by positivity
  exact (div_lt_iff₀ (by positivity)).mpr (by linarith)

private theorem smallCut_tendsto : Tendsto smallCut atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ))
  convert (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
    (tendsto_add_atTop_nat 1) using 1
  ext n
  simp [Nat.cast_add]
  ring

private theorem discard_apply (δ : ℝ) (a : LengthSequence) (i : ℕ) :
    (a - truncateLengths δ a) i = if a i ≤ δ then a i else 0 := by
  rw [lp.coeFn_sub, Pi.sub_apply, ShiftLimits.truncateLengths_apply]
  by_cases hi : δ < a i <;> simp [hi, le_of_not_gt, not_le.mpr]

private theorem discard_norm_mono {a : LengthSequence} (ha : ∀ i, 0 ≤ a i)
    {s t : ℝ} (hst : s ≤ t) :
    ‖a - truncateLengths s a‖ ≤ ‖a - truncateLengths t a‖ := by
  simp only [lengthSequence_norm_eq_tsum_abs]
  refine (lp.memℓp _).summable_of_one.abs.tsum_le_tsum ?_ (lp.memℓp _).summable_of_one.abs
  intro i
  simp only [discard_apply]
  split_ifs with hs ht ht
  all_goals (simp_all [abs_of_nonneg]; try linarith)

private theorem mass_split (δ : ℝ) {a : LengthSequence} (ha : ∀ i, 0 ≤ a i) :
    ‖a - truncateLengths δ a‖ + ‖truncateLengths δ a‖ = ∑' i, a i := by
  simp only [lengthSequence_norm_eq_tsum_abs]
  rw [← Summable.tsum_add (lp.memℓp _).summable_of_one.abs (lp.memℓp _).summable_of_one.abs]
  apply tsum_congr
  intro i
  rw [discard_apply, ShiftLimits.truncateLengths_apply]
  by_cases h : δ < a i
  · simp [h, not_le.mpr h, abs_of_nonneg (ha i)]
  · simp [h, le_of_not_gt h, abs_of_nonneg (ha i)]

private theorem discard_tendsto_zero {a : LengthSequence} (ha : ∀ i, 0 ≤ a i) :
    Tendsto (fun n => ‖a - truncateLengths (smallCut n) a‖) atTop (𝓝 0) := by
  have h (i : ℕ) : Tendsto (fun n => |(a - truncateLengths (smallCut n) a) i|)
      atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    by_cases hi : a i = 0
    · exact Eventually.of_forall fun n => by change 0 = |(a - truncateLengths (smallCut n) a) i|; simp [discard_apply, hi]
    · filter_upwards [smallCut_tendsto.eventually_lt_const (lt_of_le_of_ne (ha i) (Ne.symm hi))]
        with n hn
      simp [discard_apply, not_le.mpr hn]
  have ht := tendsto_tsum_of_dominated_convergence (lp.memℓp a).summable_of_one.abs h
    (Eventually.of_forall fun n i => by rw [discard_apply]; split <;> simp)
  simpa only [lengthSequence_norm_eq_tsum_abs, tsum_zero] using ht

private theorem discard_integrable (σ : FiniteMeasure LengthSequence)
    (hs : ∀ᵐ a ∂(σ : Measure LengthSequence), RankedPartition a) (δ : ℝ) :
    Integrable (fun a => ‖a - truncateLengths δ a‖) (σ : Measure LengthSequence) :=
  Integrable.of_bound (measurable_id.sub
    (ShiftLimits.measurable_truncateLengths δ)).norm.aestronglyMeasurable 1
    (hs.mono fun a ha => by
      have := mass_split δ ha.1
      rw [norm_norm]
      linarith [ha.2.2, norm_nonneg (truncateLengths δ a)])

private theorem mean_discard_tendsto_zero (σ : FiniteMeasure LengthSequence)
    (hs : ∀ᵐ a ∂(σ : Measure LengthSequence), RankedPartition a) :
    Tendsto (fun n => ∫ a, ‖a - truncateLengths (smallCut n) a‖ ∂(σ : Measure LengthSequence))
      atTop (𝓝 0) := by
  rw [← integral_zero (α := LengthSequence) (μ := (σ : Measure LengthSequence)) (G := ℝ)]
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
  · exact fun n => (discard_integrable σ hs (smallCut n)).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    filter_upwards [hs] with a ha
    rw [norm_norm]
    linarith [mass_split (smallCut n) ha.1, ha.2.2, norm_nonneg (truncateLengths (smallCut n) a)]
  · exact hs.mono (fun _ ha => discard_tendsto_zero ha.1)

private theorem integral_discard_error (σ : FiniteMeasure LengthSequence)
    (hs : ∀ᵐ a ∂(σ : Measure LengthSequence), RankedPartition a)
    (f : LengthSequence →ᵇ ℝ) {L : ℝ≥0} (hL : LipschitzWith L f) (δ : ℝ) :
    dist (∫ a, f a ∂(σ : Measure LengthSequence))
      (∫ a, f (truncateLengths δ a) ∂(σ : Measure LengthSequence)) ≤
        (L : ℝ) * (∫ a, ‖a - truncateLengths δ a‖ ∂(σ : Measure LengthSequence)) := by
  have hf : Integrable (fun a => f (truncateLengths δ a)) (σ : Measure LengthSequence) :=
    Integrable.of_bound (f.continuous.measurable.comp
      (ShiftLimits.measurable_truncateLengths δ)).aestronglyMeasurable ‖f‖
      (Eventually.of_forall fun _ => f.norm_coe_le_norm _)
  rw [dist_eq_norm, ← integral_sub (f.integrable (μ := (σ : Measure LengthSequence))) hf, ← integral_const_mul]
  apply norm_integral_le_of_norm_le ((discard_integrable σ hs δ).const_mul _)
  filter_upwards with a
  simpa only [dist_eq_norm] using hL.dist_le_mul a (truncateLengths δ a)

theorem partitionConvergence : partitionConvergenceStatement := by
  intro μ ν hμ hν hc htail
  apply tendsto_of_lipschitz_integrals
  rintro f ⟨L, hL⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η := ε / (3 * ((L : ℝ) + 1))
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨δ₁, hδ₁, hδ₁', hn₁⟩ := htail η hη
  obtain ⟨j, hj⟩ := ((mean_discard_tendsto_zero ν hν).eventually_lt_const hη).exists
  let δ := min δ₁ (smallCut j)
  have hδ : 0 < δ := lt_min hδ₁ (smallCut_pos j)
  have hδ' : δ < 1 := (min_le_left _ _).trans_lt hδ₁'
  have hνtail : (∫ a, ‖a - truncateLengths δ a‖ ∂(ν : Measure LengthSequence)) < η :=
    (integral_mono_ae (discard_integrable ν hν δ) (discard_integrable ν hν _)
      (hν.mono fun _ ha => discard_norm_mono ha.1 (min_le_right _ _))).trans_lt hj
  have hsmall : (L : ℝ) * η < ε / 3 := by
    dsimp [η]
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith [show 0 ≤ (L : ℝ) by positivity]
  have hm := truncatedIntegral_convergence hμ hν hc hδ hδ' f hL
  filter_upwards [hn₁, (Metric.tendsto_nhds.mp hm) (ε / 3) (by positivity)] with n hn hmid
  have hνerr := (integral_discard_error ν hν f hL δ).trans_lt
    ((mul_le_mul_of_nonneg_left hνtail.le (by positivity)).trans_lt hsmall)
  have hμtail : (∫ a, ‖a - truncateLengths δ a‖ ∂(μ n : Measure LengthSequence)) < η :=
    (integral_mono_ae (discard_integrable (μ n) (hμ n) δ) (discard_integrable (μ n) (hμ n) _)
      ((hμ n).mono fun _ ha => discard_norm_mono ha.1 (min_le_left _ _))).trans_lt hn
  have hμerr := (integral_discard_error (μ n) (hμ n) f hL δ).trans_lt
    ((mul_le_mul_of_nonneg_left hμtail.le (by positivity)).trans_lt hsmall)
  apply (dist_triangle _ (∫ a, f (truncateLengths δ a) ∂(μ n : Measure LengthSequence)) _).trans_lt
  have htri := dist_triangle
    (∫ a, f (truncateLengths δ a) ∂(μ n : Measure LengthSequence))
    (∫ a, f (truncateLengths δ a) ∂(ν : Measure LengthSequence))
    (∫ a, f a ∂(ν : Measure LengthSequence))
  rw [dist_comm (∫ a, f (truncateLengths δ a) ∂(ν : Measure LengthSequence))] at htri
  linarith


theorem partitionConvergenceOfMassOne : partitionConvergenceOfMassOneStatement := by
  intro μ ν hμ hν hc
  have hν' : ∀ᵐ a ∂(ν : Measure LengthSequence), RankedPartition a :=
    hν.mono fun _ ha => ha.1
  refine partitionConvergence μ ν hμ hν' hc ?_
  intro ε hε
  obtain ⟨j, hj⟩ := ((mean_discard_tendsto_zero ν hν').eventually_lt_const hε).exists
  let δ := smallCut j
  refine ⟨δ, smallCut_pos j, smallCut_lt_one j, ?_⟩
  let g : LengthSequence → ℝ := fun a => min ‖a‖ 1
  have hg (a : LengthSequence) : g a ∈ Icc 0 1 := ⟨le_min (norm_nonneg _) zero_le_one, min_le_right _ _⟩
  let f : LengthSequence →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨g, continuous_norm.min continuous_const⟩ 1 (fun a b => by
      change dist (g a) (g b) ≤ 1
      rw [Real.dist_eq, abs_le]
      have ha := hg a
      have hb := hg b
      exact ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩)
  have hclip {a : LengthSequence} (ha : RankedPartition a) :
      f (truncateLengths δ a) = ‖truncateLengths δ a‖ := by
    change min ‖truncateLengths δ a‖ 1 = _
    have he := mass_split δ ha.1
    exact min_eq_left (by linarith [ha.2.2, norm_nonneg (a - truncateLengths δ a)])
  have hcalc (σ : FiniteMeasure LengthSequence)
      (hs : ∀ᵐ a ∂(σ : Measure LengthSequence), RankedPartition a) :
      (∫ a, ‖a - truncateLengths δ a‖ ∂(σ : Measure LengthSequence)) ≤
      (∫ a, 1 - f (truncateLengths δ a) ∂(σ : Measure LengthSequence)) := by
    have hi : Integrable (fun a => f (truncateLengths δ a)) (σ : Measure LengthSequence) :=
      Integrable.of_bound (f.continuous.measurable.comp
        (ShiftLimits.measurable_truncateLengths δ)).aestronglyMeasurable ‖f‖
        (Eventually.of_forall fun _ => f.norm_coe_le_norm _)
    apply integral_mono_ae (discard_integrable σ hs δ) ((integrable_const _).sub hi)
    filter_upwards [hs] with a ha
    change ‖a - truncateLengths δ a‖ ≤ 1 - f (truncateLengths δ a)
    rw [hclip ha]
    linarith [mass_split δ ha.1, ha.2.2]
  have hlimeq : (∫ a, 1 - f (truncateLengths δ a) ∂(ν : Measure LengthSequence)) =
      ∫ a, ‖a - truncateLengths δ a‖ ∂(ν : Measure LengthSequence) := by
    apply integral_congr_ae
    filter_upwards [hν] with a ha
    rw [hclip ha.1]
    linarith [mass_split δ ha.1.1, ha.2]
  let f' : LengthSequence →ᵇ ℝ := BoundedContinuousFunction.const _ 1 - f
  have h := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp
    (truncatedPartitionConvergence μ ν hμ hν' hc δ (smallCut_pos j) (smallCut_lt_one j)) f'
  simp only [integral_map_truncate] at h
  simp only [f', BoundedContinuousFunction.sub_apply, BoundedContinuousFunction.const_apply] at h
  rw [hlimeq] at h
  exact (h.eventually_lt_const hj).mono fun n hn => (hcalc (μ n) (hμ n)).trans_lt hn

theorem partitionLawDetermined : partitionLawDeterminedStatement := by
  intro μ ν hμ hν hm
  have hc : CountsConverge (fun _ => μ) ν := by
    intro δ hδ hδ₁ r B hB x
    have he : countMass B x μ = countMass B x ν := by
      by_cases hx : ∀ j, x j ≤ ⌊1 / δ⌋₊
      · let y : CountBox r ⌊1 / δ⌋₊ := fun j => ⟨x j, Nat.lt_succ_of_le (hx j)⟩
        have hbox := ShiftLimits.BinLaws.factorialMomentsDetermine r ⌊1 / δ⌋₊
          (fun y => countMass B (entries y) μ) (fun y => countMass B (entries y) ν)
          (fun k => by
            simpa only [moment_eq_sum hδ hB μ hμ, moment_eq_sum hδ hB ν hν] using
              hm δ hδ hδ₁ r B hB (entries k))
        exact congrFun hbox y
      · rw [countMass_eq_zero hδ hB μ hμ hx, countMass_eq_zero hδ hB ν hν hx]
    exact he ▸ tendsto_const_nhds
  apply tendsto_nhds_unique (f := fun _ : ℕ => μ) (l := atTop) tendsto_const_nhds
  refine partitionConvergence _ ν (fun _ => hμ) hν hc ?_
  intro ε hε
  obtain ⟨j, hj⟩ := ((mean_discard_tendsto_zero μ hμ).eventually_lt_const hε).exists
  exact ⟨smallCut j, smallCut_pos j, smallCut_lt_one j, Eventually.of_forall fun _ => hj⟩

theorem restrictedPartitionLawDetermined : restrictedPartitionLawDeterminedStatement := by
  intro s μ ν hμ hν h
  apply FiniteMeasure.eq_of_forall_toMeasure_apply_eq
  intro S hS
  suffices he : (μ : Measure ((Fin s → ℝ) × LengthSequence)) = ν by rw [he]
  apply Measure.ext_prod
  intro A T hA hT
  let R (σ : FiniteMeasure ((Fin s → ℝ) × LengthSequence)) : FiniteMeasure LengthSequence :=
    (σ.restrict (Prod.fst ⁻¹' A)).map Prod.snd
  have hfst : MeasurableSet (Prod.fst ⁻¹' A : Set ((Fin s → ℝ) × LengthSequence)) :=
    measurable_fst hA
  have hR (σ : FiniteMeasure ((Fin s → ℝ) × LengthSequence))
      (hs : ∀ᵐ z ∂(σ : Measure ((Fin s → ℝ) × LengthSequence)), RankedPartition z.2) :
      ∀ᵐ a ∂(R σ : Measure LengthSequence), RankedPartition a := by
    change ∀ᵐ a ∂(Measure.map Prod.snd ((σ : Measure ((Fin s → ℝ) × LengthSequence)).restrict (Prod.fst ⁻¹' A))), _
    have hmeas : MeasurableSet {a : LengthSequence | RankedPartition a} := by
      have he (i : ℕ) := (lp.lipschitzWith_one_eval (E := fun _ : ℕ => ℝ) 1 i).continuous.measurable
      have hnonneg : MeasurableSet {a : LengthSequence | ∀ i, 0 ≤ a i} := by
        simpa only [Set.ofPred_forall] using
          MeasurableSet.iInter (fun i => measurableSet_le measurable_const (he i))
      have hanti : MeasurableSet {a : LengthSequence | Antitone (fun i => a i)} := by
        unfold Antitone
        simp only [Set.ofPred_forall]
        exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
          MeasurableSet.iInter fun _ : i ≤ j => measurableSet_le (he j) (he i)
      have hsum : MeasurableSet {a : LengthSequence | (∑' i, a i) ≤ 1} :=
        measurableSet_le (Measurable.tsum (fun i => he i)) measurable_const
      exact hnonneg.inter (hanti.inter hsum)
    exact (MeasureTheory.ae_map_iff measurable_snd.aemeasurable hmeas).mpr
      (ae_restrict_of_ae hs)
  have hRm (σ : FiniteMeasure ((Fin s → ℝ) × LengthSequence)) {r : ℕ}
      {δ : ℝ} {B : Fin r → Set ℝ} (hB : IsBinning δ B) (k : Fin r → ℕ) :
      countMoment B k (R σ) =
        ∫ z, (A.indicator fun _ => (mixedFactorial k (stickBinCounts B z.2) : ℝ)) z.1
          ∂(σ : Measure ((Fin s → ℝ) × LengthSequence)) := by
    unfold countMoment
    change (∫ a, _ ∂(Measure.map Prod.snd ((σ : Measure ((Fin s → ℝ) × LengthSequence)).restrict (Prod.fst ⁻¹' A)))) = _
    have hmeas : Measurable (fun a : LengthSequence => (mixedFactorial k (stickBinCounts B a) : ℝ)) :=
      (measurable_of_countable fun x : Fin r → ℕ => (mixedFactorial k x : ℝ)).comp
        (measurable_stickBinCounts hB)
    rw [integral_map measurable_snd.aemeasurable hmeas.aestronglyMeasurable, ← integral_indicator hfst]
    congr 1

  have he := partitionLawDetermined (R μ) (R ν) (hR μ hμ) (hR ν hν)
    (fun δ hδ hδ₁ r B hB k => by rw [hRm μ hB, hRm ν hB]; exact h A hA δ hδ hδ₁ r B hB k)
  have happly (σ : FiniteMeasure ((Fin s → ℝ) × LengthSequence)) :
      (R σ : Measure LengthSequence) T = (σ : Measure ((Fin s → ℝ) × LengthSequence)) (A ×ˢ T) := by
    rw [FiniteMeasure.map_apply' _ measurable_snd.aemeasurable hT]
    change ((σ : Measure ((Fin s → ℝ) × LengthSequence)).restrict (Prod.fst ⁻¹' A)) (Prod.snd ⁻¹' T) = _
    rw [Measure.restrict_apply (measurable_snd hT), inter_comm]
    rfl
  rw [← happly μ, ← happly ν, he]

abbrev truncateLengthsClosed := PartitionCountsSpec.truncateLengthsClosed

theorem measurable_truncateLengthsClosed (δ : ℝ) : Measurable (truncateLengthsClosed δ) := by
  classical
  apply ShiftLimits.measurable_packLengths.comp
  apply Measurable.of_eval
  intro i
  have he := (lp.lipschitzWith_one_eval (E := fun _ : ℕ => ℝ) 1 i).continuous.measurable
  exact he.piecewise (measurableSet_le measurable_const he) measurable_const

theorem truncateLengthsClosed_apply (δ : ℝ) (a : LengthSequence) (i : ℕ) :
    truncateLengthsClosed δ a i = if δ ≤ a i then a i else 0 := by
  apply ShiftLimits.packLengths_apply
  exact (lp.memℓp a).mono' fun j => by split <;> simp

private theorem no_ties_agree (δ : ℝ) (a : LengthSequence) (ha : ∀ i, a i ≠ δ) :
    truncateLengthsClosed δ a = truncateLengths δ a := by
  apply Subtype.ext
  funext i
  change truncateLengthsClosed δ a i = truncateLengths δ a i
  rw [truncateLengthsClosed_apply, ShiftLimits.truncateLengths_apply]
  have he : δ ≤ a i ↔ δ < a i := ⟨fun h => lt_of_le_of_ne h (Ne.symm (ha i)), le_of_lt⟩
  by_cases h : δ < a i
  · simp [h, (he.mpr h)]
  · simp [h, (mt he.mp h)]

/-- Strict and closed truncation have the same law at a cutoff avoided by
every part almost surely. -/
theorem truncateLengthsClosed_map_eq (μ : FiniteMeasure LengthSequence) (δ : ℝ)
    (hμ : ∀ᵐ a ∂(μ : Measure LengthSequence), ∀ i, a i ≠ δ) :
    μ.map (truncateLengthsClosed δ) = μ.map (truncateLengths δ) :=
  Subtype.ext (Measure.map_congr (hμ.mono fun a ha => no_ties_agree δ a ha))

private theorem ties_mass_tendsto_zero {μ : ℕ → FiniteMeasure LengthSequence}
    {ν : FiniteMeasure LengthSequence} (hc : CountsConverge μ ν)
    {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hν : ∀ᵐ a ∂(ν : Measure LengthSequence), ∀ i, a i ≠ δ) :
    Tendsto (fun n => (μ n : Measure LengthSequence).real {a | ∃ i, a i = δ}) atTop (𝓝 0) := by
  let B : Fin 1 → Set ℝ := fun _ => Icc δ δ
  have hδ₂ : δ / 2 < δ := by linarith
  have hB : IsBinning (δ / 2) B := by
    refine ⟨fun _ x hx => ⟨hδ₂.trans_le hx.1, hx.2.trans hδ₁⟩,
      fun i j hij => (hij (Subsingleton.elim i j)).elim, fun _ => ⟨δ, δ, Or.inl rfl⟩⟩
  have hset : {a | stickBinCounts B a = 0} = {a : LengthSequence | ∃ i, a i = δ}ᶜ := by
    ext a
    have hfinite : {i | a i = δ}.Finite :=
      (ShiftLimits.finite_lengthIndices_above (lp.memℓp a) (by positivity : 0 < δ / 2)).subset
        (fun i hi => hδ₂.trans_le (le_of_eq hi.symm))
    have he (j : Fin 1) : stickBinCounts B a j = {i | a i = δ}.ncard := by
      simp [stickBinCounts, B]
    simp only [mem_ofPred_eq, mem_compl_iff, not_exists]
    constructor
    · intro ha i hi
      have hn : {i | a i = δ}.ncard = 0 := by rw [← he 0, ha]; rfl
      rw [Set.ncard_eq_zero hfinite] at hn
      exact (Set.eq_empty_iff_forall_notMem.mp hn i) hi
    · intro ha
      ext j
      change stickBinCounts B a j = 0
      rw [he, Set.ncard_eq_zero hfinite]
      exact Set.eq_empty_iff_forall_notMem.mpr ha
  let E : Set LengthSequence := {a | ∃ i, a i = δ}
  have hE : MeasurableSet E := by
    have hm : MeasurableSet {a | stickBinCounts B a = 0} :=
      measurableSet_eq_fun (measurable_stickBinCounts hB) measurable_const
    rw [hset] at hm
    exact MeasurableSet.of_compl hm
  have hzero (σ : FiniteMeasure LengthSequence) :
      countMass B 0 σ = (σ : Measure LengthSequence).real univ - (σ : Measure LengthSequence).real E := by
    rw [countMass, hset, measureReal_compl hE]
  have ht := (mass_tendsto_of_counts hc).sub
    (hc (δ / 2) (by positivity) (hδ₂.trans_le hδ₁) 1 B hB 0)
  simp_rw [hzero, sub_sub_cancel] at ht
  have hn : (ν : Measure LengthSequence) E = 0 := by
    have hne : ∀ᵐ a ∂(ν : Measure LengthSequence), a ∉ E :=
      hν.mono fun _ h he => let ⟨i, hi⟩ := he; h i hi
    simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hne
  simpa [measureReal_def, hn, E] using ht

theorem closedTruncationConvergence : closedTruncationConvergenceStatement := by
  classical
  intro μ ν hμ hν hc δ hδ hno
  apply tendsto_of_lipschitz_integrals
  intro f hf
  have hm := mass_tendsto_of_counts hc
  have hi : Tendsto (fun n => ∫ a, f (truncateLengths δ a) ∂(μ n : Measure LengthSequence))
      atTop (𝓝 (∫ a, f (truncateLengths δ a) ∂(ν : Measure LengthSequence))) := by
    by_cases hδ₁ : δ < 1
    · obtain ⟨L, hL⟩ := hf
      exact truncatedIntegral_convergence hμ hν hc hδ hδ₁ f hL
    · have hz (a : LengthSequence) (ha : RankedPartition a) : truncateLengths δ a = 0 := by
        apply Subtype.ext
        funext i
        change truncateLengths δ a i = 0
        rw [ShiftLimits.truncateLengths_apply, ite_eq_right]
        exact not_lt_of_ge ((GoodList.entry_le_one (show GoodList a from ha) i).trans (le_of_not_gt hδ₁))
      have he (σ : FiniteMeasure LengthSequence)
          (hs : ∀ᵐ a ∂(σ : Measure LengthSequence), RankedPartition a) :
          (∫ a, f (truncateLengths δ a) ∂(σ : Measure LengthSequence)) =
            (σ : Measure LengthSequence).real univ * f 0 := by
        rw [← smul_eq_mul, ← integral_const (μ := (σ : Measure LengthSequence))]
        exact integral_congr_ae (hs.mono fun a ha => congrArg f (hz a ha))
      simp only [he _ (hμ _), he ν hν]
      exact hm.mul tendsto_const_nhds
  let E : Set LengthSequence := {a | ∃ i, a i = δ}
  have hE : MeasurableSet E := by
    have he (i : ℕ) := (lp.lipschitzWith_one_eval (E := fun _ : ℕ => ℝ) 1 i).continuous.measurable
    change MeasurableSet {a : LengthSequence | ∃ i, a i = δ}
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion (fun i => measurableSet_eq_fun (he i) measurable_const)
  have hties : Tendsto (fun n => (μ n : Measure LengthSequence).real E) atTop (𝓝 0) := by
    by_cases h : δ ≤ 1
    · exact ties_mass_tendsto_zero hc hδ h hno
    · have hz (n : ℕ) : (μ n : Measure LengthSequence).real E = 0 := by
        have hne : ∀ᵐ a ∂(μ n : Measure LengthSequence), a ∉ E := by
          filter_upwards [hμ n] with a ha ht
          obtain ⟨i, hi⟩ := ht
          exact h (hi ▸ GoodList.entry_le_one (show GoodList a from ha) i)
        have hn : (μ n : Measure LengthSequence) E = 0 := by
          simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hne
        simp [measureReal_def, hn]
      simpa only [hz] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  have hbound (σ : FiniteMeasure LengthSequence) :
      ‖(∫ a, f (truncateLengthsClosed δ a) ∂(σ : Measure LengthSequence)) -
        (∫ a, f (truncateLengths δ a) ∂(σ : Measure LengthSequence))‖ ≤
        (σ : Measure LengthSequence).real E * (2 * ‖f‖) := by
    have hfi {g : LengthSequence → LengthSequence} (hg : Measurable g) :
        Integrable (fun a => f (g a)) (σ : Measure LengthSequence) :=
      Integrable.of_bound (f.continuous.measurable.comp hg).aestronglyMeasurable ‖f‖
        (Eventually.of_forall fun _ => f.norm_coe_le_norm _)
    rw [← integral_sub (hfi (measurable_truncateLengthsClosed δ))
      (hfi (ShiftLimits.measurable_truncateLengths δ)), ← smul_eq_mul,
      ← integral_indicator_const (2 * ‖f‖) hE]
    apply norm_integral_le_of_norm_le ((integrable_const _).indicator hE)
    filter_upwards with a
    by_cases ha : a ∈ E
    · rw [indicator_of_mem ha]
      refine (norm_sub_le _ _).trans ?_
      have h₁ := f.norm_coe_le_norm (truncateLengthsClosed δ a)
      have h₂ := f.norm_coe_le_norm (truncateLengths δ a)
      linarith
    · have he : ∀ i, a i ≠ δ := fun i hi => ha ⟨i, hi⟩
      simp [indicator_of_notMem ha, no_ties_agree δ a he]
  have herr : Tendsto (fun n =>
      (∫ a, f (truncateLengthsClosed δ a) ∂(μ n : Measure LengthSequence)) -
        (∫ a, f (truncateLengths δ a) ∂(μ n : Measure LengthSequence))) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun _ => norm_nonneg _) (fun n => hbound (μ n))
    simpa only [zero_mul] using hties.mul (tendsto_const_nhds (x := 2 * ‖f‖))
  rw [integral_map_truncate]
  simp_rw [show ∀ n, (∫ a, f a ∂((μ n).map (truncateLengthsClosed δ) : Measure LengthSequence)) =
      ∫ a, f (truncateLengthsClosed δ a) ∂(μ n : Measure LengthSequence) from fun _ =>
    integral_map (measurable_truncateLengthsClosed δ).aemeasurable
      f.continuous.measurable.aestronglyMeasurable]
  simpa only [sub_add_cancel, zero_add] using herr.add hi

end
end ComplexShiftLimits
