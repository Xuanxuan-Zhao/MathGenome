import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.RadialSeries
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Radial
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LocalSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

namespace ComplexShiftLimits.RadialSeries

noncomputable section

abbrev cutoffMask := @RadialSeriesSpec.cutoffMask
abbrev cutoffUnmaskedRadius := @RadialSeriesSpec.cutoffUnmaskedRadius
abbrev cutoffRadius := @RadialSeriesSpec.cutoffRadius

open private memPrimesThrough primesThroughTendsto from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LocalSeries

private theorem summable_good_primes {B : Set Nat.Primes} {f : Nat.Primes → ℝ}
    (hf : ∀ p ∈ B, f p = 0)
    (hs : Summable (fun p : {p : Nat.Primes // p ∉ B} => f p.val)) : Summable f := by
  apply (Function.Injective.summable_iff (g := fun p : {p : Nat.Primes // p ∉ B} => p.val)
    Subtype.val_injective ?_).mp hs
  intro p hp
  apply hf p
  by_contra hn
  exact hp ⟨⟨p, hn⟩, rfl⟩

private theorem small_summable {B : Set Nat.Primes} {a : RadialLogWeights B}
    (ha : AdmissibleRadial B a) : SquareSummablePrimeWeights (smallRadialWeight B a) := by
  classical
  change Summable (fun p : Nat.Primes => (smallRadialWeight B a p) ^ 2 / (p.val : ℝ))
  apply summable_good_primes (B := B)
  · intro p hp
    simp [RadialSpec.smallRadialWeight, hp]
  · refine ha.2.of_nonneg_of_le (fun p => by positivity) (fun p => ?_)
    by_cases hs : |a p| ≤ 1
    · have hsq : (a p) ^ 2 ≤ 1 := by
        calc
          (a p) ^ 2 = |a p| ^ 2 := (sq_abs _).symm
          _ ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hs 2
      rw [min_eq_right hsq]
      simp [RadialSpec.smallRadialWeight, p.property, hs]
    · simp [RadialSpec.smallRadialWeight, p.property, hs]
      positivity

theorem smallSeriesL2 : RadialSeriesSpec.smallSeriesL2Statement := by
  intro B a ha
  exact LocalSeries.centredSeriesL2 _ (small_summable ha)

theorem smallSeriesTail : RadialSeriesSpec.smallSeriesTailStatement := by
  intro B a ha
  exact LocalSeries.centredSeriesTail _ (small_summable ha)

private theorem large_rate_summable {B : Set Nat.Primes} {a : RadialLogWeights B}
    (ha : AdmissibleRadial B a) :
    Summable (fun p : Nat.Primes => if largeRadialWeight B a p ≠ 0 then
      1 / (p.val : ℝ) else 0) := by
  classical
  apply summable_good_primes (B := B)
  · intro p hp
    simp [RadialSpec.largeRadialWeight, hp]
  · refine ha.2.of_nonneg_of_le (fun p => ?_) (fun p => ?_)
    · split <;> positivity
    · by_cases hl : 1 < |a p|
      · have hsq : 1 ≤ (a p) ^ 2 := by
          calc
            1 = (1 : ℝ) ^ 2 := by norm_num
            _ ≤ |a p| ^ 2 := pow_le_pow_left₀ (by norm_num) hl.le 2
            _ = (a p) ^ 2 := sq_abs _
        have hn : a p ≠ 0 := fun e => by norm_num [e] at hl
        simp [RadialSpec.largeRadialWeight, p.property, hl, hn, min_eq_left hsq]
      · simp [RadialSpec.largeRadialWeight, p.property, hl]
        positivity

theorem largeTermsFinite : RadialSeriesSpec.largeTermsFiniteStatement := by
  classical
  intro B a ha
  apply ae_all_iff.2
  intro h
  let S (p : Nat.Primes) : Set ProfiniteInt :=
    {z | largeRadialWeight B a p * (valuation p (translate h z) : ℝ) ≠ 0}
  have hmass (p : Nat.Primes) : residueHaar (S p) =
      ENNReal.ofReal (if largeRadialWeight B a p ≠ 0 then 1 / (p.val : ℝ) else 0) := by
    by_cases hw : largeRadialWeight B a p ≠ 0
    · have he : S p = {z | 1 ≤ valuation p (translate h z)} := by
        ext z
        simp [S, hw, Nat.one_le_iff_ne_zero]
      rw [he, ResidueBasics.valuationTail]
      have hp : (0 : ℝ) < p.val := by exact_mod_cast p.property.pos
      simp [hw, one_div, ENNReal.ofReal_inv_of_pos hp]
    · simp [S, not_ne_iff.mp hw]
  apply ae_finite_setOfPred_mem (s := S)
  simpa only [hmass] using (large_rate_summable ha).tsum_ofReal_ne_top

private theorem measurable_translate (h : ℤ) : Measurable (translate h) :=
  (continuous_id.add continuous_const).measurable

private theorem large_sum_eventually {B : Set Nat.Primes} {a : RadialLogWeights B}
    (ha : AdmissibleRadial B a) (h : ℤ) :
    ∀ᵐ z ∂residueHaar, ∀ᶠ N : ℕ in atTop,
      (∑ p ∈ primesThrough N, largeRadialWeight B a p * (valuation p (translate h z) : ℝ)) =
        largeRadialSeries B a (translate h z) := by
  classical
  filter_upwards [largeTermsFinite B a ha] with z hz
  let f (p : Nat.Primes) := largeRadialWeight B a p * (valuation p (translate h z) : ℝ)
  have hf : (Function.support f).Finite := hz h
  filter_upwards [primesThroughTendsto.eventually_ge_atTop hf.toFinset] with N hN
  exact (tsum_eq_sum (s := primesThrough N) fun p hp =>
    Function.notMem_support.mp (fun hpf => hp (hN (hf.mem_toFinset.mpr hpf)))).symm

private def badPrimesThrough (B : Set Nat.Primes) (N : ℕ) : Finset B :=
  by
    classical
    exact (primesThrough N).subtype (· ∈ B)

@[simp] private theorem mem_badPrimesThrough (B : Set Nat.Primes) (p : B) (N : ℕ) :
    p ∈ badPrimesThrough B N ↔ p.val.val ≤ N := by
  classical
  rw [badPrimesThrough, Finset.mem_subtype, memPrimesThrough]

private theorem zero_translate (z : ProfiniteInt) : translate 0 z = z := by
  change z + ((0 : ℤ) : ProfiniteInt) = z
  simp

private theorem residue_zero_congr {m n : ℕ} [NeZero m] [NeZero n]
    (hmn : m = n) (z : ProfiniteInt) : residue m z = 0 ↔ residue n z = 0 := by
  subst n
  rfl

private theorem ae_residue_nonzero_iff_valuation_zero (p : Nat.Primes) :
    ∀ᵐ z ∂residueHaar, (residue p.val z ≠ 0 ↔ valuation p (translate 0 z) = 0) := by
  filter_upwards [ResidueBasics.valuationsFinite] with z hz
  have hfinite : extendedValuation p z ≠ ⊤ := by
    simpa only [zero_translate] using hz p 0
  have hn : z p ≠ 0 := fun he => hfinite (extendedValuationAtZero p z he)
  have hr := leExtendedValuationIffResidueZero p z 1
  rw [extendedValuationOfNonzero p z hn] at hr
  have hv : ((1 : ℤ) : WithTop ℤ) ≤ ((valuation p z : ℤ) : WithTop ℤ) ↔
      (1 : ℕ) ≤ valuation p z := by
    exact_mod_cast Iff.rfl
  have hr' : 1 ≤ valuation p z ↔ residue p.val z = 0 := by
    exact hv.symm.trans (hr.trans (residue_zero_congr (pow_one p.val) z))
  simpa only [zero_translate, Nat.one_le_iff_ne_zero, not_ne_iff] using not_congr hr'.symm

private theorem finite_live_probability (B : Set Nat.Primes) (s : Finset B) :
    residueHaar.real (⋂ p ∈ s, {z : ProfiniteInt | residue p.val.val z ≠ 0}) =
      ∏ p ∈ s, (1 - 1 / (p.val.val : ℝ)) := by
  classical
  let A (p : B) : Set ProfiniteInt := {z | residue p.val.val z ≠ 0}
  let V (p : B) : ProfiniteInt → ℕ := fun z => valuation p.val (translate 0 z)
  let C (p : B) : Set ProfiniteInt := V p ⁻¹' {0}
  have hAC (p : B) : A p =ᵐ[residueHaar] C p := by
    filter_upwards [ae_residue_nonzero_iff_valuation_zero p.val] with z hz
    exact propext hz
  have hAll : (⋂ p ∈ s, A p) =ᵐ[residueHaar] (⋂ p ∈ s, C p) := by
    filter_upwards [ae_all_iff.2 hAC] with z hz
    exact propext (by simp only [mem_iInter, hz])
  have hind : iIndepFun V residueHaar :=
    iIndepFun.precomp Subtype.val_injective (ResidueBasics.valuationsIndependent 0)
  have hprod : residueHaar (⋂ p ∈ s, C p) = ∏ p ∈ s, residueHaar (C p) :=
    hind.meas_biInter fun p _ =>
      MeasurableSpace.measurableSet_comap.mpr ⟨{0}, measurableSet_singleton 0, rfl⟩
  change (residueHaar (⋂ p ∈ s, A p)).toReal = _
  rw [measure_congr hAll, hprod, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [← measure_congr (hAC p)]
  let D : Set ProfiniteInt := {z | residue p.val.val z = 0}
  have hD : MeasurableSet D :=
    (OrdinaryV89.ProfiniteInt.isClopen_residue_fiber p.val.val 0).1.measurableSet
  have hmass : residueHaar D = (p.val.val : ℝ≥0∞)⁻¹ :=
    OrdinaryV89.ProfiniteInt.haar_residue_mass p.val.val 0
  change (residueHaar Dᶜ).toReal = _
  rw [measure_compl hD, ENNReal.toReal_sub_of_le (measure_mono (subset_univ _))
    (measure_ne_top _ _), hmass]
  · simp [one_div]
  · exact measure_ne_top _ _

theorem liveDensity : RadialSeriesSpec.liveDensityStatement := by
  classical
  intro B hB
  let L (N : ℕ) : Set ProfiniteInt := ⋂ p ∈ badPrimesThrough B N,
    {z : ProfiniteInt | residue p.val.val z ≠ 0}
  have hL (N : ℕ) : MeasurableSet (L N) :=
    MeasurableSet.biInter (badPrimesThrough B N).countable_toSet fun p _ =>
      (OrdinaryV89.ProfiniteInt.isClopen_residue_fiber p.val.val 0).1.measurableSet.compl
  have hmono : Monotone (badPrimesThrough B) :=
    fun _ _ h _ hp => mem_badPrimesThrough .. |>.2 ((mem_badPrimesThrough .. |>.1 hp).trans h)
  have hanti : Antitone L := fun _ _ h => biInter_subset_biInter_left (hmono h)
  have he : (⋂ N, L N) = radialLiveSet B := by
    ext z
    simp only [L, RadialSpec.radialLiveSet, mem_iInter, mem_ofPred_eq, mem_badPrimesThrough]
    exact ⟨fun H p => H p.val.val p le_rfl, fun H _ p _ => H p⟩
  have hlim : Tendsto (fun N => residueHaar.real (L N)) atTop
      (𝓝 (residueHaar.real (radialLiveSet B))) := by
    have ht := tendsto_measure_iInter_atTop (fun N => (hL N).nullMeasurableSet) hanti
      ⟨0, measure_ne_top residueHaar (L 0)⟩
    rw [he] at ht
    exact (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp ht
  let t (p : B) : ℝ := 1 / (p.val.val : ℝ)
  have hnorm : Summable (fun p => ‖t p‖) := hB.norm
  have hfactor (p : B) : 0 < 1 - t p := by
    have hp : (1 : ℝ) < p.val.val := by exact_mod_cast p.val.property.one_lt
    exact sub_pos.mpr ((div_lt_one (by linarith : (0 : ℝ) < p.val.val)).2 hp)
  have hm := multipliable_one_sub_of_summable hnorm
  have hcut : Tendsto (badPrimesThrough B) atTop atTop :=
    hmono.tendsto_atTop_finset fun p => ⟨p.val.val, (mem_badPrimesThrough B p _).2 le_rfl⟩
  have hprod := hm.hasProd.comp hcut
  have hlim' : Tendsto (fun N => residueHaar.real (L N)) atTop
      (𝓝 (radialDensity B)) := by
    simpa only [L, finite_live_probability, t, RadialSpec.radialDensity, Function.comp_def]
      using hprod
  have hmass := tendsto_nhds_unique hlim hlim'
  refine ⟨hmass, lt_of_le_of_ne ?_ ?_⟩
  · change 0 ≤ radialDensity B
    rw [← hmass]
    exact ENNReal.toReal_nonneg
  ·
    have hneg : Summable (fun p => ‖-t p‖) := by simpa using hnorm
    have hne := tprod_one_add_ne_zero_of_summable (f := fun p => -t p)
      (fun p => ne_of_gt (by simpa only [← sub_eq_add_neg] using hfactor p)) hneg
    simpa only [RadialSpec.radialDensity, ← sub_eq_add_neg, t] using hne.symm

private theorem measurable_cutoffMask (B : Set Nat.Primes) (N : ℕ) :
    Measurable (cutoffMask B N) := by
  classical
  apply measurable_const.indicator
  have he : {z : ProfiniteInt | ∀ p : B, p.val.val ≤ N → residue p.val.val z ≠ 0} =
      ⋂ p : B, ⋂ (_ : p.val.val ≤ N), {z : ProfiniteInt | residue p.val.val z = 0}ᶜ := by
    ext z
    simp
  rw [he]
  exact MeasurableSet.iInter fun p => MeasurableSet.iInter fun _ =>
    (OrdinaryV89.ProfiniteInt.isClopen_residue_fiber p.val.val 0).1.measurableSet.compl

private theorem cutoffMask_eventually (B : Set Nat.Primes) (z : ProfiniteInt) :
    ∀ᶠ N : ℕ in atTop, cutoffMask B N z = radialMask B z := by
  classical
  by_cases hz : z ∈ radialLiveSet B
  · have hl : ∀ p : B, residue p.val.val z ≠ 0 := hz
    exact Eventually.of_forall fun N => by
      have hc : z ∈ {y : ProfiniteInt | ∀ p : B, p.val.val ≤ N → residue p.val.val y ≠ 0} :=
        fun p _ => hl p
      simp only [RadialSeriesSpec.cutoffMask, RadialSpec.radialMask,
        Set.indicator_of_mem hz, Set.indicator_of_mem hc]
  · change ¬ ∀ p : B, residue p.val.val z ≠ 0 at hz
    push Not at hz
    obtain ⟨p, hp⟩ := hz
    filter_upwards [eventually_ge_atTop p.val.val] with N hN
    have hcut : ¬ (∀ q : B, q.val.val ≤ N → residue q.val.val z ≠ 0) :=
      fun H => H p hN hp
    have hfull : z ∉ radialLiveSet B := fun H => H p hp
    have hc : z ∉ {y : ProfiniteInt | ∀ q : B, q.val.val ≤ N → residue q.val.val y ≠ 0} :=
      hcut
    simp only [RadialSeriesSpec.cutoffMask, RadialSpec.radialMask,
      Set.indicator_of_notMem hc, Set.indicator_of_notMem hfull]

private theorem measurable_cutoffUnmaskedRadius (B : Set Nat.Primes) (a : RadialLogWeights B)
    (N : ℕ) : Measurable (cutoffUnmaskedRadius B a N) := by
  apply Real.continuous_exp.measurable.comp
  apply (measurableCentredPrimeSum (smallRadialWeight B a) N).add
  exact Finset.measurable_sum _ fun p _ => measurable_const.mul
    ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (measurableValuation p))

private theorem coordinate_convergence {B : Set Nat.Primes} {a : RadialLogWeights B}
    (ha : AdmissibleRadial B a) (h : ℤ) :
    TendstoInMeasure residueHaar (fun N z => let y := translate h z
      (cutoffMask B N y, cutoffUnmaskedRadius B a N y, cutoffRadius B a N y))
      atTop (fun z => let y := translate h z
        (radialMask B y, unmaskedRadius B a y, radialRadius B a y)) := by
  have hLp := (smallSeriesL2 B a ha h).2.2
  have hs : TendstoInMeasure residueHaar
      (fun N z => centredPrimeSum (smallRadialWeight B a) N (translate h z)) atTop
      (fun z => centredSeries (smallRadialWeight B a) (translate h z)) :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) hLp
  apply (exists_seq_tendstoInMeasure_atTop_iff fun N => ?_).2
  · intro ns hns
    obtain ⟨ms, hms, hs'⟩ := (hs.comp hns.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨ms, hms, ?_⟩
    have hindex : Tendsto (fun i => ns (ms i)) atTop atTop := hns.tendsto_atTop.comp hms.tendsto_atTop
    filter_upwards [hs', large_sum_eventually ha h] with z hz hlarge
    have hmEq : (fun i => cutoffMask B (ns (ms i)) (translate h z)) =ᶠ[atTop]
        (fun _ => radialMask B (translate h z)) :=
      hindex.eventually (cutoffMask_eventually B (translate h z))
    have hLEq : (fun i => ∑ p ∈ primesThrough (ns (ms i)),
        largeRadialWeight B a p * (valuation p (translate h z) : ℝ)) =ᶠ[atTop]
        (fun _ => largeRadialSeries B a (translate h z)) := hindex.eventually hlarge
    have hm := tendsto_const_nhds.congr' hmEq.symm
    have hL := tendsto_const_nhds.congr' hLEq.symm
    have hR := Real.continuous_exp.continuousAt.tendsto.comp (hz.add hL)
    exact hm.prodMk_nhds (hR.prodMk_nhds (hm.mul hR))
  · have hm := measurable_cutoffMask B N
    have hr := measurable_cutoffUnmaskedRadius B a N
    exact ((hm.prodMk (hr.prodMk (hm.mul hr))).comp (measurable_translate h)).aestronglyMeasurable

theorem cutoffConvergence : RadialSeriesSpec.cutoffConvergenceStatement := by
  intro B a ha J ε hε
  let f N (z : ProfiniteInt) (h : J) := let y := translate h.val z
    (cutoffMask B N y, cutoffUnmaskedRadius B a N y, cutoffRadius B a N y)
  let g (z : ProfiniteInt) (h : J) := let y := translate h.val z
    (radialMask B y, unmaskedRadius B a y, radialRadius B a y)
  let A N (h : J) := {z : ProfiniteInt | ε ≤ edist (f N z h) (g z h)}
  have hlim : Tendsto (fun N => ∑ h : J, residueHaar (A N h)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.univ : Finset J)
      (fun h _ => coordinate_convergence ha h.val ε hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => bot_le) fun N => ?_
  refine (measure_mono (t := ⋃ h : J, A N h) ?_).trans (measure_iUnion_fintype_le residueHaar _)
  intro z hz
  change ε ≤ edist (f N z) (g z) at hz
  simp only [mem_iUnion, A, mem_ofPred_eq]
  by_contra! hn
  exact (not_lt_of_ge hz) (by simpa [edist_pi_def, Finset.sup_lt_iff hε] using hn)

end
end ComplexShiftLimits.RadialSeries
