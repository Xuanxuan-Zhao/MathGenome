import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.NoncompleteLaw
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.GeneralRadius
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PhaseNecessity
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.NoncompleteRealization
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory
open scoped Topology

namespace ComplexShiftLimits.NoncompleteLaw

noncomputable section

open Classical
open ShiftSpec PowerCorrectionSpec PhaseModelSpec GeneralModulusSpec NoncompleteLawSpec
open ResidueSpec (ProfiniteInt residueHaar translate)
open private constructedLimit from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.NoncompleteRealization
open private markedResiduePosition from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PhaseNecessity
open private radialPhasePower_ne_zero from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PowerCorrection
open private probability_map_comp from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling

private theorem forgetMarks (a : Path ℂ) (N : ℕ → Positive) (Q : MarkedLaw ℂ)
    (h : IsMarkedShiftLimitAlong (fun _ => a) N Q) :
    IsShiftLimitAlong (fun _ => a) N (Q.map fun x => x.2.2) := by
  refine ⟨h.1, ?_⟩
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h.2 continuous_snd.snd
  have hm (j : ℕ) := ComplexShiftLimits.markedMarginal a (N j)
  change Tendsto (fun j => (ShiftSpec.markedEmpiricalLaw a (N j)).map (fun x => x.2.2))
    atTop (𝓝 (Q.map fun x => x.2.2)) at ht
  change Tendsto (fun j => empiricalLaw a (N j)) atTop (𝓝 (Q.map fun x => x.2.2))
  simpa only [hm] using ht

theorem necessity : necessityStatement := by
  intro f N μ hmul hlim hnz
  obtain ⟨hf, hrad⟩ := GeneralRadius.admissibility f N μ hmul hlim hnz
  obtain ⟨ℓ, hℓ, _⟩ := GeneralRadius.finiteDrift f N μ hmul hlim hnz
  let g := canonicalPhase f
  obtain ⟨X, σ, hσ, hX⟩ :=
    probabilityMeasureSubsequence (E := Path Circle) (fun j => empiricalLaw g.circleExtend (N j))
  have hordinary : IsShiftLimitAlong (fun _ => g.circleExtend) (N ∘ σ) X :=
    ⟨hlim.1.comp hσ.tendsto_atTop, hX⟩
  obtain ⟨τ, a, hτ, _, ha, _, hg, hbranch⟩ := phaseNecessity g (N ∘ σ) X hordinary
  let s := σ ∘ τ
  have hs : StrictMono s := hσ.comp hτ
  have hℓs : Tendsto (fun j => correctionCentre (canonicalLogWeight f) (N (s j)))
      atTop (𝓝 ℓ) := hℓ.comp hs.tendsto_atTop
  have hfixed : match (generalizing := false) a with
      | .fixed _ _ w t η => Tendsto (fun j => fixedPhaseCentre w t (N (s j))) atTop (𝓝 η)
      | .haar | .moving .. => True := by
    cases he : a with
    | haar => trivial
    | moving => trivial
    | fixed =>
      rw [he] at hbranch
      exact hbranch.2
  let d : PowerCorrectionModelData :=
    ⟨badPrimes f, canonicalLogWeight f, canonicalCorrection f, ℓ, a⟩
  have hzero : ∀ p ∈ d.bad, d.logWeight p = 0 := canonicalLogWeightBad f
  have htable : IsPowerCorrection d.bad d.correction := canonicalCorrectionConditions f hf
  have hweights : RadialSpec.AdmissibleRadial d.bad (fun p => d.logWeight p.val) := by
    refine ⟨hrad.1, ?_⟩
    have hgood (p : {p : Nat.Primes // p ∉ badPrimes f}) :
        canonicalLogWeight f p.val = Real.log ‖f ⟨p.val.val, p.val.property.pos⟩‖ :=
      ite_eq_right p.property
    change Summable (fun p : {p : Nat.Primes // p ∉ badPrimes f} =>
      min 1 ((canonicalLogWeight f p.val)^2) / (p.val.val : ℝ))
    simpa only [hgood] using hrad.2
  have hcluster : match (generalizing := false) a with
      | .fixed _ _ w t η =>
          (ℓ, η) ∈ cutoffClusterSet
            (fun M => (correctionCentre d.logWeight M, fixedPhaseCentre w t M))
      | .haar | .moving .. => ℓ ∈ cutoffClusterSet (correctionCentre d.logWeight) := by
    cases he : a with
    | haar => exact ⟨N, hlim.1, hℓ⟩
    | moving => exact ⟨N, hlim.1, hℓ⟩
    | fixed =>
      rw [he] at hfixed
      exact ⟨N ∘ s, hg.1, hℓs.prodMk_nhds hfixed⟩
  have hd : IsAdmissiblePowerCorrectionModel d :=
    ⟨hweights.1, hweights.2, hzero, htable, ha, hcluster⟩
  have hrec : f = fromCorrection d.correction d.logWeight g :=
    primePowerReconstruction f hf hmul
  have hmarked : IsMarkedShiftLimitAlong (fun _ => extend f) (N ∘ s)
      (powerCorrectionMarkedLaw d) := by
    rw [hrec]
    exact constructedLimit d g (N ∘ s) htable hzero hweights hℓs hg
  have hobs := forgetMarks _ _ _ hmarked
  have heq : μ = powerCorrectionLaw d :=
    tendsto_nhds_unique (hlim.2.comp hs.tendsto_atTop) hobs.2
  exact ⟨d, s, hf, rfl, rfl, rfl, hs, hd, hℓ, hg, hmarked, heq, hfixed⟩

private theorem admissibleCutoffs (d : PowerCorrectionModelData)
    (hd : IsAdmissiblePowerCorrectionModel d) :
    ∃ N : ℕ → Positive, Tendsto (fun j => (N j : ℕ)) atTop atTop ∧
      Tendsto (fun j => correctionCentre d.logWeight (N j)) atTop (𝓝 d.drift) ∧
      match d.phase with
      | .fixed _ _ w t η => Tendsto (fun j => fixedPhaseCentre w t (N j)) atTop (𝓝 η)
      | .haar | .moving .. => True := by
  obtain ⟨_, _, _, _, _, hc⟩ := hd
  cases h : d.phase with
  | haar =>
    rw [h] at hc
    obtain ⟨N, hN, hℓ⟩ := hc
    exact ⟨N, hN, hℓ, trivial⟩
  | moving =>
    rw [h] at hc
    obtain ⟨N, hN, hℓ⟩ := hc
    exact ⟨N, hN, hℓ, trivial⟩
  | fixed =>
    rw [h] at hc
    obtain ⟨N, hN, hpair⟩ := hc
    exact ⟨N, hN, continuous_fst.continuousAt.tendsto.comp hpair,
      continuous_snd.continuousAt.tendsto.comp hpair⟩

private theorem liveProbabilityOfMarkedPhase (d : PowerCorrectionModelData)
    (hd : IsAdmissiblePowerCorrectionModel d) {g : Phase} {N : ℕ → Positive}
    (hg : IsMarkedShiftLimitAlong (fun _ => g.circleExtend) N (phaseModelMarkedLaw d.phase)) :
    0 < correctionDensity d.correction ∧ ∀ h : ℤ,
      (powerCorrectionLaw d : Measure (Path ℂ)).real {x | x h ≠ 0} =
        correctionDensity d.correction := by
  obtain ⟨hbad, _, _, htable, _, _⟩ := hd
  obtain ⟨hpos, hden⟩ := CorrectionLimit.liveDensity d.bad d.correction htable hbad
  let P := phaseModelMarkedLaw d.phase
  let project (x : MarkedPhaseSample) := (x.1, x.2.1)
  have hp : Measurable project := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hres : (P.map (fun x => x.1) : Measure ProfiniteInt) = residueHaar := by
    have ht := congrArg (fun η : ProbabilityMeasure (ProfiniteInt × ℝ) => η.map Prod.fst)
      (markedResiduePosition _ _ _ hg)
    rw [probability_map_comp _ hp measurable_fst] at ht
    rw [show (fun x : MarkedPhaseSample => x.1) = Prod.fst ∘ project from rfl, ht]
    rw [ProbabilityMeasure.toMeasure_map]
    change (residueHaar.prod ResidueSamplingSpec.positionMeasure).map Prod.fst = residueHaar
    let : IsProbabilityMeasure ResidueSamplingSpec.positionMeasure :=
      ⟨by simp [ResidueSamplingSpec.positionMeasure]⟩
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  refine ⟨hpos, fun h => ?_⟩
  let F (x : MarkedPhaseSample) := powerCorrectionWord d x.1 x.2.2
  have hF : Measurable F := measurable_snd.comp (measurable_snd.comp (measurablePowerCorrectionSample d))
  let A := {z : ProfiniteInt | residueCorrection d.correction (translate h z) ≠ 0}
  have hA : MeasurableSet A := by
    apply (measurableSet_singleton (0 : ℂ)).compl.preimage
    exact (measurableResidueCorrection _).comp
      (continuous_id.add continuous_const : Continuous (translate h)).measurable
  have hpath : MeasurableSet {x : Path ℂ | x h ≠ 0} :=
    (measurableSet_singleton (0 : ℂ)).compl.preimage (measurable_pi_apply h)
  have hpre : F ⁻¹' {x : Path ℂ | x h ≠ 0} = Prod.fst ⁻¹' A := by
    ext x
    have he : (Real.exp d.drift : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
    have hr : (RadialSpec.unmaskedRadius ∅ (allPrimeLogWeights d.logWeight)
        (translate h x.1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (unmaskedRadiusPos _ _ _).ne'
    have hy : (x.2.2 h : ℂ) ≠ 0 := Circle.coe_ne_zero _
    change (residueCorrection d.correction (translate h x.1) *
      (Real.exp d.drift : ℂ) *
      (RadialSpec.unmaskedRadius ∅ (allPrimeLogWeights d.logWeight) (translate h x.1) : ℂ) *
      (x.2.2 h : ℂ) ≠ 0) ↔ residueCorrection d.correction (translate h x.1) ≠ 0
    simp only [ne_eq, mul_eq_zero, he, hr, hy, or_false]
  have hmap : powerCorrectionLaw d = P.map F :=
    probability_map_comp P (measurablePowerCorrectionSample d) (measurable_snd.comp measurable_snd)
  rw [hmap]
  change (P.map F : Measure (Path ℂ)).real _ = _
  rw [measureReal_def, ProbabilityMeasure.toMeasure_map, Measure.map_apply hF hpath, hpre,
    ← Measure.map_apply measurable_fst hA, ← ProbabilityMeasure.toMeasure_map, hres]
  exact (hden h).1

private theorem canonicalData (d : PowerCorrectionModelData) (g : Phase)
    (hd : IsAdmissiblePowerCorrectionModel d) (f : Positive → ℂ)
    (hbad : badPrimes f = d.bad)
    (hpow : ∀ (p : Nat.Primes) (ν : ℕ), f (⟨p.val, p.property.pos⟩ ^ ν) =
      d.correction p ν * radialPhasePower d.logWeight g p ν) :
    canonicalLogWeight f = d.logWeight ∧
    (∀ p : Nat.Primes, canonicalPhase f p.val = if p ∈ d.bad then 1 else g p.val) ∧
    (∀ (p : Nat.Primes) (ν : ℕ), canonicalCorrection f p ν =
      d.correction p ν * (if p ∈ d.bad then (g p.val : ℂ)^ν else 1)) := by
  obtain ⟨_, _, hzero, htable, _, _⟩ := hd
  change PowerCorrectionSpec.badPrimes f = d.bad at hbad
  have hprime (p : Nat.Primes) (hp : p ∉ d.bad) :
      f ⟨p.val, p.property.pos⟩ = (Real.exp (d.logWeight p) : ℂ) * (g p.val : ℂ) := by
    calc
      f ⟨p.val, p.property.pos⟩ = f ((⟨p.val, p.property.pos⟩ : Positive) ^ (1 : ℕ)) :=
        congrArg f (pow_one _).symm
      _ = d.correction p 1 * radialPhasePower d.logWeight g p 1 := hpow p 1
      _ = _ := by
        simp only [htable.2 p, ite_eq_right hp, one_mul, PowerCorrectionSpec.radialPhasePower,
          Nat.cast_one, pow_one]
  have hnorm (p : Nat.Primes) (hp : p ∉ d.bad) :
      ‖f ⟨p.val, p.property.pos⟩‖ = Real.exp (d.logWeight p) := by
    rw [hprime p hp, norm_mul, Circle.norm_coe, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, mul_one]
  have ha : canonicalLogWeight f = d.logWeight := by
    funext p
    by_cases hp : p ∈ d.bad
    · exact (canonicalLogWeightBad f p (by rwa [hbad])).trans (hzero p hp).symm
    · have hgood : p ∉ PowerCorrectionSpec.badPrimes f := by rwa [hbad]
      simp only [PowerCorrectionSpec.canonicalLogWeight, ite_eq_right hgood, hnorm p hp, Real.log_exp]
  have hg (p : Nat.Primes) : canonicalPhase f p.val = if p ∈ d.bad then 1 else g p.val := by
    apply Subtype.ext
    rw [canonicalPhasePrime]
    by_cases hp : p ∈ d.bad
    · have hz : p ∈ PowerCorrectionSpec.badPrimes f := by rwa [hbad]
      change f ⟨p.val, p.property.pos⟩ = 0 at hz
      simp [hp, hz]
    · have hz : p ∉ PowerCorrectionSpec.badPrimes f := by rwa [hbad]
      change f ⟨p.val, p.property.pos⟩ ≠ 0 at hz
      rw [ite_eq_right hz, ite_eq_right hp, hnorm p hp, hprime p hp, mul_comm,
        mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))]
  refine ⟨ha, hg, fun p ν => ?_⟩
  change f (⟨p.val, p.property.pos⟩ ^ ν) /
    radialPhasePower (canonicalLogWeight f) (canonicalPhase f) p ν = _
  rw [ha, hpow p ν]
  by_cases hp : p ∈ d.bad
  · change (d.correction p ν *
        ((Real.exp ((ν : ℝ) * d.logWeight p) : ℂ) * (g p.val : ℂ)^ν)) /
        ((Real.exp ((ν : ℝ) * d.logWeight p) : ℂ) * (canonicalPhase f p.val : ℂ)^ν) = _
    simp only [hg, ite_eq_left hp, Circle.coe_one, one_pow, mul_one]
    rw [mul_comm (Real.exp ((ν : ℝ) * d.logWeight p) : ℂ) ((g p.val : ℂ) ^ ν),
      ← mul_assoc,
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))]
  · rw [ite_eq_right hp, mul_one]
    have he : radialPhasePower d.logWeight (canonicalPhase f) p ν =
        radialPhasePower d.logWeight g p ν := by
      change (Real.exp ((ν : ℝ) * d.logWeight p) : ℂ) * (canonicalPhase f p.val : ℂ)^ν =
        (Real.exp ((ν : ℝ) * d.logWeight p) : ℂ) * (g p.val : ℂ)^ν
      rw [hg, ite_eq_right hp]
    rw [he, mul_div_cancel_right₀ _ (radialPhasePower_ne_zero _ _ _ _)]

theorem liveProbability : liveProbabilityStatement := by
  intro d hd
  obtain ⟨N, hN, hℓ, hfixed⟩ := admissibleCutoffs d hd
  obtain ⟨g, s, _, hg, _⟩ := NoncompleteRealization.realization d N hd hN hℓ hfixed
  exact liveProbabilityOfMarkedPhase d hd hg

theorem sufficiency : sufficiencyStatement := by
  intro d hd
  obtain ⟨N, hN, hℓ, hfixed⟩ := admissibleCutoffs d hd
  obtain ⟨g, s, hs, hg, h1, hm, hbad, hpow, hmarked⟩ :=
    NoncompleteRealization.realization d N hd hN hℓ hfixed
  obtain ⟨ha, hphase, hcorrection⟩ := canonicalData d g hd _ hbad hpow
  have hfixed' : match d.phase with
      | .fixed _ _ w t η =>
          Tendsto (fun j => fixedPhaseCentre w t ((N ∘ s) j)) atTop (𝓝 η)
      | .haar | .moving .. => True := by
    cases he : d.phase <;> rw [he] at hfixed
    · trivial
    · exact hfixed.comp hs.tendsto_atTop
    · trivial
  refine ⟨g, N ∘ s, hℓ.comp hs.tendsto_atTop, hg, hfixed',
    h1, hm, hbad, hpow, ha, hphase, hcorrection, hmarked, forgetMarks _ _ _ hmarked, ?_⟩
  intro he
  obtain ⟨hpos, hμ⟩ := liveProbabilityOfMarkedPhase d hd hg
  have hn : MeasurableSet {x : Path ℂ | x 0 ≠ 0} :=
    (measurableSet_singleton (0 : ℂ)).compl.preimage (measurable_pi_apply 0)
  have hz : (powerCorrectionLaw d : Measure (Path ℂ)).real {x | x 0 ≠ 0} = 0 := by
    rw [show powerCorrectionLaw d = BadPrimesSpec.zeroLaw from he, measureReal_def]
    change (Measure.dirac (0 : Path ℂ) {x | x 0 ≠ 0}).toReal = 0
    rw [Measure.dirac_apply' _ hn]
    simp
  exact hpos.ne' ((hμ 0).symm.trans hz)

end
end ComplexShiftLimits.NoncompleteLaw
