import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ReadComplex
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Collapse
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ComplexNecessity
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ReadPhase
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseExtension

open Filter MeasureTheory
open scoped Topology

namespace ComplexShiftLimits
open ReadComplexSpec RadialSpec ComplexNecessitySpec ReadPhaseSpec DecisionDataSpec
open ResidueSpec
open Collapse (value_one_iff_ne_zero identicallyZeroCollapse completelyMultiplicativeCollapse)
open ShiftLimits.ProcessSpec (shiftedRow)

noncomputable section

open private probabilityMapComp from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PoweredWord
open private residuePhaseEmpirical_eq from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ReadPhase
open private tendsto_map_parameter from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Drift
open private observation_measurable from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.RadialLimit
set_option backward.isDefEq.respectTransparency false

theorem canonicalSupportPhase : canonicalSupportPhaseStatement := by
  classical
  intro f p hp
  rw [supportPhase, ShiftLimits.Phase.ofPrimeValues_apply_prime _ _ p.property,
    dite_eq_left p.property.pos]
  split_ifs with h
  · exact (hp h).elim
  · rfl

private theorem phase_modulus_factorization (f : Positive → ℂ) (g : Phase)
    (hf : IsCompletelyMultiplicative f) (h1 : f 1 = 1)
    (hg : IsSupportPhaseExtension f g) (n : Positive) :
    f n = (‖f n‖ : ℂ) * (g n.val : ℂ) := by
  refine Nat.recOnMul (motive := fun k => ∀ hk : 0 < k,
    f ⟨k, hk⟩ = (‖f ⟨k, hk⟩‖ : ℂ) * (g k : ℂ)) ?_ ?_ ?_ ?_ n.val n.pos
  · omega
  · intro h
    change f 1 = (‖f 1‖ : ℂ) * (g 1 : ℂ)
    simp [h1, ShiftLimits.Phase.one_apply]
  · intro p hp h
    by_cases hz : f ⟨p, h⟩ = 0
    · simp [hz]
    · have hphase := hg (⟨p, hp⟩ : Nat.Primes) hz
      change (g p : ℂ) = f ⟨p, h⟩ / (‖f ⟨p, h⟩‖ : ℂ) at hphase
      rw [hphase]
      let z := f (⟨p, h⟩ : Positive)
      change z = (‖z‖ : ℂ) * (z / (‖z‖ : ℂ))
      have hr : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
      rw [← mul_div_assoc, mul_comm (‖z‖ : ℂ), mul_div_cancel_right₀ _ hr]
  · intro p q ihp ihq hpq
    have hp := Nat.pos_of_ne_zero (Nat.ne_zero_of_mul_ne_zero_left hpq.ne')
    have hq := Nat.pos_of_ne_zero (Nat.ne_zero_of_mul_ne_zero_right hpq.ne')
    rw [show f ⟨p * q, hpq⟩ = f ⟨p, hp⟩ * f ⟨q, hq⟩ from hf (⟨p, hp⟩ : Positive) ⟨q, hq⟩,
      norm_mul, Complex.ofReal_mul, ShiftLimits.Phase.map_mul _ hp hq, Circle.coe_mul]
    nth_rw 1 [ihp hp, ihq hq]
    ring

private theorem value_one_of_admissible (f : Positive → ℂ) (hf : IsCompletelyMultiplicative f)
    (ha : AdmissibleRadial (badPrimeSet f) (goodPrimeLogs f)) : f 1 = 1 := by
  apply (value_one_iff_ne_zero (fun m n _ => hf m n)).2
  intro hz
  let e : Nat.Primes ≃ badPrimeSet f :=
    ⟨fun p => ⟨p, congrFun hz ⟨p.val, p.property.pos⟩⟩, Subtype.val,
      fun _ => rfl, fun _ => Subtype.eta _ _⟩
  have hs : Summable (fun p : Nat.Primes => 1 / ((e p).val.val : ℝ)) :=
    e.summable_iff.mpr ha.1
  exact Nat.Primes.not_summable_one_div hs

private theorem attachRadius (f : Positive → ℂ) (g : Phase) (N : ℕ → Positive)
    (μ : ResiduePhaseLaw) (ℓ : ℝ) (hf : IsCompletelyMultiplicative f)
    (hg : IsSupportPhaseExtension f g) (ha : AdmissibleRadial (badPrimeSet f) (goodPrimeLogs f))
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (hμ : Tendsto (fun j => residuePhaseEmpirical g (N j)) atTop (𝓝 μ))
    (hc : Tendsto (fun j => radialCentre (badPrimeSet f) (goodPrimeLogs f) (N j)) atTop (𝓝 ℓ)) :
    IsOrdinaryShiftLimitAlong f N (observedPhaseLaw f ℓ μ) := by
  let B := badPrimeSet f
  let a := goodPrimeLogs f
  let x (n : ℕ) := shiftedRow g.circleExtend n
  let swap : ProfiniteInt × Path Circle → Path Circle × ProfiniteInt :=
    fun y => (y.2, y.1)
  have hs : Continuous swap := continuous_snd.prodMk continuous_fst
  have hx : Tendsto (fun j => (uniformPrefix (N j)).map (fun n => (x n, (n : ProfiniteInt))))
      atTop (𝓝 (μ.map swap)) := by
    have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ hs
    simpa only [residuePhaseEmpirical_eq, probabilityMapComp _ (measurable_of_countable _)
      hs.measurable, Function.comp_def, swap, x] using ht
  obtain ⟨hm, hp⟩ := RadialLimit.normRadialData f hf
  have hj := RadialLimit.adjoinRadial N (fun _ => x) (μ.map swap) (fun n => ‖f n‖) B a
    hm hp ha hN hx
  let R := (Path Circle × ProfiniteInt) × Path (ℝ × ℝ)
  let F : ℝ × R → Path ℂ := fun p h =>
    ((Real.exp p.1 * (p.2.2 h).2 : ℝ) : ℂ) * (p.2.1.1 h : ℂ)
  have hF : Continuous F := continuous_pi fun h =>
    (Complex.continuous_ofReal.comp ((Real.continuous_exp.comp continuous_fst).mul
      ((continuous_apply h).comp continuous_snd.snd).snd)).mul
      (continuous_subtype_val.comp ((continuous_apply h).comp continuous_snd.fst.fst))
  have hFm (r : ℝ) : Measurable (fun y : R => F (r, y)) :=
    (hF.comp (continuous_const.prodMk continuous_id)).measurable
  have hobs : Measurable (fun y : Path Circle × ProfiniteInt =>
      (y, RadialLimitSpec.radialObservation B a y.2)) :=
    measurable_id.prodMk ((observation_measurable B a).comp measurable_snd)
  have hmap := tendsto_map_parameter hj hc hF
  rw [probabilityMapComp _ hobs (hFm ℓ),
    probabilityMapComp _ hs.measurable ((hFm ℓ).comp hobs)] at hmap
  let row (j : ℕ) (i : ℤ) : ℂ :=
    ((Real.exp (radialCentre B a (N j)) *
      (RadialLimitSpec.normalizedObservation (fun n => ‖f n‖) B a (N j) i).2 : ℝ) : ℂ) *
        (g.circleExtend i : ℂ)
  have hrow : IsShiftLimitAlong row N (observedPhaseLaw f ℓ μ) := by
    refine ⟨hN, hmap.congr' (.of_forall fun j => ?_)⟩
    exact probabilityMapComp _ (measurable_of_countable _) (hFm _)
  apply (ShiftLaws.nonpositiveConvention row (fun _ => ShiftSpec.extend f) N _ ?_).1 hrow
  intro j i hi
  let m : Positive := ⟨i.toNat, by omega⟩
  have hgi : g.circleExtend i = g m.val := rfl
  dsimp only [row]
  rw [hgi]
  simp only [RadialLimitSpec.normalizedObservation, ShiftSpec.extend, dite_eq_left hi]
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  exact (phase_modulus_factorization f g hf (value_one_of_admissible f hf ha) hg m).symm

private theorem phaseResidueMarginal (g : Phase) (N : ℕ → Positive) (μ : ResiduePhaseLaw)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (hμ : Tendsto (fun j => residuePhaseEmpirical g (N j)) atTop (𝓝 μ)) :
    (μ.map Prod.fst : Measure ProfiniteInt) = residueHaar := by
  have he (T : Positive) : (residuePhaseEmpirical g T).map Prod.fst =
      (ResidueSamplingSpec.residuePositionEmpirical T).map Prod.fst := by
    rw [residuePhaseEmpirical_eq, ResidueSamplingSpec.residuePositionEmpirical,
      probabilityMapComp _ (measurable_of_countable _) measurable_fst,
      probabilityMapComp _ (measurable_of_countable _) measurable_fst]
    rfl
  have h₁ := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ continuous_fst
  have h₂ := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (ResidueSampling.residuePosition N hN) continuous_fst
  rw [tendsto_nhds_unique (h₁.congr' (.of_forall fun j => he (N j))) h₂,
    ProbabilityMeasure.toMeasure_map]
  change Measure.map Prod.fst (residueHaar.prod ResidueSamplingSpec.positionMeasure) = residueHaar
  let : IsProbabilityMeasure ResidueSamplingSpec.positionMeasure := ⟨by
    simp [ResidueSamplingSpec.positionMeasure]⟩
  simp

private theorem observed_ne_zero (f : Positive → ℂ) (ℓ : ℝ) (μ : ResiduePhaseLaw)
    (ha : AdmissibleRadial (badPrimeSet f) (goodPrimeLogs f))
    (hz : (μ.map Prod.fst : Measure ProfiniteInt) = residueHaar) :
    observedPhaseLaw f ℓ μ ≠ zeroComplexLaw := by
  let B := badPrimeSet f
  let a := goodPrimeLogs f
  let S : Set (Path ℂ) := {y | y 0 ≠ 0}
  let F : ProfiniteInt × Path Circle → Path ℂ := fun x =>
    ComplexModelSpec.complexWord B a ℓ x.1 x.2
  have hF : Measurable F :=
    measurable_snd.comp (measurable_snd.comp ((measurableComplexMarkedWord B a ℓ).comp
      (measurable_fst.prodMk ((measurable_const (a := (0 : ℝ))).prodMk measurable_snd))))
  have hS : MeasurableSet S :=
    (isOpen_ne_fun (continuous_apply (0 : ℤ)) continuous_const).measurableSet
  have he : F ⁻¹' S = Prod.fst ⁻¹' radialLiveSet B := by
    ext x
    change ComplexModelSpec.complexWord B a ℓ x.1 x.2 0 ≠ 0 ↔ x.1 ∈ radialLiveSet B
    rw [complexWordNeZeroIff]
    change x.1 + ((0 : ℤ) : ProfiniteInt) ∈ radialLiveSet B ↔ _
    simp
  have hL := measurableRadialLiveSet B
  have hmass : (observedPhaseLaw f ℓ μ : Measure (Path ℂ)) S = residueHaar (radialLiveSet B) := by
    change (μ.map F : Measure (Path ℂ)) S = _
    rw [ProbabilityMeasure.map_apply' _ hF.aemeasurable hS, he, ← hz,
      ProbabilityMeasure.map_apply' _ measurable_fst.aemeasurable hL]
  intro heq
  rw [heq] at hmass
  change Measure.dirac (0 : Path ℂ) S = _ at hmass
  rw [Measure.dirac_apply' _ hS] at hmass
  have hpos := RadialSeries.liveDensity B ha.1
  have hzero : residueHaar (radialLiveSet B) = 0 := by simpa [S] using hmass.symm
  exact hpos.2.ne' (hpos.1.symm.trans (by simp [measureReal_def, hzero]))

theorem readComplexPrediction : readComplexPredictionStatement := by
  intro f g N ℓ X hf hg ha hc hpred
  obtain ⟨hd, μ, hμ, rfl⟩ := hpred
  have hlim := (decidedPhaseLimit g N hd).2 μ hμ
  exact ⟨attachRadius f g N μ ℓ hf hg ha hd.1 hlim hc,
    observed_ne_zero f ℓ μ ha (phaseResidueMarginal g N μ hd.1 hlim)⟩

private theorem extractPrediction (f : Positive → ℂ) (g : Phase) (N : ℕ → Positive) (ℓ : ℝ)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) :
    ∃ (s : ℕ → ℕ) (X : ProcessLaw ℂ), StrictMono s ∧ IsComplexPrediction f g (N ∘ s) ℓ X := by
  obtain ⟨s, hs, hd⟩ := extractSimultaneousPowerDecisions g N hN
  obtain ⟨μ, hμ⟩ := (decidedPhaseLimit g (N ∘ s) hd).1
  exact ⟨s, _, hs, hd, μ, hμ, rfl⟩

theorem prescribedComplexLimits : prescribedComplexLimitsStatement := by
  intro f g N hf hg hN X
  constructor
  · rintro ⟨hX, s, hs, hx⟩
    obtain ⟨ha, _, _, ℓ, hc⟩ := radialNecessity f (N ∘ s) X hf hx hX
    obtain ⟨t, Y, ht, hy⟩ := extractPrediction f g (N ∘ s) ℓ (hN.comp hs.tendsto_atTop)
    have hct := hc.comp ht.tendsto_atTop
    have hlim := (readComplexPrediction f g (N ∘ (s ∘ t)) ℓ Y hf hg ha hct hy).1
    have he := tendsto_nhds_unique (hx.2.comp ht.tendsto_atTop) hlim.2
    exact ⟨ha, s ∘ t, ℓ, hs.comp ht, hct, he.symm ▸ hy⟩
  · rintro ⟨ha, s, ℓ, hs, hc, hy⟩
    exact ⟨(readComplexPrediction f g (N ∘ s) ℓ X hf hg ha hc hy).2,
      s, hs, (readComplexPrediction f g (N ∘ s) ℓ X hf hg ha hc hy).1⟩

theorem readComplex : readComplexStatement := by
  intro f g N hf hg hN X
  constructor
  · rintro ⟨hx, hX⟩
    obtain ⟨ha, _, _, ℓ, hc⟩ := radialNecessity f N X hf hx hX
    refine ⟨ha, ℓ, hc, fun s Y hs hy => ?_⟩
    have hlim := (readComplexPrediction f g (N ∘ s) ℓ Y hf hg ha (hc.comp hs.tendsto_atTop) hy).1
    exact tendsto_nhds_unique hlim.2 (hx.2.comp hs.tendsto_atTop)
  · rintro ⟨ha, ℓ, hc, hall⟩
    obtain ⟨s, Y, hs, hy⟩ := extractPrediction f g N ℓ hN
    have hY := (readComplexPrediction f g (N ∘ s) ℓ Y hf hg ha
      (hc.comp hs.tendsto_atTop) hy).2
    refine ⟨⟨hN, ?_⟩, hall s Y hs hy ▸ hY⟩
    apply Filter.tendsto_of_subseq_tendsto
    intro t ht
    obtain ⟨u, hu, htu⟩ := strictMono_subseq_of_tendsto_atTop ht
    obtain ⟨v, Z, hv, hz⟩ := extractPrediction f g (N ∘ (t ∘ u)) ℓ (hN.comp htu.tendsto_atTop)
    have hmono := htu.comp hv
    have hlim := (readComplexPrediction f g (N ∘ ((t ∘ u) ∘ v)) ℓ Z hf hg ha
      (hc.comp hmono.tendsto_atTop) hz).1
    exact ⟨u ∘ v, hall ((t ∘ u) ∘ v) Z hmono hz ▸ hlim.2⟩

theorem readComplexZero : readComplexZeroStatement := by
  intro f W N hf hw hN
  by_cases h : f = fun _ => 0
  · subst f
    have htop : Tendsto N atTop atTop :=
      tendsto_atTop.2 fun ⟨b, _⟩ => hN.eventually_ge_atTop b
    have hz : IsFullShiftLimit (extend (fun _ : Positive => (0 : ℂ))) zeroComplexLaw :=
      identicallyZeroCollapse
    exact iff_of_true ⟨hN, hz.comp htop⟩ (Or.inl rfl)
  · have h1 := (value_one_iff_ne_zero (fun m n _ => hf m n)).2 h
    have he : CollapseSpec.zeroLaw = zeroComplexLaw := rfl
    simpa only [h, false_or, h1, true_and, zeroReadout, he] using
      completelyMultiplicativeCollapse f h1 hf W hw N hN

end
end ComplexShiftLimits
