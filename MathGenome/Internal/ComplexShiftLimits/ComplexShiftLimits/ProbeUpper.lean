import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ProbeUpper
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ComplexNecessity
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConditionalStrength
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Observer
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.TwistLimits
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.BackgroundJoining
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.RadialLimit
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Probe
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Data.Nat.Periodic
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ComplexNecessity
open Filter MeasureTheory Set TopologicalSpace ProbabilityTheory
open scoped Topology BoundedContinuousFunction MeasureTheory ENNReal BigOperators

set_option backward.isDefEq.respectTransparency false

namespace ComplexShiftLimits

noncomputable section

open ShiftSpec (Positive Path ProcessLaw IsOrdinaryShiftLimitAlong)
open ComplexNecessitySpec


namespace ProbeUpper
open RadialLimitSpec RadialSpec ResidueSpec RadialSeries

open private norm_phaseHarmonic_le_one from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Probe
open private measurableHarmonic from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConditionalStrength

private theorem probabilityMapComp {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (μ : ProbabilityMeasure A) {f : A → B} {g : B → C}
    (hf : Measurable f) (hg : Measurable g) :
    (μ.map f).map g = μ.map (g ∘ f) := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  exact Measure.map_map hg hf

private def boundedOfNorm {A E : Type*} [TopologicalSpace A] [SeminormedAddCommGroup E]
    (f : A → E) (hf : Continuous f) (h : ∀ x, ‖f x‖ ≤ 1) : A →ᵇ E :=
  BoundedContinuousFunction.mkOfBound ⟨f, hf⟩ 2 (fun x y => by
    change dist (f x) (f y) ≤ 2
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [h x, h y]))

private def live (z : ℂ) : ℝ := if z = 0 then 0 else 1

private theorem measurableLive : Measurable live := by
  exact measurable_const.ite (measurableSet_singleton 0) measurable_const

private theorem supportMass (f : Positive → ℂ) (N : ℕ → Positive)
    (hf : ShiftSpec.IsCompletelyMultiplicative f)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (ha : RadialSpec.AdmissibleRadial (badPrimeSet f) (goodPrimeLogs f)) :
    Tendsto (fun j => ∫ x, live (x 0) ∂(ShiftSpec.empiricalLaw (ShiftSpec.extend f) (N j) :
      Measure (Path ℂ))) atTop (𝓝 (RadialSpec.radialDensity (badPrimeSet f))) := by
  classical
  let B := badPrimeSet f
  let a := goodPrimeLogs f
  obtain ⟨hm, hd⟩ := RadialLimit.normRadialData f hf
  have hn : Tendsto N atTop atTop := by
    apply tendsto_atTop.2
    intro n
    exact (tendsto_atTop.1 hN (n : ℕ)).mono fun j hj => hj
  have hr := (RadialLimit.radialLimit (fun n => ‖f n‖) B a hm hd ha).comp hn
  let clip (u : ℝ) := min 1 (max 0 u)
  have hc : Continuous clip := continuous_const.min (continuous_const.max continuous_id)
  have hbound (u : ℝ) : ‖clip u‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (le_min zero_le_one (le_max_left _ _))]
    exact min_le_left _ _
  let test (x : ProfiniteInt × Path (ℝ × ℝ)) := clip (x.2 0).1
  have ht : Continuous test := hc.comp ((continuous_apply (0 : ℤ)).comp continuous_snd).fst
  let t := boundedOfNorm test ht (fun x => hbound (x.2 0).1)
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hr) t
  change Tendsto (fun j => ∫ x, test x ∂(((ShiftSpec.uniformPrefix (N j)).map
    (fun n : ℕ => ((n : ProfiniteInt), fun i : ℤ =>
      normalizedObservation (fun m => ‖f m‖) B a (N j) ((n : ℤ) + i)))) :
      Measure (ProfiniteInt × Path (ℝ × ℝ)))) atTop _ at h
  simp_rw [ProbabilityMeasure.toMeasure_map, integral_map (measurable_of_countable _).aemeasurable
    ht.measurable.aestronglyMeasurable] at h
  have eN (j : ℕ) :
      (∫ x, live (x 0) ∂(ShiftSpec.empiricalLaw (ShiftSpec.extend f) (N j) : Measure (Path ℂ))) =
      ∫ n : ℕ, test ((n : ProfiniteInt), fun i : ℤ =>
        normalizedObservation (fun m => ‖f m‖) B a (N j) ((n : ℤ) + i))
        ∂(ShiftSpec.uniformPrefix (N j) : Measure ℕ) := by
    change (∫ x, live (x 0) ∂(((ShiftSpec.uniformPrefix (N j)).map
      (ShiftLimits.ProcessSpec.shiftedRow (ShiftSpec.extend f))) : Measure (Path ℂ))) = _
    have hmeas : Measurable (fun x : Path ℂ => live (x 0)) :=
      measurableLive.comp (measurable_pi_apply (0 : ℤ))
    rw [ProbabilityMeasure.toMeasure_map,
      integral_map (measurable_of_countable _).aemeasurable hmeas.aestronglyMeasurable]
    congr 1
    funext n
    simp only [test, ShiftLimits.ProcessSpec.shiftedRow, Int.add_zero,
      normalizedObservation, ShiftSpec.extend]
    split
    · rename_i hn
      simp only [norm_eq_zero]
      split <;> simp_all [live, clip]
    · norm_num [live, clip]
  simp_rw [eN]
  convert h using 2
  symm
  let base : ProbabilityMeasure ProfiniteInt := ⟨residueHaar, inferInstance⟩
  change (∫ x, test x ∂((base.map (fun z => (z, radialObservation B a z))) :
    Measure (ProfiniteInt × Path (ℝ × ℝ)))) = _
  rw [ProbabilityMeasure.toMeasure_map]
  change (∫ x, test x ∂residueHaar.map (fun z => (z, radialObservation B a z))) = _
  have hobs : Measurable (fun z : ProfiniteInt => (z, radialObservation B a z)) := by
    refine measurable_id.prodMk (Measurable.of_eval fun i => ?_)
    exact ((measurableRadialMask B).comp ((continuous_id.add continuous_const).measurable)).prodMk
      ((measurableRadialRadius B a).comp ((continuous_id.add continuous_const).measurable))
  rw [integral_map hobs.aemeasurable ht.measurable.aestronglyMeasurable]
  have hzero (z : ProfiniteInt) : translate 0 z = z := by simp [ResidueSpec.translate, ResidueSpec.diagonal]
  simp only [test, radialObservation, hzero]
  have hclip (z : ProfiniteInt) : clip (radialMask B z) = radialMask B z := by
    by_cases hz : z ∈ radialLiveSet B <;> simp [clip, RadialSpec.radialMask, hz]
  simp_rw [hclip]
  change (∫ z : ProfiniteInt, (RadialSpec.radialLiveSet B).indicator
    (fun _ => (1 : ℝ)) z ∂residueHaar) = _
  rw [integral_indicator (measurableRadialLiveSet B)]
  simpa using (liveDensity B ha.1).1

private def taper (k : ℕ) (z : ℂ) : ℝ := min 1 (max 0 ((k : ℝ) * ‖z‖ - 1))

private theorem continuousTaper (k : ℕ) : Continuous (taper k) := by
  unfold taper
  fun_prop

private theorem taperBounds (k : ℕ) (z : ℂ) : 0 ≤ taper k z ∧ taper k z ≤ live z := by
  refine ⟨le_min zero_le_one (le_max_left _ _), ?_⟩
  by_cases hz : z = 0
  · simp [hz, taper, live]
  · simpa only [live, hz, ite_false, taper] using (min_le_left (1 : ℝ) _)

private theorem limitTaper (z : ℂ) :
    Tendsto (fun k : ℕ => taper k z) atTop (𝓝 (live z)) := by
  by_cases hz : z = 0
  · simp [hz, live, taper]
  · have hp := norm_pos_iff.mpr hz
    have he : ∀ᶠ k : ℕ in atTop, (2 / ‖z‖ : ℝ) ≤ (k : ℝ) :=
      tendsto_atTop.1 tendsto_natCast_atTop_atTop _
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with k hk
    have hk' := (div_le_iff₀ hp).mp hk
    have h1 : (1 : ℝ) ≤ (k : ℝ) * ‖z‖ - 1 := by linarith
    simp [taper, live, hz, min_eq_left (h1.trans (le_max_right _ _))]

private theorem continuousTaperedHarmonic (k : ℕ) (b : ℤ) :
    Continuous (fun z : ℂ => (taper k z : ℂ) * phaseHarmonic b z) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst z
    have he : ∀ᶠ z : ℂ in 𝓝 0, (k : ℝ) * ‖z‖ < 1 := by
      have hc : Continuous (fun z : ℂ => (k : ℝ) * ‖z‖) := by fun_prop
      exact hc.continuousAt.eventually (eventually_lt_nhds (by simp))
    have heq : (fun z : ℂ => (0 : ℂ)) =ᶠ[𝓝 0]
        fun z => (taper k z : ℂ) * phaseHarmonic b z := by
      filter_upwards [he] with z hz
      have h : (k : ℝ) * ‖z‖ - 1 ≤ 0 := by linarith
      simp [taper, max_eq_left h]
    apply ContinuousAt.congr continuousAt_const heq
  · have hphase : ContinuousAt (fun w : ℂ => (w / (‖w‖ : ℂ)) ^ b) z :=
      (continuousAt_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousAt
        (by simpa using hz)).zpow₀ b (Or.inl (div_ne_zero hz (by simpa using hz)))
    have ht : ContinuousAt (fun w : ℂ => (taper k w : ℂ)) z :=
      (Complex.continuous_ofReal.comp (continuousTaper k)).continuousAt
    apply (ht.mul hphase).congr
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    simp [phaseHarmonic, ProbeSpec.phaseHarmonic, hw]

private theorem normHarmonic (b : ℤ) (z : ℂ) : ‖phaseHarmonic b z‖ = live z := by
  by_cases hz : z = 0
  · simp [phaseHarmonic, ProbeSpec.phaseHarmonic, live, hz]
  · simp only [phaseHarmonic, ProbeSpec.phaseHarmonic, live, hz, ite_false]
    rw [Complex.norm_zpow, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
      div_self (norm_ne_zero_iff.mpr hz), one_zpow]

/-- Weak convergence and convergence of the live mass suffice for the
discontinuous masked harmonic, even with an auxiliary continuous test. -/
private theorem tendstoHarmonicIntegral {Ω : Type*} [TopologicalSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {μj : ℕ → ProbabilityMeasure Ω}
    {μ : ProbabilityMeasure Ω} (hμ : Tendsto μj atTop (𝓝 μ))
    {z w : Ω → ℂ} (hz : Continuous z) (hw : Continuous w) (hw₁ : ∀ x, ‖w x‖ ≤ 1)
    (hl : Tendsto (fun j => ∫ x, live (z x) ∂(μj j : Measure Ω))
      atTop (𝓝 (∫ x, live (z x) ∂(μ : Measure Ω)))) (b : ℤ) :
    Tendsto (fun j => ∫ x, phaseHarmonic b (z x) * w x ∂(μj j : Measure Ω))
      atTop (𝓝 (∫ x, phaseHarmonic b (z x) * w x ∂(μ : Measure Ω))) := by
  let F (x : Ω) := phaseHarmonic b (z x) * w x
  let T (k : ℕ) (x : Ω) := taper k (z x)
  let G (k : ℕ) (x : Ω) := (T k x : ℂ) * F x
  have hF : Measurable F := ((measurableHarmonic b).comp hz.measurable).mul hw.measurable
  have hFn (x : Ω) : ‖F x‖ ≤ live (z x) := by
    rw [show F x = phaseHarmonic b (z x) * w x from rfl, norm_mul, normHarmonic]
    exact mul_le_of_le_one_right (by rw [← normHarmonic b]; positivity) (hw₁ x)
  have hl₁ (x : Ω) : live (z x) ≤ 1 := by by_cases h : z x = 0 <;> simp [live, h]
  have hT (k : ℕ) : Continuous (T k) := (continuousTaper k).comp hz
  have hG (k : ℕ) : Continuous (G k) := by
    have h : G k = ((fun u : ℂ => (taper k u : ℂ) * phaseHarmonic b u) ∘ z) * w := by
      funext x
      exact (mul_assoc _ _ _).symm
    rw [h]
    exact ((continuousTaperedHarmonic k b).comp hz).mul hw
  have hTn (k : ℕ) (x : Ω) : ‖T k x‖ ≤ 1 :=
    (Real.norm_of_nonneg (taperBounds k (z x)).1).trans_le
      ((taperBounds k (z x)).2.trans (hl₁ x))
  have hGn (k : ℕ) (x : Ω) : ‖G k x‖ ≤ 1 := by
    change ‖(T k x : ℂ) * F x‖ ≤ 1
    rw [norm_mul, Complex.norm_real]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hTn k x)).trans ((hFn x).trans (hl₁ x))
  have hweakT (k : ℕ) := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ
    (boundedOfNorm (T k) (hT k) (hTn k))
  have hweakG (k : ℕ) := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hμ
    (boundedOfNorm (G k) (hG k) (hGn k))
  have happ := tendsto_integral_of_dominated_convergence (μ := (μ : Measure Ω)) (fun _ => 1)
    (fun k => (hT k).measurable.aestronglyMeasurable) (integrable_const _) 
    (fun k => ae_of_all _ (hTn k)) (ae_of_all _ fun x => limitTaper (z x))
  have herror (ν : ProbabilityMeasure Ω) (k : ℕ) :
      dist (∫ x, F x ∂(ν : Measure Ω)) (∫ x, G k x ∂(ν : Measure Ω)) ≤
        (∫ x, live (z x) ∂(ν : Measure Ω)) - ∫ x, T k x ∂(ν : Measure Ω) := by
    have hFi : Integrable F (ν : Measure Ω) :=
      (integrable_const (1 : ℝ)).mono' hF.aestronglyMeasurable
        (ae_of_all _ fun x => (hFn x).trans (hl₁ x))
    have hGi : Integrable (G k) (ν : Measure Ω) :=
      (integrable_const (1 : ℝ)).mono' (hG k).measurable.aestronglyMeasurable
        (ae_of_all _ (hGn k))
    have hTi : Integrable (T k) (ν : Measure Ω) :=
      (integrable_const (1 : ℝ)).mono' (hT k).measurable.aestronglyMeasurable
        (ae_of_all _ (hTn k))
    have hLi : Integrable (fun x => live (z x)) (ν : Measure Ω) :=
      (integrable_const (1 : ℝ)).mono' (measurableLive.comp hz.measurable).aestronglyMeasurable
        (ae_of_all _ fun x => by by_cases h : z x = 0 <;> simp [live, h])
    rw [dist_eq_norm, ← integral_sub hFi hGi, ← integral_sub hLi hTi]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (ae_of_all _ fun _ => norm_nonneg _) (hLi.sub hTi) (ae_of_all _ fun x => ?_))
    change ‖F x - (T k x : ℂ) * F x‖ ≤ live (z x) - T k x
    rw [show F x - (T k x : ℂ) * F x = (1 - (T k x : ℂ)) * F x by simp [sub_mul],
      norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr ((taperBounds k (z x)).2.trans (hl₁ x)))]
    by_cases hzero : z x = 0
    · have hFx := le_antisymm (hFn x) (by simp [hzero, live])
      simp [hzero, live, T, taper] at hFx ⊢
      simp [hFx]
    · have h : live (z x) = 1 := by simp [live, hzero]
      rw [h]
      exact mul_le_of_le_one_right
        (sub_nonneg.mpr ((taperBounds k (z x)).2.trans (hl₁ x))) ((hFn x).trans (hl₁ x))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hsmall := (tendsto_const_nhds (x := ∫ x, live (z x) ∂(μ : Measure Ω))).sub happ
  have hk := (tendsto_order.1 hsmall).2 (ε / 3) (by linarith)
  obtain ⟨k, hk⟩ := hk.exists
  have he := hl.sub (hweakT k)
  filter_upwards [(tendsto_order.1 he).2 (ε / 3) hk,
    (Metric.tendsto_nhds.1 (hweakG k)) (ε / 3) (by positivity)] with j hj hj'
  have h₁ := herror (μj j) k
  have h₂ := herror μ k
  have h₃ := dist_triangle4 (∫ x, F x ∂(μj j : Measure Ω))
    (∫ x, G k x ∂(μj j : Measure Ω)) (∫ x, G k x ∂(μ : Measure Ω))
    (∫ x, F x ∂(μ : Measure Ω))
  rw [dist_comm (∫ x, G k x ∂(μ : Measure Ω)) (∫ x, F x ∂(μ : Measure Ω))] at h₃
  change dist (∫ x, F x ∂(μj j : Measure Ω)) (∫ x, F x ∂(μ : Measure Ω)) < ε
  change (∫ x, live (z x) ∂(μj j : Measure Ω)) -
    (∫ x, T k x ∂(μj j : Measure Ω)) < ε / 3 at hj
  change dist (∫ x, G k x ∂(μj j : Measure Ω)) (∫ x, G k x ∂(μ : Measure Ω)) < ε / 3 at hj'
  linarith

private theorem tightRange {A : Type*} [TopologicalSpace A] [PolishSpace A]
    [MeasurableSpace A] [BorelSpace A] {μ : ℕ → ProbabilityMeasure A}
    {ν : ProbabilityMeasure A} (h : Tendsto μ atTop (𝓝 ν)) :
    IsTightMeasureSet (range fun j => (μ j : Measure A)) := by
  letI := upgradeIsCompletelyMetrizable A
  have hco : Tendsto μ (Filter.cocompact ℕ) (𝓝 ν) := by rwa [cocompact_eq_atTop]
  have hc : IsCompact (insert ν (range μ)) :=
    hco.isCompact_insert_range_of_cocompact continuous_of_discreteTopology
  have hc' : IsCompact (closure (range μ)) :=
    hc.of_isClosed_subset isClosed_closure
      (closure_minimal (subset_insert _ _) hc.isClosed)
  apply (isTightMeasureSet_of_isCompact_closure hc').subset
  rintro _ ⟨j, rfl⟩
  exact ⟨μ j, mem_range_self j, rfl⟩

private theorem jointSubsequence {A D : Type*} [TopologicalSpace A] [PolishSpace A]
    [MeasurableSpace A] [BorelSpace A] [TopologicalSpace D] [PolishSpace D]
    [MeasurableSpace D] [BorelSpace D] (π : ℕ → ProbabilityMeasure (A × D))
    {μ : ProbabilityMeasure A} {ν : ProbabilityMeasure D}
    (hA : Tendsto (fun j => (π j).map Prod.fst) atTop (𝓝 μ))
    (hD : Tendsto (fun j => (π j).map Prod.snd) atTop (𝓝 ν)) :
    ∃ (ω : ProbabilityMeasure (A × D)) (σ : ℕ → ℕ), StrictMono σ ∧
      Tendsto (π ∘ σ) atTop (𝓝 ω) := by
  have ht : IsTightMeasureSet (range fun j => (π j : Measure (A × D))) := by
    apply IsTightMeasureSet.prodMk
    · apply (tightRange hA).subset
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨j, (ProbabilityMeasure.toMeasure_map _).symm⟩
    · apply (tightRange hD).subset
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨j, (ProbabilityMeasure.toMeasure_map _).symm⟩
  have hc : IsCompact (closure (range π)) := by
    apply isCompact_closure_of_isTightMeasureSet
    apply ht.subset
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact mem_range_self j
  obtain ⟨ω, -, σ, hσ, hlim⟩ :=
    hc.isSeqCompact.subseq_of_frequently_in (Frequently.of_forall fun j =>
      subset_closure (mem_range_self j))
  exact ⟨ω, σ, hσ, hlim⟩

private theorem periodicSubsequence {q : ℕ} [NeZero q] (ψ : ℕ → ℕ → ℂ)
    (hp : ∀ j, Function.Periodic (ψ j) q) (hb : ∀ j n, ‖ψ j n‖ ≤ 1) :
    ∃ (u : ZMod q → ℂ) (σ : ℕ → ℕ), StrictMono σ ∧ (∀ z, ‖u z‖ ≤ 1) ∧
      ∀ ε > 0, ∀ᶠ j in atTop, ∀ n : ℕ, ‖ψ (σ j) n - u (n : ZMod q)‖ < ε := by
  let word (j : ℕ) (z : ZMod q) : Metric.closedBall (0 : ℂ) 1 :=
    ⟨ψ j z.val, by simpa [Metric.mem_closedBall, dist_zero_right] using hb j z.val⟩
  letI : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  obtain ⟨u, σ, hσ, hu⟩ := SeqCompactSpace.tendsto_subseq word
  refine ⟨fun z => u z, σ, hσ, fun z => by
    have hv : dist (u z : ℂ) 0 ≤ 1 := (u z).property
    simpa only [dist_zero_right] using hv, ?_⟩
  intro ε hε
  have he (z : ZMod q) : ∀ᶠ j in atTop, ‖ψ (σ j) z.val - (u z : ℂ)‖ < ε := by
    simpa [word, Subtype.dist_eq, dist_eq_norm, Function.comp_def] using
      (Metric.tendsto_nhds.1 ((continuous_apply z).continuousAt.tendsto.comp hu)) ε hε
  filter_upwards [Filter.eventually_all.mpr he] with j hj n
  simpa only [ZMod.val_natCast, (hp (σ j)).map_mod_nat] using hj (n : ZMod q)

open EntropySpec (completedField observedField IsConditionalLaw RecoveryHypotheses processEntropy)
open ShiftLimits.ProcessSpec (Stationary firstProcessMarginal secondProcessMarginal)
open private singletonConditionalLaw integralConditionalLaw from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConditionalStrength
open private map_completion from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConditionOnKernel

private theorem observedMoment
    {A : Type*} [MeasurableSpace A] (μ : ProcessLaw (A × ℂ)) (X : ProcessLaw ℂ)
    (hm : secondProcessMarginal μ = X) (I : Set ℤ)
    (k : Path ℂ → ProbabilityMeasure ℂ) (hk : Measurable k)
    (hlaw : IsConditionalLaw (μ : Measure (Path (A × ℂ)))
      (observedField (μ : Measure (Path (A × ℂ))) (fun x i => (x i).2) I)
      (fun x => (x 0).2) (fun x => k (fun i => (x i).2))) (b : ℤ) :
    (∫ x, ‖∫ y, phaseHarmonic b y ∂(k x : Measure ℂ)‖ ∂(X : Measure (Path ℂ))) =
      ProbeUpperSpec.observedHarmonicNorm X I b := by
  let Y : Path (A × ℂ) → Path ℂ := fun x i => (x i).2
  let P : Measure (Path (A × ℂ)) := μ
  let Q : Measure (Path ℂ) := X
  let G (_ : Unit) := observedField Q id I
  let H (_ : Unit) := observedField P Y I
  let R (x : Path ℂ) (i : I) := x i
  let m (x : Path ℂ) : ℂ := ∫ y, phaseHarmonic b y ∂(k x : Measure ℂ)
  have hY : Measurable Y := Measurable.of_eval fun i => (measurable_pi_apply i).snd
  have hmap : P.map Y = Q := by
    exact (ProbabilityMeasure.toMeasure_map μ).symm.trans
      (congrArg (fun ξ : ProcessLaw ℂ => (ξ : Measure (Path ℂ))) hm)
  have hp : MeasurePreserving Y P Q := ⟨hY, hmap⟩
  have hp' : @MeasurePreserving (NullMeasurableSpace (Path (A × ℂ)) P)
      (NullMeasurableSpace (Path ℂ) Q) _ _ Y P.completion Q.completion := by
    have h : @Measurable (NullMeasurableSpace (Path (A × ℂ)) P)
        (NullMeasurableSpace (Path ℂ) Q) _ _ Y :=
      fun _ hs => NullMeasurableSet.preimage hs hp.quasiMeasurePreserving
    refine ⟨h, Measure.ext fun s hs => ?_⟩
    rw [Measure.map_apply h hs]
    exact hp.measure_preimage hs
  have hR : Measurable R := Measurable.of_eval fun i => measurable_pi_apply (i : ℤ)
  have hG : G () ≤ (inferInstance : MeasurableSpace (NullMeasurableSpace (Path ℂ) Q)) := by
    rintro s ⟨t, ⟨u, hu, rfl⟩, he⟩
    exact ⟨R ⁻¹' u, hR hu, he⟩
  have hcomp (s : Set (Path ℂ))
      (hs : @MeasurableSet (NullMeasurableSpace (Path ℂ) Q) _ s) :
      MeasurableSet[G ()] s ↔ MeasurableSet[H ()] (Y ⁻¹' s) := by
    constructor
    · rintro ⟨t, ⟨u, hu, rfl⟩, ht⟩
      exact ⟨(R ∘ Y) ⁻¹' u, ⟨u, hu, rfl⟩, hp.quasiMeasurePreserving.ae ht⟩
    · rintro ⟨t, ⟨u, hu, rfl⟩, ht⟩
      refine ⟨R ⁻¹' u, ⟨u, hu, rfl⟩, ?_⟩
      have htest : @MeasurableSet (NullMeasurableSpace (Path ℂ) Q) _
          {x | s x = (R ⁻¹' u) x} := by
        have htu := (hR hu).nullMeasurableSet (μ := Q)
        convert (hs.inter htu).union (hs.compl.inter htu.compl) using 1
        ext x
        change (x ∈ s) = (x ∈ R ⁻¹' u) ↔
          ((x ∈ s ∧ x ∈ R ⁻¹' u) ∨ (x ∉ s ∧ x ∉ R ⁻¹' u))
        by_cases h₁ : x ∈ s <;> by_cases h₂ : x ∈ R ⁻¹' u <;> simp [h₁, h₂]
      have ht' : ∀ᵐ x : NullMeasurableSpace (Path (A × ℂ)) P ∂P.completion,
          s (Y x) = (R ⁻¹' u) (Y x) := ht
      have hh := (ae_map_iff hp'.measurable.aemeasurable htest).2 ht'
      rw [hp'.map_eq] at hh
      exact hh
  let Ω := NullMeasurableSpace (Path ℂ) Q
  let Ω' := NullMeasurableSpace (Path (A × ℂ)) P
  have hY0 : @Measurable _ _ MeasurableSpace.pi _ (fun x : Path ℂ => x 0) :=
    measurable_pi_apply _
  have hLC : IsConditionalLaw Q (G ()) (fun x : Path ℂ => x 0) k := by
    refine ⟨fun s hs => (hcomp _ ((hk hs).nullMeasurableSet (μ := Q))).2 (hlaw.1 hs), ?_⟩
    intro s hs t ht
    have ht' : MeasurableSet[G ()] t := ht
    calc
      (∫⁻ x in t, (k x : Measure ℂ) s ∂Q.completion) =
          ∫⁻ x in Y ⁻¹' t, (k (Y x) : Measure ℂ) s ∂P.completion :=
        (hp'.setLIntegral_comp_preimage (hG _ ht) ((Measure.measurable_coe hs).comp
          (measurable_subtype_coe.comp (hk.mono le_eventuallyMeasurableSpace le_rfl)))).symm
      _ = P.completion (Y ⁻¹' t ∩ (fun x : Ω' => (x 0).2) ⁻¹' s) :=
        hlaw.2 s hs _ ((hcomp _ (hG _ ht)).1 ht')
      _ = Q.completion (t ∩ (fun x : Ω => x 0) ⁻¹' s) :=
        hp'.measure_preimage (((hG _ ht).inter ((hY0.mono le_eventuallyMeasurableSpace le_rfl) hs)).nullMeasurableSet)
  have heq := integralConditionalLaw hG hY0 hLC (measurableHarmonic b) 1
    (norm_phaseHarmonic_le_one b)
  have hm' : Measurable m := by
    exact (measurableHarmonic b).stronglyMeasurable.integral_kernel
      (κ := ⟨fun x => k x, measurable_subtype_coe.comp hk⟩) |>.measurable
  change (∫ x, ‖m x‖ ∂Q) =
    ∫ x, ‖Q.completion[fun y => ProbeSpec.phaseHarmonic b (y 0) | G ()] x‖ ∂Q.completion
  have hid := map_completion Q (f := (id : Path ℂ → Path ℂ)) measurable_id
  rw [Measure.map_id] at hid
  have hId : @Measurable Ω (Path ℂ) _ MeasurableSpace.pi id :=
    fun _ hs => hs.nullMeasurableSet
  calc
    (∫ x, ‖m x‖ ∂Q) = ∫ x : Ω, ‖m x‖ ∂Q.completion := by
      have h := integral_map (μ := Q.completion) hId.aemeasurable hm'.norm.aestronglyMeasurable
      rwa [hid] at h
    _ = _ := integral_congr_ae (heq.mono fun x hx => congrArg norm hx)

private theorem joiningBound {A D : Type*} [MeasurableSpace A] [StandardBorelSpace A]
    [MeasurableSpace D] {μ : ProcessLaw (A × ℂ)}
    {K : Path (A × ℂ) → Path (ProbabilityMeasure ℂ)} (hK : RecoveryHypotheses μ K)
    {X : ProcessLaw ℂ} (hX : secondProcessMarginal μ = X)
    (ν : ProcessLaw (ℂ × D)) (hν : Stationary ν) (hfst : firstProcessMarginal ν = X)
    (hzero : processEntropy (secondProcessMarginal ν) = 0) {I : Set ℤ}
    (hI : I ∈ ({ConditionalStrengthSpec.strictPast, ConditionalStrengthSpec.otherSites} : Set (Set ℤ)))
    (b : ℤ) (w : Path D → ℂ) (hw : Measurable w) (hw₁ : ∀ x, ‖w x‖ ≤ 1) :
    ‖∫ x, phaseHarmonic b (x 0).1 * w (fun i => (x i).2) ∂(ν : Measure (Path (ℂ × D)))‖ ≤
      ProbeUpperSpec.observedHarmonicNorm X I b := by
  obtain ⟨k, hk, he, hobs⟩ := Observer.stability μ K hK
  let P : Measure (Path (ℂ × D)) := ν
  let Y : Path (ℂ × D) → Path ℂ := fun x i => (x i).1
  let V : Path (ℂ × D) → Path D := fun x i => (x i).2
  let F (_ : Unit) := MeasurableSpace.comap (fun x => (k (Y x), V x)) inferInstance
  let G (_ : Unit) := completedField P (F ())
  let Ω := NullMeasurableSpace (Path (ℂ × D)) P
  letI : MeasurableSpace Ω := NullMeasurableSpace.instMeasurableSpace
  let Pc : Measure Ω := P.completion
  letI : IsFiniteMeasure Pc := ⟨measure_lt_top (μ := P) _⟩
  let W (x : Ω) := w (V x)
  let H (x : Ω) := phaseHarmonic b (x 0).1
  let M (x : Path ℂ) := ∫ y, phaseHarmonic b y ∂(k x 0 : Measure ℂ)
  have hY : Measurable Y := Measurable.of_eval fun i => (measurable_pi_apply i).fst
  have hV : Measurable V := Measurable.of_eval fun i => (measurable_pi_apply i).snd
  have hG : G () ≤ (inferInstance : MeasurableSpace Ω) := by
    rintro s ⟨t, ⟨u, hu, rfl⟩, heq⟩
    exact ⟨_, ((hk.comp hY).prodMk hV) hu, heq⟩
  have hW : Measurable[G ()] W := by
    intro s hs
    exact le_eventuallyMeasurableSpace _ ⟨Prod.snd ⁻¹' (w ⁻¹' s), measurable_snd (hw hs), rfl⟩
  have hH : Measurable H := ((measurableHarmonic b).comp (measurable_pi_apply 0).fst).mono
    le_eventuallyMeasurableSpace le_rfl
  have hHi : Integrable H Pc := (integrable_const (1 : ℝ)).mono' hH.aestronglyMeasurable
    (ae_of_all _ fun x => norm_phaseHarmonic_le_one b (x 0).1)
  have hWi : Integrable (fun x => H x * W x) Pc :=
    hHi.mul_bdd ((hW.mono hG le_rfl).aestronglyMeasurable) (ae_of_all _ fun x => hw₁ (V x))
  have hG' : IsConditionalLaw P (G ()) (fun x => (x 0).1) (fun x => k (Y x) 0) :=
    hobs ν hν (hfst.trans hX.symm) hzero
  have he' := integralConditionalLaw hG (measurable_pi_apply 0).fst hG'
    (measurableHarmonic b) 1 (norm_phaseHarmonic_le_one b)
  have he'' := condExp_bilin_of_stronglyMeasurable_right
    (ContinuousLinearMap.mul ℝ ℂ) hW.stronglyMeasurable hWi hHi
  have hCL := singletonConditionalLaw
    (show MaskPredictionSpec.Conclusions μ K X from by
      obtain ⟨hpast, hfuture, htail, hpin, hout, hstrict, _⟩ := Recovery.recovery μ K hK
      exact ⟨hX, hpast, hfuture, htail, hpin, hout, hstrict⟩) hI
  have hLaw : IsConditionalLaw (μ : Measure (Path (A × ℂ)))
      (observedField (μ : Measure (Path (A × ℂ))) (fun x i => (x i).2) I)
      (fun x => (x 0).2) (fun x => k (fun i => (x i).2) 0) := by
    refine ⟨?_, ?_⟩
    · intro s hs
      obtain ⟨t, ht, het⟩ := hCL.1 hs
      refine ⟨t, ht, ?_⟩
      filter_upwards [he, het] with x hx ht
      simpa [hx] using ht
    · intro s hs t ht
      have hae : (fun x => ((k (fun i => (x i).2) 0) : Measure ℂ) s) =ᵐ[
          (μ : Measure (Path (A × ℂ))).completion.restrict t] fun x => (K x 0 : Measure ℂ) s :=
        ae_restrict_of_ae (show _ =ᵐ[(μ : Measure (Path (A × ℂ))).completion] _ from
          he.mono fun x hx => congrArg (fun g : Path (ProbabilityMeasure ℂ) =>
            (g 0 : Measure ℂ) s) hx)
      rw [lintegral_congr_ae hae]
      exact hCL.2 s hs t ht
  have hnorm := observedMoment μ X hX I (fun x => k x 0)
    ((measurable_pi_apply 0).comp hk) hLaw b
  have hM : Measurable M := by
    exact (measurableHarmonic b).stronglyMeasurable.integral_kernel
      (κ := ⟨fun x => k x 0, measurable_subtype_coe.comp ((measurable_pi_apply 0).comp hk)⟩)
        |>.measurable
  have hMi : Integrable (fun x : Ω => ‖M (Y x)‖) Pc := by
    have hmeas : Measurable (fun x : Ω => ‖M (Y x)‖) :=
      (hM.comp hY).norm.mono le_eventuallyMeasurableSpace le_rfl
    apply (integrable_const (μ := Pc) (1 : ℝ)).mono' hmeas.aestronglyMeasurable
    exact ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      simpa [M] using (norm_integral_le_of_norm_le_const
        (μ := (k (Y x) 0 : Measure ℂ)) (ae_of_all _ (norm_phaseHarmonic_le_one b)))
  have hYmap : @Measure.map Ω (Path ℂ) _ MeasurableSpace.pi Y Pc = (X : Measure (Path ℂ)) :=
    (map_completion P hY).trans ((ProbabilityMeasure.toMeasure_map ν).symm.trans
      (congrArg (fun ξ : ProcessLaw ℂ => (ξ : Measure (Path ℂ))) hfst))
  have hInt : (∫ x, H x * W x ∂Pc) = ∫ x, M (Y x) * W x ∂Pc := by
    letI : SigmaFinite (Pc.trim hG) := (isFiniteMeasure_trim (μ := Pc) hG).toSigmaFinite
    refine (integral_condExp (μ := Pc) (f := fun x => H x * W x) hG).symm.trans ?_
    refine integral_congr_ae ?_
    filter_upwards [he', he''] with x h₁ h₂
    change Pc[(fun ω => H ω * W ω) | G ()] x = _
    exact h₂.trans (congrArg (· * W x) h₁.symm)
  have hraw : (∫ x, H x * W x ∂Pc) =
      ∫ x, phaseHarmonic b (x 0).1 * w (fun i => (x i).2) ∂P := by
    have e := map_completion P (f := (id : Path (ℂ × D) → Path (ℂ × D))) measurable_id
    rw [Measure.map_id] at e
    have hid : @Measurable Ω (Path (ℂ × D)) _ MeasurableSpace.pi id :=
      measurable_id.mono le_eventuallyMeasurableSpace le_rfl
    exact (integral_map (μ := Pc) hid.aemeasurable
      (((measurableHarmonic b).comp (measurable_pi_apply 0).fst).mul (hw.comp hV)).aestronglyMeasurable).symm.trans
        (congrArg (fun q : Measure (Path (ℂ × D)) =>
          ∫ x, phaseHarmonic b (x 0).1 * w (fun i => (x i).2) ∂q) e)
  rw [← hraw, hInt, ← hnorm]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← hYmap, integral_map (hY.mono le_eventuallyMeasurableSpace le_rfl).aemeasurable
    hM.norm.aestronglyMeasurable]
  exact integral_mono_of_nonneg (ae_of_all _ fun x => norm_nonneg _) hMi
    (ae_of_all _ fun x => by
      change ‖M (Y x) * W x‖ ≤ ‖M (Y x)‖
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hw₁ _))

open AbstractMaskSpec
open MaskStationarySpec (backgroundStep maskBackgroundPath)
open MaskPredictionSpec (haarPath rootedPath)
open ZeroBackgroundSpec (profiniteResiduePath)
open private productRecovery rootedDecode measurable_rootedBackground rootedDecode_background
  rootedBackground_step translate_zero from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MaskPrediction
open private measurable_profiniteResiduePath profiniteResiduePath_translate
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ZeroBackground

/-- The classified laws each admit the background required by the observer lemma. -/
private theorem modelRecovery {B a ℓ p}
    (hm : ComplexModelSpec.IsAdmissibleComplexModel (.nonzero B a ℓ p)) :
    ∃ (A : Type) (m : MeasurableSpace A) (hsb : @StandardBorelSpace A m)
      (μ : @ProcessLaw (A × ℂ) (@Prod.instMeasurableSpace A ℂ m _))
      (K : Path (A × ℂ) → Path (ProbabilityMeasure ℂ)),
      @RecoveryHypotheses A ℂ m _ hsb _ μ K ∧
        @secondProcessMarginal A ℂ m _ μ = ComplexModelSpec.complexModelLaw (.nonzero B a ℓ p) := by
  have rooted (M : ResidueMask) (r : Positive) (ρ : MaskNoise) (d : ℕ)
      (τ : ProbabilityMeasure Circle) :
      ∃ (μ : ProcessLaw ((ProfiniteInt × Circle) × ℂ))
        (K : Path ((ProfiniteInt × Circle) × ℂ) → Path (ProbabilityMeasure ℂ)),
        RecoveryHypotheses μ K ∧ secondProcessMarginal μ = maskLaw M r ρ d τ := by
    let ν : ProbabilityMeasure MaskBackground :=
      ⟨maskBackgroundKernel d ∘ₘ (τ : Measure Circle), inferInstance⟩
    let Q : ProbabilityMeasure (MaskBackground × Path ℂ) :=
      ⟨(ν : Measure MaskBackground) ⊗ₘ maskPathKernel M r ρ, inferInstance⟩
    have hQ := ((maskDisintegration M r ρ d).2.1 τ).2.2.2
    have hpres : MeasurePreserving Prod.snd
        (maskJointLaw M r ρ d τ : Measure (Circle × (MaskBackground × Path ℂ)))
        (Q : Measure (MaskBackground × Path ℂ)) := ⟨measurable_snd, hQ⟩
    have hs := hpres.of_semiconj (maskStationary M r ρ d τ).1 (fun _ => rfl)
      (frozenMaskStationary M r ρ d 1).1.measurable
    refine ⟨Q.map rootedPath, MaskPredictionSpec.rootedK M r ρ, ?_, ?_⟩
    · exact productRecovery ν (maskPathKernel M r ρ) (maskSiteKernel M r ρ)
        maskBackgroundPath rootedDecode measurable_rootedBackground
        (((measurable_pi_apply (0 : ℤ)).fst).prodMk
          (Measurable.of_eval fun i => (measurable_pi_apply i).snd))
        rootedDecode_background (maskPathKernelProduct M r ρ) (maskBackgroundEntropy d τ).2
        backgroundStep rootedBackground_step (maskKernelEquivariance M r ρ).1 hs
    · have hf : Measurable rootedPath := by
        refine Measurable.of_eval fun i => ?_
        exact ((measurable_pi_apply i).comp (measurable_rootedBackground.comp measurable_fst)).prodMk
          ((measurable_pi_apply i).comp (show Measurable (Prod.snd : MaskBackground × Path ℂ → Path ℂ)
            from measurable_snd))
      change (Q.map rootedPath).map (fun x i => (x i).2) = _
      rw [probabilityMapComp _ hf (Measurable.of_eval fun i => (measurable_pi_apply i).snd)]
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map]
      change (Q : Measure (MaskBackground × Path ℂ)).snd = _
      have ho := maskJointLaw_observed M r ρ d τ
      rw [hQ] at ho
      exact ho
  have h := complexModelUsesMask B a ℓ p hm
  cases p with
  | haar =>
    obtain ⟨M, _, hM⟩ := h
    let ν : ProbabilityMeasure ProfiniteInt := ⟨residueHaar, inferInstance⟩
    let μ := (haarMaskJointLaw M).map haarPath
    let K := MaskPredictionSpec.haarK M
    refine ⟨ProfiniteInt, inferInstance, inferInstance, μ, K, ?_, ?_⟩
    · exact productRecovery ν (haarMaskPathKernel M) (haarMaskSiteKernel M)
        _ (fun x => x 0) measurable_profiniteResiduePath (measurable_pi_apply (0 : ℤ))
        translate_zero (haarMaskPathKernelProduct M) profiniteResidueEntropyZero
        (translate 1) profiniteResiduePath_translate
        (haarMaskKernelEquivariance M).1 (haarMaskStationary M).1
    · exact (MaskPrediction.haar M).1.1.trans hM.symm
  | fixed r χ w t η =>
    obtain ⟨M, ρ, _, _, hM⟩ := h
    obtain ⟨μ, K, hh, he⟩ := rooted M r ρ 0 (ComplexAsMaskSpec.complexTopLaw (.fixed t η))
    exact ⟨_, inferInstance, inferInstance, μ, K, hh, he.trans hM.symm⟩
  | moving r χ w d β ρ =>
    obtain ⟨M, σ, _, _, hM⟩ := h
    obtain ⟨μ, K, hh, he⟩ := rooted M r σ _
      (ComplexAsMaskSpec.complexTopLaw (.moving d β))
    exact ⟨_, inferInstance, inferInstance, μ, K, hh, he.trans hM.symm⟩

open BackgroundJoiningSpec (Marks expandedLaw expandedEmpiricalLaw)
open ShiftLimits.ProcessSpec (WeakConverges)
open ShiftLimits.ProcessSpec (shiftedRow pairPaths)
open ShiftSpec (uniformPrefix extend markedEmpiricalLaw)
open TwistLimitsSpec (Observation observation sampleLaw withResidues)
open private continuous_expand from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.BackgroundJoining
open private probeScore_le_one probeScores_nonempty from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Probe

local instance : PolishSpace Circle :=
  (Metric.isClosed_sphere : IsClosed (Metric.sphere (0 : ℂ) 1)).polishSpace

local instance : BorelSpace (Path (ℂ × (Circle × Marks))) :=
  inferInstanceAs (BorelSpace (ℤ → ℂ × (Circle × (ProfiniteInt × unitInterval))))

local instance : TopologicalSpace (ProcessLaw (ℂ × (Circle × Marks))) :=
  ProbabilityMeasure.instTopologicalSpace

private def combinedRow (f : Positive → ℂ) (t : ℝ) : Path (ℂ × Circle) :=
  pairPaths (extend f) (extend fun n : Positive => ShiftSpec.twist t (n : ℕ))

private theorem extractJoining (f : Positive → ℂ) (N : ℕ → Positive) (t : ℕ → ℝ)
    (X : ProcessLaw ℂ) (hX : IsOrdinaryShiftLimitAlong f N X)
    (ν : ProbabilityMeasure (ℝ × Path Circle))
    (hν : Tendsto (fun j => sampleLaw (N j) (t j)) atTop (𝓝 (withResidues ν)))
    (hzero : processEntropy (ν.map Prod.snd) = 0) :
    ∃ (σ : ℕ → ℕ) (η : ProcessLaw (ℂ × (Circle × Marks))), StrictMono σ ∧
      Stationary η ∧ firstProcessMarginal η = X ∧ processEntropy (secondProcessMarginal η) = 0 ∧
      Tendsto (fun j => expandedEmpiricalLaw (combinedRow f (t (σ j))) (N (σ j))) atTop (𝓝 η) := by
  let A := Path ℂ
  let π (j : ℕ) : ProbabilityMeasure (A × Observation) :=
    (uniformPrefix (N j)).map fun n => (shiftedRow (extend f) n, observation (N j) (t j) n)
  have hπ₁ (j : ℕ) : (π j).map Prod.fst = ShiftSpec.empiricalLaw (extend f) (N j) :=
    probabilityMapComp _ (measurable_of_countable _) measurable_fst
  have hπ₂ (j : ℕ) : (π j).map Prod.snd = sampleLaw (N j) (t j) :=
    probabilityMapComp _ (measurable_of_countable _) measurable_snd
  have hxWeak : Tendsto (fun j => ShiftSpec.empiricalLaw (extend f) (N j)) atTop (𝓝 X) := hX.2
  obtain ⟨ω, σ, hσ, hω⟩ := jointSubsequence π (by simpa only [hπ₁] using hxWeak)
    (by simpa only [hπ₂] using hν)
  let read (x : A × Observation) : ProfiniteInt × ℝ × Path (ℂ × Circle) :=
    (x.2.2, x.2.1.1, pairPaths x.1 x.2.1.2)
  have hread : Continuous read :=
    continuous_snd.snd.prodMk (continuous_snd.fst.fst.prodMk
      (continuous_pi fun i => ((continuous_apply i).comp continuous_fst).prodMk
        ((continuous_apply i).comp continuous_snd.fst.snd)))
  let μ := ω.map read
  let η := expandedLaw μ
  have hmarks (j : ℕ) : (π j).map read = markedEmpiricalLaw (combinedRow f (t j)) (N j) :=
    probabilityMapComp _ (measurable_of_countable _) hread.measurable
  have hjoint : ShiftSpec.IsMarkedShiftLimitAlong (fun j => combinedRow f (t (σ j))) (N ∘ σ) μ :=
    ⟨hX.1.comp hσ.tendsto_atTop, by
      simpa only [μ, Function.comp_def, hmarks] using
        ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hω hread⟩
  have hlim := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hjoint.2
    continuous_expand
  have hafst : firstProcessMarginal η = X := by
    have he : Tendsto (fun i => firstProcessMarginal
        (expandedEmpiricalLaw (combinedRow f (t (σ i))) (N (σ i)))) atTop
        (𝓝 (firstProcessMarginal η)) :=
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim
        (continuous_pi fun i => (continuous_apply i).fst)
    simp_rw [BackgroundJoining.firstExpandedEmpiricalLaw] at he
    exact tendsto_nhds_unique he (hxWeak.comp hσ.tendsto_atTop)
  have hτω : ω.map Prod.snd = withResidues ν :=
    tendsto_nhds_unique
      (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hω continuous_snd)
      (by simpa only [Function.comp_def, hπ₂] using hν.comp hσ.tendsto_atTop)
  have htw : firstProcessMarginal (secondProcessMarginal η) = ν.map Prod.snd := by
    let v (x : Observation) : Path Circle := x.1.2
    have hv : Measurable v := measurable_fst.snd
    calc
      _ = ω.map (v ∘ Prod.snd) := by
        change (((ω.map read).map BackgroundJoiningSpec.expand).map (fun x i => (x i).2)).map
          (fun x i => (x i).1) = _
        rw [probabilityMapComp _ hread.measurable
          continuous_expand.measurable,
          probabilityMapComp _ (continuous_expand.measurable.comp hread.measurable)
            (Measurable.of_eval fun i => (measurable_pi_apply i).snd),
          probabilityMapComp _ ((Measurable.of_eval fun i => (measurable_pi_apply i).snd).comp
              (continuous_expand.measurable.comp hread.measurable))
            (Measurable.of_eval fun i => (measurable_pi_apply i).fst)]
        rfl
      _ = (withResidues ν).map v := by
        rw [← probabilityMapComp _ measurable_snd hv, hτω]
      _ = ν.map Prod.snd := by
        have hfirst : (withResidues ν).map Prod.fst = ν := by
          apply ProbabilityMeasure.toMeasure_injective
          rw [ProbabilityMeasure.toMeasure_map]
          exact Measure.fst_prod
        calc
          (withResidues ν).map v = ((withResidues ν).map Prod.fst).map Prod.snd :=
            (probabilityMapComp _ measurable_fst measurable_snd).symm
          _ = ν.map Prod.snd := congrArg (fun m => m.map Prod.snd) hfirst
  exact ⟨σ, η, hσ, (BackgroundJoining.expandedStationary _ _ μ hjoint).1, hafst,
    BackgroundJoining.backgroundEntropyZero _ _ μ hjoint (htw ▸ hzero), hlim⟩

private theorem integralPrefix (N : Positive) (F : ℕ → ℂ) :
    (∫ n, F n ∂(uniformPrefix N : Measure ℕ)) =
      ((N : ℕ) : ℂ)⁻¹ * ∑ n ∈ Finset.range (N : ℕ), F (n + 1) := by
  let s := Finset.Icc 1 (N : ℕ)
  have hs : (s : Set ℕ) = Icc 1 (N : ℕ) := by simp [s]
  have hcard : s.card = (N : ℕ) := by simp [s]
  have hf : IntegrableOn F (s : Set ℕ) Measure.count := by
    refine Measure.integrableOn_of_bounded (by simp)
      (measurable_of_countable F).aestronglyMeasurable (M := ∑ i ∈ s, ‖F i‖) ?_
    rw [ae_restrict_iff' s.measurableSet]
    exact Eventually.of_forall fun i hi =>
      Finset.single_le_sum (fun j _ => norm_nonneg (F j)) hi
  change (∫ n, F n ∂uniformOn (Icc 1 (N : ℕ))) = _
  rw [← hs, uniformOn, ProbabilityTheory.cond, integral_smul_measure, setIntegral_finset s hf,
    Measure.count_apply_finset, hcard]
  simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_natCast]
  congr 1
  have heq : s = Finset.Ico 1 ((N : ℕ) + 1) := by ext n; simp [s]
  rw [heq, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  simp only [Nat.add_comm 1]

private def periodicTest {q : ℕ} [NeZero q] (u : ZMod q → ℂ)
    (v : Circle × Marks) : ℂ := u (ResidueSpec.residue q v.2.1) * (v.1 : ℂ)

private theorem continuousPeriodicTest {q : ℕ} [NeZero q] (u : ZMod q → ℂ) :
    Continuous (periodicTest u) :=
  ((continuous_of_discreteTopology (f := u)).comp
    ((OrdinaryV89.ProfiniteInt.continuous_residue q).comp continuous_snd.fst)).mul
      (continuous_subtype_val.comp continuous_fst)

private theorem periodicTestBound {q : ℕ} [NeZero q] (u : ZMod q → ℂ)
    (hu : ∀ z, ‖u z‖ ≤ 1) (v : Circle × Marks) : ‖periodicTest u v‖ ≤ 1 := by
  rw [periodicTest, norm_mul, Circle.norm_coe, mul_one]
  exact hu _

private theorem frozenScore {q : ℕ} [NeZero q] (u : ZMod q → ℂ) (b : ℤ)
    (f : Positive → ℂ) (t : ℝ) (N : Positive) :
    ‖∫ x, phaseHarmonic b (x 0).1 * periodicTest u (x 0).2
      ∂(expandedEmpiricalLaw (combinedRow f (-t)) N : Measure (Path (ℂ × (Circle × Marks))))‖ =
      ProbeSpec.probeScore b f N t (fun n => u (n : ZMod q)) := by
  let test (x : Path (ℂ × (Circle × Marks))) :=
    phaseHarmonic b (x 0).1 * periodicTest u (x 0).2
  have ht : Measurable test := ((measurableHarmonic b).comp (measurable_pi_apply 0).fst).mul
    ((continuousPeriodicTest u).measurable.comp (measurable_pi_apply 0).snd)
  change ‖∫ x, test x ∂(((markedEmpiricalLaw (combinedRow f (-t)) N).map
    BackgroundJoiningSpec.expand) : Measure _)‖ = _
  have hex : Continuous (BackgroundJoiningSpec.expand (E := ℂ) (F := Circle)) :=
    continuous_expand
  rw [ProbabilityMeasure.toMeasure_map, integral_map hex.measurable.aemeasurable ht.aestronglyMeasurable]
  change ‖∫ x, test (BackgroundJoiningSpec.expand x) ∂(((uniformPrefix N).map
    (fun n : ℕ => ((n : ProfiniteInt), (n : ℝ) / ((N : ℕ) : ℝ),
      shiftedRow (combinedRow f (-t)) n))) : Measure (ProfiniteInt × ℝ × Path (ℂ × Circle)))‖ = _
  rw [ProbabilityMeasure.toMeasure_map]
  have htest : Measurable (fun x : ProfiniteInt × ℝ × Path (ℂ × Circle) =>
      test (BackgroundJoiningSpec.expand x)) := ht.comp hex.measurable
  rw [integral_map (measurable_of_countable _).aemeasurable htest.aestronglyMeasurable,
    integralPrefix]
  unfold ProbeSpec.probeScore
  congr 2
  apply Finset.sum_congr rfl
  intro k hk
  simp only [test, BackgroundJoiningSpec.expand, periodicTest, combinedRow, pairPaths,
    shiftedRow, ZeroBackgroundSpec.profiniteResiduePath, Int.add_zero, translate_zero,
    map_natCast]
  have hp : 0 < (k : ℤ) + 1 := by positivity
  simp [ShiftSpec.extend, hp, mul_assoc, phaseHarmonic, Nat.succPNat]

private theorem probeScoreLeAdd {b : ℤ} {f : Positive → ℂ} {N : Positive} {t : ℝ}
    {ψ u : ℕ → ℂ} {ε : ℝ} (he : ∀ n, ‖ψ n - u n‖ ≤ ε) :
    ProbeSpec.probeScore b f N t ψ ≤ ProbeSpec.probeScore b f N t u + ε := by
  let F (g : ℕ → ℂ) (k : ℕ) :=
    phaseHarmonic b (f k.succPNat) * g (k + 1) * (ShiftSpec.twist (-t) (k + 1) : ℂ)
  let S (g : ℕ → ℂ) := ((N : ℕ) : ℂ)⁻¹ * ∑ k ∈ Finset.range (N : ℕ), F g k
  change ‖S ψ‖ ≤ ‖S u‖ + ε
  have hdiff : ‖S ψ - S u‖ ≤ ε := by
    unfold S
    rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
    have hN : 0 < ((N : ℕ) : ℝ) := by exact_mod_cast N.pos
    rw [inv_mul_le_iff₀ hN]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ k ∈ Finset.range (N : ℕ), ε := by
        apply Finset.sum_le_sum
        intro k _
        rw [show F ψ k - F u k =
          phaseHarmonic b (f k.succPNat) * (ψ (k + 1) - u (k + 1)) *
            (ShiftSpec.twist (-t) (k + 1) : ℂ) from by simp [F, mul_sub, sub_mul]]
        rw [norm_mul, norm_mul, Circle.norm_coe, mul_one]
        exact (mul_le_of_le_one_left (norm_nonneg _) (norm_phaseHarmonic_le_one b _)).trans (he _)
      _ = _ := by simp
  exact (norm_le_norm_add_norm_sub' (S ψ) (S u)).trans (add_le_add_right hdiff _)

private theorem liveIntegral (X : ProcessLaw ℂ) :
    (∫ x, live (x 0) ∂(X : Measure (Path ℂ))) = (X : Measure (Path ℂ)).real {x | x 0 ≠ 0} := by
  have he : (fun x : Path ℂ => live (x 0)) =
      {x : Path ℂ | x 0 ≠ 0}.indicator (fun _ => (1 : ℝ)) := by
    funext x
    by_cases hx : x 0 = 0 <;> simp [live, hx]
  have hs : MeasurableSet {x : Path ℂ | x 0 ≠ 0} := by
    have hmeas : Measurable (fun x : Path ℂ => x 0) := measurable_pi_apply (0 : ℤ)
    exact (hmeas (measurableSet_singleton (0 : ℂ))).compl
  rw [he, integral_indicator hs]
  simp

private theorem upperForConvergentTwist (necessity : complexNecessityStatement)
    (f : Positive → ℂ) (N : ℕ → Positive) (X : ProcessLaw ℂ)
    (hf : ShiftSpec.IsCompletelyMultiplicative f) (hX : IsOrdinaryShiftLimitAlong f N X)
    (hnz : X ≠ ComplexModelSpec.zeroComplexLaw)
    {I : Set ℤ} (hI : I ∈ ({ConditionalStrengthSpec.strictPast, ConditionalStrengthSpec.otherSites} : Set (Set ℤ)))
    (b : ℤ) {q : ℕ} [NeZero q] (u : ZMod q → ℂ) (hu : ∀ z, ‖u z‖ ≤ 1)
    (t : ℕ → ℝ) (ν : ProbabilityMeasure (ℝ × Path Circle))
    (hν : Tendsto (fun j => sampleLaw (N j) (-t j)) atTop (𝓝 (withResidues ν)))
    (hzero : processEntropy (ν.map Prod.snd) = 0) :
    ∃ v : ℝ, v ≤ ProbeUpperSpec.observedHarmonicNorm X I b ∧
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
        Tendsto (fun j => ProbeSpec.probeScore b f (N (σ j)) (t (σ j)) (fun n => u (n : ZMod q)))
          atTop (𝓝 v) := by
  obtain ⟨ha, hm, -, ℓ, phase, raw, φ, hd, hφ, hp, _, _, _, hmodel⟩ :=
    necessity f N X hf hX hnz
  obtain ⟨A, m, hsb, μ, K, hK, hμ⟩ := modelRecovery ⟨ha, hp⟩
  letI : MeasurableSpace A := m
  letI : StandardBorelSpace A := hsb
  obtain ⟨σ, η, hσ, hs, hfst, hz, ht⟩ :=
    extractJoining f N (fun j => -t j) X hX ν hν hzero
  let Z (x : Path (ℂ × (Circle × Marks))) := (x 0).1
  let W (x : Path (ℂ × (Circle × Marks))) := periodicTest u (x 0).2
  let ηj (j : ℕ) := expandedEmpiricalLaw (combinedRow f (-t (σ j))) (N (σ j))
  have hZ : Continuous Z := (continuous_apply (0 : ℤ)).fst
  have hW : Continuous W := (continuousPeriodicTest u).comp (continuous_apply (0 : ℤ)).snd
  have hmap (j : ℕ) : firstProcessMarginal (ηj j) =
      ShiftSpec.empiricalLaw (extend f) (N (σ j)) :=
    BackgroundJoining.firstExpandedEmpiricalLaw _ _
  have hsupp (ξ : ProcessLaw (ℂ × (Circle × Marks))) :
      (∫ x, live (Z x) ∂(ξ : Measure (Path (ℂ × (Circle × Marks))))) =
        ∫ x, live (x 0) ∂(firstProcessMarginal ξ : Measure (Path ℂ)) := by
    change _ = ∫ x : Path ℂ, live (x 0) ∂(ξ.map (fun x i => (x i).1)).toMeasure
    have hp : Measurable (fun (x : Path (ℂ × (Circle × Marks))) i => (x i).1) :=
      Measurable.of_eval fun i => (measurable_pi_apply i).fst
    have hl : Measurable (fun x : Path ℂ => live (x 0)) :=
      measurableLive.comp (measurable_pi_apply (0 : ℤ))
    rw [ProbabilityMeasure.toMeasure_map, integral_map hp.aemeasurable hl.aestronglyMeasurable]
  have hl : Tendsto (fun j => ∫ x, live (Z x) ∂(ηj j : Measure _)) atTop
      (𝓝 (∫ x, live (Z x) ∂(η : Measure _))) := by
    simp_rw [hsupp, hmap, hfst, liveIntegral X, hm]
    exact (supportMass f N hf hX.1 ha).comp hσ.tendsto_atTop
  let v := ‖∫ x, phaseHarmonic b (Z x) * W x ∂(η : Measure _)‖
  refine ⟨v, ?_, σ, hσ, ?_⟩
  · exact joiningBound hK (hμ.trans hmodel.symm) η hs hfst hz hI b
      (fun x => periodicTest u (x 0))
      ((continuousPeriodicTest u).measurable.comp (measurable_pi_apply 0)) (fun x => periodicTestBound u hu (x 0))
  · have hi := tendstoHarmonicIntegral (μj := ηj) ht hZ hW
      (fun x => periodicTestBound u hu (x 0).2) hl b
    simpa only [ηj, Z, W, frozenScore, v] using hi.norm

end ProbeUpper

open ProbeUpper
open TwistLimitsSpec (sampleLaw withResidues)
open private probeScore_le_one probeScores_nonempty from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Probe

theorem probeUpper_conditional (necessity : complexNecessityStatement) :
    ProbeUpperSpec.probeUpperStatement := by
  classical
  intro f N X b J hf hX hnz hb I hI
  let a := ProbeUpperSpec.observedHarmonicNorm X I b
  by_contra! h
  obtain ⟨c, hc, hcl⟩ := exists_between h
  have hg : ∃ᶠ j in atTop, c < ProbeSpec.harmonicProbe b J f (N j) := by
    apply frequently_lt_of_lt_limsup (isCoboundedUnder_le_of_le atTop (x := 0) ?_) hcl
    intro j
    obtain ⟨x, hx⟩ := probeScores_nonempty b J (N j) f
    exact (by rcases hx with ⟨t, ψ, ht, rfl⟩; exact norm_nonneg _ : 0 ≤ x).trans
      (le_csSup ⟨1, by rintro _ ⟨t, ψ, ht, rfl⟩; exact probeScore_le_one ht⟩ hx)
  obtain ⟨σ, hσ, hg⟩ := extraction_of_frequently_atTop hg
  have htj (j : ℕ) : ∃ t ψ, ProbeSpec.IsProbeTest J (N (σ j)) t ψ ∧
      c < ProbeSpec.probeScore b f (N (σ j)) t ψ := by
    by_contra! hn
    exact (not_le_of_gt (hg j)) (csSup_le (probeScores_nonempty b J (N (σ j)) f)
      (by rintro _ ⟨t, ψ, ht, rfl⟩; exact hn t ψ ht))
  choose t ψ ht hscore using htj
  let q := Nat.factorial (J : ℕ)
  letI : NeZero q := ⟨Nat.factorial_ne_zero _⟩
  obtain ⟨u, τ, hτ, hu, hψ⟩ := periodicSubsequence (q := q) ψ
    (fun j => (ht j).2.1) (fun j => (ht j).2.2)
  let N' := N ∘ σ ∘ τ
  let t' := t ∘ τ
  have hX' : IsOrdinaryShiftLimitAlong f N' X :=
    ⟨hX.1.comp (hσ.comp hτ).tendsto_atTop, hX.2.comp (hσ.comp hτ).tendsto_atTop⟩
  have hpoly : TwistLimitsSpec.HasPolynomialHeight N' (fun j => -t' j) (J : ℕ) := by
    intro j
    simpa [N', t', Real.rpow_natCast] using (ht (τ j)).1
  obtain ⟨ι, hι, hscale⟩ := extractTwistScale N' (fun j => -t' j) (J : ℕ) hX'.1 hpoly
  have hX'' : IsOrdinaryShiftLimitAlong f (N' ∘ ι) X :=
    ⟨hX'.1.comp hι.tendsto_atTop, hX'.2.comp hι.tendsto_atTop⟩
  have hpoly' : TwistLimitsSpec.HasPolynomialHeight (N' ∘ ι) (fun j => -t' (ι j)) (J : ℕ) :=
    fun j => hpoly (ι j)
  obtain ⟨ν, hν, hzero⟩ : ∃ ν : ProbabilityMeasure (ℝ × Path Circle),
      Tendsto (fun j => sampleLaw ((N' ∘ ι) j) (-t' (ι j))) atTop (𝓝 (withResidues ν)) ∧
      processEntropy (ν.map Prod.snd) = 0 := by
    rcases hscale with ⟨s, γ, hs⟩ | ⟨d, β, hd⟩
    · refine ⟨fixedPhasePositionLaw s γ, fixedTwistLimit _ _ _ s γ hX''.1 hpoly' hs, ?_⟩
      rw [fixedPhasePositionLaw_snd]
      exact fixedPhaseEntropyZero s γ
    · refine ⟨polynomialPhasePositionLaw d β, polynomialTwistLimit _ _ _ d β hX''.1 hpoly' hd, ?_⟩
      rw [polynomialPhasePositionLaw_snd]
      exact polynomialPhaseEntropyZero d β
  obtain ⟨v, hv, ξ, hξ, hlim⟩ := upperForConvergentTwist necessity f (N' ∘ ι) X hf hX'' hnz hI b
    u hu (t' ∘ ι) ν hν hzero
  let ε := (c - a) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hfinite : ∀ᶠ j : ℕ in atTop, ∀ n : ℕ, ‖ψ (τ (ι (ξ j))) n - u (n : ZMod q)‖ < ε :=
    (hι.comp hξ).tendsto_atTop.eventually (hψ ε hε)
  have hsmall := (tendsto_order.1 hlim).2 (c - ε) (by dsimp [ε]; linarith)
  have hfalse : ∀ᶠ j : ℕ in atTop, False := by
    filter_upwards [hfinite, hsmall] with j hj hj'
    have he := probeScoreLeAdd (f := f) (N := (N' ∘ ι) (ξ j)) (t := (t' ∘ ι) (ξ j))
      (b := b) (ψ := ψ (τ (ι (ξ j)))) (u := fun n => u (n : ZMod q))
      (fun n => (hj n).le)
    have hhigh := hscore (τ (ι (ξ j)))
    change c < ProbeSpec.probeScore b f ((N' ∘ ι) (ξ j)) ((t' ∘ ι) (ξ j)) _ at hhigh
    linarith
  exact hfalse.exists.choose_spec

end
end ComplexShiftLimits

theorem _root_.«ComplexShiftLimits».«probeUpper» : _root_.«ComplexShiftLimits».«ProbeUpperSpec».«probeUpperStatement» :=
  @_root_.«ComplexShiftLimits».«probeUpper_conditional» (@_root_.«ComplexShiftLimits».«complexNecessity»)
