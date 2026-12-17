import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.LiftRealization
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.RandomRoots
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FourierTests
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PhaseModel
import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseAverage

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal BigOperators

namespace ComplexShiftLimits

noncomputable section

open ShiftLimits.MomentsSpec (circleMonomial)
open ShiftLimits.Phase (ofPrimeValues_apply_prime ext_on_primes)
open LiftRealizationSpec

private instance primeChoicesProb (d : RandomRootsSpec.Model) :
    IsProbabilityMeasure (RandomRootsSpec.law d) := by
  unfold RandomRootsSpec.law
  infer_instance

private theorem root_atom_pos (r : ℕ+) (z w : Circle) (hw : w ^ (r : ℕ) = z) :
    0 < NoiseSpec.rootKernel r z {w} := by
  classical
  obtain ⟨e, _, hE, hK⟩ := NoiseSymmetry.uniformRootFiber r z
  obtain ⟨j, hj⟩ : w ∈ range e := by rw [hE]; exact hw
  have hpos : 0 < (∑ i, Measure.dirac (e i)) ({w} : Set Circle) := by
    rw [Measure.finsetSum_apply]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun i _ => zero_le) (Finset.mem_univ j))
    simp [hj]
  rw [hK, Measure.smul_apply, smul_eq_mul]
  exact pos_iff_ne_zero.mpr (mul_ne_zero (by simp) hpos.ne')

private theorem root_fiber_full (r : ℕ+) (z : Circle) :
    ∀ᵐ w ∂NoiseSpec.rootKernel r z, w ^ (r : ℕ) = z := by
  classical
  obtain ⟨e, _, hE, hK⟩ := NoiseSymmetry.uniformRootFiber r z
  rw [hK, Measure.ae_ennreal_smul_measure_iff (by simp), ae_finsetSum_measure_iff]
  intro j hj
  have hmeas : MeasurableSet {w : Circle | w ^ (r : ℕ) = z} :=
    (isClosed_eq (continuous_id.pow _) continuous_const).measurableSet
  apply (ae_dirac_iff hmeas).mpr
  change e j ∈ {w : Circle | w ^ (r : ℕ) = z}
  rw [← hE]
  exact mem_range_self j

private theorem ae_prime_power (r : ℕ+) (F : Phase) :
    ∀ᵐ x ∂RandomRootsSpec.law (some (r, F)), ∀ n : ℕ,
      (ofPrimeValues x) n ^ (r : ℕ) = F n := by
  have hc (p : Nat.Primes) :
      ∀ᵐ x ∂RandomRootsSpec.law (some (r, F)), x p.val ^ (r : ℕ) = F p.val := by
    have he := measurePreserving_eval_infinitePi
      (RandomRootsSpec.primeLaw (some (r, F))) p.val
    have hf := root_fiber_full r (F p.val)
    rw [← show RandomRootsSpec.primeLaw (some (r, F)) p.val =
      NoiseSpec.rootKernel r (F p.val) by simp [RandomRootsSpec.primeLaw, p.property],
      ← he.map_eq] at hf
    exact ae_of_ae_map he.measurable.aemeasurable hf
  filter_upwards [ae_all_iff.mpr hc] with x hx n
  let f := ofPrimeValues x
  let g : Phase := ShiftLimits.Phase.ofFun (fun n => f n ^ (r : ℕ))
    (by simp) (by simp) (fun m n hm hn => by rw [f.map_mul hm hn, mul_pow])
  have hg : g = F := ext_on_primes fun p hp => by
    change f p ^ (r : ℕ) = F p
    rw [ofPrimeValues_apply_prime _ _ hp]
    exact hx ⟨p, hp⟩
  exact congrArg (fun a : Phase => a n) hg

private theorem prime_cylinder_pos (r : ℕ+) (F : Phase) (S : Finset Nat.Primes)
    (v : S → Circle) (hv : ∀ p : S, v p ^ (r : ℕ) = F p.val.val) :
    0 < RandomRootsSpec.law (some (r, F)) {x | ∀ p : S, x p.val.val = v p} := by
  classical
  let T := S.image (fun p : Nat.Primes => p.val)
  let W (n : ℕ) : Set Circle :=
    if h : ∃ p : S, p.val.val = n then {v h.choose} else univ
  have hW (p : S) : W p.val.val = {v p} := by
    let h : ∃ q : S, q.val.val = p.val.val := ⟨p, rfl⟩
    have he : h.choose = p := Subtype.ext (Subtype.ext h.choose_spec)
    simp only [W, dite_eq_left h, he]
  have hset : {x : ℕ → Circle | ∀ p : S, x p.val.val = v p} = Set.pi (T : Set ℕ) W := by
    ext x
    constructor
    · intro hx n hn
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn
      rw [hW ⟨p, hp⟩]
      exact hx ⟨p, hp⟩
    · intro hx p
      simpa only [hW p, mem_singleton_iff] using hx p.val.val
        (Finset.mem_image.mpr ⟨p.val, p.property, rfl⟩)
  rw [hset, RandomRootsSpec.law, Measure.infinitePi_pi]
  · apply pos_iff_ne_zero.mpr
    apply Finset.prod_ne_zero_iff.mpr
    intro n hn
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn
    rw [hW ⟨p, hp⟩]
    simpa [RandomRootsSpec.primeLaw, p.property] using (root_atom_pos r (F p.val) (v ⟨p, hp⟩)
      (hv ⟨p, hp⟩)).ne'
  · intro n hn
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn
    rw [hW ⟨p, hp⟩]
    exact measurableSet_singleton _

private theorem prescribedPrimeLift_of_almostSure (h : almostSureLiftStatement) :
    prescribedPrimeLiftStatement := by
  intro r F S v hv
  have hp := (prime_cylinder_pos r F S v hv).ne'
  have hx : ∃ x, (∀ p : S, x p.val.val = v p) ∧
      LiftsEveryMarkedLimit r F (ofPrimeValues x) := by
    by_contra! hb
    apply hp
    exact measure_mono_null (fun x hx => hb x hx) (ae_iff.mp (h r F))
  obtain ⟨x, hx, hL⟩ := hx
  exact ⟨ofPrimeValues x, fun p => (ofPrimeValues_apply_prime _ _ p.val.property).trans (hx p), hL⟩

private abbrev Sample := PhaseModelSpec.MarkedPhaseSample
private abbrev Word := Path Circle
private abbrev Marks := ProfiniteInt × ℝ

open OrdinaryV89.ProfiniteInt (residue_compatible)

open private fiber fiber_open probability_map_comp
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling
open private fiber_subset_of_mem_nhds from
  MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApResidueLaws
open private integral_uniformPrefix from
  MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseAverage

private def marks (x : Sample) : Marks := (x.1, x.2.1)

private theorem continuous_marks : Continuous marks := by unfold marks; fun_prop

private def cell (q : ℕ+) (c : ZMod q.val) (l u : ℚ) : Set Marks :=
  letI : NeZero q.val := ⟨q.ne_zero⟩
  fiber q.val c ×ˢ Ioc (l : ℝ) (u : ℝ)

private theorem cell_measurable (q : ℕ+) (c : ZMod q.val) (l u : ℚ) :
    MeasurableSet (cell q c l u) := by
  letI : NeZero q.val := ⟨q.ne_zero⟩
  exact (fiber_open q.val c).measurableSet.prod measurableSet_Ioc

private theorem cell_null_frontier (q : ℕ+) (c : ZMod q.val) (l u : ℚ) :
    (ResidueSamplingSpec.residuePositionLaw : Measure Marks) (frontier (cell q c l u)) = 0 := by
  letI : NeZero q.val := ⟨q.ne_zero⟩
  have hc : IsClopen (fiber q.val c) := OrdinaryV89.ProfiniteInt.isClopen_residue_fiber _ _
  change (ResidueSpec.residueHaar.prod ResidueSamplingSpec.positionMeasure)
    (frontier (fiber q.val c ×ˢ Ioc (l : ℝ) (u : ℝ))) = 0
  letI : IsProbabilityMeasure ResidueSamplingSpec.positionMeasure := ⟨by simp [ResidueSamplingSpec.positionMeasure]⟩
  rw [frontier_prod_eq, hc.frontier_eq, empty_prod, union_empty, hc.1.closure_eq,
    Measure.prod_prod]
  by_cases h : (l : ℝ) < u
  · rw [frontier_Ioc h]
    letI : NullSingletonClass ResidueSamplingSpec.positionMeasure := by
      unfold ResidueSamplingSpec.positionMeasure
      infer_instance
    exact mul_eq_zero_of_right _ (Set.Countable.measure_zero (by simp) _)
  · simp [Ioc_eq_empty h]

private def cellMoment (μ : MarkedLaw Circle) (B : Set Marks) (H : Finset ℤ) (a : ℤ → ℤ) :
    ℂ := ∫ x, (marks ⁻¹' B).indicator (fun x : Sample => circleMonomial H a x.2.2) x
      ∂(μ : Measure Sample)

private theorem monomial_norm (H : Finset ℤ) (a : ℤ → ℤ) (w : Word) :
    ‖circleMonomial H a w‖ = 1 := by
  simp [circleMonomial, norm_prod, norm_zpow, Circle.norm_coe]

private theorem monomial_continuous (H : Finset ℤ) (a : ℤ → ℤ) :
    Continuous (circleMonomial H a : Word → ℂ) :=
  (FourierTestsSpec.cylinderMonomial H a).continuous

private theorem test_measurable {B : Set Marks} (hB : MeasurableSet B)
    (H : Finset ℤ) (a : ℤ → ℤ) :
    Measurable ((marks ⁻¹' B).indicator (fun x : Sample => circleMonomial H a x.2.2)) :=
  ((monomial_continuous H a).measurable.comp (measurable_snd.comp measurable_snd)).indicator
    (continuous_marks.measurable hB)

private theorem test_integrable {B : Set Marks} (hB : MeasurableSet B)
    (H : Finset ℤ) (a : ℤ → ℤ) (μ : Measure Sample) [IsFiniteMeasure μ] :
    Integrable ((marks ⁻¹' B).indicator (fun x : Sample => circleMonomial H a x.2.2)) μ := by
  refine Integrable.of_bound (test_measurable hB H a).aestronglyMeasurable 1
    (Eventually.of_forall fun x => ?_)
  by_cases hx : marks x ∈ B <;> simp [hx, monomial_norm]

private def eraseOutside (B : Set Marks) (x : Sample) : Word := by
  classical
  exact if marks x ∈ B then x.2.2 else 1

private theorem erase_measurable {B : Set Marks} (hB : MeasurableSet B) :
    Measurable (eraseOutside B) := by
  classical
  exact (measurable_snd.comp measurable_snd).piecewise (continuous_marks.measurable hB) measurable_const

private theorem erase_continuousAt {B : Set Marks} {x : Sample}
    (hx : marks x ∉ frontier B) : ContinuousAt (eraseOutside B) x := by
  have hh : marks x ∈ interior B ∨ marks x ∈ interior Bᶜ := by
    rw [interior_compl, mem_compl_iff]
    simp only [frontier, Set.mem_sdiff, not_and_or, not_not] at hx
    exact hx.symm
  rcases hh with h | h
  · refine (continuous_snd.comp continuous_snd).continuousAt.congr ?_
    filter_upwards [continuous_marks.continuousAt (mem_interior_iff_mem_nhds.mp h)] with y hy
    exact (ite_eq_left hy).symm
  · refine (continuousAt_const (y := (1 : Word))).congr ?_
    filter_upwards [continuous_marks.continuousAt (mem_interior_iff_mem_nhds.mp h)] with y hy
    exact (ite_eq_right hy).symm

private theorem padded_moment (μ : MarkedLaw Circle) {B : Set Marks} (hB : MeasurableSet B)
    (H : Finset ℤ) (a : ℤ → ℤ) :
    ShiftLimits.MomentsSpec.processMoment (μ.map (eraseOutside B)) H a =
      cellMoment μ B H a + 1 - cellMoment μ B ∅ a := by
  let E := marks ⁻¹' B
  let m := circleMonomial H a
  have hE : MeasurableSet E := continuous_marks.measurable hB
  change (∫ w, m w ∂(μ.map (eraseOutside B) : Measure Word)) = _
  rw [ProbabilityMeasure.toMeasure_map _, integral_map (erase_measurable hB).aemeasurable
    (monomial_continuous H a).aestronglyMeasurable]
  have e : (fun x => m (eraseOutside B x)) =
      fun x => E.indicator (fun y : Sample => m y.2.2) x + (1 - E.indicator (fun _ => 1) x) := by
    funext x
    by_cases hx : marks x ∈ B <;> simp [m, E, eraseOutside, hx, circleMonomial]
  rw [e]
  change (∫ x, (E.indicator (fun y : Sample => m y.2.2) +
    ((fun _ : Sample => (1 : ℂ)) - E.indicator (fun _ => 1)) : Sample → ℂ) x
      ∂(μ : Measure Sample)) = _
  have hf : Integrable (E.indicator (fun y : Sample => m y.2.2)) (μ : Measure Sample) :=
    test_integrable hB H a _
  have hi : Integrable (E.indicator (fun _ : Sample => (1 : ℂ))) (μ : Measure Sample) :=
    (integrable_const _).indicator hE
  have hsub : Integrable ((fun _ : Sample => (1 : ℂ)) - E.indicator (fun _ => 1))
      (μ : Measure Sample) := (integrable_const _).sub hi
  rw [integral_add' hf hsub, integral_sub' (integrable_const _) hi, integral_const]
  simp [cellMoment, circleMonomial, E, m, add_sub_assoc]

private theorem marked_empirical_marks (w : Word) (N : Positive) :
    (markedEmpiricalLaw w N).map marks = ResidueSamplingSpec.residuePositionEmpirical N := by
  unfold markedEmpiricalLaw ShiftSpec.markedEmpiricalLaw
  rw [probability_map_comp _ (measurable_of_countable _) continuous_marks.measurable]
  rfl

private theorem marked_limit_marks (w : Word) (N : ℕ → Positive)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    {μ : MarkedLaw Circle}
    (h : Tendsto (fun j => markedEmpiricalLaw w (N j)) atTop (𝓝 μ)) :
    μ.map marks = ResidueSamplingSpec.residuePositionLaw := by
  apply tendsto_nhds_unique
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h continuous_marks)
  simpa only [marked_empirical_marks] using ResidueSampling.residuePosition N hN

private theorem empirical_cellMoment (f : Phase) (N q : Positive) (c : ZMod q.val)
    (l u : ℚ) (H : Finset ℤ) (a : ℤ → ℤ) :
    cellMoment (markedEmpiricalLaw f.circleExtend N) (cell q c l u) H a =
      ShiftLimits.Phase.mean N (fun n =>
        RandomRootsSpec.intervalWeight q.val c.val l u false true N n *
          ∏ h : H, (f.circleExtend ((n : ℤ) + h.val) : ℂ) ^ a h) := by
  letI : NeZero q.val := ⟨q.ne_zero⟩
  unfold cellMoment
  rw [show (markedEmpiricalLaw f.circleExtend N : Measure Sample) =
    ((uniformPrefix N : Measure ℕ).map _) from
      ProbabilityMeasure.toMeasure_map _,
    integral_map (measurable_of_countable _).aemeasurable
      (test_measurable (cell_measurable q c l u) H a).aestronglyMeasurable,
    integral_uniformPrefix]
  simp only [ShiftLimits.Phase.mean, div_eq_mul_inv, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_natCast]
  rw [mul_comm]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  have hc : (n : ZMod q.val) = c ↔ n % q.val = c.val % q.val := by
    rw [← ZMod.natCast_zmod_val c, ZMod.natCast_eq_natCast_iff]
    simp [Nat.ModEq, ZMod.natCast_zmod_val]
  simp only [RandomRootsSpec.intervalWeight, Bool.false_eq_true, ↓reduceIte]
  have he : ((n : ProfiniteInt), (n : ℝ) * (N.val : ℝ)⁻¹,
        ShiftLimits.ProcessSpec.shiftedRow f.circleExtend n) ∈ marks ⁻¹' cell q c l u ↔
      n % q.val = c.val % q.val ∧ (l : ℝ) < (n : ℝ) / N.val ∧ (n : ℝ) / N.val ≤ (u : ℝ) := by
    change OrdinaryV89.ProfiniteInt.residue q.val (n : ProfiniteInt) = c ∧
      (l : ℝ) < (n : ℝ) * (N.val : ℝ)⁻¹ ∧ (n : ℝ) * (N.val : ℝ)⁻¹ ≤ (u : ℝ) ↔ _
    rw [map_natCast, hc, div_eq_mul_inv]
  by_cases ht : n % q.val = c.val % q.val ∧ (l : ℝ) < (n : ℝ) / N.val ∧
      (n : ℝ) / N.val ≤ (u : ℝ)
  · rw [Set.indicator_of_mem (he.mpr ht), ite_eq_left ht, one_mul]
    exact (Finset.prod_coe_sort H _).symm
  · rw [Set.indicator_of_notMem (mt he.mp ht), ite_eq_right ht, zero_mul]

private theorem cellMass_tendsto (μs : ℕ → MarkedLaw Circle) (μ : MarkedLaw Circle)
    (hm : Tendsto (fun j => (μs j).map marks) atTop (𝓝 (μ.map marks)))
    (hμ : μ.map marks = ResidueSamplingSpec.residuePositionLaw)
    (q : ℕ+) (c : ZMod q.val) (l u : ℚ) :
    Tendsto (fun j => (μs j : Measure Sample) (marks ⁻¹' cell q c l u)) atTop
      (𝓝 ((μ : Measure Sample) (marks ⁻¹' cell q c l u))) := by
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hm
    (hμ ▸ cell_null_frontier q c l u)
  simpa only [ProbabilityMeasure.toMeasure_map,
    Measure.map_apply continuous_marks.measurable (cell_measurable q c l u)] using h

private theorem cellMoment_empty (μ : MarkedLaw Circle) {B : Set Marks} (hB : MeasurableSet B)
    (a : ℤ → ℤ) :
    cellMoment μ B ∅ a = (((μ : Measure Sample) (marks ⁻¹' B)).toReal : ℂ) := by
  simp [cellMoment, circleMonomial, integral_indicator (continuous_marks.measurable hB),
    ProbabilityMeasure, Measure.real]

private theorem padded_weak_of_weak (μs : ℕ → MarkedLaw Circle) (μ : MarkedLaw Circle)
    (h : Tendsto μs atTop (𝓝 μ))
    (hμ : μ.map marks = ResidueSamplingSpec.residuePositionLaw)
    (q : ℕ+) (c : ZMod q.val) (l u : ℚ) :
    Tendsto (fun j => (μs j).map (eraseOutside (cell q c l u))) atTop
      (𝓝 (μ.map (eraseOutside (cell q c l u)))) := by
  let B := cell q c l u
  have hb := cell_measurable q c l u
  have hfull : ∀ᵐ x ∂(μ : Measure Sample), marks x ∉ frontier B := by
    have hn := cell_null_frontier q c l u
    rw [← hμ, ProbabilityMeasure.toMeasure_map,
      Measure.map_apply continuous_marks.measurable isClosed_frontier.measurableSet] at hn
    rw [ae_iff]
    change (μ : Measure Sample) {x | ¬ marks x ∉ frontier B} = 0
    simpa only [not_not, ← Set.preimage_ofPred_eq, Set.ofPred_mem_eq] using hn
  apply tendsto_of_forall_isOpen_le_liminf'
  intro U hU
  let F := eraseOutside B
  have he : interior (F ⁻¹' U) =ᵐ[(μ : Measure Sample)] F ⁻¹' U := by
    filter_upwards [hfull] with x hx
    exact propext ⟨fun hx => interior_subset hx, fun hxu =>
      mem_interior_iff_mem_nhds.mpr (erase_continuousAt hx (hU.mem_nhds hxu))⟩
  simp only [ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (erase_measurable hb) hU.measurableSet]
  rw [← he.measure_eq]
  exact (ProbabilityMeasure.le_liminf_measure_open_of_tendsto h isOpen_interior).trans
    (liminf_le_liminf (Eventually.of_forall fun j => measure_mono interior_subset))

private theorem cellMoment_of_weak (μs : ℕ → MarkedLaw Circle) (μ : MarkedLaw Circle)
    (h : Tendsto μs atTop (𝓝 μ))
    (hμ : μ.map marks = ResidueSamplingSpec.residuePositionLaw)
    (q : ℕ+) (c : ZMod q.val) (l u : ℚ) (H : Finset ℤ) (a : ℤ → ℤ) :
    Tendsto (fun j => cellMoment (μs j) (cell q c l u) H a) atTop
      (𝓝 (cellMoment μ (cell q c l u) H a)) := by
  have hb := cell_measurable q c l u
  have hm := cellMass_tendsto μs μ
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h continuous_marks) hμ q c l u
  have he : Tendsto (fun j => cellMoment (μs j) (cell q c l u) ∅ a) atTop
      (𝓝 (cellMoment μ (cell q c l u) ∅ a)) := by
    simp only [cellMoment_empty _ hb]
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hm)
  have hh := (FourierTests.processLaw_weakConverges_iff_moments _ _).mp
    (padded_weak_of_weak μs μ h hμ q c l u) H a
  simp only [padded_moment _ hb] at hh
  convert (hh.add he).sub_const (1 : ℂ) using 1 <;> [ext j; congr 1] <;> ring

private def box (B : Set Marks) (D : Set Word) : Set Sample :=
  marks ⁻¹' B ∩ (fun x : Sample => x.2.2) ⁻¹' D

private theorem box_measurable {B : Set Marks} {D : Set Word}
    (hB : MeasurableSet B) (hD : MeasurableSet D) : MeasurableSet (box B D) :=
  (continuous_marks.measurable hB).inter ((measurable_snd.comp measurable_snd) hD)

private theorem padded_apply (μ : MarkedLaw Circle) {B : Set Marks} {D : Set Word}
    (hB : MeasurableSet B) (hD : MeasurableSet D) :
    (μ.map (eraseOutside B) : Measure Word) D =
      (μ : Measure Sample) (box B D) +
      (by classical exact if (1 : Word) ∈ D then 1 - (μ : Measure Sample) (marks ⁻¹' B) else 0) := by
  classical
  have hm := continuous_marks.measurable hB
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (erase_measurable hB) hD]
  by_cases h : (1 : Word) ∈ D
  · have e : eraseOutside B ⁻¹' D = box B D ∪ (marks ⁻¹' B)ᶜ := by
      ext x
      by_cases hx : marks x ∈ B <;> simp [eraseOutside, box, hx, h]
    have hd : Disjoint (box B D) ((marks ⁻¹' B)ᶜ) :=
      Set.disjoint_left.mpr fun x hx hy => (show marks x ∉ B from hy) hx.1
    rw [e, measure_union hd hm.compl,
      measure_compl hm (measure_ne_top _ _), measure_univ, ite_eq_left h]
  · have e : eraseOutside B ⁻¹' D = box B D := by
      ext x
      by_cases hx : marks x ∈ B <;> simp [eraseOutside, box, hx, h]
    simp [e, h]

private theorem fiber_inter {q q' : ℕ+} (z : ProfiniteInt) :
    let m : ℕ+ := ⟨q.val.lcm q'.val, Nat.pos_of_ne_zero (Nat.lcm_ne_zero q.ne_zero q'.ne_zero)⟩
    letI : NeZero q.val := ⟨q.ne_zero⟩
    letI : NeZero q'.val := ⟨q'.ne_zero⟩
    letI : NeZero m.val := ⟨m.ne_zero⟩
    fiber q.val (ResidueSpec.residue q.val z) ∩ fiber q'.val (ResidueSpec.residue q'.val z) =
      fiber m.val (ResidueSpec.residue m.val z) := by
  dsimp only
  let m : ℕ+ := ⟨q.val.lcm q'.val, Nat.pos_of_ne_zero (Nat.lcm_ne_zero q.ne_zero q'.ne_zero)⟩
  letI : NeZero m.val := ⟨m.ne_zero⟩
  letI : NeZero q.val := ⟨q.ne_zero⟩
  letI : NeZero q'.val := ⟨q'.ne_zero⟩
  ext x
  change (_ ∧ _) ↔ ResidueSpec.residue m.val x = ResidueSpec.residue m.val z
  have reduce_mod (k : ℕ) [NeZero k] (hk : k ∣ m.val) :
      ∀ y : ProfiniteInt, ((ResidueSpec.residue m.val y).val : ZMod k) =
        ResidueSpec.residue k y := by
    intro y
    rw [← map_natCast (ZMod.castHom hk (ZMod k)), ZMod.natCast_zmod_val, residue_compatible]
  constructor
  · rintro ⟨h, h'⟩
    have at_mod (k : ℕ) [NeZero k] (hk : k ∣ m.val)
        (he : ResidueSpec.residue k x = ResidueSpec.residue k z) :
        (ResidueSpec.residue m.val x).val ≡ (ResidueSpec.residue m.val z).val [MOD k] := by
      rw [← ZMod.natCast_eq_natCast_iff, reduce_mod k hk, reduce_mod k hk, he]
    have hh := Nat.mod_lcm (at_mod q.val (Nat.dvd_lcm_left _ _) h)
      (at_mod q'.val (Nat.dvd_lcm_right _ _) h')
    change _ ≡ _ [MOD m.val] at hh
    simpa only [ZMod.natCast_zmod_val] using (ZMod.natCast_eq_natCast_iff _ _ m.val).mpr hh
  · intro h
    exact ⟨by change ResidueSpec.residue q.val x = _
              rw [← reduce_mod q.val (Nat.dvd_lcm_left _ _) x, h, reduce_mod q.val (Nat.dvd_lcm_left _ _) z],
           by change ResidueSpec.residue q'.val x = _
              rw [← reduce_mod q'.val (Nat.dvd_lcm_right _ _) x, h, reduce_mod q'.val (Nat.dvd_lcm_right _ _) z]⟩

private def pathBoundaryMeasure (μ : MarkedLaw Circle) : Measure Word :=
  (μ : Measure Sample).map (fun x => x.2.2) + Measure.dirac 1

private theorem weak_of_cellMoments (μs : ℕ → MarkedLaw Circle) (μ : MarkedLaw Circle)
    (hm : Tendsto (fun j => (μs j).map marks) atTop (𝓝 (μ.map marks)))
    (hμ : μ.map marks = ResidueSamplingSpec.residuePositionLaw)
    (h : ∀ (q : ℕ+) (c : ZMod q.val) (l u : ℚ) (H : Finset ℤ) (a : ℤ → ℤ),
      Tendsto (fun j => cellMoment (μs j) (cell q c l u) H a) atTop
        (𝓝 (cellMoment μ (cell q c l u) H a))) :
    Tendsto μs atTop (𝓝 μ) := by
  classical
  let S : Set (Set Sample) := {s | ∃ (q : ℕ+) (c : ZMod q.val) (l u : ℚ) (D : Set Word),
    IsOpen D ∧ pathBoundaryMeasure μ (frontier D) = 0 ∧ s = box (cell q c l u) D}
  have hpi : IsPiSystem S := by
    rintro _ ⟨q,c,l,u,D,ho,hd,rfl⟩ _ ⟨q',c',l',u',D',ho',hd',rfl⟩ ⟨x,hx,hx'⟩
    letI : NeZero q.val := ⟨q.ne_zero⟩
    letI : NeZero q'.val := ⟨q'.ne_zero⟩
    let m : ℕ+ := ⟨q.val.lcm q'.val, Nat.pos_of_ne_zero (Nat.lcm_ne_zero q.ne_zero q'.ne_zero)⟩
    letI : NeZero m.val := ⟨m.ne_zero⟩
    have hc : ResidueSpec.residue q.val x.1 = c := hx.1.1
    have hc' : ResidueSpec.residue q'.val x.1 = c' := hx'.1.1
    refine ⟨m, ResidueSpec.residue m.val x.1, max l l', min u u', D ∩ D', ho.inter ho', ?_, ?_⟩
    · apply measure_mono_null (frontier_inter_subset _ _)
      exact measure_union_null (measure_mono_null Set.inter_subset_left hd)
        (measure_mono_null Set.inter_subset_right hd')
    · have hf := fiber_inter (q := q) (q' := q') x.1
      change _ = fiber m.val _ at hf
      rw [hc, hc'] at hf
      ext y
      have hfy : (y.1 ∈ fiber q.val c ∧ y.1 ∈ fiber q'.val c') ↔
          y.1 ∈ fiber m.val (ResidueSpec.residue m.val x.1) := by
        rw [← Set.mem_inter_iff, hf]
      simp only [box, cell, marks, Set.mem_inter_iff, mem_preimage, mem_prod, mem_Ioc,
        Rat.cast_max, Rat.cast_min, max_lt_iff, le_min_iff]
      tauto
  apply hpi.tendsto_probabilityMeasure_of_tendsto_of_mem
  · rintro _ ⟨q,c,l,u,D,ho,_,rfl⟩
    exact box_measurable (cell_measurable q c l u) ho.measurableSet
  · rintro U hU ⟨z,t,w⟩ hx
    obtain ⟨V, hV, W, hW, hVW⟩ := mem_nhds_prod_iff.mp (hU.mem_nhds hx)
    obtain ⟨A, hA, C, hC, hCW⟩ := mem_nhds_prod_iff.mp hW
    obtain ⟨q,hq⟩ := fiber_subset_of_mem_nhds hV
    let k : ℕ+ := ⟨q.val, Nat.pos_of_ne_zero q.property⟩
    letI : NeZero k.val := ⟨k.ne_zero⟩
    obtain ⟨a,b,⟨ha,hb⟩,hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp hA
    obtain ⟨l,hal,hlt⟩ := exists_rat_btwn ha
    obtain ⟨u,htu,hub⟩ := exists_rat_btwn hb
    letI : PseudoMetricSpace Word := TopologicalSpace.pseudoMetrizableSpacePseudoMetric Word
    have hfin : IsFiniteMeasure (pathBoundaryMeasure μ) := by unfold pathBoundaryMeasure; infer_instance
    obtain ⟨ε,hε,hεC⟩ := Metric.mem_nhds_iff.mp hC
    obtain ⟨δ,⟨hδ,hδε⟩,hnull⟩ := exists_null_frontier_thickening
      (pathBoundaryMeasure μ) ({w} : Set Word) hε
    rw [Metric.thickening_singleton] at hnull
    refine ⟨_, ⟨k, ResidueSpec.residue k.val z,l,u,Metric.ball w δ,Metric.isOpen_ball,hnull,rfl⟩, ?_, ?_⟩
    · have e : box (cell k (ResidueSpec.residue k.val z) l u) (Metric.ball w δ) =
          fiber k.val (ResidueSpec.residue k.val z) ×ˢ (Ioc (l : ℝ) (u : ℝ) ×ˢ Metric.ball w δ) := by
        ext ⟨a,b,c⟩
        simp only [box, cell, marks, mem_preimage, Set.mem_inter_iff, mem_prod]
        tauto
      rw [e]
      rw [nhds_prod_eq, nhds_prod_eq]
      exact Filter.prod_mem_prod ((fiber_open _ _).mem_nhds rfl)
        (Filter.prod_mem_prod (Ioc_mem_nhds hlt htu) (Metric.ball_mem_nhds _ hδ))
    · rintro ⟨z',t',w'⟩ h'
      exact hVW ⟨hq h'.1.1, hCW ⟨hab ⟨hal.trans h'.1.2.1, h'.1.2.2.trans_lt hub⟩,
        hεC (Metric.ball_subset_ball hδε.le h'.2)⟩⟩
  · rintro _ ⟨q,c,l,u,D,ho,hd,rfl⟩
    let B := cell q c l u
    have hb := cell_measurable q c l u
    have hh : Tendsto (fun j => (μs j : Measure Sample) (marks ⁻¹' B)) atTop
        (𝓝 ((μ : Measure Sample) (marks ⁻¹' B))) := cellMass_tendsto μs μ hm hμ q c l u
    have he (a : ℤ → ℤ) : Tendsto (fun j => cellMoment (μs j) B ∅ a) atTop
        (𝓝 (cellMoment μ B ∅ a)) := h q c l u ∅ a
    have hp : Tendsto (fun j => (μs j).map (eraseOutside B)) atTop
        (𝓝 (μ.map (eraseOutside B))) := by
      apply (FourierTests.processLaw_weakConverges_iff_moments _ _).mpr
      intro H a
      change Tendsto (fun j => ShiftLimits.MomentsSpec.processMoment
        ((μs j).map (eraseOutside B)) H a) atTop
        (𝓝 (ShiftLimits.MomentsSpec.processMoment (μ.map (eraseOutside B)) H a))
      have e (ν : MarkedLaw Circle) :
          ShiftLimits.MomentsSpec.processMoment (ν.map (eraseOutside B)) H a =
            cellMoment ν B H a + 1 - cellMoment ν B ∅ a :=
        padded_moment ν (B := B) hb H a
      simp only [e]
      exact ((h q c l u H a).add_const 1).sub (he a)
    have hzero : (μ.map (eraseOutside B) : Measure Word) (frontier D) = 0 := by
      have hsum : ((μ : Measure Sample).map (fun x => x.2.2)) (frontier D) +
          Measure.dirac (1 : Word) (frontier D) = 0 := hd
      have hnot : (1 : Word) ∉ frontier D := by
        simpa [Measure.dirac_apply' _ isClosed_frontier.measurableSet] using
          (add_eq_zero.mp hsum).2
      rw [padded_apply _ hb isClosed_frontier.measurableSet, ite_eq_right hnot, add_zero]
      apply measure_mono_null Set.inter_subset_right
      exact (Measure.map_apply (f := fun x : Sample => x.2.2)
        (measurable_snd.comp measurable_snd) isClosed_frontier.measurableSet).symm.trans
          (add_eq_zero.mp hsum).1
    have ht := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hp hzero
    apply ENNReal.tendsto_coe.mp
    simp only [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    change Tendsto (fun j => ((μs j).map (eraseOutside B) : Measure Word) D) atTop
      (𝓝 ((μ.map (eraseOutside B) : Measure Word) D)) at ht
    have e (ν : MarkedLaw Circle) : (ν.map (eraseOutside B) : Measure Word) D =
        (ν : Measure Sample) (box B D) +
        (if (1 : Word) ∈ D then 1 - (ν : Measure Sample) (marks ⁻¹' B) else 0) :=
      padded_apply ν (B := B) hb ho.measurableSet
    simp only [e] at ht
    by_cases h1 : (1 : Word) ∈ D
    · simp only [ite_eq_left h1] at ht
      have ht' := ENNReal.Tendsto.sub ht (ENNReal.Tendsto.sub tendsto_const_nhds hh
        (Or.inl (by simp))) (Or.inr (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self))
      simpa only [ENNReal.add_sub_cancel_right (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)]
        using ht'
    · simpa only [ite_eq_right h1, add_zero] using ht

open private markedRootProduct measurableMarkReassoc
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PhaseModel
open private haarMoment from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.RandomRoots

private def attachRoot (r : ℕ+) : Kernel Sample Sample :=
  (markedRootProduct r).map (fun x => (x.1.1, x.1.2, x.2))

private theorem attachRoot_apply (r : ℕ+) (x : Sample) :
    attachRoot r x =
      (NoiseSpec.rootProcessKernel r x.2.2).map (fun w => (x.1, x.2.1, w)) := by
  ext S hS
  rw [attachRoot, Kernel.map_apply _ measurableMarkReassoc, Measure.map_apply measurableMarkReassoc hS,
    markedRootProduct, Kernel.deterministic_prod_apply' _ _ _ (measurableMarkReassoc hS),
    Kernel.comap_apply, Measure.map_apply (by fun_prop) hS]
  rfl

private theorem lift_cellMoment (r : ℕ+) (μ : MarkedLaw Circle) {B : Set Marks}
    (hB : MeasurableSet B) (H : Finset ℤ) (a : ℤ → ℤ) :
    cellMoment (liftMarkedPhase r μ) B H a =
      if ∀ h ∈ H, (r : ℤ) ∣ a h then cellMoment μ B H (fun h => a h / (r : ℤ)) else 0 := by
  classical
  let g := (marks ⁻¹' B).indicator (fun x : Sample => circleMonomial H a x.2.2)
  let κ := attachRoot r
  haveI : IsMarkovKernel (markedRootProduct r) := by unfold markedRootProduct; infer_instance
  haveI : IsMarkovKernel κ := Kernel.IsMarkovKernel.map _ measurableMarkReassoc
  have hg : Integrable g (κ ∘ₘ (μ : Measure Sample)) := test_integrable hB H a _
  change (∫ x, g x ∂(κ ∘ₘ (μ : Measure Sample))) = _
  rw [Measure.comp_eq_comp_const_apply] at hg ⊢
  rw [Kernel.integral_comp hg]
  simp only [Kernel.const_apply]
  have hpoint (x : Sample) :
      (∫ y, g y ∂κ x) =
        (B.indicator (fun _ => (1 : ℂ)) (marks x)) *
        (if ∀ h ∈ H, (r : ℤ) ∣ a h then
          circleMonomial H (fun h => a h / (r : ℤ)) x.2.2 else 0) := by
    rw [show κ x = _ from attachRoot_apply r x,
      integral_map (by fun_prop : Measurable (fun w : Word => (x.1, x.2.1, w))).aemeasurable
        (test_measurable hB H a).aestronglyMeasurable]
    change (∫ w : Word, g (x.1, x.2.1, w) ∂NoiseSpec.rootProcessKernel r x.2.2) = _
    by_cases hx : marks x ∈ B
    · have hy (w : Word) : g (x.1,x.2.1,w) = circleMonomial H a w :=
        Set.indicator_of_mem (show (x.1,x.2.1,w) ∈ marks ⁻¹' B from hx) _
      simp only [hy, Set.indicator_of_mem hx, one_mul]
      exact NoiseSymmetry.rootProcessKernel_moment r x.2.2 H a
    · have hy (w : Word) : g (x.1,x.2.1,w) = 0 :=
        Set.indicator_of_notMem (show (x.1,x.2.1,w) ∉ marks ⁻¹' B from hx) _
      simp only [hy, Set.indicator_of_notMem hx, zero_mul, integral_zero]
  by_cases hh : ∀ h ∈ H, (r : ℤ) ∣ a h
  · rw [ite_eq_left hh]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change (∫ y, g y ∂κ x) = _
    rw [hpoint x, ite_eq_left hh]
    change _ = (marks ⁻¹' B).indicator (fun y : Sample =>
      circleMonomial H (fun h => a h / (r : ℤ)) y.2.2) x
    by_cases hx : marks x ∈ B
    · rw [Set.indicator_of_mem hx, one_mul,
        Set.indicator_of_mem (show x ∈ marks ⁻¹' B from hx)]
    · rw [Set.indicator_of_notMem hx, zero_mul,
        Set.indicator_of_notMem (show x ∉ marks ⁻¹' B from hx)]
  · rw [ite_eq_right hh, ← integral_zero]
    exact integral_congr_ae (Eventually.of_forall fun x => by
      change (∫ y, g y ∂κ x) = 0
      rw [hpoint x, ite_eq_right hh, mul_zero])

private theorem monomial_of_power (r : ℕ+) (f F : Phase)
    (hp : ∀ n : ℕ, f n ^ (r : ℕ) = F n) (H : Finset ℤ) (a : ℤ → ℤ)
    (hd : ∀ h ∈ H, (r : ℤ) ∣ a h) (n : ℕ) :
    (∏ h : H, (f.circleExtend ((n : ℤ) + h.val) : ℂ) ^ a h) =
      ∏ h : H, (F.circleExtend ((n : ℤ) + h.val) : ℂ) ^ (a h / (r : ℤ)) := by
  apply Finset.prod_congr rfl
  intro h _
  have he := Int.ediv_mul_cancel (hd h h.property)
  have hh : a h = (r : ℤ) * (a h / (r : ℤ)) := by rw [mul_comm, he]
  conv_lhs => rw [hh, zpow_mul, zpow_natCast]
  rw [← Circle.coe_pow, ShiftLimits.Phase.circleExtend, hp]
  rfl

private theorem exceptional_cellMoment (d : RandomRootsSpec.Model) (x : ℕ → Circle)
    (hx : ∀ (H : Finset ℤ) (a : H → ℤ), (∃ h, RandomRootsSpec.Exceptional d (a h)) →
      ∀ (q c : ℕ), 0 < q → ∀ (l u : ℚ) (lc uc : Bool),
        Tendsto (fun N => RandomRootsSpec.average H a
          (RandomRootsSpec.intervalWeight q c l u lc uc N) N x) atTop (𝓝 0))
    (N : ℕ → Positive) (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (q : ℕ+) (c : ZMod q.val) (l u : ℚ) (H : Finset ℤ) (a : ℤ → ℤ)
    (he : ∃ h : H, RandomRootsSpec.Exceptional d (a h)) :
    Tendsto (fun j => cellMoment (markedEmpiricalLaw (ofPrimeValues x).circleExtend (N j))
      (cell q c l u) H a) atTop (𝓝 0) := by
  simpa only [empirical_cellMoment, RandomRootsSpec.average, Function.comp_def, ofPrimeValues] using
    (hx H (fun h => a h) he q.val c.val q.property l u false true).comp hN

theorem almostSureLift : almostSureLiftStatement := by
  classical
  intro r F
  filter_upwards [ae_prime_power r F, RandomRoots.intervalCancellation (some (r,F))]
    with x hp hx
  refine ⟨hp, ?_⟩
  intro N μ h
  obtain ⟨hN,hF⟩ := h
  refine ⟨hN, ?_⟩
  have hmarks := marked_limit_marks F.circleExtend N hN hF
  have hl : (liftMarkedPhase r μ).map marks = ResidueSamplingSpec.residuePositionLaw :=
    (liftMarkedPhaseMarks r μ).trans hmarks
  refine weak_of_cellMoments _ _ ?_ hl ?_
  · simpa only [marked_empirical_marks, hl] using ResidueSampling.residuePosition N hN
  · intro q c l u H a
    rw [lift_cellMoment r μ (cell_measurable q c l u)]
    by_cases hd : ∀ h ∈ H, (r : ℤ) ∣ a h
    · rw [ite_eq_left hd]
      have ht := cellMoment_of_weak _ _ hF hmarks q c l u H (fun h => a h / (r : ℤ))
      simpa only [empirical_cellMoment, monomial_of_power r (ofPrimeValues x) F hp H a hd] using ht
    · rw [ite_eq_right hd]
      have he : ∃ h : H, RandomRootsSpec.Exceptional (some (r,F)) (a h) := by
        push Not at hd
        obtain ⟨h,hH,ha⟩ := hd
        exact ⟨⟨h,hH⟩,ha⟩
      exact exceptional_cellMoment (some (r,F)) x hx N hN q c l u H a he

theorem prescribedPrimeLift : prescribedPrimeLiftStatement :=
  prescribedPrimeLift_of_almostSure almostSureLift

private def iidMarked (ρ : ProbabilityMeasure Circle) : MarkedLaw Circle :=
  ⟨residueHaar.prod
    ((PolynomialSpec.unitIntervalUniform : Measure ℝ).prod
      (ShiftLimits.ProcessSpec.iid ρ : Measure Word)), inferInstance⟩

private theorem iidMarked_meas (ρ : ProbabilityMeasure Circle) :
    (iidMarked ρ : Measure Sample) =
      ((ResidueSamplingSpec.residuePositionLaw : Measure Marks).prod
        (ShiftLimits.ProcessSpec.iid ρ : Measure Word)).map
          (fun x : Marks × Word => (x.1.1, x.1.2, x.2)) := by
  change residueHaar.prod ((volume.restrict (Ioo (0 : ℝ) 1)).prod _) =
    ((residueHaar.prod (volume.restrict (Icc (0 : ℝ) 1))).prod _).map _
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc]
  exact (measurePreserving_prodAssoc _ _ _).map_eq.symm

private theorem iidMarked_marks (ρ : ProbabilityMeasure Circle) :
    (iidMarked ρ).map marks = ResidueSamplingSpec.residuePositionLaw := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, iidMarked_meas,
    Measure.map_map continuous_marks.measurable measurableMarkReassoc]
  change (((ResidueSamplingSpec.residuePositionLaw : Measure Marks).prod
    (ShiftLimits.ProcessSpec.iid ρ : Measure Word))).fst = _
  exact Measure.fst_prod

private theorem iidMarked_cellMoment (ρ : ProbabilityMeasure Circle) {B : Set Marks}
    (hB : MeasurableSet B) (H : Finset ℤ) (a : ℤ → ℤ) :
    cellMoment (iidMarked ρ) B H a =
      cellMoment (iidMarked ρ) B ∅ a * ∏ h ∈ H, (∫ z : Circle, (z : ℂ) ^ a h ∂(ρ : Measure Circle)) := by
  have ht (J : Finset ℤ) :
      cellMoment (iidMarked ρ) B J a =
        (∫ m, B.indicator (fun _ => (1 : ℂ)) m
          ∂(ResidueSamplingSpec.residuePositionLaw : Measure Marks)) *
        (∫ w, circleMonomial J a w ∂(ShiftLimits.ProcessSpec.iid ρ : Measure Word)) := by
    unfold cellMoment
    rw [iidMarked_meas, integral_map measurableMarkReassoc.aemeasurable
      (test_measurable hB J a).aestronglyMeasurable, ← integral_prod_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun ⟨m,w⟩ => by by_cases hm : m ∈ B <;> simp [marks, hm]
  rw [ht H, ht ∅]
  have h0 : (∫ w, circleMonomial ∅ a w ∂(ShiftLimits.ProcessSpec.iid ρ : Measure Word)) = 1 := by
    simp [circleMonomial, Measure.real]
  rw [h0, mul_one]
  congr 1
  exact (ShiftLimits.processLaw_eq_iid_iff_moments _ _).mp rfl H a

private theorem monomial_of_nonexceptional_haar (f : Phase) (H : Finset ℤ) (a : ℤ → ℤ)
    (ha : ∀ h ∈ H, ¬ RandomRootsSpec.Exceptional none (a h)) (n : ℕ) :
    (∏ h : H, (f.circleExtend ((n : ℤ) + h.val) : ℂ) ^ a h) = 1 :=
  Finset.prod_eq_one fun h _ => by
    have he : a h = 0 := not_ne_iff.mp (ha h h.property)
    simp [he]

private theorem iidMarked_from_cancellation (d : RandomRootsSpec.Model) (x : ℕ → Circle)
    (ρ : ProbabilityMeasure Circle)
    (hx : ∀ (H : Finset ℤ) (a : H → ℤ), (∃ h, RandomRootsSpec.Exceptional d (a h)) →
      ∀ (q c : ℕ), 0 < q → ∀ (l u : ℚ) (lc uc : Bool),
        Tendsto (fun N => RandomRootsSpec.average H a
          (RandomRootsSpec.intervalWeight q c l u lc uc N) N x) atTop (𝓝 0))
    (hmoment : ∀ a : ℤ, (∫ z : Circle, (z : ℂ) ^ a ∂(ρ : Measure Circle)) =
      (by classical exact if RandomRootsSpec.Exceptional d a then 0 else 1))
    (hgood : ∀ (H : Finset ℤ) (a : ℤ → ℤ), (∀ h ∈ H, ¬ RandomRootsSpec.Exceptional d (a h)) →
      ∀ n : ℕ, (∏ h : H, ((ofPrimeValues x).circleExtend ((n : ℤ) + h.val) : ℂ) ^ a h) = 1) :
    Tendsto (markedEmpiricalLaw (ofPrimeValues x).circleExtend) atTop (𝓝 (iidMarked ρ)) := by
  classical
  let N := Nat.succPNat
  have hN : Tendsto (fun j => (N j : ℕ)) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
  have hPred : Tendsto PNat.natPred atTop atTop := by
    apply tendsto_atTop.mpr
    intro n
    filter_upwards [eventually_ge_atTop (N n)] with m hm
    change n ≤ (m : ℕ) - 1
    exact Nat.le_sub_one_of_lt hm
  have hstep : Tendsto (fun j => markedEmpiricalLaw (ofPrimeValues x).circleExtend (N j))
      atTop (𝓝 (iidMarked ρ)) := by
    refine weak_of_cellMoments _ _ ?_ (iidMarked_marks ρ) ?_
    · simpa only [marked_empirical_marks, iidMarked_marks] using ResidueSampling.residuePosition N hN
    intro q c l u H a
    rw [iidMarked_cellMoment ρ (cell_measurable q c l u)]
    by_cases h : ∃ h : H, RandomRootsSpec.Exceptional d (a h)
    · obtain ⟨i, hi⟩ := h
      rw [Finset.prod_eq_zero i.property (by simp [hmoment, hi]), mul_zero]
      exact exceptional_cellMoment d x hx N hN q c l u H a ⟨i, hi⟩
    · have ha : ∀ h ∈ H, ¬ RandomRootsSpec.Exceptional d (a h) :=
        fun i hi he => h ⟨⟨i, hi⟩, he⟩
      rw [Finset.prod_eq_one (fun j hj => by simp [hmoment, ha j hj]), mul_one]
      have h0 := cellMass_tendsto
        (fun j => markedEmpiricalLaw (ofPrimeValues x).circleExtend (N j))
        (iidMarked ρ) (by simpa only [marked_empirical_marks, iidMarked_marks] using
          ResidueSampling.residuePosition N hN) (iidMarked_marks ρ) q c l u
      have ht : Tendsto (fun j => cellMoment
          (markedEmpiricalLaw (ofPrimeValues x).circleExtend (N j)) (cell q c l u) ∅ a)
          atTop (𝓝 (cellMoment (iidMarked ρ) (cell q c l u) ∅ a)) := by
        simp only [cellMoment_empty _ (cell_measurable q c l u)]
        exact Complex.continuous_ofReal.continuousAt.tendsto.comp
          ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h0)
      have he (j : ℕ) : cellMoment
          (markedEmpiricalLaw (ofPrimeValues x).circleExtend (N j)) (cell q c l u) H a =
          cellMoment (markedEmpiricalLaw (ofPrimeValues x).circleExtend (N j))
            (cell q c l u) ∅ a := by
        simp only [empirical_cellMoment, hgood H a ha]
        rfl
      simpa only [he] using ht
  simpa only [Function.comp_def, N, PNat.succPNat_natPred] using hstep.comp hPred

theorem almostSureHaar : almostSureHaarStatement := by
  filter_upwards [RandomRoots.intervalCancellation none] with x hx
  apply iidMarked_from_cancellation none x ShiftLimits.ProcessSpec.circleHaar hx
  · intro a
    by_cases ha : a = 0
    · simp [ha, RandomRootsSpec.Exceptional]
    · simpa [RandomRootsSpec.Exceptional, ha] using haarMoment ha
  · exact monomial_of_nonexceptional_haar (ofPrimeValues x)

theorem almostSureUnity : almostSureUnityStatement := by
  classical
  intro r
  filter_upwards [RandomRoots.intervalCancellation (some (r, (1 : Phase))),
    ae_prime_power r (1 : Phase)] with x hx hp
  apply iidMarked_from_cancellation (some (r, 1)) x ⟨NoiseSpec.rootKernel r 1, inferInstance⟩ hx
  · intro a
    change (∫ z : Circle, (z : ℂ) ^ a ∂NoiseSpec.rootKernel r 1) = _
    rw [NoiseSymmetry.rootKernel_moment]
    by_cases h : (r : ℤ) ∣ a <;> simp [RandomRootsSpec.Exceptional, h]
  · intro H a ha n
    have hd : ∀ h ∈ H, (r : ℤ) ∣ a h := fun h hh => not_not.mp (ha h hh)
    rw [monomial_of_power r (ofPrimeValues x) 1 hp H a hd]
    simp [ShiftLimits.Phase.circleExtend]

end
end ComplexShiftLimits
