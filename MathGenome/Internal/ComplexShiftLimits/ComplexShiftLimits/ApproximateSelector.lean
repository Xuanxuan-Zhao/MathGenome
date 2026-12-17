import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.BinomialPhases
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ApproximateSelector
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open Set MeasureTheory
open scoped BigOperators ENNReal

namespace ComplexShiftLimits

noncomputable section

abbrev minimumCost := @ApproximateSelectorSpec.minimumCost
abbrev LowerCoefficients := @ApproximateSelectorSpec.LowerCoefficients
abbrev fixedTopPaths := @ApproximateSelectorSpec.fixedTopPaths

theorem measurableMinimum : ApproximateSelectorSpec.measurableMinimumStatement := by
  intro X K _ _ _ _ cost d hd hnonneg hmeas hcont
  have hattain (x : X) : ∃ a, cost x a = minimumCost cost x := by
    obtain ⟨a, _, ha⟩ := isCompact_univ.exists_isMinOn univ_nonempty (hcont x).continuousOn
    have hmin : ∀ b, cost x a ≤ cost x b := fun b => ha (mem_univ b)
    exact ⟨a, le_antisymm (le_ciInf hmin)
      (ciInf_le ⟨0, fun _ ⟨b, hb⟩ => hb ▸ hnonneg x b⟩ a)⟩
  have hdense (x : X) : minimumCost cost x = ⨅ n, cost x (d n) := by
    obtain ⟨a, ha⟩ := hattain x
    have hb : BddBelow (range (cost x)) := ⟨0, fun _ ⟨b, hb⟩ => hb ▸ hnonneg x b⟩
    refine le_antisymm (le_ciInf fun n => ciInf_le hb (d n)) ?_
    rw [← ha]
    have hall : ∀ b, (⨅ n, cost x (d n)) ≤ cost x b := by
      intro b
      exact hd.induction_on (p := fun b => (⨅ n, cost x (d n)) ≤ cost x b) b
        (isClosed_le continuous_const (hcont x))
        (fun n => ciInf_le ⟨0, fun _ ⟨j, hj⟩ => hj ▸ hnonneg x (d j)⟩ n)
    exact hall a
  refine ⟨?_, fun x => ⟨hattain x, hdense x⟩⟩
  change Measurable (minimumCost cost)
  rw [funext hdense]
  exact Measurable.iInf (fun n => hmeas (d n))

theorem approximateMinimizer : ApproximateSelectorSpec.approximateMinimizerStatement := by
  classical
  intro X K _ _ _ _ _ _ cost d hd hnonneg hmeas hcont ε hε
  obtain ⟨hmin, hspec⟩ := measurableMinimum cost d hd hnonneg hmeas hcont
  let threshold := fun x => minimumCost cost x + ε
  have hthreshold : Measurable threshold := hmin.add_const ε
  have hex (x : X) : ∃ n, cost x (d n) < threshold x := by
    by_contra! h
    have hh : threshold x ≤ ApproximateSelectorSpec.minimumCost cost x := by
      rw [(hspec x).2]
      exact le_ciInf h
    exact (not_le_of_gt (lt_add_of_pos_right _ hε)) hh
  let index : X → ℕ := fun x => Nat.find (hex x)
  have hindex : Measurable index := by
    apply measurable_to_countable'
    intro n
    have hfiber : index ⁻¹' {n} =
        {x | cost x (d n) < threshold x} ∩
          ⋂ j ∈ Iio n, {x | ¬ cost x (d j) < threshold x} := by
      ext x
      simpa only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_ofPred_eq,
        mem_iInter, mem_Iio, index] using (Nat.find_eq_iff (hex x) (m := n))
    rw [hfiber]
    exact (measurableSet_lt (hmeas (d n)) hthreshold).inter
      (MeasurableSet.biInter (to_countable _) fun j _ =>
        (measurableSet_lt (hmeas (d j)) hthreshold).compl)
  refine ⟨index, hindex, (measurable_of_countable d).comp hindex, fun x => ⟨?_, ?_⟩⟩
  · exact Nat.find_spec (hex x)
  · intro j hj
    exact le_of_not_gt (Nat.find_min (hex x) hj)

theorem integratedMinima : ApproximateSelectorSpec.integratedMinimaStatement := by
  intro X K _ _ _ _ μ cost d hd hnonneg hmeas hcont hmono
  have hspec (n : ℕ) :=
    measurableMinimum (cost n) d hd (hnonneg n) (hmeas n) (hcont n)
  have hzero (n : ℕ) :
      (∫⁻ x, ENNReal.ofReal (minimumCost (cost n) x) ∂μ = 0) ↔
        ∀ᵐ x ∂μ, minimumCost (cost n) x = 0 := by
    rw [lintegral_eq_zero_iff (hspec n).1.ennreal_ofReal]
    refine Filter.eventually_congr (Filter.Eventually.of_forall fun x => ?_)
    obtain ⟨a, ha⟩ := ((hspec n).2 x).1
    change ENNReal.ofReal (minimumCost (cost n) x) = 0 ↔ minimumCost (cost n) x = 0
    rw [ENNReal.ofReal_eq_zero]
    have hnonneg_min : 0 ≤ ApproximateSelectorSpec.minimumCost (cost n) x := by
      rw [← ha]
      exact hnonneg n x a
    exact ⟨fun h => le_antisymm h hnonneg_min, le_of_eq⟩
  simp_rw [hzero]
  rw [← ae_all_iff]
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun x => ?_)
  constructor
  · intro h
    let zeros (n : ℕ) : Set K := {a | cost n x a = 0}
    have hclosed (n : ℕ) : IsClosed (zeros n) := isClosed_eq (hcont n x) continuous_const
    have hnonempty (n : ℕ) : (zeros n).Nonempty := by
      obtain ⟨a, ha⟩ := ((hspec n).2 x).1
      exact ⟨a, ha.trans (h n)⟩
    have hnested (n : ℕ) : zeros (n + 1) ⊆ zeros n := by
      intro a ha
      exact le_antisymm ((hmono x a (Nat.le_succ n)).trans (le_of_eq ha)) (hnonneg n x a)
    obtain ⟨a, ha⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      zeros hnested hnonempty (hclosed 0).isCompact hclosed
    exact ⟨a, fun n => show a ∈ zeros n from mem_iInter.mp ha n⟩
  · rintro ⟨a, ha⟩ n
    exact le_antisymm ((ciInf_le ⟨0, fun _ ⟨b, hb⟩ => hb ▸ hnonneg n x b⟩ a).trans
      (le_of_eq (ha n))) (le_ciInf (hnonneg n x))

/-- For bounded nonnegative costs on a finite measure space, the real integral
and the nonnegative integral give the same zero test. -/
theorem integral_minimumCost_eq_zero_iff {X K : Type*} [MeasurableSpace X] [Nonempty K]
    (μ : Measure X) [IsFiniteMeasure μ] (cost : X → K → ℝ) (bound : ℝ)
    (hmin : Measurable (minimumCost cost))
    (hnonneg : ∀ x a, 0 ≤ cost x a) (hbound : ∀ x a, cost x a ≤ bound) :
    (∫ x, minimumCost cost x ∂μ = 0) ↔
      ∫⁻ x, ENNReal.ofReal (minimumCost cost x) ∂μ = 0 := by
  have h0 : ∀ x, 0 ≤ minimumCost cost x := fun x => le_ciInf (hnonneg x)
  have hle (x : X) : minimumCost cost x ≤ bound := by
    obtain ⟨a⟩ := ‹Nonempty K›
    exact (ciInf_le ⟨0, fun _ ⟨b, hb⟩ => hb ▸ hnonneg x b⟩ a).trans (hbound x a)
  have hfi : Integrable (minimumCost cost) μ :=
    (integrable_const bound).mono_nonneg hmin.aestronglyMeasurable
      (Filter.Eventually.of_forall h0) (Filter.Eventually.of_forall hle)
  rw [← ofReal_integral_eq_lintegral_ofReal hfi (Filter.Eventually.of_forall h0),
    ENNReal.ofReal_eq_zero]
  exact ⟨le_of_eq, fun h => le_antisymm h (integral_nonneg h0)⟩

theorem fixedTopPathsRange : ApproximateSelectorSpec.fixedTopPathsRangeStatement := by
  classical
  intro ι k t P
  constructor
  · rintro ⟨a, rfl⟩ i
    exact ⟨Fin.lastCases (t i) (a i), by simp [TopCoordinatesSpec.topCoefficient], rfl⟩
  · intro h
    choose A htop hpath using h
    refine ⟨fun i j => A i j.castSucc, funext fun i => ?_⟩
    rw [hpath i]
    apply congrArg TopCoordinatesSpec.binomialPhase
    funext j
    induction j using Fin.lastCases with
    | last => simpa [TopCoordinatesSpec.topCoefficient] using (htop i).symm
    | cast j => simp

theorem continuousFixedTopPaths : ApproximateSelectorSpec.continuousFixedTopPathsStatement := by
  intro ι k t
  refine continuous_pi (fun i => continuous_pi (fun h => ?_))
  change Continuous (fun a : LowerCoefficients k =>
    ∏ j : Fin (k i + 1), (Fin.lastCases (t i) (a i) j : Circle) ^ signedBinomial h j.val)
  refine continuous_finsetProd _ (fun j _ => Continuous.zpow ?_ _)
  induction j using Fin.lastCases with
  | last => simpa only [Fin.lastCases_last] using
      (continuous_const : Continuous (fun _ : LowerCoefficients k => t i))
  | cast j => simpa only [Fin.lastCases_castSucc, Function.comp_def] using
      (continuous_apply j).comp (continuous_apply i : Continuous (fun a : LowerCoefficients k => a i))

theorem fixedTopFiniteCosts : ApproximateSelectorSpec.fixedTopFiniteCostsStatement := by
  classical
  intro X ι J _ _ μ k t disc window hw hnonneg hmeas hcont
  dsimp only
  let cost := fun n x (a : LowerCoefficients k) =>
    ∑ j ∈ window n, disc j x (fixedTopPaths t a)
  let d := TopologicalSpace.denseSeq (LowerCoefficients k)
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq _
  have hc_nonneg n x a : 0 ≤ cost n x a := Finset.sum_nonneg fun j _ => hnonneg j x _
  have hc_meas n a : Measurable fun x => cost n x a :=
    Finset.measurable_sum _ fun j _ => hmeas j _
  have hc_cont n x : Continuous (cost n x) :=
    continuous_finsetSum _ fun j _ => hcont j x
  have hc_mono x a : Monotone fun n => cost n x a := by
    intro n m hnm
    exact Finset.sum_le_sum_of_subset_of_nonneg (hw hnm) fun j _ _ => hnonneg j x _
  refine ⟨d, hd, fun n => measurableMinimum (cost n) d hd (hc_nonneg n) (hc_meas n)
    (hc_cont n), ?_, ?_⟩
  · intro n ε hε
    obtain ⟨index, hindex, hcoeff, hcost⟩ :=
      approximateMinimizer (cost n) d hd (hc_nonneg n) (hc_meas n) (hc_cont n) ε hε
    exact ⟨index, hindex, hcoeff, (measurable_of_countable (fixedTopPaths t ∘ d)).comp hindex,
      hcost⟩
  · refine (integratedMinima μ cost d hd hc_nonneg hc_meas hc_cont hc_mono).trans ?_
    refine Filter.eventually_congr (Filter.Eventually.of_forall fun x => ?_)
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨fixedTopPaths t a, (fixedTopPathsRange k t _).mp ⟨a, rfl⟩, fun n => ?_⟩
      exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hnonneg j x _).mp (ha n)
    · rintro ⟨P, hP, hdisc⟩
      obtain ⟨a, rfl⟩ := (fixedTopPathsRange k t P).mpr hP
      exact ⟨a, fun n => Finset.sum_eq_zero (hdisc n)⟩

end
end ComplexShiftLimits
