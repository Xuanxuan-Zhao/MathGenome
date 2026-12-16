import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Arithmetic.ForwardArithmetic
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Arithmetic.RestoreRoots
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Entropy.ArcModulation
import MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.JointPower
import MathGenome.Internal.ShiftLimits.ShiftLimits.Entropy.ArcRate
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.Structure
import Mathlib.Topology.Instances.EReal.Lemmas

import MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.RestoreRoots
import MathGenome.Internal.ShiftLimits.ShiftLimits.Entropy.ArcModulation
open Filter MeasureTheory
open scoped Topology

namespace ShiftLimits

open private rate_le_block_ratio from MathGenome.Internal.ShiftLimits.ShiftLimits.Entropy.ArcRate

private theorem arcEntropyRate_represented
    (modulate : ArcModulationSpec.arcEntropyRateModulationMulStatement)
    {α : ℝ} (hα : ArcSpec.IsArcLength α)
    {X Y : ProcessLaw Circle} {ν : ProbabilityMeasure Circle}
    (h : IsNoiseRepresentation X Y ν) :
    ArcSpec.arcEntropyRate α X = ArcSpec.arcEntropy α ν := by
  rcases h with ⟨hY, hzero, rfl⟩
  let join (p : Path Circle × Path Circle) : Path (Circle × Circle) :=
    pairPaths p.2 p.1
  have hjoin : Measurable join := measurable_pairPaths.comp measurable_swap
  let P := (productRealization Y ν).map join
  have hstat : Stationary P := by
    have hshiftY := (stationary_iff_measurePreserving Y).mp hY
    have hshiftNoise := (stationary_iff_measurePreserving (iid ν)).mp (stationary_iid ν)
    have hmap : MeasurePreserving join (productRealization Y ν : Measure _) (P : Measure _) :=
      ⟨hjoin, rfl⟩
    exact (stationary_iff_measurePreserving P).mpr
      (hmap.of_semiconj (hshiftY.prod hshiftNoise) (fun _ => rfl) measurable_shift)
  have hfirst : ProcessSpec.firstProcessMarginal P = iid ν := by
    apply Subtype.ext
    change Measure.map (EntropySpec.symbolCoding Prod.fst)
      (Measure.map join (productRealization Y ν : Measure _)) = (iid ν : Measure _)
    rw [Measure.map_map (measurable_symbolCoding measurable_fst) hjoin]
    change Measure.map Prod.snd ((Y : Measure (Path Circle)).prod (iid ν : Measure (Path Circle))) = _
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hsecond : ProcessSpec.secondProcessMarginal P = Y := by
    apply Subtype.ext
    change Measure.map (EntropySpec.symbolCoding Prod.snd)
      (Measure.map join (productRealization Y ν : Measure _)) = (Y : Measure _)
    rw [Measure.map_map (measurable_symbolCoding measurable_snd) hjoin]
    change Measure.map Prod.fst ((Y : Measure (Path Circle)).prod (iid ν : Measure (Path Circle))) = _
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hproduct : P.map (EntropySpec.symbolCoding (fun z : Circle × Circle => z.1 * z.2)) =
      representedLaw Y ν := by
    apply Subtype.ext
    change Measure.map (EntropySpec.symbolCoding (fun z : Circle × Circle => z.1 * z.2))
      (Measure.map join (productRealization Y ν : Measure _)) =
      Measure.map multiplyPaths (productRealization Y ν : Measure _)
    have hmul : Measurable (fun z : Circle × Circle => z.1 * z.2) :=
      measurable_fst.mul measurable_snd
    rw [Measure.map_map (measurable_symbolCoding hmul) hjoin]
    congr 1
    funext p i
    exact mul_comm _ _
  have hrate := modulate α hα P hstat (by rw [hsecond]; exact hzero)
  rw [hproduct, hfirst] at hrate
  exact hrate.trans (arcEntropyRate_iid α hα ν)

theorem arithmeticEntropyLimit_of_conditions_conditional
    (restore : RestoreRootsSpec.restoreRootsStatement)
    (modulate : ArcModulationSpec.arcEntropyRateModulationMulStatement) :
    ForwardArithmeticSpec.arithmeticEntropyLimitOfConditionsStatement := by
  intro hi hii α hα f N data s X ν hN hs hX hν
  obtain ⟨⟨Y, hY⟩, _⟩ := restore hi hii data s X ν hN hs hX hν
  exact ⟨arcEntropyRate_represented modulate hα hY, Y, hY⟩

private theorem exists_arithmeticLimits {f : Phase} {N : ℕ → ℕ+}
    (data : PowerData f N) (s : ℕ → ℕ) (hs : StrictMono s)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) :
    ∃ (t : ℕ → ℕ) (X : ProcessLaw Circle) (ν : ProbabilityMeasure Circle),
      StrictMono t ∧
      IsShiftLimitAlong (fun _ => f.circleExtend) (selectedCutoffs data ∘ s ∘ t) X ∧
      WeakConverges atTop (fun j => powerNoiseLaw data (s (t j))) ν := by
  cases data with
  | noPower hnone =>
    obtain ⟨t, X, ht, hX, _, hν, _, _⟩ := exists_noPower_subsequence hnone s hs hN
    exact ⟨t, X, circleHaar, ht, hX, hν⟩
  | positive d =>
    obtain ⟨t, P, ht, hP, _, _⟩ := exists_jointPower_subsequence d s hs hN
    obtain ⟨_, hX, _, hν⟩ := jointPowerLimit d (s ∘ t) P hP
    exact ⟨t, processMarginal 0 P, _, ht, hX 0, hν⟩

theorem arithmeticEntropyCriterion_of_conditions_conditional
    (restore : RestoreRootsSpec.restoreRootsStatement)
    (modulate : ArcModulationSpec.arcEntropyRateModulationMulStatement) :
    ForwardArithmeticSpec.arithmeticEntropyCriterionOfConditionsStatement := by
  intro hi hii α hα f N hN data m
  let gap (j : ℕ) : ℝ :=
    ArcSpec.arcWordEntropy α (empiricalWordLaw f.circleExtend (selectedCutoffs data j) m) /
      (m : ℝ) - ArcSpec.arcEntropy α (powerNoiseLaw data j)
  change 0 ≤ Filter.liminf (fun j => (gap j : EReal)) atTop
  by_contra! hliminf
  obtain ⟨c, hc₁, hc₂⟩ := exists_between hliminf
  have hfreq : ∃ᶠ j in atTop, (gap j : EReal) < c :=
    frequently_lt_of_liminf_lt (h := hc₁)
  obtain ⟨s, hs, hgap⟩ := extraction_of_frequently_atTop hfreq
  obtain ⟨t, X, ν, ht, hX, hν⟩ := exists_arithmeticLimits data s hs hN
  obtain ⟨hrate, _⟩ := arithmeticEntropyLimit_of_conditions_conditional restore modulate
    hi hii α hα data (s ∘ t) X ν hN (hs.comp ht) hX hν
  have hword : Continuous (word (E := Circle) m) :=
    continuous_pi fun i => continuous_apply ((i : ℕ) : ℤ)
  have hwords := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hX.2 hword
  have hJ := ((continuous_arc_word_entropy α hα m).tendsto _).comp hwords
  have hF := ((continuous_arc_entropy α hα).tendsto ν).comp hν
  have hgaplim : Tendsto (fun j => gap (s (t j))) atTop
      (𝓝 (ArcSpec.arcBlockEntropy α X m / (m : ℝ) - ArcSpec.arcEntropy α ν)) :=
    (hJ.div_const (m : ℝ)).sub hF
  have hnonneg : 0 ≤ ArcSpec.arcBlockEntropy α X m / (m : ℝ) - ArcSpec.arcEntropy α ν := by
    apply sub_nonneg.mpr
    rw [← hrate]
    exact rate_le_block_ratio hα X m
  have hle := le_of_tendsto'
    ((continuous_coe_real_ereal.tendsto _).comp hgaplim) fun j => (hgap (t j)).le
  exact hc₂.not_ge ((EReal.coe_nonneg.mpr hnonneg).trans hle)

end ShiftLimits

theorem _root_.«ShiftLimits».«arithmeticEntropyCriterion_of_conditions» : _root_.«ShiftLimits».«ForwardArithmeticSpec».«arithmeticEntropyCriterionOfConditionsStatement» :=
  @_root_.«ShiftLimits».«arithmeticEntropyCriterion_of_conditions_conditional» (@_root_.«ShiftLimits».«restoreRoots») (@_root_.«ShiftLimits».«arcEntropyRateModulationMul»)
theorem _root_.«ShiftLimits».«arithmeticEntropyLimit_of_conditions» : _root_.«ShiftLimits».«ForwardArithmeticSpec».«arithmeticEntropyLimitOfConditionsStatement» :=
  @_root_.«ShiftLimits».«arithmeticEntropyLimit_of_conditions_conditional» (@_root_.«ShiftLimits».«restoreRoots») (@_root_.«ShiftLimits».«arcEntropyRateModulationMul»)
