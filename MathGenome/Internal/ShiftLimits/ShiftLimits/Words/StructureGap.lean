import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Words.StructureGap
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Entropy.ArcModulation
import MathGenome.Internal.ShiftLimits.ShiftLimits.Words.CodeBound
import MathGenome.Internal.ShiftLimits.ShiftLimits.Words.RandomGrouping
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.Structure
import MathGenome.Internal.ShiftLimits.ShiftLimits.Entropy.ArcRate

import MathGenome.Internal.ShiftLimits.ShiftLimits.Entropy.ArcModulation
open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace ShiftLimits

noncomputable section

open private stationary_map_of_semiconj from MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.Entropy
open private letterEntropy_map rateBoundedBelow from MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PastRate
open private groupingCost_nonneg from MathGenome.Internal.ShiftLimits.ShiftLimits.Words.RandomGrouping
open private pooledResidual_apply from MathGenome.Internal.ShiftLimits.ShiftLimits.Words.CodeBound
open private marginal_shift_nat from MathGenome.Internal.ShiftLimits.ShiftLimits.Entropy.ArcRate

private theorem probabilityMap_comp {A B C : Type*} [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace C] (P : ProbabilityMeasure A)
    {f : A → B} {g : B → C} (hf : Measurable f) (hg : Measurable g) :
    (P.map f).map g = P.map (g ∘ f) :=
  Subtype.ext (Measure.map_map hg hf)

private abbrev PhasePaths := Path Circle × Path Circle

private def joinNoiseBackground (p : PhasePaths) : Path (Circle × Circle) :=
  pairPaths p.2 p.1

private theorem measurable_joinNoiseBackground : Measurable joinNoiseBackground :=
  measurable_pairPaths.comp measurable_swap

private theorem realizationShift (Y : ProcessLaw Circle) (ν : ProbabilityMeasure Circle)
    (hY : Stationary Y) :
    MeasurePreserving (fun p : PhasePaths => (shift p.1, shift p.2))
      (productRealization Y ν : Measure PhasePaths) (productRealization Y ν : Measure PhasePaths) :=
  ((stationary_iff_measurePreserving Y).mp hY).prod
    ((stationary_iff_measurePreserving (iid ν)).mp (stationary_iid ν))

private theorem representedArcRate
    (modulation : ArcModulationSpec.arcEntropyRateModulationMulStatement)
    {α : ℝ} (hα : IsArcLength α)
    {Y : ProcessLaw Circle} {ν : ProbabilityMeasure Circle}
    (hY : Stationary Y) (hzero : processEntropy Y = 0) :
    arcEntropyRate α (representedLaw Y ν) = arcEntropy α ν := by
  let P := productRealization Y ν
  let J := P.map joinNoiseBackground
  have hJ : Stationary J := by
    have hmap : MeasurePreserving joinNoiseBackground (P : Measure PhasePaths) (J : Measure _) :=
      ⟨measurable_joinNoiseBackground, rfl⟩
    exact (stationary_iff_measurePreserving J).mpr
      (hmap.of_semiconj (realizationShift Y ν hY) (fun _ => rfl) measurable_shift)
  have hfst : ProcessSpec.firstProcessMarginal J = iid ν := by
    change (P.map joinNoiseBackground).map (symbolCoding Prod.fst) = iid ν
    rw [probabilityMap_comp P measurable_joinNoiseBackground
      (measurable_symbolCoding measurable_fst)]
    exact Subtype.ext <| (measurePreserving_snd (μ := (Y : Measure (Path Circle)))
      (ν := (iid ν : Measure (Path Circle)))).map_eq
  have hsnd : ProcessSpec.secondProcessMarginal J = Y := by
    change (P.map joinNoiseBackground).map (symbolCoding Prod.snd) = Y
    rw [probabilityMap_comp P measurable_joinNoiseBackground
      (measurable_symbolCoding measurable_snd)]
    exact Subtype.ext <| (measurePreserving_fst (μ := (Y : Measure (Path Circle)))
      (ν := (iid ν : Measure (Path Circle)))).map_eq
  have hmul : J.map (symbolCoding (fun z : Circle × Circle => z.1 * z.2)) =
      representedLaw Y ν := by
    have h : Measurable (fun z : Circle × Circle => z.1 * z.2) :=
      measurable_fst.mul measurable_snd
    change (P.map joinNoiseBackground).map (symbolCoding _) = representedLaw Y ν
    rw [probabilityMap_comp P measurable_joinNoiseBackground (measurable_symbolCoding h)]
    congr 1
    funext p i
    exact mul_comm _ _
  have hz : EntropySpec.processEntropy (ProcessSpec.secondProcessMarginal J) = 0 := hsnd.symm ▸ hzero
  calc
    arcEntropyRate α (representedLaw Y ν) =
        ArcSpec.arcEntropyRate α (J.map (EntropySpec.symbolCoding (fun z => z.1 * z.2))) :=
      congrArg (ArcSpec.arcEntropyRate α) hmul.symm
    _ = ArcSpec.arcEntropyRate α (ProcessSpec.firstProcessMarginal J) := modulation α hα J hJ hz
    _ = arcEntropy α ν := hfst.symm ▸ arcEntropyRate_iid α hα ν

private theorem measurableFiniteApproximation (ε : ℝ) (hε : 0 < ε) :
    ∃ q : Circle → Circle, Measurable q ∧ (range q).Finite ∧ ∀ z, dist (q z) z < ε := by
  classical
  obtain ⟨s, hc⟩ := isCompact_univ.elim_finite_subcover
    (fun z : Circle => Metric.ball z ε) (fun _ => Metric.isOpen_ball) (by
      intro z _
      exact mem_iUnion.mpr ⟨z, Metric.mem_ball_self hε⟩)
  have hchoose (s : Finset Circle) :
      ∃ q : Circle → Circle, Measurable q ∧ range q ⊆ insert 1 (s : Set Circle) ∧
        ∀ z ∈ ⋃ w ∈ (s : Set Circle), Metric.ball w ε, dist (q z) z < ε := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨fun _ => 1, measurable_const, by simp, by simp⟩
    | insert w s _ ih =>
      obtain ⟨q, hq, hqr, hqd⟩ := ih
      refine ⟨(Metric.ball w ε).piecewise (fun _ => w) q,
        measurable_const.piecewise Metric.isOpen_ball.measurableSet hq, ?_, ?_⟩
      · rintro _ ⟨z, rfl⟩
        by_cases hz : z ∈ Metric.ball w ε
        · simp [piecewise_eq_of_mem _ _ _ hz]
        · rw [piecewise_eq_of_notMem _ _ _ hz, Finset.coe_insert]
          exact insert_subset_insert (subset_insert _ _) (hqr (mem_range_self z))
      · intro z hz
        by_cases hz' : z ∈ Metric.ball w ε
        · rw [piecewise_eq_of_mem _ _ _ hz', dist_comm]
          exact hz'
        · rw [piecewise_eq_of_notMem _ _ _ hz']
          apply hqd
          simp only [Finset.mem_coe, Finset.mem_insert, mem_iUnion, exists_prop] at hz ⊢
          obtain ⟨v, he, hv⟩ := hz
          exact ⟨v, he.resolve_left (fun h => hz' (h ▸ hv)), hv⟩
  obtain ⟨q, hq, hqr, hqd⟩ := hchoose s
  exact ⟨q, hq, (s.finite_toSet.insert 1).subset hqr, fun z => hqd z (hc (mem_univ z))⟩

private def residualAt (q : Circle → Circle) (i : ℤ) (p : PhasePaths) : Circle :=
  p.1 i * p.2 i * (q (p.1 i))⁻¹

private theorem measurable_residualAt {q : Circle → Circle} (hq : Measurable q) (i : ℤ) :
    Measurable (residualAt q i) := by
  exact (((measurable_pi_apply i).comp measurable_fst).mul
    ((measurable_pi_apply i).comp measurable_snd)).mul
    (hq.comp ((measurable_pi_apply i).comp measurable_fst)).inv

private theorem wordResidual_stationary {Y : ProcessLaw Circle} {ν : ProbabilityMeasure Circle}
    (hY : Stationary Y) {q : Circle → Circle} (hq : Measurable q) (n : ℕ) :
    (productRealization Y ν).map (residualAt q n) =
      (productRealization Y ν).map (residualAt q 0) := by
  let P := productRealization Y ν
  let μ := P.map (fun p i => residualAt q i p)
  have hm : Measurable (fun p i => residualAt q i p) :=
    measurable_pi_iff.mpr (measurable_residualAt hq)
  have hμ : Stationary μ := by
    have hp : MeasurePreserving (fun p i => residualAt q i p) (P : Measure PhasePaths)
        (μ : Measure (Path Circle)) := ⟨hm, rfl⟩
    exact (stationary_iff_measurePreserving μ).mpr
      (hp.of_semiconj (realizationShift Y ν hY) (fun _ => rfl) measurable_shift)
  have hk := marginal_shift_nat μ hμ n
  simp only [ProcessSpec.marginal, μ, probabilityMap_comp P hm (measurable_pi_apply _)] at hk
  exact hk

private def quantizedWordPair {m : ℕ} (q : Circle → Circle) (p : PhasePaths) :
    CircleWord m × CircleWord m :=
  (word m (multiplyPaths p), word m (symbolCoding q p.1))

private theorem measurable_quantizedWordPair {m : ℕ} {q : Circle → Circle} (hq : Measurable q) :
    Measurable (quantizedWordPair (m := m) q) :=
  ((measurable_word m).comp measurable_multiplyPaths).prodMk
    (((measurable_word m).comp (measurable_symbolCoding hq)).comp measurable_fst)

private theorem quantizedWordGrouping (Y : ProcessLaw Circle) (ν : ProbabilityMeasure Circle)
    {q : Circle → Circle} (hq : Measurable q) (hfinite : (range q).Finite) (m : ℕ) :
    ∃ Γ : RandomizedGrouping (wordLaw m (representedLaw Y ν)),
      Γ.val = (productRealization Y ν).map (quantizedWordPair q) := by
  let P := productRealization Y ν
  let Γ := P.map (quantizedWordPair (m := m) q)
  have hm := measurable_quantizedWordPair (m := m) hq
  refine ⟨⟨Γ, ?_, ?_⟩, rfl⟩
  · change (P.map (quantizedWordPair (m := m) q)).map Prod.fst =
      (P.map multiplyPaths).map (word m)
    rw [probabilityMap_comp P hm measurable_fst,
      probabilityMap_comp P measurable_multiplyPaths (measurable_word m)]
    rfl
  · let s : Set (CircleWord m) := Set.pi univ (fun _ => range q)
    have hs : s.Finite := Set.Finite.pi (fun _ => hfinite)
    refine ⟨s, hs, ?_⟩
    unfold Γ
    rw [probabilityMap_comp P hm measurable_snd,
      ProbabilityMeasure.map_apply' _ (measurable_snd.comp hm).aemeasurable hs.measurableSet]
    have he : (Prod.snd ∘ quantizedWordPair (m := m) q) ⁻¹' s = univ := by
      ext p
      simp [s, quantizedWordPair, ProcessSpec.word, EntropySpec.symbolCoding]
    rw [he, measure_univ]

private theorem pooledResidual_quantized (Y : ProcessLaw Circle) (ν : ProbabilityMeasure Circle)
    (hY : Stationary Y) {q : Circle → Circle} (hq : Measurable q) (m : ℕ) [NeZero m] :
    pooledResidual ((productRealization Y ν).map (quantizedWordPair (m := m) q)) =
      (productRealization Y ν).map (residualAt q 0) := by
  apply Subtype.ext
  ext s hs
  erw [pooledResidual_apply _ hs]
  have hm := measurable_quantizedWordPair (m := m) hq
  have hterm (i : Fin m) :
      ((productRealization Y ν).map (quantizedWordPair (m := m) q) : Measure _)
          ((fun p : CircleWord m × CircleWord m => p.1 i * (p.2 i)⁻¹) ⁻¹' s) =
        ((productRealization Y ν).map (residualAt q 0) : Measure Circle) s := by
    have hi : Measurable (fun p : CircleWord m × CircleWord m => p.1 i * (p.2 i)⁻¹) :=
      ((measurable_pi_apply i).comp measurable_fst).mul
        ((measurable_pi_apply i).comp measurable_snd).inv
    rw [← ProbabilityMeasure.map_apply' _ hi.aemeasurable hs,
      probabilityMap_comp _ hm hi]
    exact congrArg (fun μ : ProbabilityMeasure Circle => (μ : Measure Circle) s)
      (wordResidual_stationary hY hq i)
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_comm (m : ℝ≥0∞), mul_assoc,
    ENNReal.mul_inv_cancel (by exact_mod_cast NeZero.ne m) (by simp), mul_one]
  rfl

open OrdinaryV89.ApEntropyDefsSpec in
private theorem finiteLetterEmbedding {Ω A B : Type*} [MeasurableSpace Ω] [Finite A]
    (μ : Measure Ω) (f : Ω → A) (e : A ↪ B) :
    letterEntropyReal μ (e ∘ f) = letterEntropyReal μ f := by
  classical
  let := Fintype.ofFinite A
  have h (a : A) : (e ∘ f) ⁻¹' {e a} = f ⁻¹' {a} := by ext x; simp [e.injective.eq_iff]
  unfold letterEntropyReal letterEntropy entropy letterLaw
  congr 1
  rw [tsum_eq_sum (s := Finset.univ.map e)]
  · rw [Finset.sum_map, tsum_fintype]
    exact Finset.sum_congr rfl fun a _ => by rw [h a]
  · intro b hb
    have he : (e ∘ f) ⁻¹' {b} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hb (Finset.mem_map.mpr ⟨f x, Finset.mem_univ _, hx⟩)
    simp [he]

private theorem quantizedClassEntropy_tendsto (Y : ProcessLaw Circle)
    (ν : ProbabilityMeasure Circle) (hY : Stationary Y) (hzero : processEntropy Y = 0)
    {q : Circle → Circle} (hq : Measurable q) (hfinite : (range q).Finite) :
    Tendsto (fun m : ℕ =>
      groupingClassEntropy ((productRealization Y ν).map (quantizedWordPair (m := m) q)) /
        (m : ℝ)) atTop (𝓝 0) := by
  let A := range q
  let : Finite A := hfinite
  let Q : Circle → A := fun z => ⟨q z, mem_range_self z⟩
  have hQ : Measurable Q := hq.subtype_mk
  let μ := Y.map (symbolCoding Q)
  have hμ : Stationary μ := stationary_symbolCoding hY hQ
  have hle : EntropySpec.processEntropy μ ≤ EntropySpec.processEntropy Y := by
    unfold EntropySpec.processEntropy
    refine iSup_le fun b => iSup_le fun T => ?_
    have he : μ.map (symbolCoding T.val) = Y.map (symbolCoding (T.val ∘ Q)) :=
      probabilityMap_comp Y (measurable_symbolCoding hQ) (measurable_symbolCoding T.property)
    rw [he]
    exact le_iSup_of_le b (le_iSup
      (fun R : {R : Circle → Fin (b : ℕ) // Measurable R} =>
        ENNReal.ofReal (entropyRate (Y.map (symbolCoding R.val))))
      ⟨T.val ∘ Q, T.property.comp hQ⟩)
  have hrate : entropyRate μ = 0 := by
    change EntropySpec.processEntropy Y = 0 at hzero
    rw [processEntropyFinite μ, hzero] at hle
    refine le_antisymm (ENNReal.ofReal_eq_zero.mp (le_antisymm hle bot_le)) ?_
    change 0 ≤ EntropySpec.entropyRate μ
    exact le_ciInf fun n => div_nonneg
      (div_nonneg ENNReal.toReal_nonneg (Real.log_nonneg (by norm_num))) (Nat.cast_nonneg _)
  have hm (m : ℕ) :
      groupingClassEntropy ((productRealization Y ν).map (quantizedWordPair (m := m) q)) =
        letterEntropyBits (μ : Measure (Path A)) (word m) := by
    let P := productRealization Y ν
    let f := quantizedWordPair (m := m) q
    let B : PhasePaths → (Fin m → A) := fun p => word m (symbolCoding Q p.1)
    let e : (Fin m → A) ↪ CircleWord m :=
      ⟨fun v i => (v i).val, fun _ _ h => funext fun i => Subtype.ext (congrFun h i)⟩
    have hP : MeasurePreserving (symbolCoding Q ∘ Prod.fst) (P : Measure PhasePaths)
        (μ : Measure (Path A)) :=
      (show MeasurePreserving (symbolCoding Q) (Y : Measure (Path Circle))
        (μ : Measure (Path A)) from ⟨measurable_symbolCoding hQ, rfl⟩).comp
          measurePreserving_fst
    change OrdinaryV89.ApEntropyDefsSpec.letterEntropyReal (P.map f : Measure (CircleWord m × CircleWord m)) Prod.snd /
      Real.log 2 = _
    have hlaw : OrdinaryV89.ApEntropyDefsSpec.letterLaw (P.map f : Measure (CircleWord m × CircleWord m)) Prod.snd =
        OrdinaryV89.ApEntropyDefsSpec.letterLaw (P : Measure PhasePaths) (e ∘ B) := by
      funext w
      unfold OrdinaryV89.ApEntropyDefsSpec.letterLaw
      rw [ProbabilityMeasure.map_apply' P (measurable_quantizedWordPair hq).aemeasurable
        (measurable_snd (measurableSet_singleton w))]
      rfl
    rw [OrdinaryV89.ApEntropyDefsSpec.letterEntropyReal,
      OrdinaryV89.ApEntropyDefsSpec.letterEntropy, hlaw]
    change OrdinaryV89.ApEntropyDefsSpec.letterEntropyReal (P : Measure PhasePaths) (e ∘ B) /
      Real.log 2 = _
    rw [finiteLetterEmbedding]
    have he := letterEntropy_map hP (measurable_word (E := A) m)
    exact he
  simpa only [hm, hrate] using entropyRateTendsto μ hμ

private theorem residualLaw_tendsto (Y : ProcessLaw Circle) (ν : ProbabilityMeasure Circle)
    {q : ℕ → Circle → Circle} (hq : ∀ k, Measurable (q k))
    (hlim : ∀ z, Tendsto (fun k => q k z) atTop (𝓝 z)) :
    Tendsto (fun k => (productRealization Y ν).map (residualAt (q k) 0)) atTop (𝓝 ν) := by
  let P := productRealization Y ν
  let g : PhasePaths → Circle := fun p => p.2 0
  have hg : Measurable g := (measurable_pi_apply 0).comp measurable_snd
  have hmap : P.map g = ν := by
    calc
      P.map g = (P.map Prod.snd).map (fun x => x 0) :=
        (probabilityMap_comp P measurable_snd (measurable_pi_apply 0)).symm
      _ = ν := by
        rw [show P.map Prod.snd = iid ν from
          Subtype.ext <| (measurePreserving_snd (μ := (Y : Measure (Path Circle)))
            (ν := (iid ν : Measure (Path Circle)))).map_eq]
        exact marginal_iid ν 0
  suffices h : Tendsto (fun k => P.map (residualAt (q k) 0)) atTop (𝓝 (P.map g)) from
    by simpa only [hmap] using h
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have hleft (k : ℕ) :
      (∫ z, f z ∂(P.map (residualAt (q k) 0) : Measure Circle)) =
        ∫ p, f (residualAt (q k) 0 p) ∂(P : Measure PhasePaths) :=
    integral_map (measurable_residualAt (hq k) 0).aemeasurable f.continuous.aestronglyMeasurable
  have hright : (∫ z, f z ∂(P.map g : Measure Circle)) =
      ∫ p, f (g p) ∂(P : Measure PhasePaths) :=
    integral_map hg.aemeasurable f.continuous.aestronglyMeasurable
  change Tendsto (fun k => ∫ z, f z
    ∂(P.map (residualAt (q k) 0) : Measure Circle)) atTop
    (𝓝 (∫ z, f z ∂(P.map g : Measure Circle)))
  rw [hright]
  simp_rw [hleft]
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
  · exact fun k => (f.continuous.measurable.comp (measurable_residualAt (hq k) 0)).aestronglyMeasurable
  · exact integrable_const _
  · exact fun k => ae_of_all _ fun p => f.norm_coe_le_norm (residualAt (q k) 0 p)
  · refine ae_of_all _ fun p => f.continuous.continuousAt.tendsto.comp ?_
    have ht := (tendsto_const_nhds (x := p.1 0 * p.2 0)).mul (hlim (p.1 0)).inv
    simpa [residualAt, g, mul_assoc, mul_left_comm] using ht

/-- A represented process has vanishing normalized grouping gap, conditional
on the multiplication form of zero-entropy arc-rate modulation. -/
theorem structureGapLimit_conditional
    (modulation : ArcModulationSpec.arcEntropyRateModulationMulStatement) :
    StructureGapSpec.structureGapLimitStatement := by
  intro α coefficient hα hcoeff X Y ν hrepr
  have hX := IsNoiseRepresentation.stationary hrepr
  obtain ⟨hY, hzero, rfl⟩ := hrepr
  let X := representedLaw Y ν
  have hrate : ArcSpec.arcEntropyRate α X = ArcSpec.arcEntropy α ν := representedArcRate modulation hα hY hzero
  have hj := (arcBlockEntropy_limit α hα X hX).comp tendsto_PNat_val_atTop_atTop
  rw [hrate] at hj
  choose q hq hfine hdist using fun k : ℕ =>
    measurableFiniteApproximation (1 / ((k : ℝ) + 1)) (by positivity)
  have hq_lim (z : Circle) : Tendsto (fun k => q k z) atTop (𝓝 z) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    exact ((tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hε)).mono
      fun k hk => (hdist k z).trans hk
  have hf := (continuous_arc_entropy α hα).continuousAt.tendsto.comp
    (residualLaw_tendsto Y ν hq hq_lim)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨k, hk⟩ := (hf.eventually_lt_const (show arcEntropy α ν < arcEntropy α ν + ε / 2 by
    linarith)).exists
  let f := arcEntropy α ((productRealization Y ν).map (residualAt (q k) 0))
  have hf' : f < arcEntropy α ν + ε / 2 := hk
  have hc := (quantizedClassEntropy_tendsto Y ν hY hzero (hq k) (hfine k)).comp
    tendsto_PNat_val_atTop_atTop
  have ht := ((tendsto_const_nhds (x := coefficient)).mul hc).add
    (tendsto_const_nhds (x := f)) |>.sub hj
  simp only [mul_zero, zero_add, Function.comp_def] at ht
  filter_upwards [ht.eventually_lt_const (show f - arcEntropy α ν < ε by linarith)] with m hm
  let : NeZero (m : ℕ) := ⟨m.ne_zero⟩
  let W := ProcessSpec.wordLaw (m : ℕ) X
  obtain ⟨Γ, hΓ⟩ := quantizedWordGrouping Y ν (hq k) (hfine k) (m : ℕ)
  have hbdd : BddBelow (range fun Γ : RandomizedGrouping W => groupingCost α coefficient Γ.val) :=
    ⟨0, by rintro _ ⟨Γ, rfl⟩; exact groupingCost_nonneg (by linarith) Γ.val⟩
  have hu : groupingInfimum α coefficient W ≤ groupingCost α coefficient Γ.val := by
    change GroupingSpec.groupingInfimum α coefficient W ≤ groupingCost α coefficient Γ.val
    rw [← randomizedGroupingInfimum_eq α coefficient hα hcoeff W]
    exact ciInf_le hbdd Γ
  have hp : (0 : ℝ) < (m : ℕ) := by exact_mod_cast m.pos
  have hb : groupingGap α coefficient W / (m : ℝ) ≤
      (groupingCost α coefficient Γ.val - arcWordEntropy α W) / (m : ℝ) :=
    div_le_div_of_nonneg_right (sub_le_sub_right hu _) hp.le
  have hn := (groupingGapBounds α coefficient hα hcoeff W).1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hn hp.le)]
  apply lt_of_le_of_lt hb
  change (coefficient * groupingClassEntropy Γ.val +
    (m : ℝ) * arcEntropy α (pooledResidual Γ.val) - arcWordEntropy α W) / (m : ℝ) < ε
  rw [hΓ, pooledResidual_quantized Y ν hY (hq k) (m : ℕ)]
  change (coefficient * groupingClassEntropy _ + (m : ℝ) * f - arcBlockEntropy α X m) /
      (m : ℝ) < ε
  rw [sub_div, add_div, mul_div_assoc, mul_div_cancel_left₀ _ hp.ne']
  exact hm

end

end ShiftLimits

theorem _root_.«ShiftLimits».«structureGapLimit» : _root_.«ShiftLimits».«StructureGapSpec».«structureGapLimitStatement» :=
  @_root_.«ShiftLimits».«structureGapLimit_conditional» (@_root_.«ShiftLimits».«arcEntropyRateModulationMul»)
