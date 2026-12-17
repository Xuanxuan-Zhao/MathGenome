import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Extract
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ShiftLaw
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ShiftLaws
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.DiracProba
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped Topology ENNReal BigOperators

namespace ArithmeticShiftLaws.Extract

open ExtractSpec (TightLaws Zhat Marked Expanded)
open ShiftLimits.ProcessSpec (empiricalLaw shiftedRow shift finiteProjection finiteMarginal
  marginal uniformPrefix)

noncomputable section

open private integral_boundary_bound from
  MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PrefixLimits

abbrev expandMarks := @ExtractSpec.expandMarks
abbrev collapseMarks := @ExtractSpec.collapseMarks

theorem compactClosureIffTight : ExtractSpec.compactClosureIffTightStatement := by
  intro E _ _ _ _ laws
  let := upgradeIsCompletelyMetrizable E
  exact ⟨isTightMeasureSet_of_isCompact_closure, isCompact_closure_of_isTightMeasureSet⟩

private theorem compactRangeIffTight {E : Type*} [TopologicalSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E] (laws : ℕ → ProbabilityMeasure E) :
    IsCompact (closure (range laws)) ↔ TightLaws laws := by
  have hset : range (fun j => (laws j : Measure E)) =
      {((μ : ProbabilityMeasure E) : Measure E) | μ ∈ range laws} := by
    ext m
    simp only [mem_range, mem_ofPred_eq]
    exact ⟨fun ⟨j, hj⟩ => ⟨laws j, mem_range_self j, hj⟩,
      fun ⟨_, ⟨j, hj⟩, hm⟩ => ⟨j, hj ▸ hm⟩⟩
  change IsCompact (closure (range laws)) ↔ IsTightMeasureSet _
  rw [hset]
  exact compactClosureIffTight (range laws)

theorem weakLimitTight : ExtractSpec.weakLimitTightStatement := by
  intro E _ _ _ _ laws μ h
  exact (compactRangeIffTight laws).mp
    (h.isCompact_insert_range.closure_of_subset (subset_insert _ _))

theorem probabilitySubsequence : ExtractSpec.probabilitySubsequenceStatement := by
  intro E _ _ _ _ laws ht
  obtain ⟨μ, _, φ, hφ, hμ⟩ := ((compactRangeIffTight laws).mpr ht).tendsto_subseq
    (fun j => subset_closure (mem_range_self j))
  exact ⟨φ, μ, hφ, hμ⟩

theorem preserveMarginal : ExtractSpec.preserveMarginalStatement := by
  intro A E _ _ _ _ _ _ _ laws μ ν f φ hf hφ hν hμ
  exact tendsto_nhds_unique
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ hf)
    (hν.comp hφ.tendsto_atTop)

theorem finiteWindowTests : ExtractSpec.finiteWindowTestsStatement := by
  intro E _ _ _ _ d rows N μ
  exact ComplexShiftLimits.ShiftLaws.finiteWindowTests
    (fun j => CoreSpec.signedExtension d (rows j)) N μ

theorem stationaryLimit : ExtractSpec.stationaryLimitStatement := by
  intro E _ _ _ _ d rows N μ h
  obtain ⟨φ, _, hφ⟩ := h
  exact ComplexShiftLimits.ShiftLaws.stationary
    (fun j => CoreSpec.signedExtension d (rows (φ j))) (N ∘ φ) μ hφ

theorem defaultIndependent : ExtractSpec.defaultIndependentStatement := by
  intro E _ _ _ _ d d' rows N μ
  have h (φ : ℕ → ℕ) := ComplexShiftLimits.ShiftLaws.nonpositiveConvention
    (fun j => CoreSpec.signedExtension d (rows (φ j)))
    (fun j => CoreSpec.signedExtension d' (rows (φ j))) (N ∘ φ) μ
    (fun j z hz => by simp [CoreSpec.signedExtension, hz])
  exact ⟨fun ⟨φ, hφ, ht⟩ => ⟨φ, hφ, (h φ).mp ht⟩,
    fun ⟨φ, hφ, ht⟩ => ⟨φ, hφ, (h φ).mpr ht⟩⟩

theorem shiftEndpointBound : ExtractSpec.shiftEndpointBoundStatement :=
  ComplexShiftLimits.ShiftLaws.shiftTestBound

theorem windowBoundaryBound : ExtractSpec.windowBoundaryBoundStatement := by
  intro E _ _ _ _ a b N H g h
  exact integral_boundary_bound a b N H h g

private theorem map_map {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (μ : ProbabilityMeasure A) {f : A → B} {g : B → C}
    (hf : Measurable f) (hg : Measurable g) :
    (μ.map f).map g = μ.map (g ∘ f) := by
  apply Subtype.ext
  change ((μ.map f).map g : Measure C) = (μ.map (g ∘ f) : Measure C)
  simp only [ProbabilityMeasure.toMeasure_map, Measure.map_map hg hf]

private theorem marginal_empirical {E : Type*} [MeasurableSpace E]
    (a : Path E) (N : ℕ+) (h : ℤ) :
    marginal h (empiricalLaw a N) = (uniformPrefix N).map (fun n => a ((n : ℤ) + h)) :=
  map_map _ (measurable_of_countable _) (measurable_pi_apply h)

private theorem prefix_map_apply {E : Type*} [MeasurableSpace E] (N : ℕ+)
    (f : ℕ → E) {s : Set E} (hs : MeasurableSet s) :
    ((uniformPrefix N).map f : Measure E) s = uniformOn (Icc 1 (N : ℕ)) (f ⁻¹' s) := by
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (measurable_of_countable _) hs]
  rfl

private theorem ordinary_center {E : Type*} [MeasurableSpace E] (d : E) (x : ℕ → E)
    (N : ℕ+) {s : Set E} (hs : MeasurableSet s) :
    (marginal 0 (ordinaryEmpiricalLaw d x N) : Measure E) s =
      (uniformPrefix N : Measure ℕ) (x ⁻¹' s) := by
  rw [ordinaryEmpiricalLaw, ShiftLawSpec.ordinaryEmpiricalLaw, marginal_empirical,
    prefix_map_apply N _ hs]
  change uniformOn (Icc 1 (N : ℕ)) _ = uniformOn (Icc 1 (N : ℕ)) _
  rw [← uniformOn_inter_self (finite_Icc _ _) (t := x ⁻¹' s),
    ← uniformOn_inter_self (finite_Icc _ _)
      (t := (fun n : ℕ => CoreSpec.signedExtension d x ((n : ℤ) + (0 : ℤ))) ⁻¹' s)]
  congr 1
  ext n
  simp only [mem_inter_iff, mem_Icc, mem_preimage, add_zero]
  refine and_congr_right fun hn => ?_
  have hp : 0 < n := by omega
  simp [CoreSpec.signedExtension, hp]

theorem tightNormTails : ExtractSpec.tightNormTailsStatement := by
  intro E _ _ _ _ _ N d rows hN
  let laws := fun j => marginal 0 (ordinaryEmpiricalLaw d (rows j) (N j))
  change PhaseClassSpec.IsTight _ _ rows ↔ IsTightMeasureSet (range fun j => (laws j : Measure E))
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  have hball (K : ℝ) (j : ℕ) :
      (laws j : Measure E) (Metric.closedBall 0 K)ᶜ =
        (uniformPrefix (N j) : Measure ℕ) {n | K < ‖rows j n‖} := by
    rw [ordinary_center d _ _ Metric.isClosed_closedBall.measurableSet.compl]
    congr 1
    ext n
    simp [Metric.mem_closedBall, dist_zero_right]
  constructor
  · intro ht ε hε
    obtain ⟨δ, _, hδ, hδε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
    obtain ⟨K, hK⟩ := ht δ (by simpa using hδ)
    refine ⟨_, isCompact_closedBall 0 K, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact (hball K j).trans_le ((hK j).le.trans hδε.le)
  · intro ht ε hε
    obtain ⟨K, hc, hK⟩ := ht (ENNReal.ofReal (ε / 2)) (by positivity)
    obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall (0 : E)
    refine ⟨R, fun j => ?_⟩
    change (uniformPrefix (N j) : Measure ℕ) _ < _
    rw [← hball]
    exact ((measure_mono (compl_subset_compl.mpr hR)).trans (hK _ (mem_range_self j))).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (by linarith))

theorem tightCountableProduct : ExtractSpec.tightCountableProductStatement := by
  intro ι _ E _ _ _ _ laws ht
  classical
  let := Encodable.ofCountable ι
  rw [TightLaws, isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  let δ (i : ι) := (ε / 2) * (2⁻¹ : ℝ≥0∞) ^ Encodable.encode i
  have δ_pos (i) : 0 < δ i := by
    dsimp [δ]
    exact ENNReal.mul_pos (by simpa using hε.ne') (pow_ne_zero _ (by norm_num))
  have hex i := (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp (ht i)) (δ i) (δ_pos i)
  choose K hK hmass using hex
  refine ⟨pi univ K, isCompact_univ_pi hK, ?_⟩
  rintro _ ⟨j, rfl⟩
  have heq : (pi univ K)ᶜ = ⋃ i, (fun x : ∀ i, E i => x i) ⁻¹' (K i)ᶜ := by
    ext x
    simp
  rw [heq]
  calc
    _ ≤ ∑' i, (laws j : Measure (∀ i, E i)) ((fun x => x i) ⁻¹' (K i)ᶜ) :=
      measure_iUnion_le _
    _ ≤ ∑' i, δ i := by
      apply ENNReal.tsum_le_tsum
      intro i
      rw [← Measure.map_apply (measurable_pi_apply i) (hK i).isClosed.measurableSet.compl]
      exact hmass i _ (mem_range_self j)
    _ ≤ ε := by
      simp only [δ, ENNReal.tsum_mul_left]
      calc
        _ ≤ (ε / 2) * 2 := by gcongr; exact ENNReal.tsum_geometric_two_encode_le_two
        _ = ε := ENNReal.div_mul_cancel (by norm_num) (by norm_num)

private theorem translateMassBound {E : Type*} [MeasurableSpace E]
    (a : Path E) (N : ℕ+) (h : ℤ) {S : Set E} (hS : MeasurableSet S) :
    ‖(marginal h (empiricalLaw a N) : Measure E).real S -
      (marginal 0 (empiricalLaw a N) : Measure E).real S‖ ≤
        (2 * (h.natAbs : ℝ)) / (N : ℕ) := by
  let f (z : ℤ) : ℝ := S.indicator (fun _ => 1) (a z)
  have hf z : ‖f z‖ ≤ 1 := by
    by_cases hz : a z ∈ S <;> simp [f, hz]
  have hm (k : ℤ) :
      (marginal k (empiricalLaw a N) : Measure E).real S =
        ∫ n : ℕ, f ((n : ℤ) + k) ∂(uniformPrefix N : Measure ℕ) := by
    rw [marginal_empirical, ← integral_indicator_one hS, ProbabilityMeasure.toMeasure_map,
      integral_map (measurable_of_countable _).aemeasurable
        (measurable_one.indicator hS).aestronglyMeasurable]
    rfl
  rw [hm, hm]
  simpa using ShiftLimits.uniformPrefix_translation_bound N h f 1 hf

theorem tightTranslate : ExtractSpec.tightTranslateStatement := by
  intro E _ _ _ _ N rows hN ht h
  classical
  rw [TightLaws, isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at ht ⊢
  intro ε hε
  obtain ⟨δ, _, hδ, hδε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  have hδ' : 0 < δ := by simpa using hδ
  obtain ⟨K, hK, hmass⟩ := ht (ENNReal.ofReal (δ / 2)) (by positivity)
  have hlim : Tendsto (fun j => (2 * (h.natAbs : ℝ)) / (N j : ℕ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat _).comp hN
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (hlim.eventually_lt_const (show 0 < δ / 2 by positivity))
  let B : Set E :=
    range (fun x : Σ j : Fin J, Fin ((N j : ℕ) + 1) => rows x.1 ((x.2.val : ℤ) + h))
  have hB : IsCompact B := (finite_range _).isCompact
  refine ⟨K ∪ B, hK.union hB, ?_⟩
  rintro _ ⟨j, rfl⟩
  by_cases hj : J ≤ j
  · set m := (marginal h (empiricalLaw (rows j) (N j)) : Measure E)
    set m₀ := (marginal 0 (empiricalLaw (rows j) (N j)) : Measure E)
    have h₀ : m₀.real Kᶜ ≤ δ / 2 := by
      rw [measureReal_def, ← ENNReal.toReal_ofReal (show 0 ≤ δ / 2 by positivity)]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hmass _ (mem_range_self j))
    have hdiff := translateMassBound (rows j) (N j) h hK.isClosed.measurableSet.compl
    have hle : m.real Kᶜ ≤ δ := by
      rw [Real.norm_eq_abs] at hdiff
      linarith [le_abs_self (m.real Kᶜ - m₀.real Kᶜ), hJ j hj]
    have : m Kᶜ ≤ ENNReal.ofReal δ := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top m Kᶜ)]
      exact ENNReal.ofReal_le_ofReal hle
    exact (measure_mono (compl_subset_compl.mpr subset_union_left)).trans (this.trans hδε.le)
  · simp only [marginal_empirical]
    rw [prefix_map_apply _ _ (hK.union hB).isClosed.measurableSet.compl]
    have hz : uniformOn (Icc 1 (N j : ℕ))
        ((fun n : ℕ => rows j ((n : ℤ) + h)) ⁻¹' (K ∪ B)ᶜ) = 0 := by
      apply (uniformOn_eq_zero_iff (finite_Icc _ _)).2
      apply eq_empty_iff_forall_notMem.mpr
      rintro n ⟨hn, hnot⟩
      apply hnot
      exact Or.inr ⟨⟨⟨j, by omega⟩, ⟨n, Nat.lt_succ_of_le hn.2⟩⟩, rfl⟩
    exact hz.trans_le zero_le

private theorem joint_site {ι : Type*} {E : ι → Type*} [∀ i, MeasurableSpace (E i)]
    (d : ∀ i, E i) (rows : ∀ i, ℕ → E i) (N : ℕ+) (h : ℤ) (i : ι) :
    (marginal h (jointEmpiricalLaw d rows N)).map (fun x => x i) =
      marginal h (ordinaryEmpiricalLaw (d i) (rows i) N) := by
  simp only [jointEmpiricalLaw, ShiftLawSpec.jointEmpiricalLaw, ordinaryEmpiricalLaw,
    ShiftLawSpec.ordinaryEmpiricalLaw, marginal_empirical]
  rw [map_map _ (measurable_of_countable _) (measurable_pi_apply i)]
  congr 1
  funext n
  simp only [Function.comp_apply, CoreSpec.signedExtension]
  split <;> rfl

theorem ordinaryExtraction : ExtractSpec.ordinaryExtractionStatement := by
  intro E _ _ _ _ N d rows hN ht
  let laws j := ordinaryEmpiricalLaw d (rows j) (N j)
  have hsite (h : ℤ) : TightLaws (fun j => marginal h (laws j)) :=
    tightTranslate N (fun j => CoreSpec.signedExtension d (rows j)) hN ht h
  have htight : TightLaws laws := tightCountableProduct laws hsite
  obtain ⟨φ, μ, hφ, hlim⟩ := probabilitySubsequence laws htight
  exact ⟨htight, μ, φ, hφ, hN.comp hφ.tendsto_atTop, hlim⟩

theorem jointExtraction : ExtractSpec.jointExtractionStatement := by
  intro ι _ E _ _ _ _ N d rows hN ht
  let laws j := jointEmpiricalLaw d (rows j) (N j)
  have hsite (h : ℤ) : TightLaws (fun j => marginal h (laws j)) := by
    apply tightCountableProduct
    intro i
    simp only [laws, joint_site]
    exact tightTranslate N (fun j => CoreSpec.signedExtension (d i) (rows j i)) hN (ht i) h
  have htight : TightLaws laws := tightCountableProduct laws hsite
  obtain ⟨φ, μ, hφ, hlim⟩ := probabilitySubsequence laws htight
  exact ⟨htight, μ, φ, hφ, hN.comp hφ.tendsto_atTop, hlim⟩


private def expandWithSlope {E : Type*} (x : Marked E × ℝ) : Expanded E :=
  fun h => (ResidueSpecs.translateValue h x.1.1, x.1.2.1 + (h : ℝ) * x.2, x.1.2.2 h)

private theorem continuous_expandWithSlope {E : Type*} [TopologicalSpace E] :
    Continuous (expandWithSlope (E := E)) := by
  apply continuous_pi
  intro h
  exact (continuous_fst.fst.add continuous_const).prodMk
    (((continuous_fst.snd.fst).add (continuous_const.mul continuous_snd)).prodMk
      ((continuous_apply h).comp continuous_fst.snd.snd))

private theorem continuous_expandMarks {E : Type*} [TopologicalSpace E] :
    Continuous (expandMarks (E := E)) := by
  apply continuous_pi
  intro h
  exact (continuous_fst.add continuous_const).prodMk
    (continuous_snd.fst.prodMk ((continuous_apply h).comp continuous_snd.snd))

private theorem continuous_collapseMarks {E : Type*} [TopologicalSpace E] :
    Continuous (collapseMarks (E := E)) :=
  (continuous_apply 0).fst.prodMk
    ((continuous_apply 0).snd.fst.prodMk (continuous_pi fun h => (continuous_apply h).snd.snd))

private theorem map_prod_dirac {A : Type*} [MeasurableSpace A]
    (μ : ProbabilityMeasure A) (c : ℝ) :
    μ.prod (diracProba c) = μ.map (fun x => (x, c)) := by
  apply Subtype.ext
  change (μ : Measure A).prod (Measure.dirac c) = (μ.map (fun x => (x, c)) : Measure (A × ℝ))
  rw [ProbabilityMeasure.toMeasure_map, Measure.prod_dirac]

private theorem markedExpansionAlong {E : Type*} [TopologicalSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E] (d : E) (rows : ℕ → ℕ → E) (N : ℕ → ℕ+)
    (μ : MarkedLaw E) (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (hμ : Tendsto (fun j => markedEmpiricalLaw d (rows j) (N j)) atTop (𝓝 μ)) :
    Tendsto (fun j => expandedMarkedEmpiricalLaw d (rows j) (N j)) atTop
      (𝓝 (μ.map expandMarks)) := by
  let c (j : ℕ) := (((N j : ℕ) : ℝ))⁻¹
  have hc : Tendsto c atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)
  have hprod := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
    (hμ.prodMk_nhds (continuous_diracProba.continuousAt.tendsto.comp hc))
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hprod
    (continuous_expandWithSlope (E := E))
  have hzero : ((μ.prod (diracProba (0 : ℝ))).map expandWithSlope) = μ.map expandMarks := by
    rw [map_prod_dirac, map_map _ (show Measurable (fun x : Marked E => (x, (0 : ℝ))) from
      measurable_id.prodMk measurable_const) continuous_expandWithSlope.measurable]
    congr 1
    funext x h
    simp [expandWithSlope, ExtractSpec.expandMarks]
  rw [hzero] at hmap
  refine hmap.congr fun j => ?_
  dsimp only [Function.comp_apply]
  rw [map_prod_dirac, map_map _ (show Measurable (fun x : Marked E => (x, c j)) from
    measurable_id.prodMk measurable_const) continuous_expandWithSlope.measurable]
  change (((uniformPrefix (N j)).map _).map _) = (uniformPrefix (N j)).map _
  have hm : Measurable (expandWithSlope ∘ fun x : Marked E => (x, c j)) :=
    continuous_expandWithSlope.measurable.comp (measurable_id.prodMk measurable_const)
  rw [map_map _ (measurable_of_countable _) hm]
  congr 1
  funext n h
  simp only [Function.comp_apply, expandWithSlope, shiftedRow, ResidueSpecs.translateValue,
    ResidueSpecs.diagonalValue, Int.cast_add, Int.cast_natCast, c]
  simp [div_eq_mul_inv, add_mul]

private theorem empiricalCollapse {E : Type*} [TopologicalSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E] (d : E) (x : ℕ → E) (N : ℕ+) :
    (expandedMarkedEmpiricalLaw d x N).map collapseMarks = markedEmpiricalLaw d x N := by
  change ((uniformPrefix N).map _).map collapseMarks = (uniformPrefix N).map _
  rw [map_map _ (measurable_of_countable _) continuous_collapseMarks.measurable]
  congr 1

theorem markedExpansion : ExtractSpec.markedExpansionStatement := by
  intro E _ _ _ _ d rows N μ h
  obtain ⟨φ, hφ, hN, hμ⟩ := h
  exact ⟨φ, hφ, hN, markedExpansionAlong d (rows ∘ φ) (N ∘ φ) μ hN hμ⟩

theorem expandedCollapse : ExtractSpec.expandedCollapseStatement := by
  intro E _ _ _ _ d rows N μ h
  obtain ⟨φ, hφ, hN, hμ⟩ := h
  have hν := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    hμ (continuous_collapseMarks (E := E))
  simp only [Function.comp_apply, empiricalCollapse] at hν
  have hback := markedExpansionAlong d (rows ∘ φ) (N ∘ φ) (μ.map collapseMarks) hN hν
  have heq : (μ.map collapseMarks).map expandMarks = μ := tendsto_nhds_unique hback hμ
  have hstat : Stationary μ := ComplexShiftLimits.ShiftLaws.stationary
    (fun j z => (ResidueSpecs.diagonalValue z, (z : ℝ) / (N (φ j) : ℕ),
      CoreSpec.signedExtension d (rows (φ j)) z)) (N ∘ φ) μ ⟨hN, hμ⟩
  refine ⟨⟨φ, hφ, hN, hν⟩, heq, hstat, ?_⟩
  rw [← heq, ProbabilityMeasure.toMeasure_map]
  have hp : MeasurableSet {x : Expanded E | ∀ h : ℤ,
      (x h).1 = ResidueSpecs.translateValue h (x 0).1 ∧ (x h).2.1 = (x 0).2.1} := by
    let A (h : ℤ) := {x : Expanded E | (x h).1 = ResidueSpecs.translateValue h (x 0).1 ∧
      (x h).2.1 = (x 0).2.1}
    have he : {x : Expanded E | ∀ h : ℤ,
        (x h).1 = ResidueSpecs.translateValue h (x 0).1 ∧ (x h).2.1 = (x 0).2.1} = ⋂ h, A h := by
      ext x
      simp [A]
    rw [he]
    exact MeasurableSet.iInter fun h =>
      (isClosed_eq (continuous_apply h).fst
        ((continuous_apply 0).fst.add continuous_const)).measurableSet.inter
        (isClosed_eq (continuous_apply h).snd.fst (continuous_apply 0).snd.fst).measurableSet
  apply (ae_map_iff continuous_expandMarks.measurable.aemeasurable hp).mpr
  exact ae_of_all _ fun x h => by
    simp [ExtractSpec.expandMarks, ResidueSpecs.translateValue, ResidueSpecs.diagonalValue]

private theorem markedBaseEmpirical {E : Type*} [MeasurableSpace E] (d : E)
    (x : ℕ → E) (N : ℕ+) :
    (markedEmpiricalLaw d x N).map (fun y => (y.1, y.2.1)) =
      ComplexShiftLimits.ResidueSamplingSpec.residuePositionEmpirical N := by
  exact map_map _ (measurable_of_countable _) (measurable_fst.prodMk measurable_snd.fst)

theorem markedBaseLaw : ExtractSpec.markedBaseLawStatement := by
  intro E _ _ _ _ d rows N μ h
  obtain ⟨φ, _, hN, hμ⟩ := h
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    hμ (continuous_fst.prodMk continuous_snd.fst)
  simp only [Function.comp_apply, markedBaseEmpirical] at hmap
  exact tendsto_nhds_unique hmap (ComplexShiftLimits.ResidueSampling.residuePosition (N ∘ φ) hN)

private theorem tightPair {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [MeasurableSpace A] [MeasurableSpace B] (laws : ℕ → ProbabilityMeasure (A × B))
    (ha : TightLaws (fun j => (laws j).map Prod.fst))
    (hb : TightLaws (fun j => (laws j).map Prod.snd)) : TightLaws laws := by
  apply IsTightMeasureSet.prodMk
  · rw [← range_comp]
    exact ha
  · rw [← range_comp]
    exact hb

private theorem markedExtractionAlong {E : Type*} [TopologicalSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E] (d : E) (rows : ℕ → ℕ → E) (N : ℕ → ℕ+)
    (μ : ProcessLaw E) (h : IsOrdinaryShiftLimitAlong d rows N μ) :
    ∃ ν, IsMarkedShiftLimit d rows N ν ∧ ν.map (fun x => x.2.2) = μ := by
  let M j := markedEmpiricalLaw d (rows j) (N j)
  let e := Homeomorph.prodAssoc Zhat ℝ (Path E)
  have ha := e.symm.continuous
  have hu := e.continuous
  let L j := (M j).map e.symm
  have hb j : (L j).map Prod.fst =
      ComplexShiftLimits.ResidueSamplingSpec.residuePositionEmpirical (N j) := by
    dsimp only [L]
    rw [map_map _ ha.measurable measurable_fst]
    exact markedBaseEmpirical d (rows j) (N j)
  have hp j : (L j).map Prod.snd = ordinaryEmpiricalLaw d (rows j) (N j) := by
    dsimp only [L]
    rw [map_map _ ha.measurable measurable_snd]
    exact ComplexShiftLimits.markedMarginal (CoreSpec.signedExtension d (rows j)) (N j)
  have ht : TightLaws L := tightPair L
    (by simpa only [hb] using weakLimitTight _ _ (ComplexShiftLimits.ResidueSampling.residuePosition N h.1))
    (by simpa only [hp] using weakLimitTight _ _ h.2)
  obtain ⟨φ, ν, hφ, hν⟩ := probabilitySubsequence L ht
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hν hu
  have he j : (L j).map e = M j := by
    dsimp only [L]
    rw [map_map _ ha.measurable hu.measurable]
    apply Subtype.ext
    change (Measure.map (e ∘ e.symm) (M j : Measure (Marked E))) = _
    exact Measure.map_id
  simp only [Function.comp_apply, he] at hmap
  refine ⟨ν.map e, ⟨φ, hφ, h.1.comp hφ.tendsto_atTop, hmap⟩, ?_⟩
  rw [map_map _ hu.measurable measurable_snd.snd]
  change ν.map Prod.snd = μ
  exact preserveMarginal L ν μ Prod.snd φ continuous_snd hφ
    (by simpa only [hp] using h.2) hν


theorem markedExtraction : ExtractSpec.markedExtractionStatement := by
  intro E _ _ _ _ d rows N μ h
  obtain ⟨ψ, hψ, h⟩ := h
  obtain ⟨ν, ⟨φ, hφ, hN, hν⟩, hmarginal⟩ := markedExtractionAlong d (rows ∘ ψ) (N ∘ ψ) μ h
  exact ⟨ν, ⟨ψ ∘ φ, hψ.comp hφ, hN, hν⟩, hmarginal⟩

private theorem collapse_expand {E : Type*} (x : Marked E) :
    collapseMarks (expandMarks x) = x := by
  simp [ExtractSpec.collapseMarks, ExtractSpec.expandMarks, ResidueSpecs.translateValue,
    ResidueSpecs.diagonalValue]

private theorem map_expand_collapse {E : Type*} [TopologicalSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E] (μ : MarkedLaw E) :
    (μ.map expandMarks).map collapseMarks = μ := by
  rw [map_map _ continuous_expandMarks.measurable continuous_collapseMarks.measurable]
  apply Subtype.ext
  change Measure.map (collapseMarks ∘ expandMarks) (μ : Measure (Marked E)) = _
  have hid : collapseMarks ∘ expandMarks = (id : Marked E → Marked E) := funext collapse_expand
  rw [hid]
  exact Measure.map_id

theorem expandedDefaultIndependent : ExtractSpec.expandedDefaultIndependentStatement := by
  intro E _ _ _ _ d d' rows N μ
  have h (φ : ℕ → ℕ) := ComplexShiftLimits.ShiftLaws.nonpositiveConvention
    (fun j z => (ResidueSpecs.diagonalValue z, (z : ℝ) / (N (φ j) : ℕ),
      CoreSpec.signedExtension d (rows (φ j)) z))
    (fun j z => (ResidueSpecs.diagonalValue z, (z : ℝ) / (N (φ j) : ℕ),
      CoreSpec.signedExtension d' (rows (φ j)) z))
    (N ∘ φ) μ (fun j z hz => by simp [CoreSpec.signedExtension, hz])
  exact ⟨fun ⟨φ, hφ, ht⟩ => ⟨φ, hφ, (h φ).mp ht⟩,
    fun ⟨φ, hφ, ht⟩ => ⟨φ, hφ, (h φ).mpr ht⟩⟩

theorem markedDefaultIndependent : ExtractSpec.markedDefaultIndependentStatement := by
  intro E _ _ _ _ d d' rows N μ
  have transfer (a b : E) (h : IsMarkedShiftLimit a rows N μ) :
      IsMarkedShiftLimit b rows N μ := by
    have h' := (expandedDefaultIndependent a b rows N _).mp (markedExpansion a rows N μ h)
    simpa only [map_expand_collapse] using (expandedCollapse b rows N _ h').1
  exact ⟨transfer d d', transfer d' d⟩

theorem markedStationary : ExtractSpec.markedStationaryStatement := by
  intro E _ _ _ _ d rows N μ h
  have h' := markedExpansion d rows N μ h
  have hs := (expandedCollapse d rows N _ h').2.2.1
  have hm := congrArg (fun ν : ProcessLaw (Zhat × ℝ × E) => ν.map collapseMarks) hs
  change ((μ.map expandMarks).map shift).map collapseMarks = _ at hm
  rw [map_expand_collapse, map_map _ ShiftLimits.measurable_shift continuous_collapseMarks.measurable,
    map_map _ continuous_expandMarks.measurable
      (continuous_collapseMarks.measurable.comp ShiftLimits.measurable_shift)] at hm
  exact hm

theorem markedWindowTests : ExtractSpec.markedWindowTestsStatement := by
  intro E _ _ _ _ d rows N μ
  let laws j := markedEmpiricalLaw d (rows j) (N j)
  let e := Homeomorph.prodAssoc Zhat ℝ (Path E)
  have ha := e.symm.continuous
  have hu := e.continuous
  have hh (p : MarkedLaw E) : (p.map e.symm).map e = p := by
    rw [map_map _ ha.measurable hu.measurable]
    apply Subtype.ext
    change Measure.map (e ∘ e.symm) (p : Measure (Marked E)) = _
    exact Measure.map_id
  have eq_conv : Tendsto laws atTop (𝓝 μ) ↔
      Tendsto (fun j => (laws j).map e.symm) atTop (𝓝 (μ.map e.symm)) := by
    refine ⟨fun h => ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h ha, fun h => ?_⟩
    simpa only [hh] using ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h hu
  change Tendsto laws atTop (𝓝 μ) ↔ _
  rw [eq_conv, ComplexShiftLimits.WindowConvergence.weakConverges_markedPath_iff]
  apply forall_congr'
  intro H
  have hp : Continuous (fun x : (Zhat × ℝ) × Path E => (x.1, finiteProjection H x.2)) :=
    continuous_fst.prodMk ((Finset.continuous_restrict H).comp continuous_snd)
  simp only [map_map _ ha.measurable hp.measurable]
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto

end
end ArithmeticShiftLaws.Extract
