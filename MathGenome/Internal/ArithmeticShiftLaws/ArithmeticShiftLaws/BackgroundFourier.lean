import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BackgroundFourier
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.FrequencyCancellation
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.TaylorPaths
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Fourier
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ResidueLimits
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JointTaylor
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.WindowIndependence
import Mathlib.Data.Finsupp.Encodable
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set
open scoped Topology BigOperators ENNReal BoundedContinuousFunction

namespace ArithmeticShiftLaws.BackgroundFourier

open BackgroundFourierSpec
open ComplexShiftLimits.OscillationSpec
open private positivePosition circlePolish expClose exp_sum from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.TaylorPaths
open private progressionIndices_admissible sampledSum_progression sampledIndices
  prefix_integral_restrict baseRectangle_inter baseRectangle_basis uniformAngle_integral
  tendsto_map_of_ae_continuous from
    MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JointTaylor

open private angleExp_map from
  MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.WindowIndependence

noncomputable section

theorem uniformCircle_eq_haar :
    uniformCircle = ShiftLimits.ProcessSpec.circleHaar.toMeasure := angleExp_map

private theorem decodeCoefficients {D : ℕ} (b : ℕ → Fin (D + 1) → ℝ)
    (s : ℝ) (v : Fin (D + 1) → ℝ)
    (hs : Tendsto (fun j => (max 1 ‖b j‖)⁻¹) atTop (𝓝 s))
    (hv : Tendsto (fun j => (max 1 ‖b j‖)⁻¹ • b j) atTop (𝓝 v)) :
    (∃ w, Tendsto b atTop (𝓝 w)) ∨
    (Tendsto (fun j => ‖b j‖) atTop atTop ∧ ∃ w, ‖w‖ = 1 ∧
      Tendsto (fun j => ‖b j‖⁻¹ • b j) atTop (𝓝 w)) := by
  by_cases h : s = 0
  · subst s
    have hs' : Tendsto (fun j => (max 1 ‖b j‖)⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hs, Eventually.of_forall fun j => Set.mem_Ioi.mpr (inv_pos.mpr
        (lt_of_lt_of_le zero_lt_one (le_max_left _ ‖b j‖)))⟩
    have hm : Tendsto (fun j => max 1 ‖b j‖) atTop atTop := by
      simpa [Function.comp_def] using tendsto_inv_nhdsGT_zero.comp hs'
    have hbig : ∀ᶠ j in atTop, 1 < ‖b j‖ := (hm.eventually_gt_atTop 1).mono
      fun j hj => by simpa only [lt_max_iff, lt_self_iff_false, false_or] using hj
    have hb : Tendsto (fun j => ‖b j‖) atTop atTop :=
      hm.congr' (hbig.mono fun j hj => max_eq_right hj.le)
    have hu : Tendsto (fun j => ‖b j‖⁻¹ • b j) atTop (𝓝 v) :=
      hv.congr' (hbig.mono fun j hj => by rw [max_eq_right hj.le])
    refine Or.inr ⟨hb, v, ?_, hu⟩
    apply tendsto_nhds_unique hu.norm
    apply tendsto_const_nhds.congr'
    filter_upwards [hbig] with j hj
    have hp : 0 < ‖b j‖ := zero_lt_one.trans hj
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  · refine Or.inl ⟨s⁻¹ • v, ((hs.inv₀ h).smul hv).congr ?_⟩
    intro j
    have hp : 0 < max 1 ‖b j‖ := zero_lt_one.trans_le (le_max_left _ _)
    rw [inv_inv, smul_smul, mul_inv_cancel₀ hp.ne', one_smul]

theorem jointlyExtract : jointlyExtractStatement := by
  classical
  intro I _ N t D
  let V (a : Test I) := Fin (D a + 1) → ℝ
  let X (a : Test I) := Circle × Icc (0 : ℝ) 1 × Metric.closedBall (0 : V a) 1
  let b (a : Test I) (j : ℕ) : V a := coefficients (N j) (t j) a (D a)
  let s (a : Test I) (j : ℕ) : ℝ := (max 1 ‖b a j‖)⁻¹
  have hs (a : Test I) (j : ℕ) : 0 < s a j :=
    inv_pos.mpr (zero_lt_one.trans_le (le_max_left _ _))
  let f (j : ℕ) (a : Test I) : X a :=
    (constantAngle (N j) (t j) a (D a),
      ⟨s a j, (hs a j).le, inv_le_one_of_one_le₀ (le_max_left _ _)⟩,
      ⟨s a j • b a j, by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (hs a j)]
        exact (mul_le_mul_of_nonneg_left (le_max_right 1 ‖b a j‖) (hs a j).le).trans_eq
          (inv_mul_cancel₀ (zero_lt_one.trans_le (le_max_left _ _)).ne')⟩)
  let (a : Test I) : CompactSpace (Metric.closedBall (0 : V a) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let (a : Test I) : CompactSpace (X a) := inferInstanceAs
    (CompactSpace (Circle × Icc (0 : ℝ) 1 × Metric.closedBall (0 : V a) 1))
  let (a : Test I) : FirstCountableTopology (X a) := inferInstanceAs
    (FirstCountableTopology (Circle × Icc (0 : ℝ) 1 × Metric.closedBall (0 : V a) 1))
  obtain ⟨x, φ, hφ, hx⟩ := CompactSpace.tendsto_subseq f
  refine ⟨φ, hφ, fun a => ?_⟩
  have ha : Tendsto (fun j => f (φ j) a) atTop (𝓝 (x a)) :=
    (continuous_apply a).continuousAt.tendsto.comp hx
  have hsa : Tendsto (fun j => s a (φ j)) atTop (𝓝 ((x a).2.1 : ℝ)) :=
    ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd) :
      Continuous (fun z : X a => (z.2.1 : ℝ))).continuousAt.tendsto.comp ha)
  have hva : Tendsto (fun j => s a (φ j) • b a (φ j)) atTop (𝓝 ((x a).2.2 : V a)) :=
    ((continuous_subtype_val.comp (continuous_snd.comp continuous_snd) :
      Continuous (fun z : X a => (z.2.2 : V a))).continuousAt.tendsto.comp ha)
  have hca : Tendsto (fun j => constantAngle (N (φ j)) (t (φ j)) a (D a)) atTop
      (𝓝 (x a).1) := (continuous_fst.continuousAt.tendsto.comp ha)
  exact ⟨⟨(x a).1, hca⟩, decodeCoefficients (b a ∘ φ) _ _ hsa hva⟩

private theorem continuousMonomial {I : Type*} (a : Test I) :
    Continuous (monomial a : (ℤ → I → Circle) → Circle) := by
  unfold monomial
  exact continuous_finsetProd _ fun p _ =>
    ((continuous_apply p.1).comp (continuous_apply p.2)).zpow (a p)

private theorem measurableFiniteValue (D : ℕ) (c : Circle) (b : Fin (D + 1) → ℝ) :
    Measurable (finiteValue D c b) := by
  unfold finiteValue ComplexShiftLimits.Specs.combinationPhaseValue
  fun_prop

private theorem continuousAtFiniteValue (D : ℕ) (c : Circle) (b : Fin (D + 1) → ℝ)
    {x : ℝ} (hx : x ≠ 0) : ContinuousAt (finiteValue D c b) x := by
  unfold finiteValue ComplexShiftLimits.Specs.combinationPhaseValue
  apply continuousAt_const.mul
  apply Circle.exp.continuous.continuousAt.comp
  refine (continuousAt_const.mul (Real.continuousAt_log hx)).add ?_
  apply tendsto_finsetSum
  intro k _
  exact (continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow _))
      (mul_ne_zero (by positivity) (pow_ne_zero _ hx))).tendsto

private def empiricalPoint {I : Type*} (N : ℕ+) (t : I → ℝ) (n : ℕ) :
    BackgroundSpec.Point I :=
  ((n : ResidueSpecs.profiniteIntValue), (n : ℝ) / (N : ℕ),
    fun h i => BackgroundSpec.frequencyPhase (t i) ((n : ℤ) + h))

private theorem empirical_eq_map {I : Type*} (N : ℕ+) (t : I → ℝ) :
    BackgroundSpec.backgroundEmpiricalLaw N t =
      (ShiftLimits.ProcessSpec.uniformPrefix N).map (empiricalPoint N t) := rfl

private theorem baseLaw {I : Type*} [Countable I] (N : ℕ → ℕ+) (t : ℕ → I → ℝ)
    (μ : BackgroundSpec.Law I)
    (h : ShiftLawSpec.IsPrefixLimitAlong N
      (fun j => BackgroundSpec.backgroundEmpiricalLaw (N j) (t j)) μ) :
    μ.map (fun x : BackgroundSpec.Point I => (x.1, x.2.1)) =
      ResidueSpecs.residuePositionLawValue := by
  apply tendsto_nhds_unique _ (ResidueLimits.residuePosition N h.1)
  have hc : Continuous fun x : BackgroundSpec.Point I => (x.1, x.2.1) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have ht := (ProbabilityMeasure.continuous_map hc).continuousAt.tendsto.comp h.2
  apply ht.congr
  intro j
  apply ProbabilityMeasure.toMeasure_injective
  simp only [Function.comp_apply]
  rw [empirical_eq_map, ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    Measure.map_map hc.measurable (measurable_of_countable _)]
  rfl

private theorem positionLaw {I : Type*} [Countable I] (N : ℕ → ℕ+) (t : ℕ → I → ℝ)
    (μ : BackgroundSpec.Law I)
    (h : ShiftLawSpec.IsPrefixLimitAlong N
      (fun j => BackgroundSpec.backgroundEmpiricalLaw (N j) (t j)) μ) :
    Measure.map (fun x : BackgroundSpec.Point I => x.2.1) (μ : Measure _) =
      ResidueSpecs.positionMeasureValue := by
  have hb := congrArg ProbabilityMeasure.toMeasure (baseLaw N t μ h)
  let g : BackgroundSpec.Point I → ResidueSpecs.profiniteIntValue × ℝ := fun x => (x.1, x.2.1)
  change (μ.map g).toMeasure = _ at hb
  rw [show (fun x : BackgroundSpec.Point I => x.2.1) = Prod.snd ∘ g from rfl,
    ← Measure.map_map measurable_snd (measurable_fst.prodMk measurable_snd.fst),
    ← ProbabilityMeasure.toMeasure_map, hb]
  change Measure.map Prod.snd (ResidueSpecs.haarValue.prod ResidueSpecs.positionMeasureValue) = _
  let : SFinite ResidueSpecs.positionMeasureValue :=
    inferInstanceAs (SFinite (volume.restrict (Icc (0 : ℝ) 1)))
  let : IsProbabilityMeasure ResidueSpecs.haarValue := ResidueLimits.uniformResidues.1
  rw [Measure.map_snd_prod, measure_univ, one_smul]

private theorem interval_measurable {I : Type*} (q : ℕ) [NeZero q]
    (r : ZMod q) (u v : ℝ) : MeasurableSet (residueInterval (I := I) q r u v) :=
  (((OrdinaryV89.ProfiniteInt.continuous_residue q).measurable.comp measurable_fst)
    (measurableSet_singleton r)).inter (measurable_snd.fst measurableSet_Ioc)

private theorem continuousAtIntervalIndicator {I : Type*} (q : ℕ) [NeZero q]
    (r : ZMod q) (u v : ℝ) {E : Type*} [Zero E] [TopologicalSpace E]
    {f : BackgroundSpec.Point I → E} {x : BackgroundSpec.Point I}
    (hu : x.2.1 ≠ u) (hv : x.2.1 ≠ v) (hf : ContinuousAt f x) :
    ContinuousAt ((residueInterval q r u v).indicator f) x := by
  let R : BackgroundSpec.Point I → ZMod q := fun y => ResidueSpecs.residueValue q y.1
  have hR : Continuous R := (OrdinaryV89.ProfiniteInt.continuous_residue q).comp continuous_fst
  have hr : ∀ᶠ y in 𝓝 x, R y = R x :=
    hR.continuousAt ((isOpen_discrete {R x}).mem_nhds (Set.mem_singleton (R x)))
  have hpos : ContinuousAt (fun y : BackgroundSpec.Point I => y.2.1) x :=
    (continuous_fst.comp continuous_snd).continuousAt
  have hl : ∀ᶠ y in 𝓝 x, (u < y.2.1) ↔ u < x.2.1 := by
    by_cases h : u < x.2.1
    · filter_upwards [hpos (Ioi_mem_nhds h)] with y hy
      exact iff_of_true hy h
    · have h' : x.2.1 < u := lt_of_le_of_ne (le_of_not_gt h) hu
      filter_upwards [hpos (Iio_mem_nhds h')] with y hy
      exact iff_of_false hy.not_gt h
  have hh : ∀ᶠ y in 𝓝 x, (y.2.1 ≤ v) ↔ x.2.1 ≤ v := by
    by_cases h : x.2.1 < v
    · filter_upwards [hpos (Iio_mem_nhds h)] with y hy
      exact iff_of_true hy.le h.le
    · have h' : v < x.2.1 := lt_of_le_of_ne (le_of_not_gt h) hv.symm
      filter_upwards [hpos (Ioi_mem_nhds h')] with y hy
      exact iff_of_false hy.not_ge h'.not_ge
  have he : ∀ᶠ y in 𝓝 x, y ∈ residueInterval q r u v ↔ x ∈ residueInterval q r u v := by
    filter_upwards [hr, hl, hh] with y hyr hyl hyv
    change R y = r ∧ (u < y.2.1 ∧ y.2.1 ≤ v) ↔ R x = r ∧ (u < x.2.1 ∧ x.2.1 ≤ v)
    rw [hyr, hyl, hyv]
  by_cases hx : x ∈ residueInterval q r u v
  · apply hf.congr_of_eventuallyEq
    exact he.mono fun y hy => indicator_of_mem (hy.mpr hx) _
  · apply continuousAt_const.congr_of_eventuallyEq
    exact he.mono fun y hy => indicator_of_notMem (fun h => hx (hy.mp h)) _

private theorem weakIntegral {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [HasOuterApproxClosed E] {μs : ℕ → ProbabilityMeasure E}
    {μ : ProbabilityMeasure E} (h : Tendsto μs atTop (𝓝 μ))
    (f : E → ℂ) (hf : Measurable f) (hc : ∀ᵐ x ∂(μ : Measure E), ContinuousAt f x)
    (B : ℝ) (hb : ∀ x, ‖f x‖ ≤ B) :
    Tendsto (fun j => ∫ x, f x ∂(μs j : Measure E)) atTop (𝓝 (∫ x, f x ∂(μ : Measure E))) := by
  let g (x : E) : Metric.closedBall (0 : ℂ) B := ⟨f x, by simpa [dist_zero_right] using hb x⟩
  have hg : Measurable g := hf.subtype_mk
  have ht := tendsto_map_of_ae_continuous (f := g) h hg
    (hc.mono fun x hx => (continuousAt_codRestrict_iff (fun y => by
      simpa [dist_zero_right] using hb y)).mpr hx)
  let test : Metric.closedBall (0 : ℂ) B →ᵇ ℂ :=
    BoundedContinuousFunction.mkOfBound ⟨Subtype.val, continuous_subtype_val⟩ (2 * B)
      (fun x y => (dist_triangle _ 0 _).trans (by
        change dist x.val 0 + dist 0 y.val ≤ _
        rw [dist_comm 0 y.val]
        exact (add_le_add x.property y.property).trans_eq (two_mul _).symm))
  have hi := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp ht test
  have he : (fun x => test (g x)) = f := rfl
  simpa only [ProbabilityMeasure.toMeasure_map,
    integral_map hg.aemeasurable test.continuous.measurable.aestronglyMeasurable, he] using hi

private theorem weakRestricted {I : Type*} [Countable I] (N : ℕ → ℕ+) (t : ℕ → I → ℝ)
    (μ : BackgroundSpec.Law I)
    (h : ShiftLawSpec.IsPrefixLimitAlong N
      (fun j => BackgroundSpec.backgroundEmpiricalLaw (N j) (t j)) μ)
    (q : ℕ) [NeZero q] (r : ZMod q) (u v : ℝ)
    (f : BackgroundSpec.Point I → ℂ) (hf : Measurable f)
    (hc : ∀ᵐ x ∂(μ : Measure (BackgroundSpec.Point I)), ContinuousAt f x)
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ x, ‖f x‖ ≤ B) :
    Tendsto (fun j => ∫ x in residueInterval q r u v, f x
      ∂(BackgroundSpec.backgroundEmpiricalLaw (N j) (t j) : Measure _))
      atTop (𝓝 (∫ x in residueInterval q r u v, f x ∂(μ : Measure _))) := by
  let : PolishSpace Circle := circlePolish
  have hn (w : ℝ) : ∀ᵐ x ∂(μ : Measure (BackgroundSpec.Point I)), x.2.1 ≠ w := by
    rw [ae_iff]
    simp only [not_ne_iff]
    change (μ : Measure (BackgroundSpec.Point I))
      ((fun x : BackgroundSpec.Point I => x.2.1) ⁻¹' {w}) = 0
    rw [← Measure.map_apply (measurable_snd.fst (α := BackgroundSpec.Point I))
      (measurableSet_singleton w), positionLaw N t μ h]
    change (volume.restrict (Icc (0 : ℝ) 1)) {w} = 0
    exact measure_singleton _
  simp_rw [← integral_indicator (interval_measurable q r u v)]
  refine weakIntegral h.2 _ (hf.indicator (interval_measurable q r u v)) ?_ B ?_
  · filter_upwards [hc, hn u, hn v] with x hcx hux hvx
    exact continuousAtIntervalIndicator q r u v hux hvx hcx
  · intro x
    by_cases hx : x ∈ residueInterval q r u v
    · simpa only [indicator_of_mem hx] using hb x
    · simpa only [indicator_of_notMem hx, norm_zero] using hB

private theorem empiricalRestricted {I : Type*} (N : ℕ+) (t : I → ℝ)
    (q : ℕ) [NeZero q] (r : ZMod q) (u v : ℝ)
    (f : BackgroundSpec.Point I → ℂ) (hf : Measurable f) :
    (∫ x in residueInterval q r u v, f x
      ∂(BackgroundSpec.backgroundEmpiricalLaw N t : Measure _)) =
      (∑ n ∈ sampledIndices q r N u v, f (empiricalPoint N t n)) / ((N : ℕ) : ℂ) := by
  classical
  rw [empirical_eq_map, ProbabilityMeasure.toMeasure_map,
    ← integral_indicator (interval_measurable q r u v),
    integral_map (measurable_of_countable _).aemeasurable
      (hf.indicator (interval_measurable q r u v)).aestronglyMeasurable]
  rw [show (fun n => (residueInterval q r u v).indicator f (empiricalPoint N t n)) =
      ((empiricalPoint N t) ⁻¹' residueInterval q r u v).indicator (f ∘ empiricalPoint N t) by
    ext n; simp [Set.indicator, Set.mem_preimage]]
  rw [integral_indicator (measurable_of_countable _ (interval_measurable q r u v)),
    prefix_integral_restrict]
  congr 1
  apply Finset.sum_congr
  · ext n
    simp only [sampledIndices, Finset.mem_filter, Set.mem_preimage, residueInterval,
      Set.mem_ofPred_eq, empiricalPoint, ResidueSpecs.residueValue]
    rw [map_natCast]
  · intro n _
    rfl

private theorem combination_eq_sum {I : Type*} (N : ℕ+) (t : I → ℝ)
    (a : Test I) (D : ℕ) (x : ℝ) :
    ComplexShiftLimits.Specs.combinationPhaseValue D (coefficients N t a D) x =
      TaylorPathsSpec.frequencyCoefficient a.support a (N : ℕ) t 0 * Real.log x +
        ∑ k ∈ Finset.range D,
          (-1 : ℝ) ^ k * TaylorPathsSpec.frequencyCoefficient a.support a (N : ℕ) t (k+1) /
            (((k+1 : ℕ) : ℝ) * x ^ (k+1)) := by
  unfold ComplexShiftLimits.Specs.combinationPhaseValue
  congr 1
  exact Fin.sum_univ_eq_sum_range
    (fun k : ℕ => (-1 : ℝ) ^ k *
      TaylorPathsSpec.frequencyCoefficient a.support a (N : ℕ) t (k + 1) /
        (((k + 1 : ℕ) : ℝ) * x ^ (k + 1))) D

private theorem bulkApprox {I : Type*} (N : ℕ → ℕ+) (t : ℕ → I → ℝ)
    (a : Test I) (D : ℕ) (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (hb : FiniteFrequencyBound N t a D) (δ : ℝ) (hδ : 0 < δ) :
    ∀ ε > 0, ∀ᶠ j in atTop, ∀ n : ℕ, n ≤ (N j : ℕ) → δ ≤ (n : ℝ) / (N j : ℕ) →
      dist (monomial a (empiricalPoint (N j) (t j) n).2.2)
        (finiteValue D (constantAngle (N j) (t j) a D) (coefficients (N j) (t j) a D)
          ((n : ℝ) / (N j : ℕ))) < ε := by
  obtain ⟨C, K, hC, hD, hK, ht⟩ := hb
  intro ε hε
  obtain ⟨η, hη, he⟩ := expClose hε
  filter_upwards [TaylorPaths.uniformMonomialTaylor N t a.support a D C K δ hC hD hK hδ hN ht η hη,
    TaylorPaths.uniformTaylor N t a.support D C K δ hC hD hK hδ hN ht 1 zero_lt_one]
    with j hj hpos n hn hx
  have hm : monomial a (empiricalPoint (N j) (t j) n).2.2 =
      Circle.exp (∑ p ∈ a.support, (a p : ℝ) * (t j p.1 * Real.log ((n : ℝ) + p.2))) := by
    rw [monomial, exp_sum]
    apply Finset.prod_congr rfl
    intro p hp
    simp only [empiricalPoint, BackgroundSpec.frequencyPhase, (hpos n hn hx p hp).1, ite_true,
      Int.cast_add, Int.cast_natCast, Circle.exp_intCast_mul]
  rw [hm, finiteValue, constantAngle, ← Circle.exp_add, combination_eq_sum, ← add_assoc]
  exact he _ _ (hj n hn hx)

private theorem coefficientBound {I : Type*} (N : ℕ → ℕ+) (t : ℕ → I → ℝ) (a : Test I)
    (D : ℕ) (h : FiniteFrequencyBound N t a D) :
    ∃ B P : ℝ, 0 < B ∧
      ∀ᶠ j in atTop, ‖coefficients (N j) (t j) a D‖ ≤ B * ((N j : ℕ) : ℝ) ^ P := by
  obtain ⟨C, K, -, -, hK, ht⟩ := h
  let A : Fin (D + 1) → ℝ := fun k => ∑ p ∈ a.support, |(a p : ℝ)| * K * |(p.2 : ℝ)| ^ k.val
  refine ⟨1 + ‖A‖, C, by positivity, ?_⟩
  filter_upwards [ht] with j hj
  let M : ℝ := (N j : ℕ)
  have hM : 1 ≤ M := by
    change (1 : ℝ) ≤ ((N j : ℕ) : ℝ)
    exact_mod_cast (show 1 ≤ (N j : ℕ) from (N j).pos)
  have hPow (k : ℕ) : 1 ≤ M ^ k := one_le_pow₀ hM
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (1 + ‖A‖) * M ^ C)).mpr
  intro k
  change ‖(M ^ k.val)⁻¹ * ∑ p ∈ a.support, (a p : ℝ) * t j p.1 * (p.2 : ℝ) ^ k.val‖ ≤ _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (M ^ k.val)⁻¹)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ (hPow _))).trans ?_
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ p ∈ a.support, (|(a p : ℝ)| * K * |(p.2 : ℝ)| ^ k.val) * M ^ C := by
      apply Finset.sum_le_sum
      intro p hp
      rw [abs_mul, abs_mul, abs_pow]
      calc
        _ ≤ |(a p : ℝ)| * (K * M ^ C) * |(p.2 : ℝ)| ^ k.val :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hj p hp) (abs_nonneg _)) (by positivity)
        _ = _ := by ring
    _ = A k * M ^ C := by rw [← Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((le_abs_self (A k)).trans ((norm_le_pi_norm A k).trans (le_add_of_nonneg_left zero_le_one)))
      (by positivity)

private theorem bulkMomentZero {I : Type*} [Countable I] (N : ℕ → ℕ+) (t : ℕ → I → ℝ)
    (μ : BackgroundSpec.Law I) (a : Test I) (D : ℕ)
    (h : ShiftLawSpec.IsPrefixLimitAlong N
      (fun j => BackgroundSpec.backgroundEmpiricalLaw (N j) (t j)) μ)
    (hb : FiniteFrequencyBound N t a D)
    (hd : Tendsto (fun j => ‖coefficients (N j) (t j) a D‖) atTop atTop)
    (q : ℕ) [NeZero q] (r : ZMod q) (u v : ℝ) (hu : 0 < u) :
    restrictedMoment μ a 1 q r u v = 0 := by
  let f := fun x : BackgroundSpec.Point I => (monomial a x.2.2 : ℂ)
  have hf : Continuous f := continuous_subtype_val.comp
    ((continuousMonomial a).comp (continuous_snd.comp continuous_snd))
  have hlim := weakRestricted N t μ h q r u v f hf.measurable
    (Eventually.of_forall fun _ => hf.continuousAt) 1 zero_le_one (fun x => (Circle.norm_coe _).le)
  have hzero : Tendsto (fun j => (∫ x in residueInterval q r u v, f x
      ∂(BackgroundSpec.backgroundEmpiricalLaw (N j) (t j) : Measure _))) atTop (𝓝 0) := by
    obtain ⟨B, P, hB, hbound⟩ := coefficientBound N t a D hb
    let M : ℕ → ℝ := fun j => (N j : ℕ)
    let b := fun j => coefficients (N j) (t j) a D
    have hM : Tendsto M atTop atTop := tendsto_natCast_atTop_atTop.comp h.1
    have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
    have hcancel := FrequencyCancellation.combinationCancellation D q (r.val : ℤ)
      u B P M b hq hu hB hM hd hbound
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [bulkApprox N t a D h.1 hb u hu (ε / 2) (by positivity),
      hcancel (ε / 2) (by positivity)] with j hj hc
    rw [dist_zero_right, empiricalRestricted _ _ _ _ _ _ _ hf.measurable]
    let s := sampledIndices q r (N j) u v
    let g (x : ℝ) := Complex.exp
      ((ComplexShiftLimits.Specs.combinationPhaseValue D (b j) (x / M j) : ℂ) * Complex.I)
    let c : ℂ := constantAngle (N j) (t j) a D
    have hdist (n : ℕ) (hn : n ∈ s) : ‖f (empiricalPoint (N j) (t j) n) - c * g n‖ ≤ ε / 2 := by
      simp only [s, sampledIndices, Finset.mem_filter, Finset.mem_Icc, mem_Ioc] at hn
      have he := (hj n hn.1.2 hn.2.2.1.le).le
      change dist (↑(monomial a (empiricalPoint (N j) (t j) n).2.2) : ℂ)
        (↑(finiteValue D (constantAngle (N j) (t j) a D) (b j) ((n : ℝ) / M j)) : ℂ) ≤ _ at he
      simp only [dist_eq_norm] at he
      simpa only [f, c, g, M, b, finiteValue, Circle.coe_mul, Circle.coe_exp, mul_comm Complex.I] using he
    have hcard : (s.card : ℝ) ≤ M j := by
      change (s.card : ℝ) ≤ ((N j : ℕ) : ℝ)
      have hs : s ⊆ Finset.Icc 1 (N j : ℕ) := Finset.filter_subset _ _
      exact_mod_cast (Finset.card_le_card hs).trans (by simp [Nat.card_Icc])
    have hMj : 0 < M j := by
      change (0 : ℝ) < ((N j : ℕ) : ℝ)
      exact_mod_cast (N j).pos
    let F : ℂ := ∑ n ∈ s, f (empiricalPoint (N j) (t j) n)
    let G : ℂ := ∑ n ∈ s, g n
    have hFG : ‖(F - c * G) / ((N j : ℕ) : ℂ)‖ ≤ ε / 2 := by
      rw [norm_div, Complex.norm_natCast]
      apply (div_le_iff₀ hMj).mpr
      simp only [F, G, Finset.mul_sum, ← Finset.sum_sub_distrib]
      calc
        _ ≤ ∑ n ∈ s, ‖f (empiricalPoint (N j) (t j) n) - c * g n‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ s, ε / 2 := Finset.sum_le_sum hdist
        _ = ε / 2 * (s.card : ℝ) := by simp [mul_comm]
        _ ≤ ε / 2 * M j := mul_le_mul_of_nonneg_left hcard (by positivity)
    have hG : ‖c * G / ((N j : ℕ) : ℂ)‖ < ε / 2 := by
      rw [norm_div, norm_mul, Circle.norm_coe, one_mul, Complex.norm_natCast]
      change ‖∑ n ∈ sampledIndices q r (N j) u v, g n‖ / M j < _
      rw [sampledSum_progression q r (N j) u v g]
      exact hc _ (progressionIndices_admissible hq r.val (N j) le_rfl)
    change ‖F / ((N j : ℕ) : ℂ)‖ < ε
    have he : F / ((N j : ℕ) : ℂ) =
        (F - c * G) / ((N j : ℕ) : ℂ) + c * G / ((N j : ℕ) : ℂ) := by ring
    rw [he]
    exact (norm_add_le _ _).trans_lt ((add_lt_add_of_le_of_lt hFG hG).trans_eq (by ring))
  simpa [restrictedMoment, f] using tendsto_nhds_unique hlim hzero

private theorem integrableBounded {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] [NormedAddCommGroup E] {f : X → E}
    (hf : AEStronglyMeasurable f μ) (B : ℝ) (hb : ∀ x, ‖f x‖ ≤ B) :
    Integrable f μ :=
  (integrable_const B).mono' hf (Eventually.of_forall hb)

private theorem bulkToInterval {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure (BackgroundSpec.Point I)} (hpos : ∀ᵐ x ∂μ, 0 < x.2.1)
    {f : BackgroundSpec.Point I → E} (hf : Integrable f μ)
    (q : ℕ) [NeZero q] (r : ZMod q) (v : ℝ)
    (hz : ∀ u > 0, ∫ x in residueInterval q r u v, f x ∂μ = 0) (u : ℝ) :
    ∫ x in residueInterval q r u v, f x ∂μ = 0 := by
  let δ (j : ℕ) : ℝ := ((j : ℝ) + 1)⁻¹
  let S (j : ℕ) := residueInterval (I := I) q r (max u (δ j)) v
  have hδ (j : ℕ) : 0 < δ j := by dsimp [δ]; positivity
  have hlim : Tendsto δ atTop (𝓝 0) := by
    exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hmono : Monotone S := by
    intro i j hij x hx
    have hd : δ j ≤ δ i :=
      (inv_le_inv₀ (by positivity) (by positivity)).mpr (add_le_add_left (Nat.cast_le.mpr hij) _)
    exact ⟨hx.1, (max_le_max_left u hd).trans_lt hx.2.1, hx.2.2⟩
  have he : (⋃ j, S j) =ᵐ[μ] (residueInterval q r u v) := by
    filter_upwards [hpos] with x hx
    apply propext
    simp only [mem_iUnion]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨hj.1, (le_max_left _ _).trans_lt hj.2.1, hj.2.2⟩
    · intro hh
      obtain ⟨j, hj⟩ := (hlim.eventually_lt_const hx).exists
      exact ⟨j, hh.1, max_lt hh.2.1 hj, hh.2.2⟩
  rw [← setIntegral_congr_set he]
  have hzero : ∀ j, ∫ x in S j, f x ∂μ = 0 :=
    fun j => hz _ ((hδ j).trans_le (le_max_right _ _))
  have hconv := tendsto_setIntegral_of_monotone (fun j => interval_measurable q r _ v)
    hmono hf.integrableOn
  exact tendsto_nhds_unique hconv (tendsto_const_nhds.congr fun j => (hzero j).symm)

private theorem coefficient_smul {I : Type*} (N : ℕ+) (t : I → ℝ) (a : Test I)
    (D : ℕ) {k : ℤ} (hk : k ≠ 0) :
    coefficients N t (k • a) D = (k : ℝ) • coefficients N t a D := by
  ext i
  simp only [coefficients, TaylorPathsSpec.frequencyCoefficient, Finsupp.support_smul_eq hk,
    Finsupp.smul_apply, smul_eq_mul, Int.cast_mul, Pi.smul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  ring

private theorem monomial_smul {I : Type*} (a : Test I) (T : ℤ → I → Circle)
    {k : ℤ} (hk : k ≠ 0) :
    monomial (k • a) T = monomial a T ^ k := by
  simp only [monomial, Finsupp.support_smul_eq hk, Finsupp.smul_apply, smul_eq_mul,
    ← Finset.prod_zpow]
  apply Finset.prod_congr rfl
  intro p _
  rw [mul_comm, zpow_mul]

private theorem restrictedZero {I : Type*} [Countable I] (N : ℕ → ℕ+) (t : ℕ → I → ℝ)
    (μ : BackgroundSpec.Law I) (a : Test I) (D : ℕ)
    (h : ShiftLawSpec.IsPrefixLimitAlong N
      (fun j => BackgroundSpec.backgroundEmpiricalLaw (N j) (t j)) μ)
    (hb : FiniteFrequencyBound N t a D)
    (hd : Tendsto (fun j => ‖coefficients (N j) (t j) a D‖) atTop atTop) :
    ∀ (k : ℤ), k ≠ 0 → ∀ (q : ℕ) [NeZero q] (r : ZMod q) (u v : ℝ),
      restrictedMoment μ a k q r u v = 0 := by
  intro k hk q _ r u v
  have hb' : FiniteFrequencyBound N t (k • a) D := by
    simpa only [FiniteFrequencyBound, Finsupp.support_smul_eq hk] using hb
  have hd' : Tendsto (fun j => ‖coefficients (N j) (t j) (k • a) D‖) atTop atTop := by
    simp only [coefficient_smul _ _ _ _ hk, norm_smul]
    exact (tendsto_const_nhds (x := ‖(k : ℝ)‖)).pos_mul_atTop
      (norm_pos_iff.mpr (by exact_mod_cast hk)) hd
  have he : restrictedMoment μ a k q r u v = restrictedMoment μ (k • a) 1 q r u v := by
    simp only [restrictedMoment, zpow_one, monomial_smul a _ hk]
  rw [he]
  simp only [restrictedMoment, zpow_one]
  apply bulkToInterval (positivePosition N t μ h) _ q r v _ u
  · exact integrableBounded ((continuous_subtype_val.comp ((continuousMonomial (k • a)).comp
      (continuous_snd.comp continuous_snd))).measurable.aestronglyMeasurable) 1
      (fun _ => (Circle.norm_coe _).le)
  · intro w hw
    simpa only [restrictedMoment, zpow_one] using bulkMomentZero N t μ (k • a) D h hb' hd' q r w v hw

private theorem positionLeOne {I : Type*} [Countable I] (N : ℕ → ℕ+) (t : ℕ → I → ℝ)
    (μ : BackgroundSpec.Law I)
    (h : ShiftLawSpec.IsPrefixLimitAlong N
      (fun j => BackgroundSpec.backgroundEmpiricalLaw (N j) (t j)) μ) :
    ∀ᵐ x ∂(μ : Measure (BackgroundSpec.Point I)), x.2.1 ≤ 1 := by
  rw [ae_iff]
  refine measure_mono_null (t := (fun x : BackgroundSpec.Point I => x.2.1) ⁻¹' (Icc 0 1)ᶜ)
    (fun x hx hx' => hx hx'.2) ?_
  rw [← Measure.map_apply (measurable_snd.fst (α := BackgroundSpec.Point I)) isClosed_Icc.measurableSet.compl,
    positionLaw N t μ h]
  simp [ResidueSpecs.positionMeasureValue]

private theorem fullPositionInterval {I : Type*} [Countable I] (N : ℕ → ℕ+) (t : ℕ → I → ℝ)
    (μ : BackgroundSpec.Law I)
    (h : ShiftLawSpec.IsPrefixLimitAlong N
      (fun j => BackgroundSpec.backgroundEmpiricalLaw (N j) (t j)) μ) :
    residueInterval (I := I) 1 0 0 1 =ᵐ[(μ : Measure _)] univ := by
  filter_upwards [positivePosition N t μ h, positionLeOne N t μ h] with x hp hle
  simp [residueInterval, Subsingleton.elim (ResidueSpecs.residueValue 1 x.1) 0, hp, hle]

private theorem uniformFiniteValue {D : ℕ} (c : ℕ → Circle) (b : ℕ → Fin (D + 1) → ℝ)
    (c₀ : Circle) (b₀ : Fin (D + 1) → ℝ)
    (hc : Tendsto c atTop (𝓝 c₀)) (hb : Tendsto b atTop (𝓝 b₀)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ ε > 0, ∀ᶠ j in atTop, ∀ x ∈ Icc δ 1,
      dist (finiteValue D (c j) (b j) x) (finiteValue D c₀ b₀ x) < ε := by
  let p (j : ℕ) := (c j, b j)
  let p₀ := (c₀, b₀)
  have hp : Tendsto p atTop (𝓝 p₀) := hc.prodMk_nhds hb
  let K := insert p₀ (range p) ×ˢ Icc δ 1
  let F := fun z : (Circle × (Fin (D + 1) → ℝ)) × ℝ => finiteValue D z.1.1 z.1.2 z.2
  have hcont : ContinuousOn F K := by
    unfold F finiteValue ComplexShiftLimits.Specs.combinationPhaseValue
    apply continuous_fst.fst.continuousOn.mul
    apply Circle.exp.continuous.comp_continuousOn
    have hx (z) (hz : z ∈ K) : z.2 ≠ 0 := (hδ.trans_le hz.2.1).ne'
    apply ContinuousOn.add
    · exact (continuous_apply 0).comp continuous_fst.snd |>.continuousOn.mul
        (continuous_snd.continuousOn.log hx)
    · refine continuousOn_finsetSum _ fun k _ => ?_
      apply ContinuousOn.div
      · exact (continuous_const.mul ((continuous_apply k.succ).comp continuous_fst.snd)).continuousOn
      · exact (continuous_const.mul (continuous_snd.pow _)).continuousOn
      · exact fun z hz => mul_ne_zero (by positivity) (pow_ne_zero _ (hx z hz))
  have hU := (hp.isCompact_insert_range.prod isCompact_Icc).uniformContinuousOn_of_continuous hcont
  intro ε hε
  obtain ⟨η, hη, hηdist⟩ := Metric.uniformContinuousOn_iff.mp hU ε hε
  filter_upwards [Metric.tendsto_nhds.mp hp η hη] with j hj x hx
  exact hηdist (p j, x) ⟨mem_insert_of_mem _ (mem_range_self j), hx⟩
    (p₀, x) ⟨mem_insert _ _, hx⟩ (by simpa only [dist_prod_same_right] using hj)

private theorem circleDistBound (x y : Circle) : dist x y ≤ 2 := by
  change dist (x : ℂ) (y : ℂ) ≤ 2
  refine (dist_triangle _ 0 _).trans_eq ?_
  rw [dist_zero_right, dist_zero_left, Circle.norm_coe, Circle.norm_coe]
  norm_num

private theorem setIntegral_baseProduct {I : Type*} {μ : BackgroundSpec.Law I}
    (hm : μ.map (fun x : BackgroundSpec.Point I => (x.1, x.2.1)) =
      ResidueSpecs.residuePositionLawValue)
    (q : ℕ) [NeZero q] (r : ZMod q) (u v : ℝ)
    (f : ℝ → ℂ) (hf : Measurable f) :
    (∫ x in residueInterval (I := I) q r u v, f x.2.1 ∂μ.toMeasure) =
      (q : ℂ)⁻¹ * ∫ x in Ioc u v, f x ∂ResidueSpecs.positionMeasureValue := by
  let g : BackgroundSpec.Point I → ResidueSpecs.profiniteIntValue × ℝ := fun x => (x.1, x.2.1)
  let A := {z | ResidueSpecs.residueValue q z = r}
  have hA : MeasurableSet A := (OrdinaryV89.ProfiniteInt.isClopen_residue_fiber q r).1.measurableSet
  let : IsProbabilityMeasure ResidueSpecs.haarValue := ResidueLimits.uniformResidues.1
  let : IsProbabilityMeasure ResidueSpecs.positionMeasureValue :=
    ⟨by simp [ResidueSpecs.positionMeasureValue]⟩
  have he := setIntegral_map (f := f ∘ Prod.snd) (g := g) (μ := (μ : Measure (BackgroundSpec.Point I)))
    (hA.prod (measurableSet_Ioc (a := u) (b := v)))
    (hf.comp measurable_snd).aestronglyMeasurable
    (measurable_fst.prodMk measurable_snd.fst).aemeasurable
  change μ.map g = _ at hm
  rw [← ProbabilityMeasure.toMeasure_map, hm] at he
  change (∫ y in A ×ˢ Ioc u v, f y.2 ∂ResidueSpecs.residuePositionLawValue.toMeasure) =
    (∫ x in residueInterval (I := I) q r u v, f x.2.1 ∂μ.toMeasure) at he
  rw [← he]
  change (∫ x in A ×ˢ Ioc u v, f x.2 ∂(ResidueSpecs.haarValue.prod
    ResidueSpecs.positionMeasureValue)) = _
  rw [show (fun x : ResidueSpecs.profiniteIntValue × ℝ => f x.2) =
      fun x => (1 : ℂ) * f x.2 by simp,
    setIntegral_prod_mul (μ := ResidueSpecs.haarValue) (ν := ResidueSpecs.positionMeasureValue)
      (fun _ => (1 : ℂ)) f A (Ioc u v), integral_const, measureReal_restrict_apply_univ,
    measureReal_def, (ResidueLimits.uniformResidues.2.2 _).mp rfl q r,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_natCast, mul_one]

theorem finiteLimit : finiteLimitStatement := by
  classical
  intro I _ N t μ a D c b h hb hc hbc
  let F (x : BackgroundSpec.Point I) :=
    dist (monomial a x.2.2) (finiteValue D c b x.2.1)
  let f : BackgroundSpec.Point I → ℂ := fun x => (F x : ℂ)
  have hmon : Continuous (fun x : BackgroundSpec.Point I => monomial a x.2.2) :=
    (continuousMonomial a).comp (continuous_snd.comp continuous_snd)
  have hfval : Measurable (fun x : BackgroundSpec.Point I => finiteValue D c b x.2.1) :=
    (measurableFiniteValue D c b).comp measurable_snd.fst
  have hF : Measurable F := hmon.measurable.dist hfval
  have hf : Measurable f := Complex.continuous_ofReal.measurable.comp hF
  have hfc : ∀ᵐ x ∂(μ : Measure (BackgroundSpec.Point I)), ContinuousAt f x := by
    filter_upwards [positivePosition N t μ h] with x hx
    have hp : ContinuousAt (fun y : BackgroundSpec.Point I => y.2.1) x :=
      (continuous_fst.comp continuous_snd).continuousAt
    have hv : ContinuousAt (fun y : BackgroundSpec.Point I => finiteValue D c b y.2.1) x :=
      (continuousAtFiniteValue D c b hx.ne').comp (f := fun y : BackgroundSpec.Point I => y.2.1) hp
    exact Complex.continuous_ofReal.continuousAt.comp (hmon.continuousAt.dist hv)
  have hFb (x) : ‖F x‖ ≤ 2 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ F x from dist_nonneg)]
    exact circleDistBound _ _
  have hfb (x) : ‖f x‖ ≤ 2 := by
    simpa only [f, Complex.norm_real] using hFb x
  have hzeroBulk (δ : ℝ) (hδ : 0 < δ) :
      ∫ x in residueInterval 1 0 δ 1, f x ∂(μ : Measure _) = 0 := by
    have hweak := weakRestricted N t μ h 1 0 δ 1 f hf hfc 2 (by norm_num) hfb
    apply tendsto_nhds_unique hweak
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [bulkApprox N t a D h.1 hb δ hδ (ε / 4) (by positivity),
      uniformFiniteValue _ _ c b hc hbc hδ (ε / 4) (by positivity)] with j hj ha
    rw [dist_zero_right, empiricalRestricted _ _ _ _ _ _ _ hf, norm_div, Complex.norm_natCast]
    let S := sampledIndices 1 0 (N j) δ 1
    let M : ℝ := (N j : ℕ)
    have hM : 0 < M := by
      change (0 : ℝ) < ((N j : ℕ) : ℝ)
      exact_mod_cast (N j).pos
    have hcard : (S.card : ℝ) ≤ M := by
      change (S.card : ℝ) ≤ ((N j : ℕ) : ℝ)
      have hs : S ⊆ Finset.Icc 1 (N j : ℕ) := Finset.filter_subset _ _
      exact_mod_cast (Finset.card_le_card hs).trans (by simp [Nat.card_Icc])
    apply (div_lt_iff₀ hM).mpr
    calc
      _ ≤ ∑ n ∈ S, ‖f (empiricalPoint (N j) (t j) n)‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ S, ε / 2 := by
        apply Finset.sum_le_sum
        intro n hn
        simp only [S, sampledIndices, Finset.mem_filter, Finset.mem_Icc, mem_Ioc] at hn
        have h₁ := hj n hn.1.2 hn.2.2.1.le
        have h₂ := ha _ ⟨hn.2.2.1.le, hn.2.2.2⟩
        rw [show ‖f (empiricalPoint (N j) (t j) n)‖ = F (empiricalPoint (N j) (t j) n) by
          simp only [f, Complex.norm_real, Real.norm_eq_abs, F, abs_of_nonneg dist_nonneg]]
        exact ((dist_triangle _ _ _).trans_lt
          ((add_lt_add h₁ h₂).trans_eq (by ring))).le
      _ = (S.card : ℝ) * (ε / 2) := by simp
      _ ≤ M * (ε / 2) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ < ε * M := by nlinarith
  have hzero := bulkToInterval (positivePosition N t μ h)
    (integrableBounded hf.aestronglyMeasurable 2 hfb) 1 0 1 hzeroBulk 0
  have htotal : ∫ x, f x ∂(μ : Measure _) = 0 := by
    rw [← setIntegral_univ, ← setIntegral_congr_set (fullPositionInterval N t μ h)]
    exact hzero
  have hFin : Integrable F (μ : Measure (BackgroundSpec.Point I)) :=
    integrableBounded hF.aestronglyMeasurable 2 hFb
  have hFzero : ∫ x, F x ∂μ.toMeasure = 0 := by
    have he : Complex.ofReal (∫ x, F x ∂μ.toMeasure) = 0 :=
      (integral_complex_ofReal (f := F) (μ := μ.toMeasure)).symm.trans htotal
    exact Complex.ofReal_eq_zero.mp he
  have hFE := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ => dist_nonneg)
    hFin).mp hFzero
  have hae : ∀ᵐ x ∂(μ : Measure (BackgroundSpec.Point I)),
      monomial a x.2.2 = finiteValue D c b x.2.1 :=
    hFE.mono fun _ hx => dist_eq_zero.mp hx
  refine ⟨hae, fun k q _ r u v => ?_⟩
  unfold restrictedMoment
  rw [setIntegral_congr_ae (interval_measurable q r u v) (hae.mono fun x hx _ =>
    congrArg (fun z : Circle => (↑(z ^ k) : ℂ)) hx)]
  let G (z : Circle) : ℂ := (z ^ k : Circle)
  have hG : Continuous G := continuous_subtype_val.comp (continuous_id.zpow k)
  exact setIntegral_baseProduct (baseLaw N t μ h) q r u v (G ∘ finiteValue D c b)
    (hG.measurable.comp (measurableFiniteValue D c b))

private theorem uniformCircleLaw {E : Type*} [MeasurableSpace E] (μ : ProbabilityMeasure E)
    (g : E → Circle) (hg : Measurable g)
    (h : ∀ k : ℤ, k ≠ 0 → (∫ x, ((g x ^ k : Circle) : ℂ) ∂(μ : Measure E)) = 0) :
    Measure.map g (μ : Measure E) = uniformCircle := by
  let ν := ComplexShiftLimits.PolynomialSpec.uniformAngle
  let e (z : Circle) : Unit → Circle := fun _ => z
  have he : Measurable e := Measurable.of_eval fun _ => measurable_id
  have hm : μ.map (e ∘ g) = ν.map (e ∘ Circle.exp) := by
    apply Fourier.torusLawEqIffMoments _ _ |>.mpr
    intro S a
    let k : ℤ := ∑ p ∈ S, a p
    have hp (z : Circle) : ShiftLimits.MomentsSpec.circleMonomial S a (e z) = ((z ^ k : Circle) : ℂ) := by
      classical
      simp only [ShiftLimits.MomentsSpec.circleMonomial, k, e, Circle.coe_zpow]
      induction S using Finset.induction_on with
      | empty => simp
      | insert j S hj ih =>
        rw [Finset.prod_insert hj, Finset.sum_insert hj, zpow_add₀ (Circle.coe_ne_zero z), ih]
    unfold ShiftLimits.TorusTestsSpec.moment
    have hs : Measurable (ShiftLimits.MomentsSpec.circleMonomial S a) :=
      (ComplexShiftLimits.FourierTestsSpec.cylinderMonomial S a).continuous.measurable
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      integral_map (he.comp hg).aemeasurable hs.aestronglyMeasurable,
      integral_map (he.comp Circle.exp.continuous.measurable).aemeasurable hs.aestronglyMeasurable]
    simp only [Function.comp_apply, hp]
    by_cases hk : k = 0
    · simp [hk]
    · rw [h k hk, uniformAngle_integral k hk]
  have hh := congrArg (fun m : ProbabilityMeasure (Unit → Circle) =>
    Measure.map (fun z : Unit → Circle => z ()) m.toMeasure) hm
  have heval : Measurable (fun z : Unit → Circle => z ()) := measurable_pi_apply ()
  change Measure.map (fun z : Unit → Circle => z ()) (μ.map (e ∘ g)).toMeasure =
    Measure.map (fun z : Unit → Circle => z ()) (ν.map (e ∘ Circle.exp)).toMeasure at hh
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    Measure.map_map heval (he.comp hg),
    Measure.map_map heval (he.comp Circle.exp.continuous.measurable)] at hh
  exact hh

theorem divergentLimit : divergentLimitStatement := by
  intro I _ N t μ a D h hb hd
  have hz := restrictedZero N t μ a D h hb hd
  refine ⟨hz, uniformCircleLaw μ _ ((continuousMonomial a).measurable.comp measurable_snd.snd) ?_⟩
  intro k hk
  rw [← setIntegral_univ, ← setIntegral_congr_set (fullPositionInterval N t μ h)]
  exact hz k hk 1 0 0 1

private theorem finiteTorusMeasuresEqual {A : Type*} [Nonempty (A → Circle)]
    (μ ν : FiniteMeasure (A → Circle))
    (h : ∀ (S : Finset A) (a : A → ℤ),
      (∫ x, ShiftLimits.MomentsSpec.circleMonomial S a x ∂(μ : Measure _)) =
        ∫ x, ShiftLimits.MomentsSpec.circleMonomial S a x ∂(ν : Measure _)) :
    μ = ν := by
  have hm : μ.mass = ν.mass := by
    have hh := h ∅ 0
    simp only [ShiftLimits.MomentsSpec.circleMonomial, Finset.prod_empty, integral_const,
      FiniteMeasure.measureReal_eq_coe_coeFn, Complex.real_smul, mul_one] at hh
    change ((μ.mass : ℝ) : ℂ) = ((ν.mass : ℝ) : ℂ) at hh
    exact_mod_cast hh
  by_cases hμ : μ = 0
  · have hv : ν.mass = 0 := by simpa [hμ] using hm.symm
    exact hμ.trans ((ν.mass_zero_iff.mp hv).symm)
  have hν : ν ≠ 0 := ν.mass_nonzero_iff.mp (hm ▸ μ.mass_nonzero_iff.mpr hμ)
  have hnorm : μ.normalize = ν.normalize := by
    apply Fourier.torusLawEqIffMoments _ _ |>.mpr
    intro S a
    rw [ShiftLimits.TorusTestsSpec.moment, ShiftLimits.TorusTestsSpec.moment,
      μ.toMeasure_normalize_eq_of_nonzero hμ, ν.toMeasure_normalize_eq_of_nonzero hν,
      integral_smul_nnreal_measure, integral_smul_nnreal_measure, hm, h S a]
  rw [μ.self_eq_mass_smul_normalize, ν.self_eq_mass_smul_normalize, hm, hnorm]

private theorem restrictedPhaseMeasuresEqual {I : Type*} [Countable I] (μ ν : BackgroundSpec.Law I)
    (q : ℕ) [NeZero q] (r : ZMod q) (u v : ℝ)
    (h : ∀ a : Test I, restrictedMoment μ a 1 q r u v = restrictedMoment ν a 1 q r u v) :
    Measure.map (fun x : BackgroundSpec.Point I => x.2.2) ((μ : Measure _).restrict (residueInterval q r u v)) =
      Measure.map (fun x : BackgroundSpec.Point I => x.2.2) ((ν : Measure _).restrict (residueInterval q r u v)) := by
  classical
  let e (T : ℤ → I → Circle) (p : I × ℤ) := T p.2 p.1
  let d (y : I × ℤ → Circle) (h : ℤ) (i : I) := y (i, h)
  have he : Measurable e := Measurable.of_eval fun p => (measurable_pi_apply p.1).comp (measurable_pi_apply p.2)
  have hd : Measurable d := Measurable.of_eval fun _ => Measurable.of_eval fun _ => measurable_pi_apply _
  let pack : BackgroundSpec.Point I → I × ℤ → Circle := e ∘ (fun x => x.2.2)
  have hp : Measurable pack := he.comp measurable_snd.snd
  let m (ρ : BackgroundSpec.Law I) : FiniteMeasure (I × ℤ → Circle) :=
    ⟨Measure.map pack (ρ.toMeasure.restrict (residueInterval q r u v)), inferInstance⟩
  have heq : m μ = m ν := by
    apply finiteTorusMeasuresEqual
    intro S a
    let g : Test I := Finsupp.onFinset S ((S : Set (I × ℤ)).indicator a) (by
      intro p hp
      by_contra hn
      apply hp
      exact indicator_of_notMem (by simpa using hn) _)
    have hgs : g.support ⊆ S := Finsupp.support_onFinset_subset
    have hge (p : I × ℤ) (hp : p ∈ S) : g p = a p := by
      simp [g, hp]
    have hmono (T : ℤ → I → Circle) :
        ShiftLimits.MomentsSpec.circleMonomial S a (e T) = (monomial g T : ℂ) := by
      unfold ShiftLimits.MomentsSpec.circleMonomial monomial
      change _ = Circle.coeHom (∏ p ∈ g.support, T p.2 p.1 ^ g p)
      rw [map_prod]
      change (∏ p ∈ S, (T p.2 p.1 : ℂ) ^ a p) =
        ∏ p ∈ g.support, ((T p.2 p.1 ^ g p : Circle) : ℂ)
      simp only [Circle.coe_zpow]
      rw [← Finset.prod_subset hgs (f := fun p => (T p.2 p.1 : ℂ) ^ a p)]
      · exact Finset.prod_congr rfl fun p hp => by rw [hge p (hgs hp)]
      · intro p hp hng
        rw [← hge p hp, Finsupp.notMem_support_iff.mp hng, zpow_zero]
    have hc : Measurable (ShiftLimits.MomentsSpec.circleMonomial S a) :=
      (ComplexShiftLimits.FourierTestsSpec.cylinderMonomial S a).continuous.measurable
    change (∫ y, ShiftLimits.MomentsSpec.circleMonomial S a y
        ∂Measure.map pack
          (μ.toMeasure.restrict (residueInterval q r u v))) =
      ∫ y, ShiftLimits.MomentsSpec.circleMonomial S a y
        ∂Measure.map pack
          (ν.toMeasure.restrict (residueInterval q r u v))
    rw [integral_map hp.aemeasurable hc.aestronglyMeasurable,
      integral_map hp.aemeasurable hc.aestronglyMeasurable]
    simp only [pack, Function.comp_apply, hmono]
    simpa only [restrictedMoment, zpow_one] using h g
  have hd' := congrArg (fun η : FiniteMeasure (I × ℤ → Circle) =>
    Measure.map d (η : Measure _)) heq
  change Measure.map d (Measure.map pack
    (μ.toMeasure.restrict (residueInterval q r u v))) =
      Measure.map d (Measure.map pack
        (ν.toMeasure.restrict (residueInterval q r u v))) at hd'
  rw [Measure.map_map hd hp, Measure.map_map hd hp] at hd'
  exact hd'

theorem determinesLaw : determinesLawStatement := by
  classical
  intro I _ μ ν h
  let : PolishSpace Circle := circlePolish
  open OrdinaryV89.ApResidueLawsSpec in
  let S : Set (Set (BackgroundSpec.Point I)) :=
    {A | ∃ (q : Modulus) (r : ZMod q.val) (u v : ℝ) (T : Set (ℤ → I → Circle)),
      MeasurableSet T ∧ A = residueInterval q.val r u v ∩ (fun x : BackgroundSpec.Point I => x.2.2) ⁻¹' T}
  have hπ : IsPiSystem S := by
    rintro _ ⟨q, r, u, v, T, hT, rfl⟩ _ ⟨q', r', u', v', T', hT', rfl⟩
      ⟨x, hx, hx'⟩
    obtain ⟨m, w, hw⟩ := baseRectangle_inter r r' u v u' v' x.1 hx.1.1 hx'.1.1
    refine ⟨m, w, max u u', min v v', T ∩ T', hT.inter hT', ?_⟩
    ext y
    have hh := Set.ext_iff.mp hw (y.1, y.2.1)
    change (y ∈ residueInterval q.val r u v ∧ y ∈ residueInterval q'.val r' u' v') ↔
      y ∈ residueInterval m.val w (max u u') (min v v') at hh
    simp only [mem_inter_iff, mem_preimage]
    tauto
  have hw : Tendsto (fun _ : ℕ => μ) atTop (𝓝 ν) := by
    apply hπ.tendsto_probabilityMeasure_of_tendsto_of_mem
    · rintro _ ⟨q, r, u, v, T, hT, rfl⟩
      exact (interval_measurable q.val r u v).inter (measurable_snd.snd hT)
    · intro U hU x hx
      obtain ⟨V, hV, W, hW, hVW⟩ := mem_nhds_prod_iff.mp (hU.mem_nhds hx)
      obtain ⟨V', hV', T, hT, hVT⟩ := mem_nhds_prod_iff.mp hW
      obtain ⟨q, r, u, v, hR, hRV⟩ := baseRectangle_basis
        (by rw [nhds_prod_eq]; exact Filter.prod_mem_prod hV hV' :
          V ×ˢ V' ∈ 𝓝 (x.1, x.2.1))
      obtain ⟨T', hTT, ho, hxT⟩ := mem_nhds_iff.mp hT
      let A := residueInterval q.val r u v ∩ (fun x : BackgroundSpec.Point I => x.2.2) ⁻¹' T'
      refine ⟨A, ⟨q, r, u, v, T', ho.measurableSet, rfl⟩, ?_, ?_⟩
      · exact Filter.inter_mem ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousAt hR)
          ((continuous_snd.comp continuous_snd).continuousAt (ho.mem_nhds hxT))
      · intro y hy
        have hs : (y.1, y.2.1) ∈ V ×ˢ V' := hRV hy.1
        exact hVW ⟨hs.1, hVT ⟨hs.2, hTT hy.2⟩⟩
    · rintro _ ⟨q, r, u, v, T, hT, rfl⟩
      have he := congrArg (fun m : Measure (ℤ → I → Circle) => m T)
        (restrictedPhaseMeasuresEqual μ ν q.val r u v (fun a => h a q.val r u v))
      rw [Measure.map_apply measurable_snd.snd hT, Measure.map_apply measurable_snd.snd hT,
        Measure.restrict_apply (measurable_snd.snd hT), Measure.restrict_apply (measurable_snd.snd hT),
        inter_comm ((fun x : BackgroundSpec.Point I => x.2.2) ⁻¹' T) _] at he
      simpa only [ProbabilityMeasure.coeFn_def, he] using
        (tendsto_const_nhds (x := ν (residueInterval q.val r u v ∩
          (fun x : BackgroundSpec.Point I => x.2.2) ⁻¹' T)))
  exact tendsto_nhds_unique tendsto_const_nhds hw

private theorem existsFrequencyDegree {I : Type*} (N : ℕ → ℕ+) (t : ℕ → I → ℝ)
    (h : BackgroundSpec.HasPolynomialFrequencyGrowth N t) (a : Test I) :
    ∃ D : ℕ, FiniteFrequencyBound N t a D := by
  choose C hC hbound using h
  let L := 1 + ∑ p ∈ a.support, C p.1
  have hL : 1 ≤ L := by
    dsimp only [L]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => zero_le_one.trans (hC p.1))
  obtain ⟨D, hD⟩ := exists_nat_gt L
  refine ⟨D, L, L, hL, hD, zero_le_one.trans hL, Eventually.of_forall fun j p hp => ?_⟩
  let M : ℝ := (N j : ℕ)
  have hM : 1 ≤ M := by
    change (1 : ℝ) ≤ ((N j : ℕ) : ℝ)
    exact_mod_cast (show 1 ≤ (N j : ℕ) from (N j).pos)
  have hpL : C p.1 ≤ L :=
    (Finset.single_le_sum (fun b _ => zero_le_one.trans (hC b.1)) hp).trans
      (le_add_of_nonneg_left zero_le_one)
  exact (hbound p.1 j).trans (mul_le_mul hpL (Real.rpow_le_rpow_of_exponent_le hM hpL)
    (by positivity) (zero_le_one.trans hL))

theorem extractRules : extractRulesStatement := by
  intro I _ N t μ h
  obtain ⟨hg, hμ⟩ := h
  choose D hD using existsFrequencyDegree N t hg
  obtain ⟨φ, hφ, hφlim⟩ := jointlyExtract N t D
  have hp := hφ.tendsto_atTop
  let N' := N ∘ φ
  let t' := t ∘ φ
  have hμ' : ShiftLawSpec.IsPrefixLimitAlong N'
      (fun j => BackgroundSpec.backgroundEmpiricalLaw (N' j) (t' j)) μ :=
    ⟨hμ.1.comp hp, hμ.2.comp hp⟩
  have hg' : BackgroundSpec.HasPolynomialFrequencyGrowth N' t' := by
    intro i
    obtain ⟨C, hC, hh⟩ := hg i
    exact ⟨C, hC, fun j => hh (φ j)⟩
  refine ⟨D, φ, hφ, ⟨hg', hμ'⟩, fun a => ?_⟩
  have hD' : FiniteFrequencyBound N' t' a (D a) := by
    obtain ⟨C, K, hC, hCD, hK, hbound⟩ := hD a
    exact ⟨C, K, hC, hCD, hK, hp.eventually hbound⟩
  obtain ⟨⟨c, hc⟩, hl⟩ := hφlim a
  refine ⟨hD', c, hc, ?_⟩
  rcases hl with ⟨b, hb⟩ | ⟨hd, hdirection⟩
  · exact Or.inl ⟨b, hb, finiteLimit N' t' μ a (D a) c b hμ' hD' hc hb⟩
  · exact Or.inr ⟨hd, hdirection, divergentLimit N' t' μ a (D a) hμ' hD' hd⟩

private theorem momentsFactor {I : Type*} [Countable I] (μ : BackgroundSpec.Law I)
    (h : BackgroundSpec.IsAllowedBackground μ) :
    ∀ (a : Test I) (q : ℕ) [NeZero q] (r : ZMod q) (u v : ℝ),
      restrictedMoment μ a 1 q r u v = (q : ℂ)⁻¹ * restrictedMoment μ a 1 1 0 u v := by
  obtain ⟨N, t, hμ⟩ := h
  obtain ⟨D, φ, _, _, hφ⟩ := extractRules N t μ hμ
  intro a q _ r u v
  obtain ⟨_, c, _, hcases⟩ := hφ a
  rcases hcases with ⟨b, _, _, hf⟩ | ⟨_, _, hz, _⟩
  · rw [hf 1 q r u v, hf 1 1 0 u v]
    simp
  · rw [hz 1 one_ne_zero q r u v, hz 1 one_ne_zero 1 0 u v, mul_zero]

theorem independentResidues : independentResiduesStatement := by
  intro I _ μ h
  let ρ := μ.map (fun x : BackgroundSpec.Point I => x.2)
  let m : ProbabilityMeasure ResidueSpecs.profiniteIntValue :=
    ⟨ResidueSpecs.haarValue, ResidueLimits.uniformResidues.1⟩
  have he : μ = m.prod ρ := by
    apply determinesLaw
    intro a q _ r u v
    rw [momentsFactor μ h a q r u v]
    let A := {z | ResidueSpecs.residueValue q z = r}
    let B : Set (ℝ × (ℤ → I → Circle)) := {y | y.1 ∈ Ioc u v}
    let f (y : ℝ × (ℤ → I → Circle)) := (monomial a y.2 : ℂ)
    have hf : Measurable f :=
      (continuous_subtype_val.comp ((continuousMonomial a).comp continuous_snd)).measurable
    have hB : MeasurableSet B := measurable_fst measurableSet_Ioc
    have hmap := setIntegral_map (μ := μ.toMeasure) (g := fun x : BackgroundSpec.Point I => x.2)
      hB hf.aestronglyMeasurable measurable_snd.aemeasurable
    rw [← ProbabilityMeasure.toMeasure_map] at hmap
    have hq1 : (fun x : BackgroundSpec.Point I => x.2) ⁻¹' B = residueInterval 1 0 u v := by
      ext x
      simp [B, residueInterval, Subsingleton.elim (ResidueSpecs.residueValue 1 x.1) 0]
    rw [hq1] at hmap
    unfold restrictedMoment
    simp only [zpow_one, ProbabilityMeasure.toMeasure_prod]
    change (q : ℂ)⁻¹ * (∫ x in residueInterval 1 0 u v, f x.2 ∂μ.toMeasure) =
      ∫ x in A ×ˢ B, f x.2 ∂(m.toMeasure.prod ρ.toMeasure)
    rw [← hmap]
    rw [show (fun x : BackgroundSpec.Point I => f x.2) =
      fun x => (1 : ℂ) * f x.2 by simp,
      setIntegral_prod_mul (μ := m.toMeasure) (ν := ρ.toMeasure) (fun _ => (1 : ℂ)) f A B,
      integral_const]
    rw [measureReal_restrict_apply_univ]
    change _ = (ResidueSpecs.haarValue.real A • (1 : ℂ)) * _
    rw [measureReal_def, (ResidueLimits.uniformResidues.2.2 _).mp rfl q r,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.real_smul, Complex.ofReal_inv,
      Complex.ofReal_natCast, mul_one]
  refine ⟨?_, ?_⟩
  · have hcomp : ρ.toMeasure = Measure.map Prod.snd μ.toMeasure :=
      ProbabilityMeasure.toMeasure_map _
    rw [← hcomp]
    exact (congrArg ProbabilityMeasure.toMeasure he).trans (ProbabilityMeasure.toMeasure_prod m ρ)
  · obtain ⟨N, t, _, hμ⟩ := h
    exact positionLaw N t μ hμ

end
end ArithmeticShiftLaws.BackgroundFourier
