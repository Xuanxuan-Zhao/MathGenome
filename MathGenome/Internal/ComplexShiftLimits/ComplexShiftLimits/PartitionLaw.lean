import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Noise
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PartitionLaw
import MathGenome.Internal.ShiftLimits.ShiftLimits.Ranked.StickLaw
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

open Filter MeasureTheory
open scoped Topology BigOperators

namespace ComplexShiftLimits

noncomputable section

open ShiftLimits.ListsSpec (LengthSequence stickInputs stickLengths stickRemainder)

theorem measurableRankedStickLengths : PartitionLawSpec.measurableRankedStickLengthsStatement :=
  ShiftLimits.measurable_rankedLengths.comp ShiftLimits.measurable_stickLengths

theorem measurablePartitionStepProduct :
    PartitionLawSpec.measurablePartitionStepProductStatement.{u} :=
  measurableStepProduct

theorem meanStickRemainder : PartitionLawSpec.meanStickRemainderStatement :=
  ShiftLimits.integral_stickRemainder

private theorem stickLengths_pos {v : ℕ → ℝ} (hv : ∀ i, v i ∈ Set.Ioo (0 : ℝ) 1) (i : ℕ) :
    0 < stickLengths v i :=
  mul_pos (hv i).1 (Finset.prod_pos fun j _ => sub_pos.mpr (hv j).2)

theorem stickLengthsPositiveMassOne : PartitionLawSpec.stickLengthsPositiveMassOneStatement := by
  have hsum := ShiftLimits.ae_tsum_stickLengths
  change ∀ᵐ v ∂(stickInputs : Measure (ℕ → ℝ)), (∑' i, stickLengths v i) = 1 at hsum
  filter_upwards [ShiftLimits.ae_stickInputs_mem_openUnitInterval, hsum] with v hv hsum
  exact ⟨stickLengths_pos hv, hsum⟩

theorem poissonDirichletOneParts : PartitionLawSpec.poissonDirichletOnePartsStatement := by
  change ∀ᵐ a ∂(poissonDirichletOne : Measure LengthSequence),
    (∀ i, a i ∈ Set.Ioc (0 : ℝ) 1) ∧ (∑' i, a i) = 1
  have hpos : ∀ᵐ a ∂(poissonDirichletOne : Measure LengthSequence), ∀ i, 0 < a i := by
    change ∀ᵐ a ∂((stickInputs : Measure (ℕ → ℝ)).map (fun v => ShiftLimits.rankedLengths (stickLengths v))), ∀ i, 0 < a i
    rw [ae_map_iff measurableRankedStickLengths.aemeasurable]
    · filter_upwards [ShiftLimits.ae_stickInputs_mem_openUnitInterval] with v hv i
      have hmem := ShiftLimits.stickLengths_memℓp (fun j => Set.Ioo_subset_Icc_self (hv j))
      rw [ShiftLimits.rankedLengths_apply hmem (fun j => (stickLengths_pos hv j).le)]
      exact (ShiftLimits.lt_rankedLength_iff hmem le_rfl i).mpr
        ⟨Fin.valEmbedding, fun j => stickLengths_pos hv j⟩
    · rw [show {a : LengthSequence | ∀ i, 0 < a i} =
          ⋂ i : ℕ, {a : LengthSequence | 0 < a i} from by ext a; simp]
      exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const
        ((lp.lipschitzWith_one_eval (E := fun _ : ℕ => ℝ) 1 i).continuous.measurable)
  have hmass : ∀ᵐ a ∂(poissonDirichletOne : Measure LengthSequence), (∑' i, a i) = 1 := by
    have hm : Measurable (fun a : LengthSequence => ∑' i, a i) := by
      apply measurable_of_tendsto_metrizable (f := fun n a => ∑ i ∈ Finset.range n, a i)
      · intro n
        exact (Finset.range n).measurable_fun_sum fun i _ =>
          (lp.lipschitzWith_one_eval (E := fun _ : ℕ => ℝ) 1 i).continuous.measurable
      · rw [tendsto_pi_nhds]
        exact fun a => (Memℓp.summable_of_one a.property).hasSum.tendsto_sum_nat
    apply (mem_ae_iff_prob_eq_one (measurableSet_eq_fun hm measurable_const)).mpr
    exact ShiftLimits.poissonDirichletOne_mass_one
  filter_upwards [hpos, hmass] with a ha hmass
  refine ⟨fun i => ⟨ha i, ?_⟩, hmass⟩
  rw [← hmass]
  exact (Memℓp.summable_of_one a.property).le_tsum i (fun j _ => (ha j).le)

private theorem mapsTo_noiseClass_of_stepLaws {E : Type*} [CommMonoid E]
    [MeasurableSpace E] [TopologicalSpace E] [BorelSpace E]
    {f : E → E} (hf : Continuous f)
    (h : ∀ (K : PartSize → E), IsIntervalStepMark K →
      (stepNoiseLaw K).map f ∈ noiseClass) :
    Set.MapsTo (fun ρ : ProbabilityMeasure E => ρ.map f) noiseClass noiseClass := by
  apply closure_minimal _ (isClosed_closure.preimage (ProbabilityMeasure.continuous_map hf))
  rintro ρ ⟨K, hK, rfl⟩
  exact h K hK

private theorem mapMonoid_mem_noiseClass {E : Type*} [CommMonoid E]
    [MeasurableSpace E] [MetricSpace E] [BorelSpace E] [MeasurableMul₂ E]
    (f : E →* E) (hf : Continuous f) {ρ : ProbabilityMeasure E} (hρ : ρ ∈ noiseClass) :
    ρ.map f ∈ noiseClass := by
  refine mapsTo_noiseClass_of_stepLaws hf (fun K hK => ?_) hρ
  have hstep : IsIntervalStepMark (f ∘ K) := by
    obtain ⟨⟨cuts, hc⟩, δ, hδ, hnear⟩ := hK
    exact ⟨⟨cuts, fun x y h => congrArg f (hc x y h)⟩,
      ⟨δ, hδ, fun x hx => by simp [hnear x hx]⟩⟩
  apply subset_closure
  refine ⟨f ∘ K, hstep, ?_⟩
  apply Subtype.ext
  change (poissonDirichletOne : Measure LengthSequence).map (stepProduct (f ∘ K)) =
    ((poissonDirichletOne : Measure LengthSequence).map (stepProduct K)).map f
  rw [Measure.map_map hf.measurable (measurableStepProduct hK)]
  congr 1
  funext a
  change (∏ᶠ i, extendMark (f ∘ K) (a i)) = f (∏ᶠ i, extendMark K (a i))
  rw [map_finprod f (finiteStepSupport hK a)]
  congr 1
  funext i
  simp only [extendMark, NoiseSpec.extendMark]
  split <;> simp [*]

theorem zpowLawMemCircleNoise : PartitionLawSpec.zpowLawMemCircleNoiseStatement := by
  intro b ρ hρ
  exact mapMonoid_mem_noiseClass (zpowGroupHom b : Circle →* Circle)
    (continuous_id.zpow b) hρ

theorem zpowLawMemTorusNoise : PartitionLawSpec.zpowLawMemTorusNoiseStatement := by
  intro l b ρ hρ
  exact mapMonoid_mem_noiseClass (zpowGroupHom b : Torus l →* Torus l)
    (continuous_id.zpow b) hρ

/-- Round down to a multiple of the mesh of size one over `n + 1`. -/
private def gridMass (n : ℕ) (x : ℝ) : ℝ :=
  (⌊(n + 1 : ℝ) * x⌋₊ : ℝ) / (n + 1)

private theorem gridMass_zero_of_small (n : ℕ) {x : ℝ} (hx : x < 1 / (n + 1 : ℝ)) :
    gridMass n x = 0 := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have h := (lt_div_iff₀ hn).mp hx
  rw [gridMass, Nat.floor_eq_zero.mpr (by simpa [mul_comm] using h)]
  simp

private theorem gridMass_eq_of_same_cell (n : ℕ) (x y : PartSize)
    (h : ∀ j ∈ Finset.range (n + 3),
      ((x : ℝ) < (j : ℝ) / (n + 1) ↔ (y : ℝ) < (j : ℝ) / (n + 1))) :
    gridMass n x = gridMass n y := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  let j := ⌊(n + 1 : ℝ) * x.val⌋₊
  have hj : j ≤ n + 1 := by
    apply Nat.floor_le_of_le
    rw [Nat.cast_add, Nat.cast_one]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left x.property.2 hn.le
  have hx := (Nat.floor_eq_iff (mul_nonneg hn.le x.property.1.le)).mp (rfl : ⌊_⌋₊ = j)
  change (j : ℝ) ≤ (n + 1 : ℝ) * x.val ∧ (n + 1 : ℝ) * x.val < (j : ℝ) + 1 at hx
  have hleft : (j : ℝ) / (n + 1) ≤ (x : ℝ) :=
    (div_le_iff₀ hn).mpr (by rw [mul_comm]; exact hx.1)
  have hright : (x : ℝ) < ((j + 1 : ℕ) : ℝ) / (n + 1) :=
    (lt_div_iff₀ hn).mpr (by rw [mul_comm, Nat.cast_add, Nat.cast_one]; exact hx.2)
  have hfloor : ⌊(n + 1 : ℝ) * y.val⌋₊ = j := by
    apply (Nat.floor_eq_iff (mul_nonneg hn.le y.property.1.le)).mpr
    constructor
    · rw [mul_comm, ← div_le_iff₀ hn]
      exact le_of_not_gt (fun hy => (not_lt_of_ge hleft) ((h j (Finset.mem_range.mpr (by omega))).mpr hy))
    · rw [mul_comm, ← lt_div_iff₀ hn]
      simpa only [Nat.cast_add, Nat.cast_one] using
        (h (j + 1) (Finset.mem_range.mpr (by omega))).mp hright
  change (j : ℝ) / (n + 1) = (⌊(n + 1 : ℝ) * y.val⌋₊ : ℝ) / (n + 1)
  rw [hfloor]

private theorem gridMass_nonneg (n : ℕ) (x : ℝ) : 0 ≤ gridMass n x := by
  unfold gridMass
  positivity

private theorem gridMass_le (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : gridMass n x ≤ x := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  exact (div_le_iff₀ hn).mpr (by
    exact (Nat.floor_le (mul_nonneg hn.le hx)).trans_eq (mul_comm _ _))

private theorem tendsto_gridMass {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n => gridMass n x) atTop (𝓝 x) := by
  have hlow (n : ℕ) : x - 1 / (n + 1 : ℝ) ≤ gridMass n x := by
    have hn : (0 : ℝ) < n + 1 := by positivity
    apply (le_div_iff₀ hn).mpr
    rw [sub_mul, div_mul_cancel₀ _ hn.ne', mul_comm x]
    linarith [Nat.lt_floor_add_one ((n + 1 : ℝ) * x)]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds hlow
    (fun n => gridMass_le n hx)
  simpa using (tendsto_const_nhds (x := x)).sub
    (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝 0))

private def gridMark {E : Type*} [Mul E] (χ : ℝ → E) (K : PartSize → E) (n : ℕ) :
    PartSize → E := fun x => χ (gridMass n x) * K x

private theorem gridMark_isStep {E : Type*} [MulOneClass E] {K : PartSize → E}
    (hK : IsIntervalStepMark K) {χ : ℝ → E} (hχ : χ 0 = 1) (n : ℕ) :
    IsIntervalStepMark (gridMark χ K n) := by
  classical
  obtain ⟨⟨cuts, hc⟩, δ, hδ, hnear⟩ := hK
  refine ⟨⟨cuts ∪ (Finset.range (n + 3)).image
      (fun j : ℕ => (j : ℝ) / (n + 1)), ?_⟩,
    ⟨min δ (1 / (2 * (n + 1 : ℝ))), lt_min hδ (by positivity), ?_⟩⟩
  · intro x y h
    have hk := hc x y (fun t ht => h t (Finset.mem_union_left _ ht))
    have hg := gridMass_eq_of_same_cell n x y fun j hj =>
      (h _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj))).1
    simp only [gridMark, hk, hg]
  · intro x hx
    have hn : (0 : ℝ) < n + 1 := by positivity
    have hsmall : (x : ℝ) < 1 / (n + 1 : ℝ) :=
      (hx.trans (min_le_right _ _)).trans_lt (one_div_lt_one_div_of_lt hn (by linarith))
    simp [gridMark, gridMass_zero_of_small n hsmall, hχ, hnear x (hx.trans (min_le_left _ _))]

private theorem stepProduct_gridMark {E : Type*} [CommMonoid E] {K : PartSize → E}
    (hK : IsIntervalStepMark K) {χ : ℝ → E} (hzero : χ 0 = 1)
    (hadd : ∀ s t, χ (s + t) = χ s * χ t)
    (a : LengthSequence) (ha : ∀ i, a i ∈ Set.Ioc (0 : ℝ) 1) (n : ℕ) :
    stepProduct (gridMark χ K n) a = χ (∑' i, gridMass n (a i)) * stepProduct K a := by
  classical
  have hlim : Tendsto (fun i : ℕ => a i) atTop (𝓝 0) := by
    rw [← Nat.cofinite_eq_atTop]
    exact (Memℓp.summable_of_one a.property).tendsto_cofinite_zero
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hlim.eventually_lt_const (show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity))
  have hq : ∀ i ∉ Finset.range N, gridMass n (a i) = 0 := by
    intro i hi
    exact gridMass_zero_of_small n (hN i (by simpa using hi))
  have hs : (Function.mulSupport fun i => χ (gridMass n (a i))) ⊆ ↑(Finset.range N) := by
    intro i hi
    by_contra hn
    apply hi
    change χ (gridMass n (a i)) = 1
    rw [hq i hn, hzero]
  have hχprod (s : Finset ℕ) : (∏ i ∈ s, χ (gridMass n (a i))) =
      χ (∑ i ∈ s, gridMass n (a i)) := by
    induction s using Finset.induction_on with
    | empty => simp [hzero]
    | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, hadd, ih]
  change (∏ᶠ i, extendMark (gridMark χ K n) (a i)) =
    χ (∑' i, gridMass n (a i)) * (∏ᶠ i, extendMark K (a i))
  have heq (i : ℕ) : extendMark (gridMark χ K n) (a i) =
      χ (gridMass n (a i)) * extendMark K (a i) := by
    simp [extendMark, NoiseSpec.extendMark, ha i, gridMark]
  simp_rw [heq]
  rw [finprod_mul_distrib ((Finset.range N).finite_toSet.subset hs) (finiteStepSupport hK a),
    finprod_eq_prod_of_mulSupport_subset _ hs, hχprod, tsum_eq_sum hq]

private theorem map_mul_mem_noiseClass {E : Type*} [CommMonoid E] [MeasurableSpace E]
    [MetricSpace E] [BorelSpace E] [ContinuousMul E] [MeasurableMul₂ E]
    {χ : ℝ → E} (hχ : Continuous χ) (hzero : χ 0 = 1)
    (hadd : ∀ s t, χ (s + t) = χ s * χ t)
    {ρ : ProbabilityMeasure E} (hρ : ρ ∈ noiseClass) :
    ρ.map (fun z => χ 1 * z) ∈ noiseClass := by
  have hmul : Continuous (fun z => χ 1 * z) := continuous_const.mul continuous_id
  refine mapsTo_noiseClass_of_stepLaws hmul (fun K hK => ?_) hρ
  have hstep := gridMark_isStep hK hzero
  have hmeas := measurableStepProduct hK
  have hdist := tendstoInDistribution_of_ae_tendsto (l := atTop)
    (μ' := (poissonDirichletOne : Measure LengthSequence))
    (X := fun n => stepProduct (gridMark χ K n))
    (Z := fun a => χ 1 * stepProduct K a)
    (fun n => (measurableStepProduct (hstep n)).aemeasurable)
    (hmul.measurable.comp hmeas).aemeasurable ?_
  · have hlim := hdist.tendsto
    change Tendsto (fun n => stepNoiseLaw (gridMark χ K n)) atTop
      (𝓝 (poissonDirichletOne.map (fun a => χ 1 * stepProduct K a))) at hlim
    have heq : poissonDirichletOne.map (fun a => χ 1 * stepProduct K a) =
        (stepNoiseLaw K).map (fun z => χ 1 * z) := by
      apply Subtype.ext
      exact (Measure.map_map hmul.measurable hmeas).symm
    rw [← heq]
    exact mem_closure_of_tendsto hlim (.of_forall fun n => ⟨_, hstep n, rfl⟩)
  · have hparts := poissonDirichletOneParts
    change ∀ᵐ a ∂(poissonDirichletOne : Measure LengthSequence),
      (∀ i, a i ∈ Set.Ioc (0 : ℝ) 1) ∧ (∑' i, a i) = 1 at hparts
    filter_upwards [hparts] with a ⟨ha, hsum⟩
    have hgrid := tendsto_tsum_of_dominated_convergence
      (f := fun n i => gridMass n (a i)) (Memℓp.summable_of_one a.property)
      (fun i => tendsto_gridMass (ha i).1.le) (.of_forall fun n i => by
        rw [Real.norm_eq_abs, abs_of_nonneg (gridMass_nonneg n (a i))]
        exact gridMass_le n (ha i).1.le)
    rw [hsum] at hgrid
    simpa only [stepProduct_gridMark hK hzero hadd a ha, Function.comp_apply] using
      (hχ.continuousAt.tendsto.comp hgrid).mul_const (stepProduct K a)

theorem rotateLawMemCircleNoise : PartitionLawSpec.rotateLawMemCircleNoiseStatement := by
  intro v ρ hρ
  obtain ⟨t, rfl⟩ := Circle.exp_surjective v
  let χ := fun x : ℝ => Circle.exp (t * x)
  have hχ : Continuous χ := Circle.exp.continuous.comp (continuous_const.mul continuous_id)
  have hzero : χ 0 = 1 := by simp [χ]
  have hadd : ∀ s a, χ (s + a) = χ s * χ a := by simp [χ, mul_add, Circle.exp_add]
  simpa [χ, rotateLaw, ShiftLimits.ProcessSpec.rotateLaw, NoiseSpec.circleNoise] using
    map_mul_mem_noiseClass hχ hzero hadd hρ

theorem rotateTorusLawMemNoise : PartitionLawSpec.rotateTorusLawMemNoiseStatement := by
  intro l v ρ hρ
  let χ (x : ℝ) : Torus l := fun i => Circle.exp (Complex.arg (v i) * x)
  have hχ : Continuous χ := continuous_pi fun i =>
    Circle.exp.continuous.comp (continuous_const.mul continuous_id)
  have hzero : χ 0 = 1 := by ext i; simp [χ]
  have hadd : ∀ s t, χ (s + t) = χ s * χ t := by
    intro s t
    funext i
    simp [χ, mul_add, Circle.exp_add]
  have hv : χ 1 = v := by funext i; simp [χ, Circle.exp_arg]
  simpa [hv, rotateTorusLaw, NoiseSpec.rotateTorusLaw, NoiseSpec.torusNoise] using
    map_mul_mem_noiseClass hχ hzero hadd hρ

end
end ComplexShiftLimits
