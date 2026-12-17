import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.NoiseRepresentation
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.StepApproximation
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.RemoveLinear
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace ComplexShiftLimits

open NoiseRepresentationSpec NoiseDataSpec MarkExtractionSpec MarkedLimitSpec
open ShiftLimits.ListsSpec (LengthSequence)

open private rotatedNoiseLaw_rotate from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.StepApproximation
open private map_withDensity_comp from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MarkExtraction
open private circle_dist_mul_right from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.RemoveLinear

noncomputable section

private theorem prescribedOfExtracted {m : ℕ → Measure MarkedPart}
    {μ : Measure MarkedPart} {B : JumpMeasure} {γ : Circle} {δ : ℕ → ℝ}
    (h : HasMarkLimits m μ B γ δ) : PrescribedMarkLimits m μ B γ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

private theorem existsNoiseComponents (μ : Measure MarkedPart) (B : JumpMeasure)
    (hμ : IsNoiseIntensity μ) :
    ∃ (κ : Kernel PartSize Angle) (_ : IsMarkovKernel κ)
      (Q : MarkedPartition → ℝ) (J : ProbabilityMeasure Circle),
      IsNoiseDisintegration μ κ ∧ IsCompensatedPartitionSum μ 1 κ Q ∧ IsJumpLaw B J := by
  obtain ⟨κ, hMarkov, _, hκ⟩ := noiseDisintegration μ hμ.1
  let := hMarkov
  obtain ⟨Q, hQ⟩ := Compensation.compensatedSum μ κ hμ hκ 1 zero_lt_one le_rfl
  obtain ⟨J, hJ, _⟩ := jumpLawExistsUnique B
  exact ⟨κ, hMarkov, Q, J, hκ, hQ, hJ⟩

theorem primeNoiseRepresentation : primeNoiseRepresentationStatement := by
  intro N g hN hp hE ρ φ hφ hρ
  let N' := N ∘ φ
  let g' := g ∘ φ
  have hN' : Tendsto (fun j => (N' j : ℕ)) atTop atTop := hN.comp hφ.tendsto_atTop
  have hp' (p : ℕ) (h : p.Prime) : Tendsto (fun j => g' j p) atTop (𝓝 1) :=
    (hp p h).comp hφ.tendsto_atTop
  obtain ⟨C, hC⟩ := hE
  have hE' : ∃ C : ℝ, ∀ j, ShiftSpec.delta (N' j) (g' j) 1 ≤ C :=
    ⟨C, fun j => hC (φ j)⟩
  have hmul (j : ℕ) : ShiftSpec.IsCompletelyMultiplicative (fun n => g' j n) :=
    fun m n => ShiftLimits.Phase.map_mul (g' j) m.pos n.pos
  obtain ⟨ψ, μ, B, γ, δ, hψ, hm, _⟩ := primeMarkExtraction N' g' hN' hmul hp' hE'
  obtain ⟨κ, hMarkov, Q, J, hκ, hQ, hJ⟩ := existsNoiseComponents μ B hm.1
  let := hMarkov
  have hlim := primeMarkedLimit (N' ∘ ψ) (g' ∘ ψ) (hN'.comp hψ.tendsto_atTop)
    (fun p h => (hp' p h).comp hψ.tendsto_atTop) ⟨C, fun j => hC (φ (ψ j))⟩
    μ B γ (prescribedOfExtracted hm) κ Q J hκ hQ hJ
  exact ⟨μ, B, γ, κ, hMarkov, Q, J, hm.1, hκ, hQ, hJ,
    tendsto_nhds_unique (hρ.comp hψ.tendsto_atTop) hlim⟩

theorem noiseRepresentationMemCircleNoise : noiseRepresentationMemCircleNoiseStatement :=
  representedNoiseMemCircleNoise

private theorem boundedStepRepresentation (K : ℕ → PartSize → Circle)
    (ρ : ProbabilityMeasure Circle) (hK : ∀ j, IsIntervalStepMark (K j))
    (C : ℝ≥0) (hC : ∀ j, stepEnergy (K j) ≤ (C : ℝ≥0∞))
    (hρ : Tendsto (fun j => stepNoiseLaw (K j)) atTop (𝓝 ρ)) :
    IsRepresentedNoise ρ := by
  obtain ⟨φ, μ, B, γ, δ, hφ, hm⟩ := stepMarkLimitsSubsequence K hK C hC
  obtain ⟨κ, hMarkov, Q, J, hκ, hQ, hJ⟩ := existsNoiseComponents μ B hm.1
  let := hMarkov
  have hlim := stepMarkedLimit (K ∘ φ) (fun j => hK (φ j)) ⟨C, fun j => hC (φ j)⟩
    μ B γ (prescribedOfExtracted hm) κ Q J hκ hQ hJ
  exact ⟨μ, B, γ, κ, hMarkov, Q, J, hm.1, hκ, hQ, hJ,
    tendsto_nhds_unique (hρ.comp hφ.tendsto_atTop) hlim⟩

private theorem sizeIntensity_map_val :
    NoiseDataSpec.sizeIntensity.map (Subtype.val : PartSize → ℝ) =
      RemoveLinearSpec.partIntensity := by
  let v : PartSize → ℝ := Subtype.val
  have hv : MeasurableEmbedding v := MeasurableEmbedding.subtype_coe measurableSet_Ioc
  unfold NoiseDataSpec.sizeIntensity RemoveLinearSpec.partIntensity
  change ((volume.comap v).withDensity ((fun x : ℝ => ENNReal.ofReal x⁻¹) ∘ v)).map v = _
  have hw : Measurable (fun x : ℝ => ENNReal.ofReal x⁻¹) := measurable_id.inv.ennreal_ofReal
  rw [map_withDensity_comp hv.measurable _ hw, hv.map_comap,
    show range v = Ioc 0 1 from Subtype.range_coe]

private theorem stepEnergy_eq_ambient {K : PartSize → Circle} (hK : IsIntervalStepMark K) :
    stepEnergy K =
      ∫⁻ x, ENNReal.ofReal (Complex.arg ((extendMark K x : Circle) : ℂ) ^ 2)
        ∂RemoveLinearSpec.partIntensity := by
  change NoiseDataSpec.stepEnergy K =
    ∫⁻ x, ENNReal.ofReal (Complex.arg ((extendMark K x : Circle) : ℂ) ^ 2)
      ∂RemoveLinearSpec.partIntensity
  rw [stepEnergyIntegral hK, ← sizeIntensity_map_val, lintegral_map]
  · apply lintegral_congr
    intro x
    change ENNReal.ofReal ((NoiseDataSpec.principalAngle (K x) : ℝ) ^ 2) =
      ENNReal.ofReal (Complex.arg ((NoiseSpec.extendMark K x : Circle) : ℂ) ^ 2)
    rw [NoiseSpec.extendMark, dite_eq_left x.property]
    rfl
  · exact (((Complex.measurable_arg.comp measurable_subtype_coe).comp
      (measurableExtendMark hK)).pow_const 2).ennreal_ofReal
  · exact measurable_subtype_coe

private theorem tendsto_map_of_mean_distance (ν : ProbabilityMeasure LengthSequence)
    {f g : ℕ → LengthSequence → Circle} (hf : ∀ j, Measurable (f j))
    (hg : ∀ j, Measurable (g j)) {ρ : ProbabilityMeasure Circle}
    (hρ : Tendsto (fun j => ν.map (g j)) atTop (𝓝 ρ))
    {e : ℕ → ℝ≥0∞} (he : Tendsto e atTop (𝓝 0))
    (herr : ∀ j, (∫⁻ t, ENNReal.ofReal (dist (f j t) (g j t)) ∂(ν : Measure _)) ≤ e j) :
    Tendsto (fun j => ν.map (f j)) atTop (𝓝 ρ) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  intro F hbounded ⟨D, hD⟩
  let F' : Circle →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨F, hD.continuous⟩
  have hlim := tendsto_iff_forall_lipschitz_integral_tendsto.mp hρ F hbounded ⟨D, hD⟩
  have hdist (j : ℕ) :
      edist (∫ z, F z ∂(ν.map (f j) : Measure _)) (∫ z, F z ∂(ν.map (g j) : Measure _)) ≤
        (D : ℝ≥0∞) * e j := by
    change edist (∫ z, F z ∂(ν : Measure _).map (f j))
      (∫ z, F z ∂(ν : Measure _).map (g j)) ≤ _
    rw [integral_map (hf j).aemeasurable hD.continuous.aestronglyMeasurable,
      integral_map (hg j).aemeasurable hD.continuous.aestronglyMeasurable]
    have hi (u : LengthSequence → Circle) (hu : Measurable u) :
        Integrable (F ∘ u) (ν : Measure _) := by
      let := (ν : Measure LengthSequence).isFiniteMeasure_map u
      exact (integrable_map_measure F'.continuous.aestronglyMeasurable hu.aemeasurable).mp
        (F'.integrable (μ := (ν : Measure LengthSequence).map u))
    apply (edist_integral_le_lintegral_edist (hi _ (hf j)) (hi _ (hg j))).trans
    calc
      (∫⁻ t, edist (F (f j t)) (F (g j t)) ∂(ν : Measure _)) ≤
          ∫⁻ t, (D : ℝ≥0∞) * ENNReal.ofReal (dist (f j t) (g j t)) ∂(ν : Measure _) :=
        lintegral_mono fun t => by simpa only [← edist_dist] using hD (f j t) (g j t)
      _ ≤ (D : ℝ≥0∞) * e j := by
        rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
        exact mul_le_mul_right (herr j) _
  have heD := ENNReal.Tendsto.const_mul he (a := (D : ℝ≥0∞)) (Or.inr ENNReal.coe_ne_top)
  rw [mul_zero] at heD
  have hzero := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds heD
    (Eventually.of_forall fun j => zero_le (a := edist
      (∫ z, F z ∂(ν.map (g j) : Measure _)) (∫ z, F z ∂(ν.map (f j) : Measure _))))
    (Eventually.of_forall fun j => (edist_comm _ _).trans_le (hdist j))
  apply hlim.congr_dist
  simpa only [Function.comp_def, dist_edist, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hzero

theorem circleNoiseRepresentation : circleNoiseRepresentationStatement := by
  intro ρ hρ hSt
  change ρ ∈ closure {ρ' | ∃ K : PartSize → Circle, IsIntervalStepMark K ∧ stepNoiseLaw K = ρ'} at hρ
  obtain ⟨laws, hlaws, hlim⟩ := mem_closure_iff_seq_limit.mp hρ
  choose K hK hEq using hlaws
  have hlimK : Tendsto (fun j => stepNoiseLaw (K j)) atTop (𝓝 ρ) := by
    simpa only [hEq] using hlim
  obtain ⟨J₀, C, a, L, hC, hL⟩ := removeLinearPhase K ρ hK hlimK hSt
  -- Keep the tail with uniformly bounded angle energy and extract its rotations.
  obtain ⟨v, φ, hφ, hv⟩ := CompactSpace.tendsto_subseq (fun j => Circle.exp (-a (j + J₀)))
  let s (j : ℕ) := φ j + J₀
  have hs : Tendsto s atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_add_right (φ j) J₀) hφ.tendsto_atTop
  have htail (j : ℕ) : J₀ ≤ s j := Nat.le_add_left _ _
  have hstep (j : ℕ) := (hL (s j) (htail j)).1
  have henergy (j : ℕ) : stepEnergy (L (s j)) ≤ (C.toNNReal : ℝ≥0∞) := by
    rw [ENNReal.coe_toNNReal hC.ne, stepEnergy_eq_ambient (hstep j)]
    exact (hL (s j) (htail j)).2.2.2.2.2
  let ν := NoiseSpec.poissonDirichletOne
  let f (j : ℕ) (t : LengthSequence) := stepProduct (L (s j)) t
  let g (j : ℕ) (t : LengthSequence) := stepProduct (K (s j)) t * v
  have hf (j : ℕ) : Measurable (f j) := measurableStepProduct (hstep j)
  have hg (j : ℕ) : Measurable (g j) := (measurableStepProduct (hK (s j))).mul_const v
  have hg_lim : Tendsto (fun j => ν.map (g j)) atTop (𝓝 (rotateLaw v ρ)) := by
    have hmap := (ProbabilityMeasure.continuous_map (f := fun z : Circle => v * z)
      (continuous_const.mul continuous_id)).continuousAt.tendsto.comp (hlimK.comp hs)
    apply hmap.congr'
    filter_upwards with j
    apply ProbabilityMeasure.toMeasure_injective
    change ((ν : Measure _).map (stepProduct (K (s j)))).map (fun z => v * z) =
      (ν : Measure _).map (g j)
    have hm : Measurable (fun z : Circle => v * z) := measurable_const.mul measurable_id
    rw [Measure.map_map hm (measurableStepProduct (hK (s j)))]
    congr 1
    funext t
    exact mul_comm _ _
  have hrecip : Tendsto (fun j => ((s j + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
    ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_atTop_mono
      (fun j => Nat.le_add_right (s j) 1) hs)
  have hv_dist : Tendsto (fun j => ENNReal.ofReal (dist (Circle.exp (-a (s j))) v)) atTop (𝓝 0) :=
    by simpa only [ENNReal.ofReal_zero, Function.comp_apply, s] using
      ENNReal.tendsto_ofReal (tendsto_iff_dist_tendsto_zero.mp hv)
  have he := hrecip.add hv_dist
  rw [add_zero] at he
  -- Evaluate the approximating and rotated products on the same partition.
  have hf_lim := tendsto_map_of_mean_distance ν hf hg hg_lim he (fun j => by
    let w := Circle.exp (-a (s j))
    let P := stepProduct (K (s j))
    calc
      (∫⁻ t, ENNReal.ofReal (dist (f j t) (g j t)) ∂(ν : Measure _)) ≤
          ∫⁻ t, ENNReal.ofReal (dist (f j t) (P t * w)) + ENNReal.ofReal (dist w v)
            ∂(ν : Measure _) := by
        apply lintegral_mono
        intro t
        change ENNReal.ofReal (dist (f j t) (g j t)) ≤
          ENNReal.ofReal (dist (f j t) (P t * w)) + ENNReal.ofReal (dist w v)
        rw [← ENNReal.ofReal_add dist_nonneg dist_nonneg]
        apply ENNReal.ofReal_le_ofReal
        change dist (f j t) (P t * v) ≤ _
        exact (dist_triangle _ (P t * w) _).trans (by
          rw [mul_comm (P t) w, mul_comm (P t) v, circle_dist_mul_right])
      _ ≤ _ := by
        rw [lintegral_add_left ((hf j).dist ((measurableStepProduct (hK (s j))).mul_const w)).ennreal_ofReal,
          lintegral_const, measure_univ, mul_one]
        exact add_le_add (hL (s j) (htail j)).2.2.2.1 le_rfl)
  obtain ⟨μ, B, γ, κ, hMarkov, Q, J, hμ, hκ, hQ, hJ, hrep⟩ :=
    boundedStepRepresentation (L ∘ s) (rotateLaw v ρ) hstep C.toNNReal henergy hf_lim
  let := hMarkov
  refine ⟨μ, B, v⁻¹ * γ, κ, hMarkov, Q, J, hμ, hκ, hQ, hJ, ?_⟩
  have hinv : rotateLaw v⁻¹ (rotateLaw v ρ) = ρ := by
    apply ProbabilityMeasure.toMeasure_injective
    change (((ρ : Measure Circle).map (fun z => v * z)).map (fun z => v⁻¹ * z)) = ρ
    have hv' (u : Circle) : Measurable (fun z : Circle => u * z) :=
      measurable_const.mul measurable_id
    rw [Measure.map_map (hv' v⁻¹) (hv' v)]
    simp only [Function.comp_def, inv_mul_cancel_left, Measure.map_id']
  exact hinv.symm.trans ((congrArg (rotateLaw v⁻¹) hrep).trans
    (rotatedNoiseLaw_rotate v⁻¹ γ J κ Q hQ))

end

end ComplexShiftLimits
