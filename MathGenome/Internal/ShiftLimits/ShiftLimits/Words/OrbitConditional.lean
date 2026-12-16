import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Words.OrbitConditional
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.Process
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd

open Filter MeasureTheory ProbabilityTheory
open scoped Topology BoundedContinuousFunction

namespace ShiftLimits

noncomputable section

open OrbitConditionalSpec

local instance : MeasurableSpace (ProbabilityMeasure Circle) :=
  borel (ProbabilityMeasure Circle)

local instance : BorelSpace (ProbabilityMeasure Circle) := ⟨rfl⟩

private abbrev CircleLaw := ProbabilityMeasure Circle

/-- Evaluation of the law itself, as a Markov kernel on the space of circle laws. -/
private def lawKernel : Kernel CircleLaw Circle where
  toFun κ := (κ : Measure Circle)
  measurable' := by
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      BorelSpace.measurable_eq isPiSystem_isOpen ?_
    intro s hs
    have hopen : IsOpen s := hs
    refine LowerSemicontinuous.measurable (lowerSemicontinuous_iff_le_liminf.mpr ?_)
    intro κ
    exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto tendsto_id hopen

private instance : IsMarkovKernel lawKernel :=
  ⟨fun κ => show IsProbabilityMeasure (κ : Measure Circle) from inferInstance⟩

private theorem continuous_rotateLaw (ν : CircleLaw) :
    Continuous (fun v => rotateLaw v ν) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr
  intro f
  have h (v : Circle) : ∫ z, f z ∂(rotateLaw v ν : Measure Circle) =
      ∫ z, f (v * z) ∂(ν : Measure Circle) := by
    rw [rotateLaw, ProcessSpec.rotateLaw, ProbabilityMeasure.toMeasure_map]
    exact integral_map (by fun_prop) f.continuous.aestronglyMeasurable
  simp_rw [h]
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ := (ν : Measure Circle))
      (f := fun v z => f (v * z)) (by fun_prop) isCompact_univ)

private theorem norm_law_integral_le (f : Circle →ᵇ ℝ) (κ : CircleLaw) :
    ‖∫ z, f z ∂(κ : Measure Circle)‖ ≤ ‖f‖ := by
  simpa using
    (norm_integral_le_of_norm_le_const (μ := (κ : Measure Circle))
      (Eventually.of_forall f.norm_coe_le_norm))

private theorem integrable_pair_test {A : Type*} [MeasurableSpace A]
    (ξ : Measure (A × Circle)) [IsFiniteMeasure ξ]
    {g : A → ℝ} (hg : Measurable g) {c : ℝ} (hb : ∀ a, ‖g a‖ ≤ c)
    (f : Circle →ᵇ ℝ) :
    Integrable (fun p : A × Circle => g p.1 * f p.2) ξ := by
  have hm : Measurable (fun p : A × Circle => g p.1 * f p.2) :=
    (hg.comp measurable_fst).mul (f.continuous.measurable.comp measurable_snd)
  refine (integrable_const (c * ‖f‖)).mono' hm.aestronglyMeasurable ?_
  exact Eventually.of_forall fun p => by
    rw [norm_mul]
    exact mul_le_mul (hb _) (f.norm_coe_le_norm _) (norm_nonneg _) ((norm_nonneg _).trans (hb p.1))

private theorem integral_conditioning {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → Circle} {Y : Ω → A}
    (hX : Measurable X) (hY : Measurable Y)
    (f : Circle →ᵇ ℝ) {g : A → ℝ} (hg : Measurable g) {c : ℝ} (hb : ∀ a, ‖g a‖ ≤ c) :
    ∫ ω, g (Y ω) * f (X ω) ∂μ =
      ∫ ω, g (Y ω) * (∫ z, f z ∂(conditionalLaw μ X Y ω : Measure Circle)) ∂μ := by
  let F (p : A × Circle) := g p.1 * f p.2
  have hF : StronglyMeasurable F :=
    ((hg.comp measurable_fst).mul (f.continuous.measurable.comp measurable_snd)).stronglyMeasurable
  calc
    _ = ∫ p, F p ∂(μ.map fun ω => (Y ω, X ω)) :=
      (integral_map (hY.prodMk hX).aemeasurable hF.aestronglyMeasurable).symm
    _ = ∫ p, F p ∂(μ.map Y ⊗ₘ condDistrib X Y μ) := by
      rw [compProd_map_condDistrib hY.aemeasurable hX.aemeasurable]
    _ = ∫ a, ∫ z, F (a, z) ∂condDistrib X Y μ a ∂μ.map Y :=
      Measure.integral_compProd (integrable_pair_test _ hg hb f)
    _ = _ := by
      rw [integral_map hY.aemeasurable hF.integral_condDistrib.aestronglyMeasurable]
      simp only [F, conditionalLaw, ProbabilityMeasure.coe_mk, integral_const_mul]

private theorem eq_of_law_tests {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → Circle} {K : Ω → CircleLaw}
    (hX : Measurable X) (hK : Measurable K)
    (htest : ∀ (g : CircleLaw →ᵇ ℝ) (f : Circle →ᵇ ℝ),
      ∫ ω, g (K ω) * f (X ω) ∂μ =
        ∫ ω, g (K ω) * (∫ z, f z ∂(K ω : Measure Circle)) ∂μ) :
    ∀ᵐ ω ∂μ, conditionalLaw μ X K ω = K ω := by
  have hjoint : μ.map (fun ω => (K ω, X ω)) = μ.map K ⊗ₘ lawKernel := by
    apply Measure.ext_of_integral_mul_boundedContinuousFunction
    intro g f
    rw [integral_map (f := fun p : CircleLaw × Circle => g p.1 * f p.2) (hK.prodMk hX).aemeasurable
      ((g.continuous.comp continuous_fst).mul
        (f.continuous.comp continuous_snd)).aestronglyMeasurable,
      Measure.integral_compProd
        (integrable_pair_test _ g.continuous.measurable g.norm_coe_le_norm f)]
    simp only [integral_const_mul]
    rw [integral_map hK.aemeasurable]
    · exact htest g f
    · exact (g.continuous.mul
        (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f)).aestronglyMeasurable
  have hae := condDistrib_ae_eq_of_measure_eq_compProd hK.aemeasurable hX.aemeasurable hjoint
  filter_upwards [ae_of_ae_map hK.aemeasurable hae] with ω hω
  exact ProbabilityMeasure.toMeasure_injective hω

theorem orbitConditional : orbitConditionalStatement := by
  intro Ω _ μ _ X Y ν K hX hY _ hK _ hR hC
  let R (j : ℕ) (ω : Ω) := rotateLaw (Y j ω) ν
  let C (j : ℕ) := conditionalLaw μ X (Y j)
  change TendstoInMeasure μ (fun j ω => LevyProkhorov.ofMeasure (R j ω)) atTop
    (fun ω => LevyProkhorov.ofMeasure (K ω)) at hR
  change TendstoInMeasure μ (fun j ω => LevyProkhorov.ofMeasure (C j ω)) atTop
    (fun ω => LevyProkhorov.ofMeasure (K ω)) at hC
  obtain ⟨r, hr, hr_ae⟩ := hR.exists_seq_tendsto_ae
  obtain ⟨s, hs, hs_ae⟩ := (hC.comp hr.tendsto_atTop).exists_seq_tendsto_ae
  let n := r ∘ s
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun j => R (n j) ω) atTop (𝓝 (K ω)) ∧
      Tendsto (fun j => C (n j) ω) atTop (𝓝 (K ω)) := by
    filter_upwards [hr_ae, hs_ae] with ω hρω hσω
    exact ⟨LevyProkhorov.continuous_toMeasure_probabilityMeasure.continuousAt.tendsto.comp
          (hρω.comp hs.tendsto_atTop),
      LevyProkhorov.continuous_toMeasure_probabilityMeasure.continuousAt.tendsto.comp hσω⟩
  apply eq_of_law_tests hX hK
  intro g f
  let I (κ : CircleLaw) := ∫ z, f z ∂(κ : Measure Circle)
  have hI : Continuous I := ProbabilityMeasure.continuous_integral_boundedContinuousFunction f
  have hG (j : ℕ) : Measurable (fun ω => g (R j ω)) :=
    (g.continuous.comp (continuous_rotateLaw ν)).measurable.comp (hY j)
  have hleft : Tendsto (fun j => ∫ ω, g (R (n j) ω) * f (X ω) ∂μ) atTop
      (𝓝 (∫ ω, g (K ω) * f (X ω) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => ‖g‖ * ‖f‖)
    · intro j
      exact ((hG (n j)).mul (f.continuous.measurable.comp hX)).aestronglyMeasurable
    · exact integrable_const _
    · intro j
      exact Eventually.of_forall fun ω => by
        rw [norm_mul]
        exact mul_le_mul (g.norm_coe_le_norm _) (f.norm_coe_le_norm _)
          (norm_nonneg _) (norm_nonneg _)
    · filter_upwards [hlim] with ω hω
      exact (g.continuous.continuousAt.tendsto.comp hω.1).mul tendsto_const_nhds
  have hright : Tendsto (fun j => ∫ ω, g (R (n j) ω) * I (C (n j) ω) ∂μ) atTop
      (𝓝 (∫ ω, g (K ω) * I (K ω) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => ‖g‖ * ‖f‖)
    · intro j
      have hm : StronglyMeasurable
          (fun y : Circle => ∫ z, f z ∂condDistrib X (Y (n j)) μ y) :=
        StronglyMeasurable.integral_condDistrib
          (f := fun p : Circle × Circle => f p.2)
          (f.continuous.stronglyMeasurable.comp_measurable measurable_snd)
      exact ((hG (n j)).stronglyMeasurable.mul
        (hm.comp_measurable (hY (n j)))).aestronglyMeasurable
    · exact integrable_const _
    · intro j
      exact Eventually.of_forall fun ω => by
        rw [norm_mul]
        exact mul_le_mul (g.norm_coe_le_norm _) (norm_law_integral_le f _)
          (norm_nonneg _) (norm_nonneg _)
    · filter_upwards [hlim] with ω hω
      exact (g.continuous.continuousAt.tendsto.comp hω.1).mul
        (hI.continuousAt.tendsto.comp hω.2)
  have heq (j : ℕ) : ∫ ω, g (R (n j) ω) * f (X ω) ∂μ =
      ∫ ω, g (R (n j) ω) * I (C (n j) ω) ∂μ :=
    integral_conditioning hX (hY (n j)) f
      (g.continuous.comp (continuous_rotateLaw ν)).measurable
      (fun v => g.norm_coe_le_norm (rotateLaw v ν))
  exact tendsto_nhds_unique hleft (hright.congr fun j => (heq j).symm)

end

end ShiftLimits
