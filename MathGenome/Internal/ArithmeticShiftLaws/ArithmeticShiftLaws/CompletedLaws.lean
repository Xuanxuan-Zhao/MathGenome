import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CompletedLaws
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.KernelSampling
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConditionalLaws
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CountableFactors

open Filter MeasureTheory MeasurableSpace ProbabilityTheory Set
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace ArithmeticShiftLaws.CompletedLaws

open OrdinaryV89.ApDisintegration.Specs (Disintegrates)
open ComplexShiftLimits.EntropySpec (IsConditionalLaw)

theorem standardBorelL2Separable : CompletedLawsSpecs.StandardBorelL2Separable.{u} :=
  ComplexShiftLimits.CountableFactors.standardBorelL2Separable

theorem countablyGeneratedModuloNull : CompletedLawsSpecs.CountablyGeneratedModuloNull.{u} :=
  ComplexShiftLimits.CountableFactors.countablyGeneratedModuloNull

theorem measurableVersion : CompletedLawsSpecs.MeasurableVersion.{u, v} :=
  ComplexShiftLimits.CountableFactors.measurableVersion

theorem borelVersions : CompletedLawsSpecs.BorelVersions.{u, v, w} :=
  ComplexShiftLimits.CountableFactors.borelVersions

theorem factorization : CompletedLawsSpecs.Factorization.{u, v, w} :=
  ComplexShiftLimits.CountableFactors.factorization

theorem borelFactorizations : CompletedLawsSpecs.BorelFactorizations.{u, v, w, z} :=
  ComplexShiftLimits.CountableFactors.borelFactorizations

theorem moduloNullLaw : CompletedLawsSpecs.ModuloNullLaw.{u, v} :=
  ComplexShiftLimits.ConditionalLaws.moduloNullLaw

theorem measurableProbabilityEvaluations : CompletedLawsSpecs.MeasurableProbabilityEvaluations := by
  intro V Y _ _ K
  constructor
  · intro hK s hs
    exact (Measure.measurable_coe hs).comp (measurable_subtype_coe.comp hK)
  · intro h
    exact (Measure.measurable_of_measurable_coe (fun v => (K v : Measure Y)) h).subtype_mk

private theorem measurable_from_completion {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) : @Measurable (NullMeasurableSpace Ω μ) Ω _ mΩ id :=
  fun _ hs => hs.nullMeasurableSet

private theorem map_completion_restrict {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    {s : Set Ω} (hs : MeasurableSet s) :
    @Measure.map (NullMeasurableSpace Ω μ) Ω _ mΩ id (μ.completion.restrict s) = μ.restrict s := by
  have hmap : @Measure.map (NullMeasurableSpace Ω μ) Ω _ mΩ id μ.completion = μ := by
    apply Measure.ext
    intro a ha
    exact (Measure.map_apply (measurable_from_completion μ) ha).trans (μ.completion_apply a)
  exact (Measure.restrict_map (μ := μ.completion) (measurable_from_completion μ) hs).symm.trans
    (congrArg (fun ν : Measure Ω => ν.restrict s) hmap)

private theorem setLIntegral_completion_congr {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    {t t₀ : Set Ω} (ht₀ : MeasurableSet t₀) (ht : t =ᵐ[μ] t₀)
    {f f₀ : Ω → ℝ≥0∞} (hf₀ : Measurable f₀) (hf : f =ᵐ[μ] f₀) :
    (∫⁻ x in t, f x ∂μ.completion) = ∫⁻ x in t₀, f₀ x ∂μ := by
  change t =ᵐ[μ.completion] t₀ at ht
  change f =ᵐ[μ.completion] f₀ at hf
  rw [Measure.restrict_congr_set ht]
  calc
    _ = ∫⁻ x in t₀, f₀ x ∂μ.completion := lintegral_congr_ae (ae_restrict_le hf)
    _ = ∫⁻ x, f₀ x ∂(@Measure.map (NullMeasurableSpace Ω μ) Ω _ mΩ id (μ.completion.restrict t₀)) :=
      (lintegral_map hf₀ (measurable_from_completion μ)).symm
    _ = _ := by rw [map_completion_restrict μ ht₀]

private theorem setIntegral_completion_congr {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    {t t₀ : Set Ω} (ht₀ : MeasurableSet t₀) (ht : t =ᵐ[μ] t₀)
    {f f₀ : Ω → ℝ} (hf₀ : Measurable f₀) (hf : f =ᵐ[μ] f₀) :
    (∫ x in t, f x ∂μ.completion) = ∫ x in t₀, f₀ x ∂μ := by
  change t =ᵐ[μ.completion] t₀ at ht
  change f =ᵐ[μ.completion] f₀ at hf
  rw [Measure.restrict_congr_set ht]
  calc
    _ = ∫ x in t₀, f₀ x ∂μ.completion := integral_congr_ae (ae_restrict_le hf)
    _ = ∫ x, f₀ x ∂(@Measure.map (NullMeasurableSpace Ω μ) Ω _ mΩ id (μ.completion.restrict t₀)) :=
      (integral_map (measurable_from_completion μ).aemeasurable hf₀.aestronglyMeasurable).symm
    _ = _ := by rw [map_completion_restrict μ ht₀]

private theorem disintegrates_event {Ω V Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace V] [MeasurableSpace Y] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {b : Ω → V} {y : Ω → Y} {κ : Kernel V Y} [IsMarkovKernel κ]
    (hb : Measurable b) (hy : Measurable y) (hκ : Disintegrates μ b y κ)
    {a : Set V} {s : Set Y} (ha : MeasurableSet a) (hs : MeasurableSet s) :
    (∫⁻ x in b ⁻¹' a, κ (b x) s ∂μ) = μ (b ⁻¹' a ∩ y ⁻¹' s) := by
  unfold Disintegrates at hκ
  rw [← lintegral_map (κ.measurable_coe hs) hb, ← Measure.restrict_map hb ha,
    ← Measure.compProd_apply_prod (κ := κ) ha hs, hκ,
    Measure.map_apply (hb.prodMk hy) (ha.prod hs)]
  rfl

theorem completedConditionalLaw : CompletedLawsSpecs.CompletedConditionalLaw := by
  intro Ω Y mΩ _ mY _ μ _ m hm y hy
  let : MeasurableSpace Ω := mΩ
  obtain ⟨b, b₀, hb, hb₀, hbEq, hrep, κ, hMarkov, hκ, htest⟩ :=
    moduloNullLaw μ m hm y hy
  obtain ⟨y₀, hy₀, hyEq⟩ := hy.aemeasurable
  have hκ₀ : Disintegrates μ b₀ y₀ κ := by
    have hpair : (fun x => (b₀ x, y x)) =ᵐ[μ] fun x => (b₀ x, y₀ x) :=
      hyEq.mono fun x hx => Prod.ext rfl hx
    unfold Disintegrates at hκ ⊢
    rwa [← Measure.map_congr hpair]
  have hEval {t : Set Ω} {a : Set (ℕ → Bool)} (ha : MeasurableSet a)
      (he : t =ᵐ[μ] b₀ ⁻¹' a) {s : Set Y} (hs : MeasurableSet s) :
      (∫⁻ x in t, κ (b x) s ∂μ.completion) = ∫⁻ x in b₀ ⁻¹' a, κ (b₀ x) s ∂μ :=
    setLIntegral_completion_congr μ (hb₀ ha) he ((κ.measurable_coe hs).comp hb₀)
      (hbEq.mono fun _ hx => congrArg (fun v => κ v s) hx)
  have hEvent {t : Set Ω} {a : Set (ℕ → Bool)} (he : t =ᵐ[μ] b₀ ⁻¹' a) (s : Set Y) :
      μ.completion (t ∩ y ⁻¹' s) = μ (b₀ ⁻¹' a ∩ y₀ ⁻¹' s) := by
    change μ (t ∩ y ⁻¹' s) = _
    exact measure_congr (ae_eq_set_inter he (hyEq.mono fun x hx => by simp [hx]))
  refine ⟨b, b₀, y₀, hb, hb₀, hy₀, hbEq.and hyEq, κ, hMarkov, hκ, hκ₀, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · exact ((Kernel.measurable κ).comp hb).subtype_mk
    intro s hs t ht
    obtain ⟨a, ha, he⟩ := hrep t ht
    exact (hEval ha he hs).trans ((disintegrates_event μ hb₀ hy₀ hκ₀ ha hs).trans
      (hEvent he s).symm)
  · intro t ht
    obtain ⟨a, ha, he⟩ := hrep t ht
    refine ⟨a, ha, he, fun _ hs => hEval ha he hs, fun s _ => hEvent he s, ?_⟩
    intro f hf hbound
    have hyTest : (fun x => f (y x)) =ᵐ[μ] fun x => f (y₀ x) :=
      hyEq.mono fun _ hx => congrArg f hx
    have hκTest : (fun x => ∫ z, f z ∂κ (b x)) =ᵐ[μ]
        fun x => ∫ z, f z ∂κ (b₀ x) :=
      hbEq.mono fun _ hx => congrArg (fun v => ∫ z, f z ∂κ v) hx
    refine ⟨setIntegral_completion_congr μ (hb₀ ha) he (hf.comp hy₀) hyTest,
      setIntegral_completion_congr μ (hb₀ ha) he
        ((hf.stronglyMeasurable.integral_kernel (κ := κ)).measurable.comp hb₀) hκTest, ?_⟩
    calc
      _ = ∫ x in t, f (y x) ∂μ := by
        rw [Measure.restrict_congr_set he, integral_congr_ae (ae_restrict_le hyTest)]
      _ = ∫ x in t, (∫ z, f z ∂κ (b x)) ∂μ := htest t ht f hf hbound
      _ = _ := by
        rw [Measure.restrict_congr_set he, integral_congr_ae (ae_restrict_le hκTest)]

end ArithmeticShiftLaws.CompletedLaws
