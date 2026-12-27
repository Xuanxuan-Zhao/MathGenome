import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.PartIV.VectorRadonNikodym
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.C03_12
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.ReflexiveRange

open ExpandedFA.PartIV.VectorRadonNikodym ExpandedFA.PartIV.ReflexiveMeasureRangeSpec
open MeasureTheory TopologicalSpace Filter
open ExpandedFA.P1.C04CanonicalMap.Spec
open scoped ENNReal
universe u v

namespace JointAnalysis.AN03.C03_13

theorem density :
  ∀ (𝕜 : Type) [RCLike 𝕜] {X : Type u} {E : Type v}
    [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E],
    IsReflexiveValue 𝕜 E →
    ∀ (μ : Measure X) [SigmaFinite μ] (m : VectorMeasure X E),
    Variation.BoundedVariation m → Variation.AbsolutelyContinuous m μ →
    letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
    let V := (Submodule.span 𝕜 (m '' {A | MeasurableSet A})).topologicalClosure
    SeparableSpace V ∧
    ∃ g : X → E, StronglyMeasurable g ∧ Integrable g μ ∧
      (∀ x, g x ∈ V) ∧
      (∀ A, MeasurableSet A → m A = ∫ x in A, g x ∂μ) ∧
      (∀ A, MeasurableSet A →
        m.variation A = ∫⁻ x in A, ‖g x‖ₑ ∂μ ∧
        m.variation.real A = ∫ x in A, ‖g x‖ ∂μ) ∧
      ∀ f : X → E, Integrable f μ →
        (∀ A, MeasurableSet A → m A = ∫ x in A, f x ∂μ) → f =ᵐ[μ] g := by
  intro 𝕜 _ X E _ _ _ _ hE μ _ m hm hac
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  have hr : m '' {A | MeasurableSet A} = Set.range m := by
    ext y
    constructor
    · rintro ⟨A, _, rfl⟩
      exact ⟨A, rfl⟩
    · rintro ⟨A, rfl⟩
      by_cases h : MeasurableSet A
      · exact ⟨A, h, rfl⟩
      · exact ⟨∅, MeasurableSet.empty, by rw [m.not_measurable h, m.empty]⟩
  rw [hr]
  refine ⟨(ReflexiveRange.separableSpan 𝕜 hE m hm).1, ?_⟩
  obtain ⟨f, hf, hmem, hrep, _⟩ := vector_radon_nikodym 𝕜 hE μ m hm hac
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  have hc : IsClosed (rangeSpan 𝕜 m : Set E) := isClosed_closure
  obtain ⟨g, hg, hgm, heq⟩ := hf.aestronglyMeasurable.exists_stronglyMeasurable_range_subset
    hc.measurableSet ⟨0, (rangeSpan 𝕜 m).zero_mem⟩ (Eventually.of_forall hmem)
  have hgi := hf.congr heq
  have hgr : ∀ A, MeasurableSet A → m A = ∫ x in A, g x ∂μ :=
    fun A hA => (hrep A hA).trans (integral_congr_ae (ae_restrict_of_ae heq))
  exact ⟨g, hg, hgi, hgm, hgr, density_consequences μ m g hgi hgr⟩

theorem reflexive_RNP :
  ∀ (𝕜 : Type) [RCLike 𝕜] (E : Type v)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E],
    IsReflexiveValue 𝕜 E →
    letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
    C03_12.RNP.{v,u} E := by
  intro 𝕜 _ E _ _ _ hE
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  intro X _ μ _ m hm hac
  obtain ⟨_, g, _, hg, _, hrep, _⟩ := density 𝕜 hE μ m hm hac
  exact ⟨g, hg, hrep⟩

end JointAnalysis.AN03.C03_13
