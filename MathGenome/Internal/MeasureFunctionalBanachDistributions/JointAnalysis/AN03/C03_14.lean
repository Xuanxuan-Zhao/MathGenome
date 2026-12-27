import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.C03_14
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.IndicatorRange
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.C03_11
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.C03_12

open MeasureTheory Set

namespace JointAnalysis.AN03.C03_14

private theorem compact_of_density {X E : Type} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure X) (m : VectorMeasure X E) (f : X → E) (hf : Integrable f μ)
    (he : ∀ A, MeasurableSet A → m A = ∫ x in A, f x ∂μ) :
    IsCompact (closure (range m)) := by
  obtain ⟨s, hs, ht⟩ :=
    (ExpandedFA.FunctionSpaces.bochnerIntegrable_identification μ f).mpr hf
  have hb : D01_01.BochnerIntegrable μ f :=
    ⟨hf.aestronglyMeasurable, s, fun n => (D01_01.simple_iff μ (s n)).mpr (hs n), ht⟩
  obtain ⟨happly, _, _, _, _, hc⟩ := C03_11.density_properties μ f hb
  apply hc.of_isClosed_subset isClosed_closure
  apply closure_mono
  rintro _ ⟨A, rfl⟩
  by_cases hA : MeasurableSet A
  · exact ⟨A, hA, (happly A hA).trans (he A hA).symm⟩
  · exact ⟨∅, MeasurableSet.empty, (μ.withDensityᵥ f).empty.trans (m.not_measurable hA).symm⟩

private theorem failure {X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {D : ℕ → Set X}
    (h : Specs.JointAnalysis.AN03.IndicatorRange.Statement μ D) :
    Specs.JointAnalysis.AN03.C03_14.Failure μ := by
  intro 𝕜 _
  obtain ⟨m, hind, hadd, hv, ha, _, _, _, hnc⟩ := h 𝕜
  have hb : Variation.BoundedVariation m := by
    change m.variation univ < ⊤
    rw [hv]
    exact measure_lt_top μ univ
  have hn : ¬ ∃ f : X → Lp 𝕜 1 μ, Integrable f μ ∧
      ∀ A, MeasurableSet A → m A = ∫ x in A, f x ∂μ := by
    rintro ⟨f, hf, he⟩
    exact hnc (compact_of_density μ m f hf he)
  refine ⟨m, hind, hadd, hv, hb, ha, hn, ?_⟩
  change ¬ C03_12.RNP.{0,0} (Lp 𝕜 1 μ)
  exact fun hr => hn (hr X μ m hb ha)

theorem borel : Specs.JointAnalysis.AN03.C03_14.borel :=
  failure UnitVolume.borelVolume IndicatorRange.borel

theorem completed : Specs.JointAnalysis.AN03.C03_14.completed :=
  failure UnitVolume.lebesgueVolume IndicatorRange.completed

end JointAnalysis.AN03.C03_14
