import MathGenome.Internal.RealAnalysis.D11.Ch01.SetSystems
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.C01_05
import Mathlib.MeasureTheory.Measure.Restrict

open Set MeasureTheory

universe u

namespace JointAnalysis.AN03.C01_07

private theorem transport_ext {Y : Type u} {a b : MeasurableSpace Y}
    (h : a = b) (ν : @Measure Y a) (ρ : @Measure Y b)
    (he : ∀ S : Set Y, ν S = ρ S) :
    cast (congrArg (@Measure Y) h) ν = ρ := by
  subst b
  exact Measure.ext fun S _ => he S

private theorem trace_value {X : Type u} [MeasurableSpace X] (μ : Measure X)
    {E : Set X} (hE : MeasurableSet E) (S : Set E) :
    μ.comap (Subtype.val : E → X) S = μ (Subtype.val '' S) :=
  (MeasurableEmbedding.subtype_coe hE).comap_apply μ S

theorem completion_restrict :
  ∀ {X : Type u} [m : MeasurableSpace X] (μ : Measure X) (E : Set X),
    MeasurableSet E →
    let ν := μ.comap (Subtype.val : E → X)
    let c := eventuallyMeasurableSpace m (ae μ)
    let t := @Subtype.instMeasurableSpace X (fun x => x ∈ E) c
    ∃ h : eventuallyMeasurableSpace (@Subtype.instMeasurableSpace X (fun x => x ∈ E) m) (ae ν) = t,
      cast (congrArg (@Measure E) h) ν.completion =
        @Measure.comap E X t c Subtype.val μ.completion := by
  intro X m μ E hE ν
  dsimp only
  have hc : MeasurableSet[eventuallyMeasurableSpace m (ae μ)] E := (C01_05.complete_extension μ).2.1 E hE
  have h : eventuallyMeasurableSpace (@Subtype.instMeasurableSpace X (fun x => x ∈ E) m) (ae ν) =
      @Subtype.instMeasurableSpace X (fun x => x ∈ E) (eventuallyMeasurableSpace m (ae μ)) := by
    apply MeasurableSpace.ext
    intro S
    rw [D11.Ch01.SetSystems.trace_measurable_iff _ hc S]
    constructor
    · exact fun hs => Measure.NullMeasurableSet.subtype_coe hE.nullMeasurableSet hs
    · intro hs
      obtain ⟨A, B, hA, hB, hAS, hSB, hz⟩ :=
        (C01_05.completion_iff μ _).mp hs
      apply (C01_05.completion_iff ν S).mpr
      refine ⟨Subtype.val ⁻¹' A, Subtype.val ⁻¹' B,
        hA.preimage measurable_subtype_coe, hB.preimage measurable_subtype_coe,
        ?_, fun x hx => hSB ⟨x, hx, rfl⟩, ?_⟩
      · exact (preimage_mono hAS).trans (Subtype.val_injective.preimage_image S).le
      · rw [← preimage_sdiff, trace_value μ hE]
        exact measure_mono_null (image_preimage_subset _ _) hz
  refine ⟨h, transport_ext h _ _ ?_⟩
  intro S
  exact (trace_value μ hE S).trans (@trace_value X (eventuallyMeasurableSpace m (ae μ)) μ.completion E hc S).symm

end JointAnalysis.AN03.C01_07
