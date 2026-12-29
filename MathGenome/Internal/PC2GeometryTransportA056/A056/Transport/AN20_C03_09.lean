import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C03_09
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTInverseMaps

open MeasureTheory
namespace A056.OT

private theorem pullback_ae {X : Type*} [MeasurableSpace X]
    {μ ν : ProbabilityMeasure X} {f : X → X} (hf : IsTransportMap μ ν f)
    {p : X → Prop} (hp : ∀ᵐ y ∂(ν : Measure X), p y) :
    ∀ᵐ x ∂(μ : Measure X), p (f x) := by
  rw [← hf.2, ProbabilityMeasure.toMeasure_map] at hp
  exact ae_of_ae_map hf.1.aemeasurable hp

theorem polarFactorization : Spec.polarFactorization := by
  intro d μ ν S hμ hν ha hb hS c
  obtain ⟨_, _, T, hT, _, _, hgrad⟩ := brenier hμ hν ha
  obtain ⟨_, _, R, hR, _⟩ := brenier hν hμ hb
  obtain ⟨_, _, _, hleft, hright⟩ := brenier_inverse hμ hν ha hb hT hR
  refine ⟨T, hT, hgrad, R ∘ S, ⟨hR.1.1.comp hS.1, ?_⟩, ?_, ?_⟩
  · apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, ← Measure.map_map hR.1.1 hS.1,
      ← ProbabilityMeasure.toMeasure_map, hS.2, ← ProbabilityMeasure.toMeasure_map, hR.1.2]
  · exact (pullback_ae hS hright).mono fun _ hx => hx.symm
  · intro V hV he
    filter_upwards [pullback_ae hV hleft, he] with x hx hex
    exact hx.symm.trans (congrArg R hex.symm)

end A056.OT
