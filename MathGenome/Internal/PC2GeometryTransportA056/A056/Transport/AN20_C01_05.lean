import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C01_05
import Mathlib.Probability.Kernel.Composition.Lemmas

open MeasureTheory ProbabilityTheory
namespace A056.OT

theorem exists_glued_triple :
  ∀ {X Y Z : Type*}
    [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [CompleteSpace Y] [TopologicalSpace.SeparableSpace Y] [Nonempty Y]
    [MeasurableSpace Y] [BorelSpace Y]
    [MetricSpace Z] [CompleteSpace Z] [TopologicalSpace.SeparableSpace Z] [Nonempty Z]
    [MeasurableSpace Z] [BorelSpace Z]
    {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y} {η : ProbabilityMeasure Z}
    {p : ProbabilityMeasure (X × Y)} {q : ProbabilityMeasure (Y × Z)},
    p ∈ couplings μ ν → q ∈ couplings ν η →
    ∃ γ : ProbabilityMeasure (X × Y × Z),
      γ.map (fun t => (t.1, t.2.1)) = p ∧ γ.map Prod.snd = q ∧
      ∀ (A : Set X) (B : Set Y) (C : Set Z),
        MeasurableSet A → MeasurableSet B → MeasurableSet C →
        γ.toMeasure (A ×ˢ B ×ˢ C) =
          ∫⁻ y in B, (p.toMeasure.map Prod.swap).condKernel y A *
            q.toMeasure.condKernel y C ∂ν.toMeasure := by
  intro X Y Z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ μ ν η p q hp hq
  let K := (p.toMeasure.map Prod.swap).condKernel
  let L := q.toMeasure.condKernel
  have hK : ν.toMeasure ⊗ₘ K = p.toMeasure.map Prod.swap := by
    have h : (p.toMeasure.map Prod.swap).fst = ν.toMeasure := by
      rw [Measure.fst_map_swap]
      exact congrArg ProbabilityMeasure.toMeasure hp.2
    rw [← h]
    exact Measure.disintegrate _ _
  have hL : ν.toMeasure ⊗ₘ L = q.toMeasure := by
    have h : q.toMeasure.fst = ν.toMeasure := congrArg ProbabilityMeasure.toMeasure hq.1
    rw [← h]
    exact Measure.disintegrate _ _
  let ρ := ν.toMeasure ⊗ₘ (K ×ₖ L)
  let f : Y × X × Z → X × Y × Z := fun t => (t.2.1, t.1, t.2.2)
  have hf : Measurable f := by unfold f; fun_prop
  refine ⟨⟨ρ.map f, inferInstance⟩, ?_, ?_, ?_⟩
  · have h : ρ.map (Prod.map id Prod.fst) = p.toMeasure.map Prod.swap := by
      unfold ρ
      rw [← Measure.compProd_map measurable_fst]
      rw [← Kernel.fst_eq, Kernel.fst_prod, hK]
    apply ProbabilityMeasure.toMeasure_injective
    change (ρ.map f).map (fun t => (t.1, t.2.1)) = p.toMeasure
    rw [Measure.map_map (by fun_prop) hf]
    change ρ.map (Prod.swap ∘ Prod.map id Prod.fst) = _
    rw [← Measure.map_map measurable_swap (by fun_prop), h,
      Measure.map_map measurable_swap measurable_swap]
    exact Measure.map_id
  · apply ProbabilityMeasure.toMeasure_injective
    change (ρ.map f).map Prod.snd = q.toMeasure
    rw [Measure.map_map measurable_snd hf]
    change (ν.toMeasure ⊗ₘ (K ×ₖ L)).map (Prod.map id Prod.snd) = _
    rw [← Measure.compProd_map measurable_snd]
    rw [← Kernel.snd_eq, Kernel.snd_prod, hL]
  · intro A B C hA hB hC
    change ρ.map f (A ×ˢ B ×ˢ C) = _
    have he : f ⁻¹' (A ×ˢ B ×ˢ C) = B ×ˢ A ×ˢ C := by
      ext t
      exact and_left_comm
    rw [Measure.map_apply hf (hA.prod (hB.prod hC)), he]
    unfold ρ
    rw [Measure.compProd_apply_prod hB (hA.prod hC)]
    simp only [Kernel.prod_apply_prod, K, L]

end A056.OT
