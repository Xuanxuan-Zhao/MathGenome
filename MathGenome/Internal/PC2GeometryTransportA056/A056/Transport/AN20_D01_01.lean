import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_D01_01
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C03_06
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTSlopeEnvelope
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTDualInverse

open MeasureTheory
namespace A056.OTTransportData

private theorem secondMoment_of_bounded {n : ℕ} {μ : ProbabilityMeasure (E n)}
    {s : Set (E n)} (hb : Bornology.IsBounded s)
    (hs : ∀ᵐ x ∂(μ : Measure (E n)), x ∈ s) : OT.HasFiniteMoment 2 μ := by
  obtain ⟨K, hK⟩ := hb.exists_norm_le
  refine ⟨0, ?_⟩
  simp only [Real.rpow_two, dist_zero_left]
  refine (integrable_const (K ^ 2)).mono' (by fun_prop) ?_
  filter_upwards [hs] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hK x hx) 2

theorem boundedPotentials : Spec.boundedPotentials := by
  intro n μ ν f g Λ h
  have hInput := h
  obtain ⟨_, _, hf, _, hb, hΛ, _, _, hν, _⟩ := h
  have hm := secondMoment_of_bounded (μ := μ) hb Measure.support_mem_ae
  have hn := secondMoment_of_bounded hΛ hν
  have hac : (μ : Measure (E n)) ≪ euclideanVolume n := by
    rw [hf]
    exact withDensity_absolutelyContinuous _ _
  obtain ⟨_, _, T, hT, _, _, φ, hφ, _, hd⟩ := OT.brenier hm hn hac
  have ht : ∀ᵐ x ∂(μ : Measure (E n)), T x ∈ Λ := by
    rw [← hT.1.2] at hν
    exact ae_of_ae_map hT.1.1.aemeasurable hν
  let D := {x | T x ∈ OTPotential.subdifferential φ x ∧ T x ∈ Λ}
  have hD : ∀ᵐ x ∂(μ : Measure (E n)), x ∈ D := by
    filter_upwards [hd, ht] with x hx hy
    refine ⟨?_, hy⟩
    rw [OTPotential.subdifferential_eq_singleton hφ hx.1]
    exact hx.2
  obtain ⟨u, _, hu, hl, _, hg, hs⟩ :=
    slopeEnvelope (φ := φ) (T := T) hInput hD (fun _ hx => hx)
  obtain ⟨hfin, hloc, S, hS, hgrad, hinv⟩ := dual_inverse hInput hu hl hT.1 hg
  exact ⟨u, T, S, hu, hl, hs, hT, hg, hfin, hloc, hS, hgrad, hinv⟩

end A056.OTTransportData
