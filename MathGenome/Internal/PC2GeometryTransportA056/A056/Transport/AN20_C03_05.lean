import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C03_05
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTInteriorPotential
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.RademacherPart
import Mathlib.Analysis.Calculus.FDeriv.Measurable

open MeasureTheory InnerProductSpace
namespace A056.OTPotential

theorem convex_gradient :
  ∀ {d : ℕ} {μ : Measure (E d)} [IsProbabilityMeasure μ] {φ : E d → EReal},
    μ ≪ euclideanVolume d → ProperConvex φ → LowerSemicontinuous φ →
    (∀ᵐ x ∂μ, x ∈ finiteDomain φ) →
    (∀ᵐ x ∂μ, DifferentiableAt φ x ∧ subdifferential φ x = {gradient φ x}) ∧
    ∃ g : E d → E d, Measurable g ∧
      (∀ x, DifferentiableAt φ x → g x = gradient φ x) ∧
      (∀ x, x ∉ interior (finiteDomain φ) → g x = 0) ∧
      g =ᵐ[μ] gradient φ := by
  intro d μ _ φ hac hφ _ hfull
  let U := interior (finiteDomain φ)
  have hU : IsOpen U := isOpen_interior
  have hint : ∀ᵐ x ∂μ, x ∈ U := by
    have hb : ∀ᵐ x ∂μ, x ∉ frontier (finiteDomain φ) := by
      rw [ae_iff]
      simpa using hac (volume_frontier_finiteDomain hφ)
    filter_upwards [hfull, hb] with x hx hn
    exact Classical.byContradiction fun ho => hn ⟨subset_closure hx, ho⟩
  -- Encode the scalar values in the one-dimensional Euclidean target.
  have hl : LocallyLipschitzOn U (lineIsometry.symm ∘ realPart φ) := by
    intro x hx
    obtain ⟨K, s, hs, hK⟩ := locallyLipschitzOn_realPart hφ hx
    exact ⟨1 * K, s, hs, lineIsometry.symm.lipschitz.comp_lipschitzOnWith hK⟩
  have hr := (ae_restrict_iff' hU.measurableSet).mp (rademacherPart hU hl).1
  have hd : ∀ᵐ x ∂μ, DifferentiableAt φ x := by
    filter_upwards [hint, hr.filter_mono hac.ae_le] with x hx h
    refine ⟨hx, ?_⟩
    simpa [Function.comp_def] using lineIsometry.differentiableAt.comp x (h hx)
  refine ⟨hd.mono fun x hx => ⟨hx, subdifferential_eq_singleton hφ hx⟩, ?_⟩
  -- Riesz representation takes the Borel derivative to a Borel gradient.
  have hm : Measurable (gradient φ) :=
    (toDual ℝ (E d)).symm.continuous.measurable.comp (measurable_fderiv ℝ (realPart φ))
  exact ⟨U.indicator (gradient φ), hm.indicator hU.measurableSet,
    fun _ hx => Set.indicator_of_mem hx.1 _, fun _ hx => Set.indicator_of_notMem hx _,
    hint.mono fun _ hx => Set.indicator_of_mem hx _⟩

end A056.OTPotential
