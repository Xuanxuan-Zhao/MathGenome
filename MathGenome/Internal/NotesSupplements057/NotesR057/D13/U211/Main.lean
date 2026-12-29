import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D13.U211.Main
import MathGenome.Internal.NotesSupplements057.NotesR057.D13.U211.Variation
import MathGenome.Internal.NotesSupplements057.NotesR057.D13.U211.Spectrum
import MathGenome.Internal.ODEDynamics.D13Unified.Ch12.LinearizedStability

/-! R057-D13-211. Exponential stability and the spectrum of the linearization. -/
namespace NotesR057.D13.U211
universe u v

theorem hurwitz_of_exponential_stability :
    Specs.NotesR057.D13.U211.hurwitz_of_exponential_stabilityType.{u,v} := by
  intro E _ _ _ n _ _ b F hF h0 heq hs
  obtain ⟨C, α, δ, hC, hα, hδ, bound⟩ := hs
  have hv := variation F hF h0 heq C α δ hC hα hδ bound
  intro μ hμ
  exact lt_of_le_of_lt (spectralBound b (fderiv ℝ
    (Specs.D13Unified.Ch01.AutonomousParameters.autonomousEvalValue F) 0)
    C α hC hα (fun t ht => (hv t ht).2) μ hμ) (neg_lt_zero.mpr hα)

theorem exponential_stability_iff_hurwitz :
    Specs.NotesR057.D13.U211.exponential_stability_iff_hurwitzType.{u,v} := by
  intro E _ _ _ n _ _ b F hF h0 heq
  exact ⟨hurwitz_of_exponential_stability b F hF h0 heq,
    D13Unified.Ch12.LinearizedStability.linearized_stability b F hF h0 heq⟩

theorem not_exponentially_stable_of_imaginary_eigenvalue :
    Specs.NotesR057.D13.U211.not_exponentially_stable_of_imaginary_eigenvalueType.{u,v} := by
  intro E _ _ _ n _ _ b F hF h0 heq μ hμ hre hs
  exact (hurwitz_of_exponential_stability b F hF h0 heq hs μ hμ).ne hre

end NotesR057.D13.U211
