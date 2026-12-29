import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.PlaneComparison

open Laplacian
namespace FourVolumes.AN05.Specs

def smallCircleCriterion : Prop := subharmonic_of_small

def radiusMonotonicity : Prop := circleMean_mono

def subharmonic_iff_laplacian_nonneg : Prop :=
  ∀ {D : Set ℂ} {u : ℂ → ℝ}, IsOpen D → ContDiffOn ℝ 2 u D →
    (IsSubharmonicOn D (fun z => (u z : EReal)) ↔ ∀ z ∈ D, 0 ≤ Δ u z)

end FourVolumes.AN05.Specs
