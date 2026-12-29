import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Modes

namespace FourVolumes.EQ01.ModeExistence.Spec
open Spatial.Spec

def exists_dirichlet_basis : Prop :=
  ∀ {d : ℕ} (𝕜 : Type) [RCLike 𝕜] (Ω : Domain (d + 1)),
    (Ω : Set (Space (d + 1))).Nonempty → P201.IsBoundedLipschitzOpen Ω →
    ∃ (e : ℕ → H10 𝕜 Ω) (ev : ℕ → ℝ), Modes.Spec.IsDirichletBasis Ω e ev

end FourVolumes.EQ01.ModeExistence.Spec
