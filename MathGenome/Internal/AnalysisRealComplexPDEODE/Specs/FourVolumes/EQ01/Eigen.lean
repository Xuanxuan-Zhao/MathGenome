import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Modes

noncomputable section
namespace FourVolumes.EQ01.Eigen.Spec
open Spatial.Spec Modes.Spec Filter
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

def EigenExpansion : Prop :=
  ∀ {d : ℕ} {𝕜 : Type} [RCLike 𝕜] {Ω : Domain (d + 1)}
    {e : ℕ → H10 𝕜 Ω} {ev : ℕ → ℝ}, IsDirichletBasis Ω e ev →
    let i := P201.hZeroUnderlying (𝕜 := 𝕜) Ω
    let G := fun v : H10 𝕜 Ω => P201.hGradient v.val
    (∀ v : H10 𝕜 Ω, HasSum (fun j => ev j * ‖coefficient e (i v) j‖ ^ 2) (‖G v‖ ^ 2)) ∧
    (Submodule.span 𝕜 (Set.range e)).topologicalClosure = ⊤ ∧
    (∀ m (x : Lp 𝕜 Ω 2), projectToV e m x ∈ modeSpan e m ∧
      (∀ z ∈ modeSpan e m, inner 𝕜 (i z) (x - projectH e m x) = 0) ∧
      ‖projectH e m x‖ ≤ ‖x‖) ∧
    (∀ m (v : H10 𝕜 Ω),
      (∀ z ∈ modeSpan e m, inner 𝕜 (G z) (G (v - projectToV e m (i v))) = 0) ∧
      ‖G (projectToV e m (i v))‖ ≤ ‖G v‖) ∧
    (∀ x : Lp 𝕜 Ω 2, Tendsto (fun m => projectH e m x) atTop (nhds x)) ∧
    (∀ v : H10 𝕜 Ω, Tendsto (fun m => projectToV e m (i v)) atTop (nhds v) ∧
      Tendsto (fun m => G (projectToV e m (i v))) atTop (nhds (G v)))

end FourVolumes.EQ01.Eigen.Spec
