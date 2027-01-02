import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.RicciFlow
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section
namespace IndexGeometry.GEO12.Support.RicciFlow

abbrev Volume := @_root_.IndexGeometry.GEO12.RicciFlow.Volume
abbrev SmoothMetrics := @_root_.IndexGeometry.GEO12.RicciFlow.SmoothMetrics
abbrev IsFlow := @_root_.IndexGeometry.GEO12.RicciFlow.IsFlow
abbrev rmNorm := @_root_.IndexGeometry.GEO12.RicciFlow.rmNorm
abbrev TypeIBound := @_root_.IndexGeometry.GEO12.RicciFlow.TypeIBound
abbrev ClosedTypeI := @_root_.IndexGeometry.GEO12.RicciFlow.ClosedTypeI
abbrev SingularPoint := @_root_.IndexGeometry.GEO12.RicciFlow.SingularPoint
abbrev ConjugateHeat := @_root_.IndexGeometry.GEO12.RicciFlow.ConjugateHeat
abbrev backwardTime := @_root_.IndexGeometry.GEO12.RicciFlow.backwardTime
abbrev density := @_root_.IndexGeometry.GEO12.RicciFlow.density
abbrev potential := @_root_.IndexGeometry.GEO12.RicciFlow.potential
abbrev gradSq := @_root_.IndexGeometry.GEO12.RicciFlow.gradSq
abbrev defect := @_root_.IndexGeometry.GEO12.RicciFlow.defect
abbrev Normalized := @_root_.IndexGeometry.GEO12.RicciFlow.Normalized
abbrev entropy := @_root_.IndexGeometry.GEO12.RicciFlow.entropy
abbrev mu := @_root_.IndexGeometry.GEO12.RicciFlow.mu
abbrev H1 := @_root_.IndexGeometry.GEO12.RicciFlow.H1
abbrev W := @_root_.IndexGeometry.GEO12.RicciFlow.W

/-- The density used by the infimum is the given positive competitor. -/
theorem density_potential {M : Manifold} {τ : ℝ} (hτ : 0 < τ)
    {u : M → ℝ} (hu : ∀ x, 0 < u x) : density τ (potential τ u) = u := by
  funext x
  have h : 0 < 4 * Real.pi * τ :=
    mul_pos (mul_pos (by norm_num) Real.pi_pos) hτ
  change (4 * Real.pi * τ) ^ (-(M.dim : ℝ) / 2) *
    Real.exp (-(-Real.log (u x) - (M.dim : ℝ) / 2 * Real.log (4 * Real.pi * τ))) = u x
  rw [Real.rpow_def_of_pos h, ← Real.exp_add]
  convert Real.exp_log (hu x) using 2
  ring

end IndexGeometry.GEO12.Support.RicciFlow
