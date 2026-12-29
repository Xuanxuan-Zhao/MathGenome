import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.GradientNorm
import Mathlib.Analysis.Normed.Operator.Compact.Basic

namespace FourVolumes.EQ01.SpatialCompact.Spec
open Spatial.Spec GradientNorm.Spec Filter Topology
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024

def CompactEmbedding {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (i : V →L[ℝ] H) : Prop :=
  Function.Injective i ∧ IsCompactOperator i ∧
    ∀ (u : ℕ → V) (v : V),
      (∀ f : V →L[ℝ] ℝ, Tendsto (fun k => f (u k)) atTop (𝓝 (f v))) →
      Tendsto (fun k => i (u k)) atTop (𝓝 (i v))

def Rellich : Prop :=
  ∀ (m : ℕ) (Ω : Domain (m + 1)), P201.IsBoundedLipschitzOpen Ω →
    CompactEmbedding (V := H10 ℝ Ω) (H := Lp ℝ Ω 2) (P201.hZeroUnderlying (𝕜 := ℝ) Ω) ∧
    ∃ E : H10 ℝ Ω ≃L[ℝ] GradientSpace ℝ Ω,
      (∀ u, (E u).val = P201.hGradient u.val) ∧
      (∀ u, ‖E u‖ = ‖P201.hGradient u.val‖) ∧
      CompactEmbedding (V := GradientSpace ℝ Ω) (H := Lp ℝ Ω 2) ((P201.hZeroUnderlying (𝕜 := ℝ) Ω).comp E.symm.toContinuousLinearMap)

end FourVolumes.EQ01.SpatialCompact.Spec
