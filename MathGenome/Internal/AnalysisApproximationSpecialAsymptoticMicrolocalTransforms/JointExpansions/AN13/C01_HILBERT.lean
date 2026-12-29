import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.Best
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C01_06
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

open scoped InnerProductSpace

namespace JointExpansions.AN13
universe u v

theorem hilbertProjection :
  ∀ (𝕜 : Type u) (H : Type v) [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H],
    letI := InnerProductSpace.rclikeToReal 𝕜 H
    ∀ (C : Set H), C.Nonempty → IsClosed C → Convex ℝ C →
      ∀ f : H, (∃! p, IsBest f C p) ∧
        ∀ p : H, IsBest f C p ↔ p ∈ C ∧ ∀ v ∈ C, RCLike.re ⟪f - p, v - p⟫_𝕜 ≤ 0 := by
  intro 𝕜 H _ _ _ _
  let := InnerProductSpace.rclikeToReal 𝕜 H
  intro C hne hc hconv f
  constructor
  · obtain ⟨p, hp, huniq⟩ :=
      JointAnalysis.AN07.C01_06.nearest_points.1 𝕜 H C hne hc hconv f
    exact ⟨p, (isBest_iff f C p).2 hp, fun q hq => huniq q ((isBest_iff f C q).1 hq)⟩
  · intro p
    rw [isBest_iff]
    exact and_congr_right fun hp =>
      JointAnalysis.AN07.C01_06.nearest_points.2.2.1 𝕜 H C hconv f p hp

theorem hilbertSubspaceProjection :
  ∀ (𝕜 : Type u) (H : Type v) [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (V : Submodule 𝕜 H),
    IsClosed (V : Set H) → ∀ f : H, (∃! p, IsBest f (V : Set H) p) ∧
      ∀ p : H, (IsBest f (V : Set H) p ↔ p ∈ V ∧ ∀ w ∈ V, ⟪f - p, w⟫_𝕜 = 0) ∧
        (IsBest f (V : Set H) p → ∀ v ∈ V, ‖f - v‖ ^ 2 = ‖f - p‖ ^ 2 + ‖p - v‖ ^ 2) := by
  intro 𝕜 H _ _ _ _ V hc f
  let := InnerProductSpace.rclikeToReal 𝕜 H
  refine ⟨(hilbertProjection 𝕜 H V ⟨0, V.zero_mem⟩ hc
    (V.restrictScalars ℝ).convex f).1, ?_⟩
  intro p
  have criterion : IsBest f (V : Set H) p ↔ p ∈ V ∧ ∀ w ∈ V, ⟪f - p, w⟫_𝕜 = 0 := by
    change (p ∈ V ∧ ‖f - p‖ = Metric.infDist f (V : Set H)) ↔ _
    simp_rw [Metric.infDist_eq_iInf, dist_eq_norm]
    exact and_congr_right fun hp => V.norm_eq_iInf_iff_inner_eq_zero hp
  refine ⟨criterion, ?_⟩
  intro hbest v hv
  obtain ⟨hp, horth⟩ := criterion.mp hbest
  calc
    ‖f - v‖ ^ 2 = ‖(f - p) + (p - v)‖ ^ 2 := by rw [sub_add_sub_cancel]
    _ = _ := by
      simpa only [pow_two] using
        norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
          (horth _ (V.sub_mem hp hv))

end JointExpansions.AN13
