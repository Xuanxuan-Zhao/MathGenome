import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.BallCover

namespace FourVolumeAnalysis.AN02
open Metric

theorem NormalizedOn.inversionOnBall
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {A : X ≃L[ℝ] Y} {F : X → Y} {a : X} {r q : ℝ}
    (h : NormalizedOn A F (closedBall a r) q) (hr : 0 < r) :
    (∀ x ∈ closedBall a r, ∀ z ∈ closedBall a r,
      (1 - q) * ‖x - z‖ ≤ normalizedDist A (F x) (F z) ∧
      normalizedDist A (F x) (F z) ≤ (1 + q) * ‖x - z‖) ∧
    {y | normalizedDist A y (F a) ≤ (1 - q) * r} ⊆ F '' closedBall a r ∧
    IsOpen (F '' ball a r) ∧
    {y | normalizedDist A y (F a) < (1 - q) * r} ⊆ F '' ball a r ∧
    ∃ G : Y → X, ∀ S : Set X, S = closedBall a r ∨ S = ball a r →
      Set.MapsTo G (F '' S) S ∧ Set.InvOn G F S (F '' S) ∧
      ∀ y ∈ F '' S, ∀ w ∈ F '' S,
        ‖G y - G w‖ ≤ (1 - q)⁻¹ * normalizedDist A y w := by
  refine ⟨h.bounds, fun y hy => h.closedBallCover hr y hy, ?_,
    fun y hy => h.openBallCover hr y hy, ?_⟩
  · apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨s, hs, hsub⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_ball.mem_nhds hx)
    have hlocal : NormalizedOn A F (closedBall x s) q :=
      ⟨h.1, h.2.1, fun u hu v hv => h.2.2 u (ball_subset_closedBall (hsub hu))
        v (ball_subset_closedBall (hsub hv))⟩
    have hc : Continuous (fun y => normalizedDist A y (F x)) :=
      (A.symm.continuous.comp (continuous_id.sub continuous_const)).norm
    have ho : IsOpen {y | normalizedDist A y (F x) < (1 - q) * s} :=
      isOpen_lt hc continuous_const
    have hm : normalizedDist A (F x) (F x) < (1 - q) * s := by
      rw [normalizedDist, sub_self, map_zero, norm_zero]
      exact mul_pos (sub_pos.mpr h.2.1) hs
    apply Filter.mem_of_superset (ho.mem_nhds hm)
    intro y hy
    obtain ⟨z, hz, he⟩ := hlocal.closedBallCover hs y (le_of_lt hy)
    exact ⟨z, hsub hz, he⟩
  · obtain ⟨G, hmap, hinv, hlip⟩ := h.exists_inverse
    refine ⟨G, ?_⟩
    rintro S (rfl | rfl)
    · exact ⟨hmap, hinv, hlip⟩
    · have hsub : F '' ball a r ⊆ F '' closedBall a r :=
        Set.image_mono ball_subset_closedBall
      refine ⟨?_, ⟨fun _ hx => hinv.1 (ball_subset_closedBall hx),
        fun _ hy => hinv.2 (hsub hy)⟩, fun y hy w hw => hlip y (hsub hy) w (hsub hw)⟩
      rintro _ ⟨x, hx, rfl⟩
      rw [hinv.1 (ball_subset_closedBall hx)]
      exact hx

end FourVolumeAnalysis.AN02
