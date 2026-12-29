import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.P201.U116.Approximation
import MathGenome.Internal.LinearPDE.P201.Potential.GreenCompactC2

open Set Filter Metric MeasureTheory P201Specs P201.GreenCompactC2
open scoped Topology Convolution ContDiff

namespace NotesR057.P201.U116

set_option maxHeartbeats 1000000

/-- R057-P2-01-116. Extend locally and smooth at radii bounded by the
clearance of the support inside the open set. -/
theorem approximation : ApproximationStatement := by
  intro n _ Ω φ hφ hS
  obtain ⟨S, hcS, hSΩ, hv⟩ := hS
  let f := (Ω : Set _).indicator φ
  have he (x : Space n) (hx : x ∈ Ω) : f =ᶠ[𝓝 x] φ :=
    (Ω.isOpen.eventually_mem hx).mono fun _ hy => indicator_of_mem hy _
  have hz (x : Space n) (hx : x ∉ S) : f x = 0 := by
    by_cases ho : x ∈ Ω
    · exact (he x ho).eq_of_nhds.trans (hv x ho hx)
    · exact indicator_of_notMem ho _
  have hs : tsupport f ⊆ S :=
    closure_minimal (fun x hx => by_contra fun h => hx (hz x h)) hcS.isClosed
  have hc : HasCompactSupport f := hcS.of_isClosed_subset (isClosed_tsupport _) hs
  have hf : ContDiff ℝ 2 f := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ Ω
    · exact (hφ.contDiffAt (Ω.isOpen.mem_nhds hx)).congr_of_eventuallyEq (he x hx)
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      exact (hcS.isClosed.isOpen_compl.eventually_mem
        (show x ∈ Sᶜ from fun h => hx (hSΩ h))).mono hz
  refine ⟨hf, hc, hs.trans hSΩ, ?_, ?_⟩
  · intro x hx
    have h := he x hx
    refine ⟨h.eq_of_nhds, fun j => (h.iteratedFDeriv ℝ j).eq_of_nhds, ?_⟩
    change laplacian f x = _
    rw [laplacian_eq_sum_coordinate, laplacian_eq_sum_coordinate]
    apply Finset.sum_congr rfl
    intro i _
    have hd : (fun y => fderiv ℝ f y (coordinate n i)) =ᶠ[𝓝 x]
        (fun y => fderiv ℝ φ y (coordinate n i)) :=
      (h.fderiv (𝕜 := ℝ)).mono fun _ hy => by simp only [hy]
    rw [hd.fderiv_eq]
  obtain ⟨d, hd, hdΩ⟩ := hc.exists_cthickening_subset_open Ω.isOpen (hs.trans hSΩ)
  let K := cthickening d (tsupport f)
  have hK : IsCompact K := hc.cthickening
  let r (k : ℕ) := min d (1 / (k + 1 : ℝ))
  have hr (k : ℕ) : 0 < r k := lt_min hd (by positivity)
  let b (k : ℕ) : ContDiffBump (0 : Space n) :=
    ⟨r k / 2, r k, half_pos (hr k), half_lt_self (hr k)⟩
  have ht : Tendsto (fun k => (b k).rOut) atTop (𝓝 0) :=
    squeeze_zero (fun k => (hr k).le) (fun k => min_le_right d _)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  let u (k : ℕ) := (b k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ] f
  have hu (k : ℕ) : tsupport (u k) ⊆ K := by
    apply tsupport_convolution_subset_cthickening
    rw [(b k).support_normed_eq]
    exact (ball_subset_ball (min_le_left d _)).trans ball_subset_closedBall
  let ψ (k : ℕ) : Test ℝ Ω :=
    ⟨u k, (b k).hasCompactSupport_normed.contDiff_convolution_left _
      (b k).contDiff_normed hf.continuous.locallyIntegrable,
      hK.of_isClosed_subset (isClosed_tsupport _) (hu k), (hu k).trans hdΩ⟩
  have hL := laplacian_continuous hf
  have hcomm (k : ℕ) : laplacian (ψ k) =
      (b k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (laplacian f) :=
    laplacian_convolution _ f (b k).integrable_normed.locallyIntegrable hc hf
  obtain ⟨M, hM⟩ := hL.bounded_above_of_compact_support (laplacian_hasCompactSupport hc)
  have hsub : tsupport f ⊆ K := self_subset_cthickening _
  refine ⟨K, ψ, 3*M, hK, hdΩ, hsub, hu, ?_, ?_, ?_, ?_⟩
  · exact fun y => ContDiffBump.convolution_tendsto_right_of_continuous
      (μ := (volume : Measure (Space n))) ht hf.continuous y
  · intro y
    change Tendsto (fun k => laplacian (ψ k) y) atTop (𝓝 (laplacian f y))
    exact (ContDiffBump.convolution_tendsto_right_of_continuous
      (μ := (volume : Measure (Space n))) ht hL y).congr'
        (Eventually.of_forall fun k => congrFun (hcomm k).symm y)
  · intro k y _
    have hdist : dist (laplacian (ψ k) y) (laplacian f y) ≤ 2*M := by
      rw [hcomm]
      apply ContDiffBump.dist_normed_convolution_le hL.aestronglyMeasurable
      intro z _
      exact (dist_le_norm_add_norm _ _).trans (by linarith [hM y, hM z])
    linarith [norm_le_norm_add_const_of_dist_le hdist, hM y]
  · intro y hy
    have vanishes (v : Space n → ℝ) (h : tsupport v ⊆ K) : laplacian v y = 0 :=
      image_eq_zero_of_notMem_tsupport (fun a => hy (h (tsupport_laplacian_subset v a)))
    exact ⟨vanishes f hsub, fun k => vanishes (u k) (hu k)⟩

end NotesR057.P201.U116
