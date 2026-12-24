import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.Jensen
import MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Mollify
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch13.PoissonHarmonic
import MathGenome.Internal.LinearPDE.P201.Potential.MeanValues
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch14.SubharmonicDefinition
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Metric MeasureTheory Filter Complex
open scoped ContDiff Topology ENNReal

namespace YeChenII

open DiskSpec (unitDisk planeArea)
open JensenSpec

local instance : IsLocallyFiniteMeasure planeArea :=
  inferInstanceAs (IsLocallyFiniteMeasure (volume : Measure ℂ))

private theorem poissonComparisonBound {u : ℂ → ℝ}
    (hu : D12Complex.SubharmonicOn unitDisk u) (hn : ∀ z ∈ unitDisk, 0 ≤ u z)
    {r t : ℝ} (hr : 0 < r) (hrt : r < t) (ht : t < 1) {z : ℂ}
    (hz : z ∈ ball 0 r) :
    u z ≤ (t + r) / (t - r) * Real.circleAverage u 0 t := by
  have ht0 := hr.trans hrt
  have hz' : ‖z‖ < r := mem_ball_zero_iff.mp hz
  have hzt : ‖z‖ < t := hz'.trans hrt
  have hD : closedBall (0 : ℂ) t ⊆ unitDisk := closedBall_subset_ball ht
  have huC : ContinuousOn u (sphere 0 t) := hu.2.1.mono (sphere_subset_closedBall.trans hD)
  have hP := hu.2.2 0 t ht0 hD z (mem_closedBall_zero_iff.mpr hzt.le)
  simp only [D12Complex.diskPoissonExtension,
    Specs.D12Complex.Ch13.DiskDirichlet.closedPoissonIntegral_value,
    zero_add, sub_zero, ite_eq_left hzt] at hP
  apply hP.trans
  rw [Specs.D12Complex.Ch13.PoissonHarmonic.poissonIntegral_value, Real.circleAverage_def,
    smul_eq_mul, ← mul_assoc, mul_comm ((t + r) / (t - r)), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← intervalIntegral.integral_const_mul]
  have hU : Continuous (circleMap 0 t) := continuous_circleMap _ _
  have hUS : MapsTo (circleMap 0 t) univ (sphere 0 t) := fun θ _ => circleMap_mem_sphere _ ht0.le θ
  have huI : Continuous (u ∘ circleMap 0 t) :=
    continuousOn_univ.mp (huC.comp hU.continuousOn hUS)
  have hPI := (D12Complex.PoissonHarmonic.integrands_integrable t u ht0 huC z hzt).1
  refine intervalIntegral.integral_mono_on (by positivity) hPI
    ((huI.const_mul _).intervalIntegrable _ _) (fun θ _ => ?_)
  apply mul_le_mul_of_nonneg_right _ (hn _ (hD (sphere_subset_closedBall (hUS trivial))))
  have hK := re_herglotzRieszKernel_le (c := 0) (w := z) (hUS (x := θ) trivial)
    (mem_ball_zero_iff.mpr hzt)
  have he := D12Complex.PoissonHarmonic.kernel_eq_re t z (circleMap 0 t θ)
    (by rw [norm_circleMap_zero, abs_of_pos ht0])
  rw [he]
  apply (show _ ≤ (t + ‖z‖) / (t - ‖z‖) from by
    change ((circleMap 0 t θ + z) / (circleMap 0 t θ - z)).re ≤ _
    simpa only [sub_zero] using hK).trans
  exact (div_le_div_of_nonneg_right (by linarith) (by linarith : 0 ≤ t - ‖z‖)).trans
    (div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith))

open MollifySpec (radius kernel localized SmallRadii iterPartial)
open P201Specs (Space)
open P201.MeanValues (unitSphereMean)

open private eventually_small smooth_locality measure_smoothing_mass from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Mollify

open private second_partial_eq from MathGenome.Internal.ComplexAnalysis.D12Complex.Ch13.HarmonicFoundation

private theorem coordinateLaplacian_eq_partials {v : ℂ → ℝ} {z : ℂ}
    (hv : ContDiffAt ℝ 2 v z) :
    D12Complex.coordinateLaplacian v z =
      iterPartial [1, 1] v z + iterPartial [Complex.I, Complex.I] v z := by
  obtain ⟨hX, hY⟩ := second_partial_eq v z hv
  have hd := (hv.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  change _ = (fderiv ℝ (fun x => fderiv ℝ v x 1) z) 1 +
    (fderiv ℝ (fun x => fderiv ℝ v x I) z) I
  simp [D12Complex.coordinateLaplacian, hX, hY,
    fderiv_clm_apply hd (differentiableAt_const _)]

private theorem smoothed_disk_laplacian {u : ℂ → ℝ} {ν : Measure ℂ}
    [IsFiniteMeasure (ν.restrict unitDisk)] (hu : LocallyIntegrableOn u unitDisk planeArea)
    (hν : HasDiskLaplacian u ν) {ε : radius} {z : ℂ}
    (hz : z ∈ MollifySpec.interior unitDisk ε) (hv : ContDiffAt ℝ 2 (localized unitDisk ε u) z) :
    D12Complex.coordinateLaplacian (localized unitDisk ε u) z =
      (2 * Real.pi) * ∫ w in unitDisk, kernel ε (z - w) ∂ν := by
  let μ := ν.restrict unitDisk
  let σ : SignedMeasure ℂ := (2 * Real.pi) • μ.toSignedMeasure
  let J : JordanDecomposition ℂ := ⟨μ, 0, Measure.MutuallySingular.zero_right⟩
  have hJ : μ.toSignedMeasure.toJordanDecomposition = J := by
    apply SignedMeasure.toJordanDecomposition_eq
    simp [J, JordanDecomposition.toSignedMeasure, Measure.toSignedMeasure_zero]
  have hs : ∀ f : ℂ → ℝ, MollifySpec.signedIntegralOn unitDisk σ f =
      (2 * Real.pi) * ∫ w in unitDisk, f w ∂ν := by
    intro f
    dsimp only [MollifySpec.signedIntegralOn, σ]
    rw [ SignedMeasure.toJordanDecomposition_smul_real, hJ]
    simp only [JordanDecomposition.real_smul_def, ite_eq_left (show 0 ≤ 2 * Real.pi by positivity),
      JordanDecomposition.smul_negPart, JordanDecomposition.smul_posPart, J, smul_zero,
      Measure.restrict_zero, integral_zero_measure, sub_zero, Measure.restrict_smul]
    change (∫ w, f w ∂ENNReal.ofReal (2 * Real.pi) • (ν.restrict unitDisk).restrict unitDisk) = _
    rw [Measure.restrict_restrict (show MeasurableSet unitDisk from measurableSet_ball),
      inter_self, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  have heq := Mollify.commute_measure_laplacian (ν := σ) isOpen_ball hu
    (U := unitDisk) (fun φ hφ => by
      rw [hs, ← hν φ φ.contDiff φ.hasCompactSupport hφ]
      apply setIntegral_congr_fun isOpen_ball.measurableSet
      intro w _
      dsimp only
      rw [coordinateLaplacian_eq_partials ((φ.contDiff.of_le (by simp)).contDiffAt (x := w))]
      rfl) ε z hz
  simpa only [coordinateLaplacian_eq_partials hv, Pi.add_apply, MollifySpec.smooth_measure, hs]
    using heq

private abbrev planeFrame : ℂ ≃ₗᵢ[ℝ] Space 2 := Complex.orthonormalBasisOneI.repr

private def diskSurfaceMean (u : ℂ → ℝ) (s : ℝ) : ℝ :=
  unitSphereMean (u ∘ planeFrame.symm) 0 s

private theorem planeFrame_mem {x : Space 2} {s : ℝ} :
    planeFrame.symm x ∈ ball 0 s ↔ x ∈ ball 0 s := by
  simp only [mem_ball_zero_iff, LinearIsometryEquiv.norm_map]

private theorem frame_laplacian {u : ℂ → ℝ} {x : Space 2}
    (hu : ContDiffAt ℝ 2 u (planeFrame.symm x)) :
    P201Specs.laplacian (u ∘ planeFrame.symm) x =
      D12Complex.coordinateLaplacian u (planeFrame.symm x) := by
  rw [P201.MeanValues.laplacian_bridge _ _ (hu.comp x planeFrame.symm.contDiff.contDiffAt),
    D12Complex.HarmonicFoundation.coordinateLaplacian_eq_laplacian _ _ hu,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
      (Complex.orthonormalBasisOneI.map planeFrame),
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
      Complex.orthonormalBasisOneI]
  have hi := planeFrame.symm.toContinuousLinearEquiv.iteratedFDerivWithin_comp_right u
    uniqueDiffOn_univ (x := x) (mem_univ _) 2
  simp only [preimage_univ, iteratedFDerivWithin_univ] at hi
  change iteratedFDeriv ℝ 2 (u ∘ planeFrame.symm) x = _ at hi
  dsimp only
  rw [hi]
  apply Finset.sum_congr rfl
  intro i _
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext j
  have h : planeFrame.symm (planeFrame (Complex.orthonormalBasisOneI i)) =
      Complex.orthonormalBasisOneI i := planeFrame.symm_apply_apply _
  fin_cases j <;> exact h

private theorem diskSurfaceMass : P201Specs.omega 2 = 2 * Real.pi := by
  change (P201Specs.unitSurface 2).real univ = _
  rw [P201.unitSurfaceMass, Measure.real, EuclideanSpace.volume_ball_fin_two]
  simp [ENNReal.toReal_ofReal Real.pi_pos.le]

private theorem diskSurfaceMean_derivative {u : ℂ → ℝ} {s R : ℝ} (hs : 0 < s) (hsR : s < R)
    (hu : ContDiffOn ℝ 2 u (ball 0 R)) :
    HasDerivAt (diskSurfaceMean u)
      ((2 * Real.pi * s)⁻¹ * ∫ z in ball (0 : ℂ) s, D12Complex.coordinateLaplacian u z) s := by
  let Ω : TopologicalSpace.Opens (Space 2) := ⟨ball 0 R, isOpen_ball⟩
  have huf : ContDiffOn ℝ 2 (u ∘ planeFrame.symm) Ω :=
    hu.comp planeFrame.symm.contDiff.contDiffOn fun _ hx => planeFrame_mem.mpr hx
  have hd := P201.MeanValues.spherical_mean_derivative (n := 2) (by decide)
    Ω _ huf 0 s hs (closedBall_subset_ball hsR)
  have he : (∫ x in ball (0 : Space 2) s, P201Specs.laplacian (u ∘ planeFrame.symm) x) =
      ∫ z in ball (0 : ℂ) s, D12Complex.coordinateLaplacian u z := by
    calc
      _ = ∫ x in ball (0 : Space 2) s, D12Complex.coordinateLaplacian u (planeFrame.symm x) := by
        apply setIntegral_congr_fun measurableSet_ball
        intro x hx
        exact frame_laplacian (hu.contDiffAt (isOpen_ball.mem_nhds
          (ball_subset_ball hsR.le (planeFrame_mem.mpr hx))))
      _ = _ := by
        have hm := planeFrame.symm.measurePreserving
        have hp : planeFrame.symm ⁻¹' ball (0 : ℂ) s = ball (0 : Space 2) s :=
          Set.ext fun _ => planeFrame_mem
        rw [← hp]
        exact hm.setIntegral_preimage_emb planeFrame.symm.toHomeomorph.measurableEmbedding _ _
  change HasDerivAt (diskSurfaceMean u)
    ((P201Specs.omega 2 * s ^ (2 - 1 : ℕ))⁻¹ •
      ∫ x in ball (0 : Space 2) s, P201Specs.laplacian (u ∘ planeFrame.symm) x) s at hd
  rw [he, diskSurfaceMass] at hd
  simpa only [Nat.reduceSub, pow_one, smul_eq_mul] using hd

private theorem frame_smul_mem_closedBall {w : Space 2} (hw : w ∈ sphere 0 1)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    planeFrame.symm (s • w) ∈ closedBall 0 t := by
  rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map, norm_smul,
    mem_sphere_zero_iff_norm.mp hw, Real.norm_of_nonneg hs, mul_one]
  exact hst

private theorem surfaceMean_eq_of_boundary {f g : ℂ → ℝ} {s : ℝ} (hs : 0 < s)
    (he : EqOn f g (sphere 0 s)) : diskSurfaceMean f s = diskSurfaceMean g s := by
  unfold diskSurfaceMean P201.MeanValues.unitSphereMean P201Specs.MeanValues.unitSphereMean
  congr 1
  apply integral_congr_ae
  filter_upwards [P201.MeanValues.unitSurface_ae_mem 2] with w hw
  simp only [zero_add, Function.comp_apply]
  apply he
  rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, norm_smul,
    mem_sphere_zero_iff_norm.mp hw, Real.norm_of_nonneg hs.le, mul_one]

private theorem diskSurfaceMean_tendsto_left {f : ℂ → ℝ} {t : ℝ} (ht : 0 < t)
    (hf : ContinuousOn f (closedBall 0 t)) :
    Tendsto (diskSurfaceMean f) (𝓝[<] t) (𝓝 (diskSurfaceMean f t)) := by
  let μ := P201Specs.unitSurface 2
  have hnear : ∀ᶠ s : ℝ in 𝓝[<] t, 0 ≤ s ∧ s ≤ t := by
    filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds ht), self_mem_nhdsWithin] with s hs hst
    exact ⟨hs.le, (mem_Iio.mp hst).le⟩
  have hmeas (s : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
      Integrable (fun w : Space 2 => f (planeFrame.symm (s • w))) μ :=
    P201.MeanValues.unitSurface_integrable_of_continuousOn
      (hf.comp (by fun_prop) fun _ hw => frame_smul_mem_closedBall hw hs hst)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) t).bddAbove_image hf.norm
  have hconv : Tendsto (fun s : ℝ => ∫ w, f (planeFrame.symm (s • w)) ∂μ)
      (𝓝[<] t) (𝓝 (∫ w, f (planeFrame.symm (t • w)) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      (hnear.mono fun s hs => (hmeas s hs.1 hs.2).aestronglyMeasurable) ?_
      (integrable_const C) ?_
    · filter_upwards [hnear] with s hs
      filter_upwards [P201.MeanValues.unitSurface_ae_mem 2] with w hw
      exact hC (mem_image_of_mem _ (frame_smul_mem_closedBall hw hs.1 hs.2))
    · filter_upwards [P201.MeanValues.unitSurface_ae_mem 2] with w hw
      exact (hf _ (frame_smul_mem_closedBall hw ht.le le_rfl)).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr
          ⟨(show Continuous (fun s : ℝ => planeFrame.symm (s • w)) by fun_prop).continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds, hnear.mono fun s hs => frame_smul_mem_closedBall hw hs.1 hs.2⟩)
  unfold diskSurfaceMean
  simp only [P201.MeanValues.unitSphereMean, P201Specs.MeanValues.unitSphereMean,
    zero_add, Function.comp_apply]
  change Tendsto (fun s : ℝ => (P201Specs.omega 2)⁻¹ •
    ∫ w, f (planeFrame.symm (s • w)) ∂μ) _ (𝓝 ((P201Specs.omega 2)⁻¹ •
      ∫ w, f (planeFrame.symm (t • w)) ∂μ))
  exact hconv.const_smul (P201Specs.omega 2)⁻¹

/-- Compare the angular and Euclidean surface means by taking the harmonic
extension of the same boundary data and evaluating it at the center. -/
private theorem circleAverage_eq_diskSurfaceMean {u : ℂ → ℝ} {t : ℝ} (ht : 0 < t)
    (hu : ContinuousOn u (sphere 0 t)) :
    Real.circleAverage u 0 t = diskSurfaceMean u t := by
  let H := D12Complex.diskPoissonExtension 0 t u
  obtain ⟨hc, hh, hb⟩ := D12Complex.SubharmonicDefinition.diskPoissonExtension_solution 0 t u ht hu
  have hcenter := D12Complex.SubharmonicDefinition.diskPoissonExtension_center 0 t u ht hu
  have hzero : ∀ s ∈ Ioo (0 : ℝ) t, H 0 = diskSurfaceMean H s := by
    intro s hs
    let Ω : TopologicalSpace.Opens (Space 2) := ⟨ball 0 t, isOpen_ball⟩
    have hH : P201.MeanValues.IsHarmonic Ω (H ∘ planeFrame.symm) := by
      have hHc : ContDiffOn ℝ 2 (H ∘ planeFrame.symm) Ω :=
        hh.2.1.comp planeFrame.symm.contDiff.contDiffOn fun _ hx => planeFrame_mem.mpr hx
      refine ⟨hHc, fun x hx => ?_⟩
      have hmem := planeFrame_mem.mpr (show x ∈ ball 0 t from hx)
      rw [frame_laplacian (hh.2.1.contDiffAt (isOpen_ball.mem_nhds hmem))]
      exact hh.2.2 _ hmem
    have h := P201.MeanValues.harmonic_sphere_means (n := 2) (by decide) Ω
      (H ∘ planeFrame.symm) hH 0 s hs.1 (closedBall_subset_ball hs.2)
    rw [P201.MeanValues.sphere_mean_normalization (by decide) _ _ _ hs.1] at h
    simpa only [Function.comp_apply, map_zero, diskSurfaceMean] using h
  have hconst : diskSurfaceMean H =ᶠ[𝓝[<] t] fun _ => H 0 := by
    filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds ht), self_mem_nhdsWithin] with s hs hs'
    exact (hzero s ⟨hs, hs'⟩).symm
  calc
    Real.circleAverage u 0 t = H 0 := hcenter.symm
    _ = diskSurfaceMean H t :=
      tendsto_nhds_unique (tendsto_const_nhds.congr' hconst.symm)
        (diskSurfaceMean_tendsto_left ht hc)
    _ = diskSurfaceMean u t := surfaceMean_eq_of_boundary ht hb

/-- Integrate the radial derivative bound by monotonicity after subtracting
`M log s` from the mean. -/
private theorem smoothMean_le_log {v : ℂ → ℝ} {a t R M : ℝ}
    (ha : 0 < a) (hat : a < t) (htR : t < R) (hv : ContDiffOn ℝ 2 v (ball 0 R))
    (hzero : EqOn v 0 (sphere 0 a))
    (hmass : ∀ s ∈ Ioo a t,
      (∫ z in ball (0 : ℂ) s, D12Complex.coordinateLaplacian v z) ≤ 2 * Real.pi * M) :
    diskSurfaceMean v t ≤ M * (Real.log t - Real.log a) := by
  let F := fun s : ℝ => diskSurfaceMean v s - M * Real.log s
  have hD (s : ℝ) (hs : s ∈ Icc a t) :
      HasDerivAt F
        ((2 * Real.pi * s)⁻¹ * (∫ z in ball (0 : ℂ) s, D12Complex.coordinateLaplacian v z) -
          M * s⁻¹) s :=
    (diskSurfaceMean_derivative (ha.trans_le hs.1) (hs.2.trans_lt htR) hv).sub
      ((Real.hasDerivAt_log (ha.trans_le hs.1).ne').const_mul M)
  have hanti : AntitoneOn F (Icc a t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a t)
      (fun s hs => (hD s hs).continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Icc]
      exact fun s hs => (hD s (Ioo_subset_Icc_self hs)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      rw [(hD s (Ioo_subset_Icc_self hs)).deriv, sub_nonpos]
      calc
        _ ≤ (2 * Real.pi * s)⁻¹ * (2 * Real.pi * M) :=
          mul_le_mul_of_nonneg_left (hmass s hs) (by positivity [ha.trans hs.1])
        _ = M * s⁻¹ := by field_simp [Real.pi_ne_zero, (ha.trans hs.1).ne']
  have h := hanti (left_mem_Icc.mpr hat.le) (right_mem_Icc.mpr hat.le) hat.le
  have hza : diskSurfaceMean v a = 0 := by
    rw [surfaceMean_eq_of_boundary ha hzero]
    simp [diskSurfaceMean, P201.MeanValues.unitSphereMean, P201Specs.MeanValues.unitSphereMean]
  dsimp only [F] at h
  rw [hza] at h
  linarith

private theorem smallRadii_neBot : NeBot SmallRadii := by
  apply Filter.comap_neBot
  intro S hS
  have he : ∀ᶠ x : ℝ in 𝓝[>] 0, x ∈ S ∧ x ∈ Ioi 0 := by
    filter_upwards [nhdsWithin_le_nhds hS, self_mem_nhdsWithin] with x hx hx0
    exact ⟨hx, hx0⟩
  obtain ⟨x, hx, hx0⟩ := he.exists
  exact ⟨⟨x, hx0⟩, hx⟩

private theorem circleAverage_localized_tendsto {u : ℂ → ℝ} {t : ℝ} (ht : 0 < t) (ht1 : t < 1)
    (hu : ContinuousOn u unitDisk) :
    Tendsto (fun ε => Real.circleAverage (localized unitDisk ε u) 0 t) SmallRadii
      (𝓝 (Real.circleAverage u 0 t)) := by
  have hK : sphere (0 : ℂ) t ⊆ unitDisk := sphere_subset_closedBall.trans (closedBall_subset_ball ht1)
  have h := Mollify.tendsto_uniformly_on_compacts (U := unitDisk) isOpen_ball hu _ (isCompact_sphere 0 t) hK
  have h' := h.comp (circleMap 0 t)
  simp_rw [Real.circleAverage_def]
  apply Tendsto.const_smul
  let : SmallRadii.IsCountablyGenerated := Filter.comap.isCountablyGenerated _ _
  apply TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn
  · -- The localized convolution is smooth wherever its kernel fits in the disk.
    filter_upwards [eventually_small (show 0 < (1 - t) / 2 by linarith)] with ε hε
    apply ContinuousOn.comp _ (continuous_circleMap _ _).continuousOn
      (fun θ _ => circleMap_mem_sphere _ ht.le θ)
    have hi : sphere (0 : ℂ) t ⊆ MollifySpec.interior unitDisk ε := by
      intro z hz
      refine ⟨(1 - t) / 2, hε, fun w hw => ?_⟩
      have hz' := mem_sphere.mp hz
      have hw' := mem_closedBall.mp hw
      exact mem_ball.mpr (by linarith [dist_triangle w z 0])
    exact (Mollify.smooth_locally_integrable isOpen_ball
      (hu.locallyIntegrableOn (μ := planeArea) measurableSet_ball) ε).continuousOn.mono hi
  · exact h'.mono (fun θ _ => circleMap_mem_sphere _ ht.le θ)

/-- Mollify inside a larger disk and start the radial estimate at a radius
strictly inside the zero disk. The mollified Laplacian has no more mass
than the original measure, uniformly in the smoothing radius. -/
private theorem circleAverage_le_log_mass {u : ℂ → ℝ} {ν : Measure ℂ}
    [IsFiniteMeasure (ν.restrict unitDisk)] {ρ t : ℝ}
    (hρ : 0 < ρ) (hρt : ρ < t) (ht : t < 1)
    (hu : ContinuousOn u unitDisk) (hzero : EqOn u 0 (ball 0 ρ))
    (hν : HasDiskLaplacian u ν) :
    Real.circleAverage u 0 t ≤ Real.log (1 / ρ) * (ν unitDisk).toReal := by
  let := smallRadii_neBot
  let M := (ν unitDisk).toReal
  let R := (1 + t) / 2
  have hRt : t < R := by dsimp [R]; linarith
  have hR1 : R < 1 := by dsimp [R]; linarith
  have ht0 := hρ.trans hρt
  have hloc := hu.locallyIntegrableOn (μ := planeArea) (show MeasurableSet unitDisk from measurableSet_ball)
  have hb (a : ℝ) (ha : a ∈ Ioo (0 : ℝ) ρ) :
      Real.circleAverage u 0 t ≤ Real.log (1 / a) * M := by
    apply le_of_tendsto (circleAverage_localized_tendsto ht0 ht hu)
    filter_upwards [eventually_small (show 0 < ρ - a by linarith [ha.2]),
      eventually_small (show 0 < (1 - R) / 2 by linarith)] with ε hεa hεR
    let v := localized unitDisk ε u
    have hsub : ball (0 : ℂ) R ⊆ MollifySpec.interior unitDisk ε := by
      intro z hz
      refine ⟨(1 - R) / 2, hεR, fun w hw => ?_⟩
      have hz' := mem_ball.mp hz
      have hw' := mem_closedBall.mp hw
      exact mem_ball.mpr (by linarith [dist_triangle w z 0])
    have hv : ContDiffOn ℝ 2 v (ball 0 R) :=
      ((Mollify.smooth_locally_integrable (U := unitDisk) isOpen_ball hloc ε).mono hsub).of_le (by simp)
    have hv0 : EqOn v 0 (sphere 0 a) := by
      intro z hz
      change MollifySpec.smooth ε (unitDisk.indicator u) z = 0
      have he : EqOn (unitDisk.indicator u) 0 (closedBall z ε.1) := by
        intro w hw
        have hwρ : w ∈ ball 0 ρ := by
          have hw' := mem_closedBall.mp hw
          have hz' := mem_sphere.mp hz
          exact mem_ball.mpr (by linarith [dist_triangle w z 0])
        have hwD : w ∈ unitDisk := ball_subset_ball ((hρt.trans ht).le) hwρ
        rw [indicator_of_mem hwD, hzero hwρ]
      rw [smooth_locality he]
      simp [MollifySpec.smooth]
    have hmass (s : ℝ) (hs : s ∈ Ioo a t) :
        (∫ z in ball (0 : ℂ) s, D12Complex.coordinateLaplacian v z) ≤ 2 * Real.pi * M := by
      have he (z : ℂ) (hz : z ∈ ball 0 s) :
          D12Complex.coordinateLaplacian v z =
            (2 * Real.pi) * ∫ w in unitDisk, kernel ε (z - w) ∂ν := by
        have hzR := ball_subset_ball (hs.2.trans hRt).le hz
        exact smoothed_disk_laplacian hloc hν (hsub hzR)
          (hv.contDiffAt (isOpen_ball.mem_nhds hzR))
      have hi := measure_smoothing_mass ε (ν.restrict unitDisk)
      rw [setIntegral_congr_fun measurableSet_ball he, integral_const_mul]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        _ ≤ ∫ z, (∫ w in unitDisk, kernel ε (z - w) ∂ν) ∂planeArea := by
          exact setIntegral_le_integral hi.1 (Eventually.of_forall fun z =>
            integral_nonneg fun w => (Mollify.kernel_properties ε).2.1 (z - w))
        _ = M := by simpa only [M, Measure.real, Measure.restrict_apply_univ] using hi.2
    change Real.circleAverage v 0 t ≤ _
    rw [circleAverage_eq_diskSurfaceMean ht0
      (hv.continuousOn.mono (sphere_subset_closedBall.trans (closedBall_subset_ball hRt)))]
    apply (smoothMean_le_log ha.1 (ha.2.trans hρt) hRt hv hv0 hmass).trans
    rw [Real.log_div one_ne_zero ha.1.ne', Real.log_one, zero_sub, mul_comm M]
    have hlog := Real.log_nonpos ht0.le ht.le
    have hlog_le : Real.log t - Real.log a ≤ -Real.log a := by linarith
    exact mul_le_mul_of_nonneg_right hlog_le ENNReal.toReal_nonneg
  have hl : Tendsto (fun a : ℝ => Real.log (1 / a) * M) (𝓝[<] ρ)
      (𝓝 (Real.log (1 / ρ) * M)) := by
    have hc : ContinuousAt (fun a : ℝ => Real.log (1 / a) * M) ρ := by
      apply ContinuousAt.mul_const
      exact (continuousAt_const.div continuousAt_id hρ.ne').log (one_div_ne_zero hρ.ne')
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hl (by
    filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds hρ), self_mem_nhdsWithin] with a ha haρ
    exact hb a ⟨ha, haρ⟩)

/-- Poisson comparison and the finite-mass Jensen estimate on the unit disk. -/
theorem diskJensenBound : JensenSpec.diskJensenBound_type := by
  intro u ν _ ρ r hρ hρ1 hr hr1 hu hn hzero hν t z hz
  have hrt : r < t := by dsimp [t]; linarith
  have ht : t < 1 := by dsimp [t]; linarith
  have hcoef : 0 ≤ (t + r) / (t - r) := div_nonneg (by linarith) (by linarith)
  by_cases h : ρ < t
  · rw [mul_assoc]
    apply (poissonComparisonBound hu hn hr hrt ht hz).trans
    exact mul_le_mul_of_nonneg_left (circleAverage_le_log_mass hρ h ht hu.2.1 hzero hν) hcoef
  · rw [hzero (ball_subset_ball (hrt.le.trans (le_of_not_gt h)) hz)]
    exact mul_nonneg (mul_nonneg hcoef (Real.log_nonneg (by rw [le_div_iff₀ hρ]; linarith)))
      ENNReal.toReal_nonneg

end YeChenII
