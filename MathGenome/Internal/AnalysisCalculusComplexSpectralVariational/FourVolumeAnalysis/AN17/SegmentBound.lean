import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.SegmentBound
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

open MeasureTheory Metric Filter Set Topology
open scoped RealInnerProductSpace NNReal Interval
namespace FourVolumeAnalysis.AN17

variable {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {x y d : EuclideanSpace ℝ (Fin n)} {r t B : ℝ} {K : ℝ≥0}

private lemma boundOnLine (hf : LipschitzOnWith K f (ball x r))
    (hy : y ∈ ball x r) (he : y + t • d ∈ ball x r) (ht : 0 < t)
    (hB : ∀ z ∈ ball x r, DifferentiableAt ℝ f z → ⟪gradient f z, d⟫ ≤ B)
    (hd : ∀ᵐ s : ℝ, y + s • d ∈ ball x r → DifferentiableAt ℝ f (y + s • d)) :
    f (y + t • d) - f y ≤ B * t := by
  let g : ℝ → EuclideanSpace ℝ (Fin n) := fun s => y + s • d
  have hm : MapsTo g (Icc 0 t) (ball x r) := by
    intro s hs
    have hu : s / t ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hs.1 ht.le, (div_le_one ht).2 hs.2⟩
    simpa only [g, smul_smul, div_mul_cancel₀ _ ht.ne'] using
      (convex_ball x r).add_smul_mem hy he hu
  let L := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) d
  have hg : LipschitzWith (0 + ‖L‖₊) g :=
    (LipschitzWith.const y).add L.lipschitzWith
  have hac : AbsolutelyContinuousOnInterval (f ∘ g) 0 t := by
    apply LipschitzOnWith.absolutelyContinuousOnInterval
    exact hf.comp hg.lipschitzOnWith (by rwa [uIcc_of_le ht.le])
  have hle : deriv (f ∘ g) ≤ᵐ[volume.restrict (Icc 0 t)] (fun _ => B) := by
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hd] with s hs hst
    have hz : DifferentiableAt ℝ f (g s) := hs (hm hst)
    have hg' : HasDerivAt g d s := by
      simpa only [one_smul] using (((hasDerivAt_id' s).smul_const d).const_add y)
    rw [(hz.hasFDerivAt.comp_hasDerivAt s hg').deriv, ← inner_gradient_left]
    exact hB _ (hm hst) hz
  have h := intervalIntegral.integral_mono_ae_restrict ht.le hac.intervalIntegrable_deriv
    intervalIntegrable_const hle
  rw [hac.integral_deriv_eq_sub, intervalIntegral.integral_const] at h
  simpa [g, mul_comm] using h

/-- A common upper bound on directional derivatives at differentiability
points controls every positive step whose endpoints lie in the ball. -/
theorem segmentBound (hf : LipschitzOnWith K f (ball x r))
    (hy : y ∈ ball x r) (he : y + t • d ∈ ball x r) (ht : 0 < t)
    (hB : ∀ z ∈ ball x r, DifferentiableAt ℝ f z → ⟪gradient f z, d⟫ ≤ B) :
    (f (y + t • d) - f y) / t ≤ B := by
  -- Enlarge the exceptional set before disintegrating along the direction d.
  have ha : ∀ᵐ z, z ∈ ball x r → DifferentiableAt ℝ f z := by
    filter_upwards [hf.ae_differentiableWithinAt_of_mem (μ := volume)] with z hz h
    exact (hz h).differentiableAt (isOpen_ball.mem_nhds h)
  obtain ⟨N, hN, hm, hn⟩ := exists_measurable_superset_of_null (ae_iff.mp ha)
  have hc : ∀ᵐ z, z ∈ Nᶜ := by simpa [ae_iff] using hn
  let L := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) d
  have lines := (ae_ae_add_linearMap_mem_iff L.toLinearMap volume volume hm.compl).2 hc
  have good := mem_closure_iff_frequently.mp (Measure.dense_of_ae lines y)
  have shift : ContinuousAt (fun z => z + t • d) y := continuousAt_id.add continuousAt_const
  have ends : ∀ᶠ z in 𝓝 y, z ∈ ball x r ∧ z + t • d ∈ ball x r :=
    (isOpen_ball.eventually_mem hy).and
      (shift.eventually (isOpen_ball.eventually_mem he))
  have cont : ContinuousAt (fun z => f (z + t • d) - f z) y :=
    ((hf.continuousOn.continuousAt (isOpen_ball.mem_nhds he)).comp (f := fun z => z + t • d) shift).sub
      (hf.continuousOn.continuousAt (isOpen_ball.mem_nhds hy))
  apply (div_le_iff₀ ht).2
  apply le_of_tendsto_of_tendsto_of_frequently cont tendsto_const_nhds
  refine (good.and_eventually ends).mono ?_
  rintro z ⟨hz, hz₀, hzt⟩
  apply boundOnLine hf hz₀ hzt ht hB
  change ∀ᵐ s : ℝ, z + s • d ∈ Nᶜ at hz
  filter_upwards [hz] with s hs
  exact of_not_not (fun h => hs (hN h))

end FourVolumeAnalysis.AN17
