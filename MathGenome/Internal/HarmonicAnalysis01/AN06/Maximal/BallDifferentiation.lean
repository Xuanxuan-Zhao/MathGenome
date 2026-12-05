import MathGenome.Internal.HarmonicAnalysis01.AN06.Maximal.LebesguePoint
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Maximal.BallDifferentiation
import Mathlib.MeasureTheory.Covering.DensityTheorem

/-! Lebesgue differentiation and density along shrinking Euclidean balls. -/

open Filter MeasureTheory Metric Set
open scoped Topology

namespace AN06.Maximal

universe u

variable {d : ℕ}

/-- The filter of center-radius pairs of shrinking open balls containing `x`. -/
abbrev containingBalls (x : Fourier.Euclidean d) : Filter (Fourier.Euclidean d × ℝ) :=
  Specs.AN06.Maximal.containingBalls x

theorem tendsto_along_containingBalls {x : Fourier.Euclidean d} {ι : Type u} {l : Filter ι}
    (z : ι → Fourier.Euclidean d) (r : ι → ℝ)
    (hr : Tendsto r l (𝓝[>] (0 : ℝ))) (hx : ∀ᶠ i in l, x ∈ ball (z i) (r i)) :
    Tendsto (fun i => (z i, r i)) l (containingBalls x) := by
  exact tendsto_inf.mpr ⟨tendsto_principal.mpr hx, tendsto_comap_iff.mpr hr⟩

private theorem tendsto_radius (x : Fourier.Euclidean d) :
    Tendsto Prod.snd (containingBalls x) (𝓝[>] (0 : ℝ)) :=
  tendsto_inf_right tendsto_comap

private theorem eventually_mem_closedBall (x : Fourier.Euclidean d) :
    ∀ᶠ p in containingBalls x, x ∈ closedBall p.1 (1 * p.2) := by
  have hx : ∀ᶠ p : Fourier.Euclidean d × ℝ in containingBalls x, x ∈ ball p.1 p.2 :=
    (eventually_mem_principal _).filter_mono inf_le_left
  exact hx.mono fun p hp => by simpa only [one_mul] using ball_subset_closedBall hp

private theorem ball_ae_eq_closedBall (z : Fourier.Euclidean d) {r : ℝ} (hr : 0 < r) :
    ball z r =ᵐ[volume] closedBall z r := by
  refine ae_eq_set.mpr ⟨?_, ?_⟩
  · rw [sdiff_eq_empty.mpr ball_subset_closedBall, measure_empty]
  · rw [closedBall_sdiff_ball]
    exact volume.addHaar_sphere_of_ne_zero z hr.ne'

private theorem ae_oscillation_tendsto [NeZero d] {F : Type u} [NormedAddCommGroup F]
    (f : Fourier.Euclidean d → F) (hf : LocallyIntegrable f volume) :
    ∀ᵐ x ∂volume,
      Tendsto (fun p : Fourier.Euclidean d × ℝ =>
        (volume.real (ball p.1 p.2))⁻¹ * ∫ y in ball p.1 p.2, ‖f y - f x‖ ∂volume)
        (containingBalls x) (𝓝 0) := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume hf 1] with x hx
  have hclosed := hx Prod.fst Prod.snd (tendsto_radius x) (eventually_mem_closedBall x)
  apply hclosed.congr'
  filter_upwards [tendsto_radius x self_mem_nhdsWithin] with p (hp : 0 < p.2)
  have hball := ball_ae_eq_closedBall p.1 hp
  simp only [setAverage_eq, smul_eq_mul, measureReal_congr hball,
    Measure.restrict_congr_set hball]

/-- Almost every point is a Lebesgue point, with convergence also along all shrinking
balls containing that point. -/
theorem ae_differentiation_by_balls [NeZero d] {F : Type u} [NormedAddCommGroup F]
    (f : Fourier.Euclidean d → F) (hf : LocallyIntegrable f volume) :
    ∀ᵐ x ∂volume, IsLebesguePoint f hf x ∧
      Tendsto (fun p : Fourier.Euclidean d × ℝ =>
        (volume.real (ball p.1 p.2))⁻¹ * ∫ y in ball p.1 p.2, ‖f y - f x‖ ∂volume)
        (containingBalls x) (𝓝 0) := by
  filter_upwards [ae_oscillation_tendsto f hf] with x hopen
  refine ⟨?_, hopen⟩
  unfold IsLebesguePoint Specs.AN06.Maximal.IsLebesguePoint
  change Tendsto (fun r : ℝ =>
    (volume.real (ball x r))⁻¹ * ∫ y in ball x r, ‖f y - f x‖ ∂volume)
    (𝓝[>] (0 : ℝ)) (𝓝 0)
  have hcenter : Tendsto (fun r : ℝ => (x, r)) (𝓝[>] (0 : ℝ)) (containingBalls x) := by
    refine tendsto_along_containingBalls (x := x) (fun _ : ℝ => x) id tendsto_id ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact mem_ball_self hr
  simpa only [Function.comp_def] using hopen.comp hcenter

private theorem ae_density_one (s : Set (Fourier.Euclidean d)) :
    ∀ᵐ x ∂volume.restrict s,
      Tendsto (fun p : Fourier.Euclidean d × ℝ =>
        volume.real (s ∩ ball p.1 p.2) / volume.real (ball p.1 p.2))
        (containingBalls x) (𝓝 1) := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div volume s 1] with x hx
  have hclosed := hx Prod.fst Prod.snd (tendsto_radius x) (eventually_mem_closedBall x)
  have hreal := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hclosed
  rw [ENNReal.toReal_one] at hreal
  apply hreal.congr'
  filter_upwards [tendsto_radius x self_mem_nhdsWithin] with p (hp : 0 < p.2)
  have hball := ball_ae_eq_closedBall p.1 hp
  simp only [Function.comp_apply, ENNReal.toReal_div, ← measureReal_def,
    measureReal_congr hball, measureReal_congr (ae_eq_set_inter Filter.EventuallyEq.rfl hball)]

/-- A Lebesgue-measurable set has density one almost everywhere on the set and
density zero almost everywhere on its complement. -/
theorem density_by_balls [NeZero d] (s : Set (Fourier.Euclidean d))
    (hs : NullMeasurableSet s volume) :
    let density := fun p : Fourier.Euclidean d × ℝ =>
      volume.real (s ∩ ball p.1 p.2) / volume.real (ball p.1 p.2)
    (∀ᵐ x ∂volume.restrict s, Tendsto density (containingBalls x) (𝓝 (1 : ℝ))) ∧
    (∀ᵐ x ∂volume.restrict sᶜ, Tendsto density (containingBalls x) (𝓝 (0 : ℝ))) := by
  refine ⟨ae_density_one s, ?_⟩
  filter_upwards [ae_density_one sᶜ] with x hx
  have hlim := tendsto_const_nhds.sub hx (a := (1 : ℝ))
  rw [sub_self] at hlim
  apply hlim.congr'
  filter_upwards [tendsto_radius x self_mem_nhdsWithin] with p (hp : 0 < p.2)
  have hfin := (measure_ball_lt_top (μ := (volume : Measure (Fourier.Euclidean d)))
    (x := p.1) (r := p.2)).ne
  have hpos : 0 < volume.real (ball p.1 p.2) :=
    ENNReal.toReal_pos (measure_ball_pos volume p.1 hp).ne' hfin
  have hsplit : volume.real (s ∩ ball p.1 p.2) + volume.real (sᶜ ∩ ball p.1 p.2) =
      volume.real (ball p.1 p.2) := by
    rw [inter_comm s, inter_comm sᶜ, ← sdiff_eq]
    exact measureReal_inter_add_sdiff₀ hs hfin
  change 1 - volume.real (sᶜ ∩ ball p.1 p.2) / volume.real (ball p.1 p.2) =
    volume.real (s ∩ ball p.1 p.2) / volume.real (ball p.1 p.2)
  rw [eq_sub_of_add_eq hsplit, sub_div, div_self hpos.ne']

end AN06.Maximal
