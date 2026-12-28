import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.ChartTests
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.ChartHessian
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.C06_02
import Mathlib.Analysis.Calculus.ContDiff.RCLike

open Filter Topology
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C03.HigherInterfaces.Model
open Specs.D04.C05.ExtremaInterfaces.Model

namespace FourVolumeAnalysis.AN02

private theorem chart_bound {m n : ℕ} {θ : E m → E n} {u₀ : E m}
    {M : Set (E n)} (ht : ContDiffAt ℝ 1 θ u₀)
    (hcov : 𝓝[M] (θ u₀) ≤ map θ (𝓝 u₀)) {b r : ℝ} (hb : 0 < b) (hr : 0 < r) :
    ∃ d > 0, ∀ᶠ x in 𝓝[M] (θ u₀), ∃ h, ‖h‖ < r ∧ θ (u₀ + h) = x ∧
      d * ‖x - θ u₀‖ ^ 2 ≤ b * ‖h‖ ^ 2 := by
  obtain ⟨K, S, hS, hK⟩ := ht.exists_lipschitzOnWith
  let C : ℝ := K + 1
  have cp : 0 < C := by unfold C; positivity
  have dp := div_pos hb (pow_pos cp 2)
  refine ⟨_, dp, Filter.Eventually.filter_mono hcov (eventually_map.mpr ?_)⟩
  filter_upwards [hS, Metric.ball_mem_nhds u₀ hr] with u hu hur
  refine ⟨u - u₀, by simpa [Metric.mem_ball, dist_eq_norm] using hur,
    by rw [add_sub_cancel], ?_⟩
  have he := hK.dist_le_mul u hu u₀ (mem_of_mem_nhds hS)
  rw [dist_eq_norm, dist_eq_norm] at he
  have hle : ‖θ u - θ u₀‖ ≤ C * ‖u - u₀‖ :=
    he.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hle 2) dp.le).trans_eq ?_
  rw [mul_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_pos cp 2).ne']

set_option maxHeartbeats 800000 in
theorem chart_tests : Specs.FourVolumeAnalysis.AN02.chart_tests := by
  intro m n F _ _ A U θ f G u₀ a c ℓ hA hU ht hf hg hm hu ha hc hl
  subst a
  intro M T B hcov hi hrange
  have hM (u) (h : u ∈ A) : θ u ∈ M := ⟨hm h, hc u h⟩
  have hta := ht.contDiffAt (hA.mem_nhds hu)
  have ht1 : ContDiffAt ℝ 1 θ u₀ := hta.of_le (by decide)
  have pull (p : E n → Prop) (hp : ∃ r > 0, ∀ x ∈ M, ‖x - θ u₀‖ < r → p x) :
      ∃ r > 0, ∀ u ∈ A, ‖u - u₀‖ < r → p (θ u) := by
    obtain ⟨r, hr, hh⟩ := hp
    obtain ⟨s, hs, h⟩ := Metric.continuousAt_iff.mp hta.continuousAt r hr
    exact ⟨s, hs, fun u h' h'' => hh _ (hM u h') (by
      rw [← dist_eq_norm]; exact h (by rwa [dist_eq_norm]))⟩
  have h2 := D04.crOn_timesDifferentiableAt 2 A (f ∘ θ) hA
    ((D04.crOn_iff_contDiffOn 2 A _ hA).mpr (hf.comp ht hm)) u₀ hu
  obtain ⟨hz, hh⟩ := chart_hessian hA hU ht hf hg hm hu rfl hc hl
  let D := fderiv ℝ θ u₀
  have mem (s) : D s ∈ T := by
    change D s ∈ (T : Set (E n))
    rw [← hrange]
    exact ⟨s, rfl⟩
  have onto (v) (hv : v ∈ T) : ∃ s, D s = v := by
    change v ∈ Set.range (fderiv ℝ θ u₀)
    rwa [hrange]
  have nz (s) (hs : s ≠ 0) : D s ≠ 0 := fun e => hs (hi (e.trans (map_zero D).symm))
  have diag (s) : differentialDiagonal (higherDifferential 2 (f ∘ θ) u₀) s = B ℓ (D s) (D s) := by
    refine Eq.trans ?_ (hh s s)
    unfold differentialDiagonal
    congr 1
    funext i
    fin_cases i <;> rfl
  have hmin : LocalMinimumOn M f (θ u₀) → ∀ v ∈ T, 0 ≤ B ℓ v v := by
    intro h v hv
    obtain ⟨s, rfl⟩ := onto v hv
    rw [← diag]
    exact (secondOrder_minimum A _ _ h2 ⟨hu, pull (fun x => f (θ u₀) ≤ f x) h.2⟩).2 s
  have hmax : LocalMaximumOn M f (θ u₀) → ∀ v ∈ T, B ℓ v v ≤ 0 := by
    intro h v hv
    obtain ⟨s, rfl⟩ := onto v hv
    rw [← diag]
    exact (secondOrder_maximum A _ _ h2 ⟨hu, pull (fun x => f x ≤ f (θ u₀)) h.2⟩).2 s
  refine ⟨?_, hmin, hmax, ?_, ?_, ?_⟩
  · intro l h v hv w hw
    obtain ⟨s, rfl⟩ := onto v hv
    obtain ⟨t, rfl⟩ := onto w hw
    exact (hh s t).symm.trans ((chart_hessian hA hU ht hf hg hm hu rfl hc h).2 s t)
  · intro hs
    obtain ⟨b, hb, r, hr, bound⟩ := (secondOrder_positive A (f ∘ θ) u₀ h2 hz (by
      intro s h
      rw [diag]
      exact hs _ (mem s) (nz s h))).2
    obtain ⟨d, hd, hd'⟩ := chart_bound ht1 hcov hb hr
    have est : ∀ᶠ x in 𝓝[M] (θ u₀), f (θ u₀) + d * ‖x - θ u₀‖ ^ 2 ≤ f x := by
      filter_upwards [hd'] with x h
      obtain ⟨v, hv, rfl, hle⟩ := h
      have hx := (bound v hv).2
      exact (add_le_add_right hle _).trans hx
    refine ⟨⟨hM _ hu, ?_⟩, d, hd, est⟩
    obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhdsWithin_iff.mp est
    refine ⟨ρ, hρ, fun x hxm hxr hne => ?_⟩
    have hx : f (θ u₀) + d * ‖x - θ u₀‖ ^ 2 ≤ f x :=
      hball (a := x) ⟨by rwa [Metric.mem_ball, dist_eq_norm], hxm⟩
    have hp := mul_pos hd (pow_pos (norm_sub_pos_iff.mpr hne) 2)
    exact (lt_add_of_pos_right _ hp).trans_le hx
  · intro hs
    obtain ⟨b, hb, r, hr, bound⟩ := (secondOrder_negative A (f ∘ θ) u₀ h2 hz (by
      intro s h
      rw [diag]
      exact hs _ (mem s) (nz s h))).2
    obtain ⟨d, hd, hd'⟩ := chart_bound ht1 hcov hb hr
    have est : ∀ᶠ x in 𝓝[M] (θ u₀), f x ≤ f (θ u₀) - d * ‖x - θ u₀‖ ^ 2 := by
      filter_upwards [hd'] with x h
      obtain ⟨v, hv, rfl, hle⟩ := h
      have hx := (bound v hv).2
      exact hx.trans (sub_le_sub_left hle _)
    refine ⟨⟨hM _ hu, ?_⟩, d, hd, est⟩
    obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhdsWithin_iff.mp est
    refine ⟨ρ, hρ, fun x hxm hxr hne => ?_⟩
    have hx : f x ≤ f (θ u₀) - d * ‖x - θ u₀‖ ^ 2 :=
      hball (a := x) ⟨by rwa [Metric.mem_ball, dist_eq_norm], hxm⟩
    have hp := mul_pos hd (pow_pos (norm_sub_pos_iff.mpr hne) 2)
    exact hx.trans_lt (sub_lt_self _ hp)
  · rintro ⟨v, hv, vp⟩ ⟨w, hw, wn⟩
    refine ⟨hM _ hu, fun r hr => ⟨?_, ?_⟩⟩
    · by_contra! h
      exact vp.not_ge (hmax ⟨hM _ hu, r, hr, h⟩ v hv)
    · by_contra! h
      exact wn.not_ge (hmin ⟨hM _ hu, r, hr, h⟩ w hw)

end FourVolumeAnalysis.AN02
