import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Identity
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C01_PRODUCT_CAUCHY
import Mathlib.Analysis.Complex.AbsMax

open Metric Filter Set
open scoped Topology

namespace FourVolumes.AN05
variable {n : ℕ} {U V : Set (Cn n)} {f g : Cn n → ℂ}

/-- Propagate equality of germs across a ball along complex lines. -/
private theorem eqOnBall {x y : Cn n} {r : ℝ}
    (hf : DifferentiableOn ℂ f (ball x r)) (hg : DifferentiableOn ℂ g (ball x r))
    (hy : y ∈ ball x r) (he : f =ᶠ[𝓝 y] g) : EqOn f g (ball x r) := by
  intro z hz
  let L : ℂ → Cn n := fun t => y + t • (z - y)
  have hL : Differentiable ℂ L := by
    exact (differentiable_const y).add ((differentiable_id : Differentiable ℂ (id : ℂ → ℂ)).smul_const (z - y))
  have h0 : L 0 = y := by simp [L]
  have h1 : L 1 = z := by simp [L]
  let S := L ⁻¹' ball x r
  have ho : IsOpen S := isOpen_ball.preimage hL.continuous
  have hc : Convex ℝ S :=
    ((convex_ball x r).translate_preimage_right y).linear_preimage
      (((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (z - y)).restrictScalars ℝ)
  have ha {p : Cn n → ℂ} (hp : DifferentiableOn ℂ p (ball x r)) :
      AnalyticOnNhd ℂ (p ∘ L) S :=
    (hp.comp hL.differentiableOn (mapsTo_preimage L _)).analyticOnNhd ho
  have ht : Tendsto L (𝓝 0) (𝓝 y) := h0 ▸ hL.continuous.continuousAt (x := 0)
  have he' : (f ∘ L) =ᶠ[𝓝 0] (g ∘ L) := he.comp_tendsto ht
  have e := (ha hf).eqOn_of_preconnected_of_eventuallyEq (ha hg) hc.isPreconnected
    (show (0 : ℂ) ∈ S from show L 0 ∈ ball x r by rwa [h0]) he'
    (show (1 : ℂ) ∈ S from show L 1 ∈ ball x r by rwa [h1])
  simpa only [Function.comp_apply, h1] using e

private theorem propagate (ho : IsOpen U) (hc : IsConnected U)
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    {a : Cn n} (ha : a ∈ U) (he : f =ᶠ[𝓝 a] g) : EqOn f g U := by
  let A := {z | f z = g z}
  have sub : U ⊆ interior A := by
    apply hc.isPreconnected.subset_of_closure_inter_subset isOpen_interior
      ⟨a, ha, mem_interior_iff_mem_nhds.mpr he⟩
    rintro x ⟨hx, hU⟩
    obtain ⟨r, hr, hsub⟩ := isOpen_iff.mp ho x hU
    obtain ⟨y, hy, hy'⟩ := mem_closure_iff.mp hx _ isOpen_ball (mem_ball_self hr)
    exact mem_interior_iff_mem_nhds.mpr (mem_of_superset (ball_mem_nhds x hr)
      (show ball x r ⊆ A from fun _ hz =>
        eqOnBall (hf.mono hsub) (hg.mono hsub) hy (mem_interior_iff_mem_nhds.mp hy') hz))
  exact fun z hz => (show z ∈ A from interior_subset (sub hz))

theorem identityOnDomain (ho : IsOpen U) (hc : IsConnected U)
    (hf : HolomorphicOn f U) (hg : HolomorphicOn g U)
    (hv : IsOpen V) (hne : V.Nonempty) (hs : V ⊆ U) (he : EqOn f g V) : EqOn f g U := by
  obtain ⟨a, ha⟩ := hne
  exact propagate ho hc (powerDifferentiable hf) (powerDifferentiable hg) (hs ha)
    ((hv.eventually_mem ha).mono fun _ hz => he hz)

theorem maximumModulus {a : Cn n} (ho : IsOpen U) (hc : IsConnected U)
    (hf : HolomorphicOn f U) (ha : a ∈ U)
    (hm : IsLocalMaxOn (fun z => ‖f z‖) U a) : ∀ z ∈ U, f z = f a := by
  have hd := powerDifferentiable hf
  have he := Complex.eventually_eq_of_isLocalMax_norm
    ((ho.eventually_mem ha).mono fun z hz => hd.differentiableAt (ho.mem_nhds hz))
    (hm.isLocalMax (ho.mem_nhds ha))
  exact fun _ hz => propagate ho hc hd (g := fun _ => f a) (differentiableOn_const _) ha he hz

end FourVolumes.AN05
