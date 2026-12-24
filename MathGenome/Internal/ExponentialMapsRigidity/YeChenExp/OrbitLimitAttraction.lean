import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.OrbitLimitAttraction
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.AdditivePeriods
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.ParameterModels
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.OmittedAttraction
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.Order.OrderClosed

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.AdditivePeriods
open Filter Function Metric Set
open scoped Topology

namespace YeChenExp

open Specs.YeChenExp.AdditivePeriods
open Specs.YeChenExp.OrbitLimitAttraction

private theorem attracting_iterate {param z : ℂ} {p : ℕ} (hparam : param ≠ 0)
    (hz : Attracting param p z) (k : ℕ) : Attracting param p ((f param)^[k] z) := by
  have hcomm : (f param)^[p] ∘ (f param)^[k] = (f param)^[k] ∘ (f param)^[p] := by
    rw [← iterate_add, ← iterate_add, Nat.add_comm p k]
  have hfix : (f param)^[p] z = z := hz.1.2
  refine ⟨⟨hz.1.1, ?_⟩, ?_⟩
  · simpa only [Function.comp_apply, hfix] using congrFun hcomm z
  · have hd (m : ℕ) (w : ℂ) : HasDerivAt ((f param)^[m]) (multiplier param m w) w :=
      (hasDerivAt_iterate param m w).differentiableAt.hasDerivAt
    have hleft := (hd p ((f param)^[k] z)).comp z (hd k z)
    have hright := (hd k ((f param)^[p] z)).comp z (hd p z)
    rw [hcomm] at hleft
    rw [hfix] at hright
    have heq := hleft.unique hright
    rw [mul_comm (multiplier param k z)] at heq
    have hne : multiplier param k z ≠ 0 := by
      rw [multiplier, (hasDerivAt_iterate param k z).deriv]
      exact Finset.prod_ne_zero_iff.mpr fun j _ => iterate_ne_zero hparam (Nat.succ_pos j) z
    rw [mul_right_cancel₀ hne heq]
    exact hz.2

private theorem orbit_limit_attracting {param z w : ℂ} {p : ℕ} {n : ℕ → ℕ}
    (hparam : param ≠ 0) (hz : Attracting param p z) (hn : Tendsto n atTop atTop)
    (hw : Tendsto (fun j => a param (n j)) atTop (𝓝 w)) :
    Attracting param p w := by
  have hatt : AttractedToCycle param p z 0 := omittedValue_attracted param hparam p z hz
  have hfinite : (cycle param p z).Finite := finite_range _
  have hnonempty : (cycle param p z).Nonempty :=
    ⟨z, ⟨⟨0, hz.1.1⟩, rfl⟩⟩
  have hdist : infDist w (cycle param p z) = 0 :=
    tendsto_nhds_unique ((continuous_infDist_pt _).continuousAt.tendsto.comp hw)
      (hatt.2.comp hn)
  obtain ⟨j, rfl⟩ := (hfinite.isClosed.mem_iff_infDist_zero hnonempty).mpr hdist
  exact attracting_iterate hparam hz j.val

/-- Conditional on openness and coverage by the exact-period loci, a limit of
the omitted orbit on the disk is a branch of attracting periodic points. -/
theorem attraction_of_orbit_limit_conditional
    (periodUnion : iUnion_additivePeriodLocus_type)
    (periodOpen : isOpen_additivePeriodLocus_type) :
    attraction_of_orbit_limit_type := by
  intro c₀ r hr hdense n hn _ g hg hlim
  let D := ball c₀ r
  let H := {c : ℂ | additiveHyperbolic c}
  have hDH : (D ∩ H).Nonempty := by
    by_contra! hempty
    have hc := hdense (mem_ball_self hr)
    change c₀ ∈ closure (D ∩ H) at hc
    simp [hempty] at hc
  obtain ⟨c₁, hc₁D, hc₁H⟩ := hDH
  have hc₁U : c₁ ∈ ⋃ p : ℕ, _root_.«Specs».«YeChenExp».«AdditivePeriods».«additivePeriodLocus» p := by
    rw [show (⋃ p : ℕ, _root_.«Specs».«YeChenExp».«AdditivePeriods».«additivePeriodLocus» p) = H from periodUnion]
    exact hc₁H
  obtain ⟨p, hc₁p⟩ := mem_iUnion.mp hc₁U
  have hn' : Tendsto n atTop atTop := hn.tendsto_atTop
  have hlimit {c : ℂ} (hcD : c ∈ D) {k : ℕ} {z : ℂ}
      (hz : Attracting (Complex.exp c) k z) : Attracting (Complex.exp c) k (g c) :=
    orbit_limit_attracting (Complex.exp_ne_zero c) hz hn' (hlim.tendsto_at hcD)
  have hperiod {c : ℂ} (hcD : c ∈ D) (hcp : c ∈ _root_.«Specs».«YeChenExp».«AdditivePeriods».«additivePeriodLocus» p) :
      Attracting (Complex.exp c) p (g c) := by
    obtain ⟨w, hw, _⟩ := hcp
    have htrans := (additiveExp_cycles (expParameter c) c rfl p (w - c)).2.2
    rw [sub_add_cancel] at htrans
    have hw' : Attracting (Complex.exp c) p (w - c) := htrans.mpr hw
    exact hlimit hcD hw'
  have hpos : 0 < p := (hperiod hc₁D hc₁p).1.1
  have hparam : DifferentiableOn ℂ (fun c => (Complex.exp c, g c)) D :=
    Complex.differentiable_exp.differentiableOn.prodMk hg
  let F := fun c => (f (Complex.exp c))^[p] (g c)
  have hF : DifferentiableOn ℂ F D :=
    (iterate_jointly_holomorphic p).comp_differentiableOn hparam
  have hevent : F =ᶠ[𝓝 c₁] g :=
    Filter.eventuallyEq_of_mem ((isOpen_ball.inter (periodOpen p)).mem_nhds ⟨hc₁D, hc₁p⟩)
      (fun c hc => (hperiod hc.1 hc.2).1.2)
  have hconn : IsPreconnected D := (convex_ball c₀ r).isPreconnected
  have hfix : EqOn F g D :=
    (hF.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
      (hg.analyticOnNhd isOpen_ball) hconn hc₁D hevent
  let M := fun c => multiplier (Complex.exp c) p (g c)
  have hM : DifferentiableOn ℂ M D :=
    (multiplier_jointly_holomorphic p).comp_differentiableOn hparam
  have hstrict : ∀ c ∈ D ∩ H, ‖M c‖ < 1 := by
    rintro c ⟨hcD, hcH⟩
    obtain ⟨k, z, hz⟩ := (additiveHyperbolic_iff c).mp hcH
    have hk : Attracting (Complex.exp c) k (g c) := hlimit hcD hz
    have hp : PeriodicPoint (Complex.exp c) p (g c) := ⟨hpos, hfix hcD⟩
    exact ((least_period_cycle hp).2.2.1.mpr ((least_period_cycle hk.1).2.2.1.mp hk)).2
  have hle (c : ℂ) (hc : c ∈ D) : ‖M c‖ ≤ 1 :=
    ContinuousWithinAt.closure_le (hdense hc)
      ((hM.continuousOn.norm c hc).mono inter_subset_left)
      continuousWithinAt_const (fun x hx => (hstrict x hx).le)
  intro c hc
  have hcM : ‖M c‖ < 1 := by
    by_contra! hge
    have hmax : IsMaxOn (norm ∘ M) D c := fun x hx => (hle x hx).trans hge
    have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      hconn isOpen_ball hM hc hmax hc₁D
    change M c₁ = M c at hconst
    exact (not_lt_of_ge hge) (hconst ▸ hstrict c₁ ⟨hc₁D, hc₁H⟩)
  exact (additiveHyperbolic_iff c).mpr ⟨p, g c, ⟨⟨hpos, hfix hc⟩, hcM⟩⟩

end YeChenExp

theorem _root_.«YeChenExp».«attraction_of_orbit_limit» : _root_.«Specs».«YeChenExp».«OrbitLimitAttraction».«attraction_of_orbit_limit_type» :=
  @_root_.«YeChenExp».«attraction_of_orbit_limit_conditional» (@_root_.«YeChenExp».«iUnion_additivePeriodLocus») (@_root_.«YeChenExp».«isOpen_additivePeriodLocus»)
