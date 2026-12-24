import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.Greenpart
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiGreenDefs
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnGreen
import Batteries.Tactic.OpenPrivate

open Set Filter Metric D12Complex
open scoped Topology

namespace YeChenII

open private chart_open chart_continuous coordinate_distance_limit
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private sphericalSpace sphericalSpace_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
open private boundary_pos from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Thickness

attribute [local instance] sphericalSpace

local notation "dₛ" => DiskSpec.sphericalDist

private theorem dist_eq_spherical (x y : S) : dist x y = dₛ x y :=
  sphericalSpace_dist x y

/-- A normalized logarithmic pole also has a finite regular part for the
spherical distance. The change in the constant is the log of the density. -/
private theorem spherical_green_limit {X : Set S} {z : S} (hG : HasSphereGreen X z) :
    Tendsto (fun y => sphereGreen X z y + Real.log (dₛ z y))
      (𝓝[≠] z) (𝓝 (greenRegularPart X z)) := by
  obtain ⟨c, hc, r, hr, _, H, hH, heq⟩ := (sphereGreen_isLeast hG).1.2.2.2.1
  let e := sphereCoordinate c
  let a := e z
  have hc' : z ∈ e.source := hc
  have hsource : ∀ᶠ y in 𝓝[≠] z, y ∈ e.source :=
    mem_nhdsWithin_of_mem_nhds ((chart_open (M := .sphere) c).mem_nhds hc)
  have hne : ∀ᶠ y in 𝓝[≠] z, y ≠ z := self_mem_nhdsWithin
  have hcoord : ContinuousAt e z := chart_continuous (M := .sphere) c hc
  have hcoord' : Tendsto e (𝓝[≠] z) (𝓝[≠] a) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hcoord.continuousWithinAt, ?_⟩
    filter_upwards [hsource, hne] with y hy hyz
    exact fun h => hyz (e.injOn hy hc' (show e y = e z from h))
  have hHc : ContinuousAt H a :=
    (hH.2.1.continuousOn a (mem_ball_self hr)).continuousAt (ball_mem_nhds a hr)
  have hratio := (coordinate_distance_limit (M := .sphere) c
    (F := id) (a := a) differentiableAt_id).comp hcoord'
  have hratio' : Tendsto (fun y => dₛ z y / ‖e y - a‖) (𝓝[≠] z)
      (𝓝 (DiskSpec.sphericalDensity a)) := by
    apply (show Tendsto (fun y => dₛ (e.symm (e y)) (e.symm a) / ‖e y - a‖)
        (𝓝[≠] z) (𝓝 (DiskSpec.sphericalDensity a)) from by
      simpa [Function.comp_def, GermSpec.distance, GermSpec.chart, GermSpec.density, e]
        using hratio).congr'
    filter_upwards [hsource] with y hy
    rw [e.left_inv hy, e.left_inv hc', ← dist_eq_spherical y z, ← dist_eq_spherical z y, dist_comm y z]
  have hdensity : 0 < DiskSpec.sphericalDensity a := by
    unfold DiskSpec.sphericalDensity
    positivity
  have hlim := (hHc.tendsto.comp hcoord.continuousWithinAt).add
    ((Real.continuousAt_log hdensity.ne').tendsto.comp hratio')
  have hlim' : Tendsto (fun y => sphereGreen X z y + Real.log (dₛ z y))
      (𝓝[≠] z) (𝓝 (H a + Real.log (DiskSpec.sphericalDensity a))) := by
    apply hlim.congr'
    have hball : ∀ᶠ y in 𝓝[≠] z, e y ∈ ball a r :=
      hcoord.continuousWithinAt (ball_mem_nhds a hr)
    filter_upwards [hsource, hne, hball] with y hy hyz hyball
    have hya : e y ≠ a := fun h => hyz (e.injOn hy hc' h)
    have hdist : 0 < dₛ z y := by
      rw [← dist_eq_spherical]
      exact dist_pos.mpr hyz.symm
    have hnorm : 0 < ‖e y - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hya)
    change H (e y) + Real.log (dₛ z y / ‖e y - a‖) = _
    have hvalue := heq (show e y ∈ ball a r \ {a} from ⟨hyball, hya⟩)
    change H (e y) = sphereGreen X z (e.symm (e y)) + Real.log ‖e y - a‖ at hvalue
    rw [e.left_inv hy] at hvalue
    rw [hvalue, Real.log_div hdist.ne' hnorm.ne']
    ring
  rwa [greenRegularPart_eq_of_tendsto hG hlim']

theorem uniformlyThick_greenRegularPart : GreenpartSpec.uniformlyThick_greenRegularPart_type := by
  intro 𝒳 hthick
  obtain ⟨⟨a, c, C, ha, hc, hC, hbounds⟩, _⟩ := uniformlyThick_green hthick
  obtain ⟨⟨σ, hσ, htriples⟩, l, h, hl, hh, hcompare⟩ := hthick
  refine ⟨|Real.log (c * l)| + |Real.log (C * h)|, by positivity, ?_⟩
  intro X hX z hz
  obtain ⟨hG, hbounds⟩ := hbounds X hX z hz
  have hb := spherical_green_limit hG
  refine ⟨hG, fun y hy => sphereGreen_eq_zero (fun hm => hy hm.1), hb, ?_⟩
  obtain ⟨p, hp, _⟩ := htriples X hX
  obtain ⟨hopen, hcompare⟩ := hcompare X hX
  obtain ⟨hlo, hhi⟩ := hcompare z hz
  let δ := CoverdefsSpec.boundaryDistance X z
  let R := CoverdefsSpec.coveringRadius X z
  have hδ : 0 < δ := boundary_pos hopen ⟨p, hp⟩ hz
  have hR : 0 < R := pos_of_mul_pos_right (hδ.trans_le hhi) hh.le
  have hsmall : ∀ᶠ y in 𝓝[≠] z, 0 < dₛ z y ∧ dₛ z y < a * δ := by
    have hball : ∀ᶠ y in 𝓝[≠] z, y ∈ ball z (a * δ) :=
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z (mul_pos ha hδ))
    filter_upwards [hball, @self_mem_nhdsWithin S _ z ({z}ᶜ : Set S)] with y hy hyz
    rw [← dist_eq_spherical, dist_comm z y]
    exact ⟨dist_pos.mpr hyz, hy⟩
  have hlocal : ∀ᶠ y in 𝓝[≠] z,
      Real.log (c * δ) ≤ sphereGreen X z y + Real.log (dₛ z y) ∧
        sphereGreen X z y + Real.log (dₛ z y) ≤ Real.log (C * δ) := by
    filter_upwards [hsmall] with y hy
    obtain ⟨hleft, hright⟩ := hbounds y hy.1 hy.2
    rw [Real.log_div (mul_pos hc hδ).ne' hy.1.ne'] at hleft
    rw [Real.log_div (mul_pos hC hδ).ne' hy.1.ne'] at hright
    exact ⟨sub_le_iff_le_add.mp hleft, le_sub_iff_add_le.mp hright⟩
  have hleft := ge_of_tendsto hb (hlocal.mono fun _ hy => hy.1)
  have hright := le_of_tendsto hb (hlocal.mono fun _ hy => hy.2)
  have hlower : Real.log ((c * l) * R) ≤ Real.log (c * δ) :=
    Real.log_le_log (mul_pos (mul_pos hc hl) hR)
      ((mul_assoc c l R).le.trans (mul_le_mul_of_nonneg_left hlo hc.le))
  have hupper : Real.log (C * δ) ≤ Real.log ((C * h) * R) :=
    Real.log_le_log (mul_pos hC hδ)
      ((mul_le_mul_of_nonneg_left hhi hC.le).trans (mul_assoc C h R).ge)
  have h₁ := hlower.trans hleft
  have h₂ := hright.trans hupper
  rw [Real.log_mul (mul_pos hc hl).ne' hR.ne'] at h₁
  rw [Real.log_mul (mul_pos hC hh).ne' hR.ne'] at h₂
  change |greenRegularPart X z - Real.log R| ≤ _
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith [neg_abs_le (Real.log (c * l)), abs_nonneg (Real.log (C * h))]
  · linarith [le_abs_self (Real.log (C * h)), abs_nonneg (Real.log (c * l))]

end YeChenII
