import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.EndpointCriterion
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.LocalReach
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.NormalNeighborhoods
import Mathlib.Analysis.Calculus.Deriv.Slope
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

namespace Geo0702.Causal.EndpointCriterion

open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.TangentData
  SmoothManifolds.MaximalFlowData
open P202.ConnectionData P202.CurveData P202.GeodesicData P202.ExponentialData P202.MetricData
open P202.ExponentialJacobiData (selectedChart selectedCoordinates)
open P202.Geometry.PiecewiseCurves (hasVelocityAt_coordinates)
open P202.Geometry.ExponentialNormalCoordinates (derivative_zero zero_section)
open Specs.Geo0702.Causal.Conventions Specs.Geo0702.Causal.NormalData
open Specs.Geo0702.Causal.EndpointCriterion
open Set Filter MeasureTheory
open scoped Topology

open private locallyLipschitz_mono closedFuture_smul from MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.ArcRules

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
  {g : LorentzMetric S} {C : Connection (tangentBundle S)}
  {F : CurveFamily (Phase S)} {U : Set M} {c : ℝ → M} {t : ℝ}

/-- The centered logarithm sends the basepoint to zero. -/
private theorem log_self (N : ConvexNormalNeighborhood C F U) {p : M} (hp : p ∈ U) :
    N.log p p = 0 := by
  have h := (ConvexNormalNeighborhood.fiberInverseLaws N ⟨p, hp⟩).2.2.1 (N.fiberZero p hp)
  change N.log p (fiberExponential F p 0) = 0 at h
  rwa [(zero_section S C F N.maximalFamily p).2] at h

/-- In the selected tangent coordinates at `c t`, the centered logarithm
has the same parameter derivative as the original curve. -/
private theorem log_hasDerivAt (N : ConvexNormalNeighborhood C F U) (ht : c t ∈ U)
    (hv : HasVelocityAt S c t (velocity S c t)) :
    HasDerivAt (fun r => selectedCoordinates S (c t) (N.log (c t) (c r)))
      (selectedCoordinates S (c t) (velocity S c t)) t := by
  let p := c t
  let e := (selectedChart S p).val
  have he := (selectedChart S p).property.1
  have hp := (selectedChart S p).property.2
  let K := selectedCoordinates S p
  let w : ℝ → Euclidean n := fun r => K (N.log p (c r))
  have hw0 : w t = 0 := by simp only [w, p, log_self N ht, map_zero]
  obtain ⟨W, hW, hpW, L, hL, hrep⟩ :=
    (N.fiberSmooth p ht).2.2.1 e he p ⟨ht, hp⟩
  have hcoord : HasDerivAt (fun r => (e (c r)).val) (K (velocity S c t)) t :=
    hasVelocityAt_coordinates hv e he hp
  have hw' := ((hL.contDiffAt (hW.mem_nhds hpW)).differentiableAt (by simp)).hasFDerivAt
    |>.comp_hasDerivAt t hcoord
    |>.congr_of_eventuallyEq (hrep.comp_tendsto hv.1).symm
  let E : Euclidean n → Euclidean n := fun x => (e (fiberExponential F p (K.symm x))).val
  have hE : HasFDerivAt E (ContinuousLinearMap.id ℝ (Euclidean n)) (w t) := by
    rw [hw0]
    exact derivative_zero S C F N.maximalFamily p e he hp
  have hleft := (ConvexNormalNeighborhood.fiberInverseLaws N ⟨p, ht⟩).2.1
  have hcompeq : (fun r => (e (c r)).val) =ᶠ[𝓝 t] E ∘ w := by
    filter_upwards [hv.1.eventually_mem (N.isOpen.mem_nhds ht)] with r hr
    simp only [Function.comp_apply, E, w, LinearEquiv.symm_apply_apply]
    exact congrArg (fun q : M => (e q).val) (hleft hr).symm
  have hsame := (hE.comp_hasDerivAt t hw').unique (hcoord.congr_of_eventuallyEq hcompeq.symm)
  simp only [ContinuousLinearMap.id_apply] at hsame
  rw [← hsame]
  exact hw'

private theorem velocity_mem_closedFuture (N : ConvexNormalNeighborhood C F U)
    (o : TimeOrientation g) (ht : c t ∈ U) (hv : HasVelocityAt S c t (velocity S c t))
    (hlog : ∀ᶠ r in 𝓝[>] t, N.log (c t) (c r) ∈ o.closedFuture (c t)) :
    velocity S c t ∈ o.closedFuture (c t) := by
  let K := selectedCoordinates S (c t)
  let f : ℝ → TangentSpace S (c t) := fun δ => δ⁻¹ • N.log (c t) (c (t + δ))
  let := fiberTopology S (c t)
  have hlim : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (velocity S c t)) := by
    change Tendsto f _ (@nhds _ (TopologicalSpace.induced K inferInstance) _)
    rw [nhds_induced, tendsto_comap_iff]
    simpa only [Function.comp_def, log_self N ht, map_zero, sub_zero, map_smul, f, K] using
      (log_hasDerivAt N ht hv).tendsto_slope_zero_right
  have hshift : Tendsto (fun δ : ℝ => t + δ) (𝓝[>] (0 : ℝ)) (𝓝[>] t) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hcont : Continuous (fun δ : ℝ => t + δ) := continuous_const.add continuous_id
      simpa only [add_zero] using
        (hcont.continuousAt (x := 0)).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact lt_add_of_pos_right t hδ
  have hscaled : ∀ᶠ δ in 𝓝[>] (0 : ℝ), f δ ∈ o.closedFuture (c t) := by
    filter_upwards [hshift.eventually hlog, self_mem_nhdsWithin] with δ hδ hpos
    exact closedFuture_smul (inv_nonneg.mpr (show 0 < δ from hpos).le) hδ
  exact isClosed_closure.mem_of_tendsto hlim hscaled

theorem closedFutureLog_of_causal : ClosedFutureLogOfCausalType.{u} := by
  intro n M _ S X C F U N hC c J hc a b hab hsub hmap
  exact (LocalReach.causal_comparison N X.timeOrientation hC c a b
    (hc.2 a b hab hsub) hmap).1 b (right_mem_Icc.mpr hab)

theorem endpoint_criterion : EndpointCriterionType.{u} := by
  intro n M _ S X c J hJ hLip
  constructor
  · intro hc t ht
    obtain ⟨_, C, F, hC, _, hnormal⟩ := NormalNeighborhoods.exists_normal_neighborhoods X
    obtain ⟨U, N, hct, _, _, _, _⟩ := hnormal (c t) univ isOpen_univ (mem_univ _)
    have hpre := (hLip.1 t ht).preimage_mem_nhdsWithin (N.isOpen.mem_nhds hct)
    obtain ⟨V, hV, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hpre
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
    refine ⟨Metric.ball t ε, Metric.ball_mem_nhds _ hε, C, F, U, N, hC, ?_, ?_⟩
    · exact fun _ hr => hsub ⟨hball hr.2, hr.1⟩
    · intro s hs r hr hsr
      have hJsr := hJ.out hs.1 hr.1
      have hBsr : Icc s r ⊆ Metric.ball t ε := (convex_ball t ε).ordConnected.out hs.2 hr.2
      exact closedFutureLog_of_causal X N hC c J hc s r hsr hJsr
        (fun _ hx => hsub ⟨hball (hBsr hx), hJsr hx⟩)
  · intro hlocal
    refine ⟨hJ, fun a b hab hsub => ⟨hab, locallyLipschitz_mono hLip hsub, ?_⟩⟩
    filter_upwards [velocity_ae (locallyLipschitz_mono hLip hsub),
      ae_restrict_mem measurableSet_Ioo] with t hv ht
    have htJ := hsub (Ioo_subset_Icc_self ht)
    obtain ⟨W, hW, C, F, U, N, _, hmap, htest⟩ := hlocal t htJ
    have htW : t ∈ J ∩ W := ⟨htJ, mem_of_mem_nhds hW⟩
    refine ⟨hv.1, velocity_mem_closedFuture N X.timeOrientation (hmap htW) hv.1 ?_⟩
    have hright : ∀ᶠ r in 𝓝[>] t, r ∈ Ioo a b ∩ W :=
      nhdsWithin_le_nhds (inter_mem (Ioo_mem_nhds ht.1 ht.2) hW)
    filter_upwards [hright, self_mem_nhdsWithin] with r hr htr
    exact htest t htW r ⟨hsub (Ioo_subset_Icc_self hr.1), hr.2⟩ (le_of_lt htr)

end Geo0702.Causal.EndpointCriterion
