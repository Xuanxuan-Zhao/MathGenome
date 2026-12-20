import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.CausalLimit
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.EndpointCriterion
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.AuxiliaryLength
import Mathlib.Topology.MetricSpace.Thickening

set_option autoImplicit false

namespace Geo0702.Causal.CausalLimit

open Set Filter
open scoped Topology
open SmoothManifolds.TangentBundleData
open P202.MetricData P202.GeodesicData P202.CompleteExponentialData
open Specs.Geo0702.Causal.CausalLimit
open Specs.Geo0702.Causal.Conventions
open Specs.Geo0702.Causal.EndpointCriterion
open Geo0702.Causal.EndpointCriterion (closedFutureLog_of_causal endpoint_criterion)

universe u

theorem futureCausal_of_uniform_limit : CausalLimitType.{u} := by
  intro n M _ S X h cSeq c hcausal hconv hdistLip
  let : ConnectedSpace M := X.connected
  obtain ⟨d, htop, hdist⟩ := Geo0702.Distance.smoothDistance_metric h
  let : MetricSpace M := d.replaceTopology htop.symm
  have hlength (p q : M) : dist p q = lengthDistance h p q :=
    (hdist p q).trans (Geo0702.Distance.lengthDistance_eq h p q)
  let J := Icc (0 : ℝ) 1
  have hunif : TendstoUniformlyOn cSeq c atTop J := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    simpa only [hlength] using hconv ε hε
  have hLip : LocallyLipschitzInChartsOn S c J :=
    (charts_iff_distance_lipschitz h c 0 1).2 hdistLip
  have hJ : OrdConnected J := ordConnected_Icc
  have hSeq (j : ℕ) : IsFutureCausalOnInterval X.timeOrientation (cSeq j) J := by
    refine ⟨hJ, fun a b hab hsub => ?_⟩
    exact causal_restrict (hcausal j) (hsub (left_mem_Icc.mpr hab)).1 hab
      (hsub (right_mem_Icc.mpr hab)).2
  have hlocal : HasLocalClosedFutureLogs X c J := by
    obtain ⟨C, F, hC, _, hnormal⟩ := NormalNeighborhoods.exists_for_metric X h
    intro t ht
    obtain ⟨U, N, hct, _, _, _, _⟩ := hnormal (c t) univ isOpen_univ (mem_univ _)
    have hpre := (hLip.1 t ht).preimage_mem_nhdsWithin (N.isOpen.mem_nhds hct)
    obtain ⟨V, hV, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hpre
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
    have hmap : MapsTo c (J ∩ Metric.ball t ε) U :=
      fun _ hx => hsub ⟨hball hx.2, hx.1⟩
    refine ⟨Metric.ball t ε, Metric.ball_mem_nhds _ hε, C, F, U, N, hC, hmap, ?_⟩
    intro a ha b hb hab
    have hsubJ : Icc a b ⊆ J := hJ.out ha.1 hb.1
    have hsubBall : Icc a b ⊆ Metric.ball t ε :=
      (convex_ball t ε).ordConnected.out ha.2 hb.2
    have hsubarc : MapsTo c (Icc a b) U :=
      fun _ hx => hmap ⟨hsubJ hx, hsubBall hx⟩
    have hcompact : IsCompact (c '' Icc a b) := isCompact_Icc.image_of_continuousOn
      (hLip.1.mono hsubJ)
    obtain ⟨δ, hδ, hthick⟩ :=
      hcompact.exists_thickening_subset_open N.isOpen hsubarc.image_subset
    have hevent : ∀ᶠ j in atTop, MapsTo (cSeq j) (Icc a b) U := by
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif δ hδ] with j hj x hx
      exact hthick (Metric.mem_thickening_iff.mpr
        ⟨c x, mem_image_of_mem c hx, (dist_comm _ _).trans_lt (hj x (hsubJ hx))⟩)
    let := (tangentStructure S).topology
    let L : M × M → Phase S := fun z => ⟨z.1, N.log z.1 z.2⟩
    have hL : ContinuousAt L (c a, c b) :=
      (N.logSmooth (c a, c b) ⟨hmap ha, hmap hb⟩).1
    have hlim : Tendsto (fun j => L (cSeq j a, cSeq j b)) atTop (𝓝 (L (c a, c b))) :=
      hL.tendsto.comp ((hunif.tendsto_at ha.1).prodMk_nhds (hunif.tendsto_at hb.1))
    apply (ConeTopology.closedTimeCones X.timeOrientation).1.mem_of_tendsto hlim
    filter_upwards [hevent] with j hj
    exact closedFutureLog_of_causal X N hC (cSeq j) J (hSeq j) a b hab hsubJ hj
  have hc := (endpoint_criterion X c J hJ hLip).2 hlocal
  exact hc.2 0 1 zero_le_one Subset.rfl

end Geo0702.Causal.CausalLimit
