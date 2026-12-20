import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.TimelikeMaximum
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.RayRigidity
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Geo0702.Causal.TimelikeMaximum

open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.TangentData
  SmoothManifolds.MaximalFlowData
open P202.ConnectionData P202.CurveData P202.GeodesicData P202.MetricData
  P202.ExponentialData P202.ExponentialJacobiData
open P202.Geometry.PiecewiseCurves (velocity_eq HasVelocityAt.reparam)
open Geo0701.PseudoMetricData.Specs (IsLeviCivita)
open Specs.Geo0702.Causal.Conventions Specs.Geo0702.Causal.NormalData
  Specs.Geo0702.Causal.RadialInequality Specs.Geo0702.Causal.TimelikeMaximum
open Set Filter MeasureTheory
open scoped Topology

open private integral_congr_Ioo lorentzianSpeed_congr lorentzianSpeed_reparam
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.ArcRules
open private future_closed future_of_closed_energy_neg energy_continuousAt segment_in_interval
  geodesic_velocity geodesic_sq from MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.LocalReach
open private future_isTimelike from MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.RadialInequality
open private log_comp_ac linear_log_ac log_zero_iff centered_log_zero positive_covector
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.RayRigidity

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
  {g : LorentzMetric S} {C : Connection (tangentBundle S)}
  {F : CurveFamily (Phase S)} {U : Set M}
  (N : ConvexNormalNeighborhood C F U) (o : TimeOrientation g)

private theorem length_reparam (hC : IsLeviCivita g.toPseudoMetric C) (p q : U) {c : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    {ρ : ℝ → ℝ} (hac : AbsolutelyContinuousOnInterval ρ a b)
    (hmon : MonotoneOn ρ (Icc a b))
    (hmap : MapsTo ρ (Icc a b) (Icc 0 1)) (hsurj : SurjOn ρ (Icc a b) (Icc 0 1))
    (heq : ∀ t ∈ Icc a b, c t = (F.curve ⟨p.val, N.log p q⟩ (ρ t)).1) :
    lorentzianLength g.toPseudoMetric c a b = Real.sqrt (-N.logEnergy g.toPseudoMetric p q) := by
  let w : Phase S := ⟨p.val, N.log p q⟩
  let γ : ℝ → M := fun t => (F.curve w t).1
  let D := Real.sqrt (-N.logEnergy g.toPseudoMetric p q)
  have ha : ρ a = 0 := by
    obtain ⟨t, ht, hρt⟩ := hsurj (left_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1))
    exact (hmon (left_mem_Icc.mpr hab) ht ht.1 |>.trans_eq hρt).antisymm
      (hmap (left_mem_Icc.mpr hab)).1
  have hb : ρ b = 1 := by
    obtain ⟨t, ht, hρt⟩ := hsurj (right_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1))
    exact (hmap (right_mem_Icc.mpr hab)).2.antisymm
      (hρt ▸ hmon ht (right_mem_Icc.mpr hab) ht.2)
  have hae : ∀ᵐ t ∂volume.restrict (Ioo a b), t ∈ uIcc a b → DifferentiableAt ℝ ρ t :=
    ae_restrict_of_ae hac.ae_differentiableAt
  have hspeed : lorentzianSpeed g.toPseudoMetric c =ᵐ[volume.restrict (Ioo a b)]
      (fun t => D * deriv ρ t) := by
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t hd ht
    have ht' := Ioo_subset_Icc_self ht
    have hφ := (hd (uIcc_of_le hab ▸ ht')).hasDerivAt
    have htime := segment_in_interval N p q (hmap ht')
    have hv := geodesic_velocity (N.maximalFamily w).2.2.1 htime
    have hv' : HasVelocityAt S γ (ρ t) (velocity S γ (ρ t)) := velocity_eq hv ▸ hv
    have he : c =ᶠ[𝓝 t] γ ∘ ρ := Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) heq
    have hder : 0 ≤ deriv ρ t := by
      rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
      exact hmon.derivWithin_nonneg
    have hsq : lorentzianSpeed g.toPseudoMetric γ (ρ t) = D := by
      unfold lorentzianSpeed
      rw [velocity_eq hv]
      exact congrArg (fun z : ℝ => Real.sqrt (-z)) (geodesic_sq N hC htime)
    have hvel := HasVelocityAt.reparam hv' hφ
    have hvel' : HasVelocityAt S (γ ∘ ρ) t (velocity S (γ ∘ ρ) t) :=
      velocity_eq hvel ▸ hvel
    rw [← lorentzianSpeed_congr (g := g) hvel' he.symm,
      lorentzianSpeed_reparam hv' hφ, hsq, abs_of_nonneg hder, mul_comm]
  change (∫ t in a..b, lorentzianSpeed g.toPseudoMetric c t) = D
  rw [integral_congr_Ioo hab hspeed, intervalIntegral.integral_const_mul,
    hac.integral_deriv_eq_sub, ha, hb, sub_zero, mul_one]

/-- Equality on an arc entirely within the future timelike logarithm region
forces radial velocities almost everywhere. -/
private theorem radial_velocity_of_equality (hC : IsLeviCivita g.toPseudoMetric C) (p : U) {c : ℝ → M} {a b : ℝ}
    (hc : IsFutureCausalOn o c a b) (hm : MapsTo c (Icc a b) (futureLogRegion N o p))
    (heq : lorentzianLength g.toPseudoMetric c a b =
      radialTimeFun N g p (c b) - radialTimeFun N g p (c a)) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      ∃ (ht : c t ∈ U) (k : ℝ), 0 ≤ k ∧ velocity S c t = k • N.radialVector p ⟨c t, ht⟩ := by
  let f := radialTimeFun N g p ∘ c
  let s := lorentzianSpeed g.toPseudoMetric c
  obtain ⟨hac, hFTC, _⟩ := RadialInequality.integrated N o p hC c a b hc hm
  have hsi := (Geo0702.Causal.speeds_intervalIntegrable hc.1 hc.2.1).2 g
  have hae := RadialInequality.almost_everywhere N o p hC c a b hc hm
  have hle : s ≤ᵐ[volume.restrict (Ioo a b)] deriv f := by
    filter_upwards [hae] with t ht
    obtain ⟨_, hd, hl, _⟩ := ht
    exact hd.deriv.symm ▸ hl
  have he : s =ᵐ[volume.restrict (Ioo a b)] deriv f := by
    rw [restrict_Ioo_eq_restrict_Ioc] at hle ⊢
    apply (integral_eq_iff_of_ae_le hsi.1 hac.intervalIntegrable_deriv.1 hle).mp
    change (∫ t in Ioc a b, s t) = ∫ t in Ioc a b, deriv f t
    rw [← intervalIntegral.integral_of_le hc.1, ← intervalIntegral.integral_of_le hc.1]
    exact heq.trans hFTC.symm
  filter_upwards [hae, he] with t ht het
  obtain ⟨ht, hd, _, hr⟩ := ht
  obtain ⟨k, hk, hv⟩ := hr.mp (hd.deriv.symm.trans het.symm)
  exact ⟨ht.1, k, hk, hv⟩

theorem timelike_maximum : TimelikeMaximumType.{u} := by
  intro n M inst S g C F U N o hC h hchart c a b hc hm hfuture
  let p : U := ⟨c a, hm (left_mem_Icc.mpr hc.1)⟩
  let q : U := ⟨c b, hm (right_mem_Icc.mpr hc.1)⟩
  let v := N.log p q
  let E := N.logEnergy g.toPseudoMetric p ∘ c
  let T := radialTimeFun N g p ∘ c
  let len := lorentzianLength g.toPseudoMetric c
  have hcomp := LocalReach.causal_comparison N o hC c a b hc hm
  change len a b ≤ T b ∧ (len a b = T b ↔ _)
  refine ⟨hcomp.2, ?_, ?_⟩
  · intro heq
    have hbneg : E b < 0 := (future_isTimelike o hfuture).2
    have hmono := LocalReach.energy_monotonicity N o hC c a b hc hm
    have hEcont : ContinuousOn E (Icc a b) := by
      intro t ht
      have hcenter : ContinuousAt (N.logEnergy g.toPseudoMetric p) (c t) :=
        (energy_continuousAt (g := g) N p.property (hm ht)).comp_of_eq
          (continuous_const.prodMk continuous_id).continuousAt rfl
      exact hcenter.comp_continuousWithinAt (hc.2.1.1 t ht)
    let Z := Icc a b ∩ E ⁻¹' {0}
    have hZ : IsCompact Z := isCompact_Icc.of_isClosed_subset
      (hEcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
    have haZ : a ∈ Z := ⟨left_mem_Icc.mpr hc.1, hmono.2.1⟩
    obtain ⟨d, hdZ, hdmax⟩ := hZ.exists_isGreatest ⟨a, haZ⟩
    have hd : d ∈ Icc a b := hdZ.1
    have hd0 : E d = 0 := hdZ.2
    have hdb : d < b := lt_of_le_of_ne hd.2 (fun hh => hbneg.ne (hh ▸ hd0))
    have hrange (s : ℝ) (hs : s ∈ Ioc d b) : c s ∈ futureLogRegion N o p := by
      have hs' : s ∈ Icc a b := ⟨hd.1.trans hs.1.le, hs.2⟩
      refine ⟨hm hs', future_of_closed_energy_neg o (hcomp.1 s hs') ?_⟩
      exact lt_of_le_of_ne ((hmono.1 hd hs' hs.1.le).trans_eq hd0)
        (fun hz => hs.1.not_ge (hdmax ⟨hs', hz⟩))
    have htail (s : ℝ) (hs : s ∈ Ioc d b) :
        IsFutureCausalOn o c s b ∧ MapsTo c (Icc s b) (futureLogRegion N o p) ∧
        len s b = T b - T s := by
      have has := hd.1.trans hs.1.le
      have hc₁ := causal_restrict hc le_rfl has hs.2
      have hc₂ := causal_restrict hc has hs.2 le_rfl
      have hr : MapsTo c (Icc s b) (futureLogRegion N o p) :=
        fun _ ht => hrange _ ⟨hs.1.trans_le ht.1, ht.2⟩
      have hprefix := (LocalReach.causal_comparison N o hC c a s hc₁
        (hm.mono_left (Icc_subset_Icc le_rfl hs.2))).2
      have hupper := (RadialInequality.integrated N o p hC c s b hc₂ hr).2.2
      have hsi₁ := (Geo0702.Causal.speeds_intervalIntegrable hc₁.1 hc₁.2.1).2 g
      have hsi₂ := (Geo0702.Causal.speeds_intervalIntegrable hc₂.1 hc₂.2.1).2 g
      have hadd : len a s + len s b = len a b :=
        intervalIntegral.integral_add_adjacent_intervals hsi₁ hsi₂
      change len a s ≤ T s at hprefix
      change len s b ≤ T b - T s at hupper
      exact ⟨hc₂, hr, hupper.antisymm (by linarith)⟩
    obtain ⟨A, hA⟩ := positive_covector o p
    have hv : v ≠ 0 := by
      intro hz
      exact hbneg.ne (by change g.toPseudoMetric.form p v v = 0; simp [hz])
    have hAv := hA v (future_closed o hfuture) hv
    let J : TangentSpace S p.val →ₗ[ℝ] ℝ := (A v)⁻¹ • A
    have hJ : J v = 1 := inv_mul_cancel₀ hAv.ne'
    let ρ : ℝ → ℝ := fun s => J (N.log p (c s))
    have hac : AbsolutelyContinuousOnInterval ρ a b := linear_log_ac N p hc.1 hc.2.1 hm J
    have hcont : ContinuousOn ρ (Icc a b) := by
      simpa only [uIcc_of_le hc.1] using hac.continuousOn
    have hray (s : ℝ) (hs : s ∈ Ioc d b) :
        MonotoneOn ρ (Icc s b) ∧
          ∀ t ∈ Icc s b, 0 < ρ t ∧ N.log p (c t) = ρ t • v := by
      obtain ⟨hc₂, hr, hlen⟩ := htail s hs
      have hne (t : ℝ) (ht : t ∈ Icc s b) : N.log (c a) (c t) ≠ 0 := by
        have hneg := (future_isTimelike o (hr ht).2).2
        intro hz
        change g.toPseudoMetric.form (c a) (N.log (c a) (c t)) (N.log (c a) (c t)) < 0 at hneg
        rw [hz, map_zero] at hneg
        exact (lt_irrefl _ hneg)
      have hpar := radial_velocity_of_equality N o hC p hc₂ hr hlen
      have hpar' : ∀ᵐ t ∂volume.restrict (Ioo s b),
          ∃ (hp : c a ∈ U) (ht : c t ∈ U) (k : ℝ), 0 ≤ k ∧
            velocity S c t = k • N.radialVector ⟨c a, hp⟩ ⟨c t, ht⟩ := by
        filter_upwards [hpar] with t ht
        exact ⟨p.property, ht⟩
      exact ((RayRigidity.ray_rigidity N o hC c a b s b hc hm (hd.1.trans hs.1.le)
        hs.2 le_rfl hne hpar').2 J hJ).2
    have hline (t : ℝ) (ht : t ∈ Ioc d b) :
        0 < ρ t ∧ N.log p (c t) = ρ t • v := (hray t ht).2 t ⟨le_rfl, ht.2⟩
    let K := selectedCoordinates S p
    have hlogcont : ContinuousOn (fun t => K (N.log p (c t))) (Icc a b) := by
      have hh := log_comp_ac N p hc.1 hc.2.1 hm id (fun _ _ => contDiff_id.contDiffAt)
      simpa only [id_eq, uIcc_of_le hc.1] using hh.continuousOn
    have hlineClosed : EqOn (fun t => K (N.log p (c t))) (fun t => ρ t • K v) (Icc d b) := by
      have hline' : EqOn (fun t => K (N.log p (c t))) (fun t => ρ t • K v) (Ioc d b) := by
        intro t ht
        change K (N.log p (c t)) = ρ t • K v
        rw [(hline t ht).2, map_smul]
      exact hline'.of_subset_closure
        (hlogcont.mono (Icc_subset_Icc hd.1 le_rfl))
        ((hcont.mono (Icc_subset_Icc hd.1 le_rfl)).smul continuousOn_const)
        Ioc_subset_Icc_self (by rw [closure_Ioc hdb.ne])
    have hwd : N.log p (c d) = ρ d • v := by
      apply K.injective
      rw [map_smul]
      exact hlineClosed (left_mem_Icc.mpr hd.2)
    have hρd : ρ d = 0 := by
      change g.toPseudoMetric.form p (N.log p (c d)) (N.log p (c d)) = 0 at hd0
      rw [hwd] at hd0
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at hd0
      rcases mul_eq_zero.mp hd0 with hz | hz
      · exact hz
      · exact (mul_eq_zero.mp hz).resolve_right hbneg.ne
    have hcd : c d = c a :=
      (log_zero_iff N p (hm hd)).mp (by rw [hwd, hρd, zero_smul])
    have hpre : ∀ t ∈ Icc a d, c t = c a :=
      RayRigidity.no_return o h hchart (causal_restrict hc le_rfl hd.1 hd.2)
        (hm.mono_left (Icc_subset_Icc le_rfl hd.2)) hcd
    have hpreρ (t : ℝ) (ht : t ∈ Icc a d) : ρ t = 0 := by
      change J (N.log p (c t)) = 0
      rw [hpre t ht, centered_log_zero N p, map_zero]
    have hρa := hpreρ a (left_mem_Icc.mpr hd.1)
    have hρb : ρ b = 1 := hJ
    have hmon : MonotoneOn ρ (Icc a b) := by
      intro x hx y hy hxy
      by_cases hxd : x ≤ d
      · rw [hpreρ x ⟨hx.1, hxd⟩]
        by_cases hyd : y ≤ d
        · rw [hpreρ y ⟨hy.1, hyd⟩]
        · exact (hline y ⟨lt_of_not_ge hyd, hy.2⟩).1.le
      · exact (hray x ⟨lt_of_not_ge hxd, hx.2⟩).1 ⟨le_rfl, hx.2⟩ ⟨hxy, hy.2⟩ hxy
    have hmap : MapsTo ρ (Icc a b) (Icc 0 1) := fun t ht =>
      ⟨hρa ▸ hmon (left_mem_Icc.mpr hc.1) ht ht.1,
        hρb ▸ hmon ht (right_mem_Icc.mpr hc.1) ht.2⟩
    have hsurj : SurjOn ρ (Icc a b) (Icc 0 1) := by
      change Icc (0 : ℝ) 1 ⊆ ρ '' Icc a b
      simpa only [hρa, hρb] using intermediate_value_Icc hc.1 hcont
    refine ⟨ρ, hac, hmon, hmap, hsurj, ?_⟩
    intro t ht
    have htlog : N.log p (c t) = ρ t • v := by
      by_cases htd : t ≤ d
      · rw [hpre t ⟨ht.1, htd⟩, centered_log_zero N p, hpreρ t ⟨ht.1, htd⟩, zero_smul]
      · exact (hline t ⟨lt_of_not_ge htd, ht.2⟩).2
    have hexp := (N.segment p p.property (c t) (hm ht)).2.1
    change fiberExponential F p (N.log p (c t)) = c t at hexp
    rw [htlog] at hexp
    exact hexp.symm.trans (P202.Geometry.ExponentialNormalCoordinates.radial_identity_at
      C F N.maximalFamily p v (ρ t) (segment_in_interval N p q (hmap ht))).2
  · rintro ⟨ρ, hac, hmon, hmap, hsurj, heq⟩
    exact length_reparam N hC p q hc.1 hac hmon hmap hsurj heq

end Geo0702.Causal.TimelikeMaximum
