import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Branching.LossCurvature
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Branching.AnalyticBoundary
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Metric
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Uniform
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Filter Function InnerProductSpace
open scoped Topology Laplacian ENNReal ContDiff

namespace YeChenII.LossCurvature

open LossCurvatureSpec GermSpec RadiusSpec MetricSpec LiftSpec ProperSpec
open DiskSpec (S)
open CoverdefsSpec (IsHyperbolic)
open BranchdefsSpec
open D12Complex.HarmonicFoundation (laplacian_comp_analyticAt)

open private continuousOn_holomorphic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Proper
open private nonconstant_of_proper from MathGenome.Internal.RationalMapsRigidity.YeChenII.Branching.AnalyticBoundary
open private pointed_exists cover_mapsTo disk_deriv_eq derivativeNorm_nonneg
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Radius
open private analytic_germ chart_open chart_inverse_open_preimage density_pos
  chart_inverse_continuous from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private chartDensity_eq from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Metric
open private diskDistance_zero norm_in_artanh from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Schwarz

private abbrev Holo := Holomorphic (M := .sphere) (N := .sphere)
private abbrev sc := chart (M := .sphere)
private abbrev region := chartRegion (M := .sphere)
private abbrev rho := chartDensity (M := .sphere)
private abbrev ratio (V W : Set S) (p : S → S) (x : S) : ℝ :=
  DiskSpec.sphereSphericalDeriv p x * CoverdefsSpec.coveringRadius V x / CoverdefsSpec.coveringRadius W (p x)

theorem analyticBordered_hyperbolic : analyticBordered_hyperbolic_type := by
  intro U hU
  obtain ⟨n, hn, C, hC, _, he⟩ := hU.2.2
  let i : Fin n := ⟨0, hn⟩
  obtain ⟨γ, _, hi, hγ, _⟩ := hC i
  have hout (t : AddCircle (1 : ℝ)) : γ t ∉ U := by
    have ht : γ t ∈ frontier U := by
      rw [he]
      exact mem_iUnion.mpr ⟨i, hγ ▸ mem_range_self t⟩
    simpa [frontier, hU.1.interior_eq] using ht.2
  have inj (a b : ℝ) (ha : a ∈ Ico (0 : ℝ) (0 + 1))
      (hb : b ∈ Ico (0 : ℝ) (0 + 1)) (hab : a ≠ b) :
      γ (a : AddCircle (1 : ℝ)) ≠ γ (b : AddCircle (1 : ℝ)) :=
    fun h => hab ((AddCircle.coe_eq_coe_iff_of_mem_Ico ha hb).mp (hi h))
  apply YeChenII.isHyperbolic_of_omitsThree U hU.1
  exact ⟨_, hout ((0 : ℝ) : AddCircle (1 : ℝ)), _, hout ((1 / 3 : ℝ) : AddCircle (1 : ℝ)),
    _, hout ((2 / 3 : ℝ) : AddCircle (1 : ℝ)),
    inj 0 (1 / 3) (by norm_num) (by norm_num) (by norm_num),
    inj 0 (2 / 3) (by norm_num) (by norm_num) (by norm_num),
    inj (1 / 3) (2 / 3) (by norm_num) (by norm_num) (by norm_num)⟩

private theorem radius_pos {V : Set S} (hV : IsHyperbolic V) {x : S} (hx : x ∈ V) :
    0 < CoverdefsSpec.coveringRadius V x := by
  obtain ⟨f, hf⟩ := pointed_exists (M := .sphere) hV hx
  exact (pointedDiskCover_radius hf).2

private theorem ratio_le_one {V W : Set S} {p : S → S}
    (hp : IsProperAnalyticBoundaryMap V W p) {x : S} (hx : x ∈ V) :
    ratio V W p x ≤ 1 := by
  obtain ⟨hm, _⟩ := hp.2.2.2.1
  have hV := analyticBordered_hyperbolic hp.1
  have hW := analyticBordered_hyperbolic hp.2.1
  exact (div_le_one (radius_pos hW (hm hx))).2 <|
    coveringRadius_comp_le (M := .sphere) (N := .sphere) hV hW hp.2.2.1 hm x hx

theorem loss_nonneg : loss_nonneg_type := by
  classical
  intro V W p hp x hx
  by_cases hc : x ∈ DegreeDefsSpec.criticalSet V p
  · simp [hyperbolicDerivativeLoss, hc]
  · obtain ⟨hm, _⟩ := hp.2.2.2.1
    have hV := analyticBordered_hyperbolic hp.1
    have hW := analyticBordered_hyperbolic hp.2.1
    have h0 : 0 ≤ ratio V W p x := div_nonneg
      (mul_nonneg (derivativeNorm_nonneg (M := .sphere) (N := .sphere) p x)
        (radius_pos hV hx).le) (radius_pos hW (hm hx)).le
    rw [hyperbolicDerivativeLoss, ite_eq_right hc]
    exact EReal.coe_le_coe_iff.mpr (neg_nonneg.mpr (Real.log_nonpos h0 (ratio_le_one hp hx)))

theorem loss_unbranched : loss_unbranched_type := by
  classical
  intro V W p hp hcrit x hx
  have hV := analyticBordered_hyperbolic hp.1
  have hW := analyticBordered_hyperbolic hp.2.1
  have hn := nonconstant_of_proper hp.1 hp.2.2.2.1
  obtain ⟨hm, _⟩ := hp.2.2.2.1
  have he : CriticalValues (M := .sphere) (N := .sphere) V p = ∅ := by
    change p '' DegreeDefsSpec.criticalSet V p = ∅
    simp [hcrit]
  have hc := Proper.regular_cover (M := .sphere) (N := .sphere) hp.2.2.1 hn
    hp.1.2.1.nonempty hp.2.1.1 hp.2.1.2.1 hp.2.2.2.1
  dsimp at hc
  simp only [he, preimage_empty, sdiff_empty] at hc
  rw [show V ∩ p ⁻¹' W = V from inter_eq_left.mpr (show V ⊆ p ⁻¹' W from hm)] at hc
  have h := coveringRadius_comp_eq hV hW hc x hx
  have hr : ratio V W p x = 1 := (div_eq_one_iff_eq (radius_pos hW (hm hx)).ne').2 h
  simp [hyperbolicDerivativeLoss, hcrit, show DiskSpec.sphereSphericalDeriv p x *
    CoverdefsSpec.coveringRadius V x / CoverdefsSpec.coveringRadius W (p x) = 1 from hr]

private theorem dilation_maps {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    MapsTo (fun z : ℂ => (r : ℂ) * z) DiskSpec.unitDisk DiskSpec.unitDisk := by
  intro z hz
  change z ∈ Metric.ball (0 : ℂ) 1 at hz
  change (r : ℂ) * z ∈ Metric.ball (0 : ℂ) 1
  rw [Metric.mem_ball, dist_zero_right] at hz ⊢
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  exact (mul_lt_mul_of_pos_left hz hr).trans (by simpa using hr')

private theorem lifted_radius_bound {V W : Set S} {p : S → S}
    (hp : IsProperAnalyticBoundaryMap V W p) {x : S} (hx : x ∈ V) {f : ℂ → S}
    (hf : PointedDiskCover (M := .sphere) W (p x) f) {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (havoid : ∀ z ∈ DiskSpec.unitDisk, f ((r : ℂ) * z) ∉ CriticalValues (M := .sphere) (N := .sphere) V p) :
    r ≤ ratio V W p x := by
  let R := W \ CriticalValues (M := .sphere) (N := .sphere) V p
  let a : ℂ → ℂ := fun z => (r : ℂ) * z
  have ha0 : a 0 = 0 := mul_zero _
  have ha : Holomorphic (M := .plane) (N := .plane) DiskSpec.unitDisk a := by
    refine ⟨Metric.isOpen_ball, ?_⟩
    exact fun z _ => (differentiableAt_const _).mul differentiableAt_id
  have hmap := dilation_maps hr hr'
  have h0 : (0 : ℂ) ∈ DiskSpec.unitDisk := Metric.mem_ball_self zero_lt_one
  have hV := analyticBordered_hyperbolic hp.1
  have hW := analyticBordered_hyperbolic hp.2.1
  have hn := nonconstant_of_proper hp.1 hp.2.2.2.1
  have hreg : HolomorphicCover (E := .sphere) (B := .sphere) (V ∩ p ⁻¹' R) R p := by
    exact Proper.regular_cover (M := .sphere) (N := .sphere) hp.2.2.1 hn
      hp.1.2.1.nonempty hp.2.1.1 hp.2.1.2.1 hp.2.2.2.1
  have hfW := (cover_mapsTo hf.2.1).mono_right (connectedComponentIn_subset W (p x))
  have hfa : MapsTo (f ∘ a) DiskSpec.unitDisk R := fun z hz => ⟨hfW (hmap hz), havoid z hz⟩
  have hfa0 : (f ∘ a) 0 = p x := by rw [comp_apply, ha0, hf.2.2]
  have hxR : x ∈ V ∩ p ⁻¹' R := ⟨hx, show p x ∈ R from hfa0 ▸ hfa h0⟩
  obtain ⟨b, hb, hbmap, hb0, he, _⟩ :=
    Lift.pointed_holomorphic_lift (A := .plane) (E := .sphere) (B := .sphere)
      Lift.unitDisk_simplyConnected hreg (Germs.holomorphic_comp ha hf.2.1.1 hmap)
      hfa h0 hxR hfa0.symm
  have hbV : MapsTo b DiskSpec.unitDisk V := fun z hz => (hbmap hz).1
  have hbound := (coveringRadius_isGreatest (M := .sphere) hV hx).2
    ⟨b, hb, hbV, hb0, rfl⟩
  have he' := disk_deriv_eq (M := .sphere)
    (he.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds h0))
  rw [Germs.derivative_norm_comp hb hreg.1 hbmap h0, hb0,
    Germs.derivative_norm_comp ha hf.2.1.1 hmap h0, ha0,
    ← (pointedDiskCover_radius hf).1] at he'
  have hd : derivativeNorm (M := .plane) (N := .plane) a 0 = r := by
    change ‖deriv a 0‖ = r
    have hda : HasDerivAt a (r : ℂ) 0 := by
      simpa [a] using (hasDerivAt_id (0 : ℂ)).const_mul (r : ℂ)
    rw [hda.deriv,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  rw [hd] at he'
  apply (le_div_iff₀ (radius_pos hW hf.1)).2
  rw [mul_comm r]
  exact he'.symm.trans_le (mul_le_mul_of_nonneg_left hbound
      (derivativeNorm_nonneg (M := .sphere) (N := .sphere) p x))

private theorem eventually_cover_avoids {V W : Set S} {p : S → S}
    (hp : IsProperAnalyticBoundaryMap V W p) {a : S} (ha : a ∈ frontier V)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    ∀ᶠ x in 𝓝[V] a, ∀ f : ℂ → S, PointedDiskCover (M := .sphere) W (p x) f →
      ∀ z ∈ DiskSpec.unitDisk, f ((r : ℂ) * z) ∉ CriticalValues (M := .sphere) (N := .sphere) V p := by
  obtain ⟨U, q, hU, hq, he, _⟩ := hp.2.2.2.2
  have hqa := AnalyticBoundary.boundary_maps_to hp hU hq he ha
  have hqaW : q a ∉ W := by
    rw [frontier, hp.2.1.1.interior_eq] at hqa
    exact hqa.2
  have hqcont : ContinuousAt q a :=
    ((Germs.holomorphic_iff (M := .sphere) (N := .sphere) U q).mp hq).2 a
      (hU (frontier_subset_closure ha)) |>.1
  obtain ⟨hm, _⟩ := hp.2.2.2.1
  obtain ⟨w, hw⟩ := hp.2.1.2.1.nonempty
  have hW := analyticBordered_hyperbolic hp.2.1
  have hconn (y : S) (hy : y ∈ W) : connectedComponentIn W y = W :=
    hp.2.1.2.1.isPreconnected.connectedComponentIn hy
  obtain ⟨m, hmDist, hmTop, _, hmProper⟩ := by
    have h := distance_complete (M := .sphere) hW w hw
    dsimp only at h
    rw [hconn w hw] at h
    exact h
  let L := 2 * Real.artanh r
  have hL : 0 ≤ L := mul_nonneg (by norm_num) (Real.artanh_nonneg hr.le)
  have hcv : (CriticalValues (M := .sphere) (N := .sphere) V p).Finite :=
    (AnalyticBoundary.finite_critical_set hp).image p
  -- For each critical value, the hyperbolic closed ball is compact in the target
  -- topology. The boundary extension has value outside the target domain.
  have hfar : ∀ᶠ x in 𝓝[V] a, ∀ y ∈ CriticalValues (M := .sphere) (N := .sphere) V p, ∀ hy : y ∈ W,
      ∀ hx : x ∈ V, L < @dist W m.toDist ⟨y, hy⟩ ⟨p x, hm hx⟩ := by
    apply hcv.eventually_all.mpr
    intro y hy
    let hyW : y ∈ W := by
      obtain ⟨b, hb, rfl⟩ := hy
      exact hm hb.1
    let K' := @Metric.closedBall W m.toPseudoMetricSpace ⟨y, hyW⟩ L
    have hK' : IsCompact K' := by
      exact (congrArg (fun T => @IsCompact W T K') hmTop).mp
        (@isCompact_closedBall W m.toPseudoMetricSpace hmProper _ _)
    let K := Subtype.val '' K'
    have hK : IsClosed K := (hK'.image continuous_subtype_val).isClosed
    have hqaK : q a ∈ Kᶜ := fun ⟨b, _, hb⟩ => hqaW (hb ▸ b.property)
    filter_upwards [nhdsWithin_le_nhds (hqcont (hK.isOpen_compl.mem_nhds hqaK))] with x hxK
    intro hyW' hx
    change q x ∈ Kᶜ at hxK
    rw [he hx] at hxK
    apply lt_of_not_ge
    intro h
    apply hxK
    refine ⟨⟨p x, hm hx⟩, ?_, rfl⟩
    change @dist W m.toDist ⟨p x, hm hx⟩ ⟨y, hyW⟩ ≤ L
    rw [@dist_comm W m.toPseudoMetricSpace]
    exact h
  filter_upwards [hfar, self_mem_nhdsWithin] with x hxFar hx
  intro f hf z hz hzcv
  let u : ℂ := (r : ℂ) * z
  have hu : u ∈ DiskSpec.unitDisk := dilation_maps hr hr' hz
  have hn : ‖u‖ ≤ r := by
    have hz' := (norm_in_artanh hz).2
    rw [show ‖u‖ = r * ‖z‖ by
      simp [u, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]]
    simpa using mul_le_mul_of_nonneg_left hz'.le hr.le
  have hdist : SchwarzSpec.diskDistance 0 u ≤ L := by
    rw [diskDistance_zero]
    exact mul_le_mul_of_nonneg_left
      (Real.artanh_le_artanh (norm_in_artanh hu).1 hr' hn) (by norm_num)
  have hclose := ((pointedCover_balls hf L hL).2 ▸
    (show f u ∈ f '' {z ∈ DiskSpec.unitDisk | SchwarzSpec.diskDistance 0 z ≤ L} from
      ⟨u, ⟨hu, hdist⟩, rfl⟩))
  have hfu : f u ∈ W := connectedComponentIn_subset W (p x) hclose.1
  have hc : (domainDistance (M := .sphere) W (p x) (f u)).toReal ≤ L := hclose.2
  have hd := hmDist ⟨p x, hm hx⟩ ⟨f u, hfu⟩
  change ENNReal.ofReal (@dist W m.toDist ⟨p x, hm hx⟩ ⟨f u, hfu⟩) = _ at hd
  rw [← hd, ENNReal.toReal_ofReal (show 0 ≤ @dist W m.toDist _ _ from @dist_nonneg W m.toPseudoMetricSpace _ _),
    @dist_comm W m.toPseudoMetricSpace] at hc
  exact (not_lt_of_ge hc) (hxFar (f u) hzcv hfu hx)

theorem loss_boundary : loss_boundary_type := by
  classical
  intro V W p hp a ha
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [self_mem_nhdsWithin] with x hx using hb.trans_le (loss_nonneg hp x hx)
  · intro b hb
    let ε := if b = ⊤ then (1 : ℝ) else b.toReal
    have hb_bot : b ≠ ⊥ := ne_of_gt (bot_le.trans_lt hb)
    have hεb : (ε : EReal) ≤ b := by
      by_cases h : b = ⊤
      · simp [h]
      · simp [ε, h, EReal.coe_toReal h hb_bot]
    have hε : 0 < ε := by
      by_cases h : b = ⊤
      · simp [ε, h]
      · have heq : (ε : EReal) = b := by simp [ε, h, EReal.coe_toReal h hb_bot]
        exact EReal.coe_lt_coe_iff.mp (by simpa [heq] using hb)
    let r := (1 + Real.exp (-ε)) / 2
    have hr0 := Real.exp_pos (-ε)
    have hr1 : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hε)
    have hr : 0 < r := by dsimp [r]; linarith
    have hr' : r < 1 := by dsimp [r]; linarith
    have hεr : Real.exp (-ε) < r := by dsimp [r]; linarith
    obtain ⟨hm, _⟩ := hp.2.2.2.1
    have hW := analyticBordered_hyperbolic hp.2.1
    filter_upwards [eventually_cover_avoids hp ha hr hr', self_mem_nhdsWithin] with x hav hx
    obtain ⟨f, hf⟩ := pointed_exists (M := .sphere) hW (hm hx)
    have hreg : x ∉ DegreeDefsSpec.criticalSet V p := by
      intro hc
      have hcv : p x ∈ CriticalValues (M := .sphere) (N := .sphere) V p := ⟨x, hc, rfl⟩
      exact hav f hf 0 (Metric.mem_ball_self zero_lt_one) (by simpa [hf.2.2] using hcv)
    have hratio := lifted_radius_bound hp hx hf hr hr' (hav f hf)
    have hlog := Real.log_lt_log hr0 (hεr.trans_le hratio)
    rw [Real.log_exp] at hlog
    refine lt_of_lt_of_le ?_ hεb
    rw [hyperbolicDerivativeLoss, ite_eq_right hreg]
    exact EReal.coe_lt_coe_iff.mpr (by linarith only [hlog])

private theorem ratio_in_charts {V W : Set S} {p : S → S}
    (hp : Holo V p) (hV : IsHyperbolic V) (hW : IsHyperbolic W) (hm : MapsTo p V W)
    {x : S} (hx : x ∈ V) (c d : D12Complex.SphereCoordinate)
    (hc : x ∈ (sc c).source) (hd : p x ∈ (sc d).source) :
    ratio V W p x =
      (rho W d (sc d (p x)) * ‖deriv (coordinateMap (M := .sphere) (N := .sphere) c d p) (sc c x)‖) /
        rho V c (sc c x) := by
  have hn := Germs.derivative_norm_in_charts (M := .sphere) (N := .sphere) c d hp hx hc hd
  change DiskSpec.sphereSphericalDeriv p x = _ at hn
  unfold ratio rho
  rw [hn, chartDensity_eq, chartDensity_eq, (sc c).left_inv hc, (sc d).left_inv hd]
  change _ = (2 / CoverdefsSpec.coveringRadius W (p x) * density .sphere (sc d (p x)) *
    ‖deriv (coordinateMap (M := .sphere) (N := .sphere) c d p) (sc c x)‖) /
      (2 / CoverdefsSpec.coveringRadius V x * density .sphere (sc c x))
  field_simp [(radius_pos hV hx).ne', (radius_pos hW (hm hx)).ne',
    (density_pos .sphere (sc c x)).ne']

theorem loss_curvature : loss_curvature_type := by
  classical
  intro V W p hp c z hz hregular
  let x := (sc c).symm z
  have hx : x ∈ V := hz.2
  have hc : x ∈ (sc c).source := (sc c).map_target hz.1
  have hcz : sc c x = z := (sc c).right_inv hz.1
  let d := chosenChart .sphere (p x)
  have hd : p x ∈ (sc d).source := Germs.chart_valid .sphere (p x)
  let g : ℂ → ℂ := coordinateMap (M := .sphere) (N := .sphere) c d p
  have hgw : g z ∈ region W d := by
    obtain ⟨hm, _⟩ := hp.2.2.2.1
    exact ⟨(sc d).map_source hd, by
      change (sc d).symm (sc d (p x)) ∈ W
      rw [(sc d).left_inv hd]
      exact hm hx⟩
  have hV := analyticBordered_hyperbolic hp.1
  have hW := analyticBordered_hyperbolic hp.2.1
  have hhol : Holo V p := hp.2.2.1
  have hnc := nonconstant_of_proper hp.1 hp.2.2.2.1
  obtain ⟨hm, _⟩ := hp.2.2.2.1
  have hg : AnalyticAt ℂ g z := hcz ▸ analytic_germ.mp
    (((Germs.holomorphic_iff (M := .sphere) (N := .sphere) V p).mp hhol).2 x hx |>.2 c d hc hd)
  let regularRegion :=
    region (SDiff.sdiff (V ∩ p ⁻¹' (sc d).source) (DegreeDefsSpec.criticalSet V p)) c
  have hop : IsOpen regularRegion := by
    apply chart_inverse_open_preimage
    apply IsOpen.sdiff _ (AnalyticBoundary.finite_critical_set hp).isClosed
    exact (continuousOn_holomorphic hhol).isOpen_inter_preimage hp.1.1
      (chart_open (M := .sphere) d)
  have hzreg : z ∈ regularRegion := ⟨hz.1, ⟨hx, hd⟩, hregular⟩
  have hnear := hop.mem_nhds hzreg
  let u : ℂ → ℝ := fun w => Real.log (rho V c w)
  let v : ℂ → ℝ := fun w => Real.log (rho W d w)
  let j : ℂ → ℝ := fun w => Real.log ‖deriv g w‖
  let H : ℂ → ℝ := fun w => (hyperbolicDerivativeLoss V W p ((sc c).symm w)).toReal
  have hder {w : ℂ} (hw : w ∈ regularRegion) :
      deriv g w ≠ 0 := by
    have hn := (Germs.derivative_order (M := .sphere) (N := .sphere) c d hhol hnc
      hw.2.1.1 ((sc c).map_target hw.1) hw.2.1.2).2
    rw [(sc c).right_inv hw.1] at hn
    exact fun he => hw.2.2 (hn.mpr he)
  have hratio {w : ℂ} (hw : w ∈ regularRegion) :
      ratio V W p ((sc c).symm w) = rho W d (g w) * ‖deriv g w‖ / rho V c w := by
    simpa only [g, coordinateMap, (sc c).right_inv hw.1] using
      ratio_in_charts hhol hV hW hm hw.2.1.1 c d ((sc c).map_target hw.1) hw.2.1.2
  have hposV := (density_regularity (M := .sphere) hV c).2
  have hposW := (density_regularity (M := .sphere) hW d).2
  -- The coordinate densities convert the spherical derivative ratio into
  -- the Euclidean conformal pullback ratio on a neighborhood of the point.
  have heq : H =ᶠ[𝓝 z] u - v ∘ g - j := by
    filter_upwards [hnear] with w hw
    have hw' : g w ∈ region W d :=
      ⟨(sc d).map_source hw.2.1.2, by
        change (sc d).symm (sc d (p ((sc c).symm w))) ∈ W
        rw [(sc d).left_inv hw.2.1.2]
        exact hm hw.2.1.1⟩
    have h₁ := (hposV w ⟨hw.1, hw.2.1.1⟩).1.ne'
    have h₂ := (hposW (g w) hw').1.ne'
    have h₃ := norm_ne_zero_iff.mpr (hder hw)
    have hreg : (sc c).symm w ∉ DegreeDefsSpec.criticalSet V p := hw.2.2
    change (hyperbolicDerivativeLoss V W p ((sc c).symm w)).toReal = _
    simp only [hyperbolicDerivativeLoss, ite_eq_right hreg, Pi.sub_apply,
      comp_apply, u, v, j]
    change -Real.log (ratio V W p ((sc c).symm w)) = _
    rw [hratio hw, Real.log_div (mul_ne_zero h₂ h₃) h₁, Real.log_mul h₂ h₃]
    ring
  have hu : ContDiffAt ℝ 2 u z := by
    have hs := (density_regularity (M := .sphere) hV c).1 z hz
    exact ((hs.contDiffAt ((chart_inverse_open_preimage (M := .sphere) c hV.1).mem_nhds hz)).of_le
      (by simp)).log (hposV z hz).1.ne'
  have hv : ContDiffAt ℝ 2 v (g z) := by
    have hs := (density_regularity (M := .sphere) hW d).1 (g z) hgw
    exact ((hs.contDiffAt ((chart_inverse_open_preimage (M := .sphere) d hW.1).mem_nhds hgw)).of_le
      (by simp)).log (hposW (g z) hgw).1.ne'
  have hj : HarmonicAt j z := hg.deriv.harmonicAt_log_norm (hder hzreg)
  have hj0 : Δ j z = 0 := hj.2.eq_of_nhds
  have hvg := hv.comp z (hg.contDiffAt.restrict_scalars ℝ)
  change Δ H z = rho V c z ^ 2 * (1 - Real.exp (-2 * H z))
  have hsub : ContDiffAt ℝ 2 (u - v ∘ g) z := hu.sub hvg
  have hΔu : Δ u z = rho V c z ^ 2 := (hposV z hz).2
  have hΔv : Δ v (g z) = rho W d (g z) ^ 2 := (hposW (g z) hgw).2
  rw [(laplacian_congr_nhds heq).eq_of_nhds, hsub.laplacian_sub (hj.1.of_le (by simp)),
    hu.laplacian_sub hvg, laplacian_comp_analyticAt v g z hv hg, hΔu, hΔv, hj0, sub_zero]
  let q := ratio V W p x
  have hq : 0 < q := by
    change 0 < ratio V W p ((sc c).symm z)
    rw [hratio hzreg]
    exact div_pos (mul_pos (hposW (g z) hgw).1 (norm_pos_iff.mpr (hder hzreg)))
      (hposV z hz).1
  have hH : H z = -Real.log q := by
    simp [H, hyperbolicDerivativeLoss, show x ∉ DegreeDefsSpec.criticalSet V p from hregular, q, x]
  rw [hH, show -2 * -Real.log q = Real.log q + Real.log q by ring, Real.exp_add,
    Real.exp_log hq]
  change _ = rho V c z ^ 2 * (1 - ratio V W p ((sc c).symm z) * ratio V W p ((sc c).symm z))
  rw [hratio hzreg]
  field_simp [(hposV z hz).1.ne']

end YeChenII.LossCurvature
