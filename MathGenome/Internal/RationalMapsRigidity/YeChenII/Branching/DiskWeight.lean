import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Branching.DiskWeight
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Branching.LossOne
import Mathlib.Analysis.Complex.Schwarz

noncomputable section

open Set Filter Function Metric InnerProductSpace
open scoped Topology ENNReal

namespace YeChenII

open DiskSpec (S unitDisk finiteChart sphereFinite sphericalDensity)
open CoverdefsSpec (IsPointedDiskCover coveringRadius)
open BranchdefsSpec (IsProperAnalyticBoundaryMap weightedRamification ramificationOrder
  hyperbolicDerivativeLoss)
open DegreeDefsSpec (criticalSet)
open DiskWeightSpec GermSpec RadiusSpec LiftSpec
open D12Complex (sphereCoordinate SphereCoordinate)
open LossGradientSpec (weightedGreen)

open private zero_mem_disk disk_open disk_preconnected cover_mapsTo cover_norm_pos
  inverse_pair_cover density_eq from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Radius
open private analytic_germ chart_open from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private nonconstant_of_proper from MathGenome.Internal.RationalMapsRigidity.YeChenII.Branching.AnalyticBoundary
open private poles mem_poles pole_data green_nonneg_regular weighted_power_regular
  weighted_power_pole from MathGenome.Internal.RationalMapsRigidity.YeChenII.Branching.LossOne
open private cover_chart_analytic cover_chart_deriv cover_lift_harmonic cover_lift_pole
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Branching.LossGradient

private abbrev diskOnSphere : Set S := sphereFinite '' unitDisk

private theorem finite_source_of_mem_disk {u : S} (hu : u ∈ diskOnSphere) :
    u ∈ (sphereCoordinate .finite).source := by
  obtain ⟨z, _, rfl⟩ := hu
  exact finiteChart.map_target (by trivial : z ∈ finiteChart.target)

private theorem finite_maps_disk : MapsTo finiteChart diskOnSphere unitDisk := by
  rintro _ ⟨z, hz, rfl⟩
  exact hz

private theorem unitDisk_norm {z : ℂ} : z ∈ unitDisk ↔ ‖z‖ < 1 :=
  mem_ball_zero_iff

private theorem diskGap_pos {z : ℂ} (hz : z ∈ unitDisk) : 0 < 1 - ‖z‖ ^ 2 := by
  have h := unitDisk_norm.mp hz
  nlinarith [mul_pos (sub_pos.mpr h) (show 0 < 1 + ‖z‖ by positivity)]

private theorem cover_radius_formula {M : Model} {U : Set M.Point} {x : M.Point}
    {q : ℂ → M.Point} (hq : PointedDiskCover U x q) {z : ℂ} (hz : z ∈ unitDisk) :
    radius U (q z) = derivativeNorm (M := .plane) q z * (1 - ‖z‖ ^ 2) := by
  have h := coveringRadius_liftedDensity hq z hz
  rw [density_eq] at h
  have hqpos := cover_norm_pos hq.2.1 hz
  have hgap := diskGap_pos hz
  have hne : radius U (q z) ≠ 0 := by
    intro he
    rw [he, div_zero, zero_mul] at h
    exact (div_pos (by norm_num) hgap).ne' h.symm
  field_simp at h ⊢
  linarith

private theorem spherical_disk_radius
    (hW : CoverdefsSpec.IsHyperbolic diskOnSphere) {u : S} (hu : u ∈ diskOnSphere) :
    coveringRadius diskOnSphere u =
      sphericalDensity (finiteChart u) * (1 - ‖finiteChart u‖ ^ 2) := by
  have himg : sphereCoordinate .finite '' diskOnSphere = unitDisk := by
    ext z
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact finite_maps_disk hu
    · intro hz
      exact ⟨sphereFinite z, mem_image_of_mem _ hz, rfl⟩
  have hcoord := (coveringRadius_coordinate .finite hW
    (fun _ hu => finite_source_of_mem_disk hu)).2 u hu |>.1
  rw [himg] at hcoord
  have hid : PointedDiskCover (M := .plane) unitDisk 0 id := by
    refine ⟨zero_mem_disk, ?_, rfl⟩
    rw [disk_preconnected.connectedComponentIn zero_mem_disk]
    have hh : Holomorphic (M := .plane) (N := .plane) unitDisk id :=
      ⟨disk_open, fun _ _ => differentiableAt_id⟩
    exact inverse_pair_cover hh hh (mapsTo_id _) (mapsTo_id _)
      (fun _ _ => rfl) (fun _ _ => rfl)
  have hr := cover_radius_formula hid (finite_maps_disk hu)
  change CoverdefsSpec.planeCoveringRadius unitDisk (finiteChart u) =
    ‖deriv id (finiteChart u)‖ * (1 - ‖finiteChart u‖ ^ 2) at hr
  rw [(hasDerivAt_id _).deriv, norm_one, one_mul] at hr
  change coveringRadius diskOnSphere (finiteChart.symm (finiteChart u)) /
    sphericalDensity (finiteChart u) = CoverdefsSpec.planeCoveringRadius unitDisk (finiteChart u) at hcoord
  rw [finiteChart.left_inv (finite_source_of_mem_disk hu), hr] at hcoord
  have hpos : 0 < sphericalDensity (finiteChart u) := by
    change 0 < (1 + ‖finiteChart u‖ ^ 2 : ℝ)⁻¹
    positivity
  linarith [(div_eq_iff hpos.ne').mp hcoord]

private theorem disk_lift_order {V : Set S} {p : S → S} {π : ℂ → S}
    (hp : IsProperAnalyticBoundaryMap V diskOnSphere p)
    (hπ : HolomorphicCover (E := .plane) (B := .sphere) unitDisk V π)
    {z : ℂ} (hz : z ∈ unitDisk) :
    let L : ℂ → ℂ := finiteChart ∘ p ∘ π
    AnalyticAt ℂ L z ∧
    analyticOrderAt (deriv L) z = (ramificationOrder p (π z) : ℕ∞) ∧
    (π z ∈ criticalSet V p ↔ deriv L z = 0) := by
  dsimp only
  let L := finiteChart ∘ p ∘ π
  let c := chosenChart .sphere (π z)
  have hc := Germs.chart_valid .sphere (π z)
  let F : ℂ → ℂ := sphereCoordinate c ∘ π
  let G : ℂ → ℂ := coordinateMap (M := .sphere) (N := .sphere) c .finite p
  have hVz := cover_mapsTo hπ hz
  obtain ⟨hm, hproper⟩ := hp.2.2.2.1
  have hd := finite_source_of_mem_disk (hm hVz)
  have hF : AnalyticAt ℂ F z := cover_chart_analytic hπ hz hc
  have hG : AnalyticAt ℂ G (F z) :=
    analytic_germ.mp (((Germs.holomorphic_iff (M := .sphere) (N := .sphere) V p).mp hp.2.2.1).2 _ hVz |>.2 c .finite hc hd)
  have hFne : deriv F z ≠ 0 := by
    intro he
    have hpos := cover_norm_pos hπ hz
    rw [cover_chart_deriv hπ hz hc] at hpos
    change 0 < ‖deriv F z‖ * _ at hpos
    simp [he] at hpos
  have hEq : L =ᶠ[𝓝 z] G ∘ F := by
    have hn := ((Germs.holomorphic_iff _ _ |>.mp hπ.1).2 z hz).1
    filter_upwards [hn ((chart_open (M := .sphere) c).mem_nhds hc)] with w hw
    change finiteChart (p (π w)) =
      finiteChart (p ((sphereCoordinate c).symm (sphereCoordinate c (π w))))
    rw [(sphereCoordinate c).left_inv hw]
  have hL := (hG.comp hF).congr hEq.symm
  have hchain : deriv L =ᶠ[𝓝 z] fun w => deriv G (F w) * deriv F w := by
    filter_upwards [hEq.deriv, hF.eventually_analyticAt,
      hF.continuousAt.eventually hG.eventually_analyticAt] with w he hwF hwG
    rw [he, (hwG.differentiableAt.hasDerivAt.comp w hwF.differentiableAt.hasDerivAt).deriv]
  obtain ⟨hord, hcrit⟩ := Germs.derivative_order (M := .sphere) (N := .sphere) c .finite hp.2.2.1
    (nonconstant_of_proper hp.1 ⟨hm, hproper⟩) hVz hc hd
  refine ⟨hL, ?_, ?_⟩
  · rw [analyticOrderAt_congr hchain]
    change analyticOrderAt ((deriv G ∘ F) * deriv F) z = _
    rw [analyticOrderAt_mul (hG.deriv.comp hF) hF.deriv,
      analyticOrderAt_comp_of_deriv_ne_zero hF hFne,
      analyticOrderAt_eq_zero.mpr (Or.inr hFne), add_zero]
    exact hord
  · change (π z ∈ criticalSet V p ↔ deriv L z = 0)
    rw [hchain.eq_of_nhds, mul_eq_zero, or_iff_left hFne]
    exact hcrit

private theorem regular_weight_value {V W : Set S} {p : S → S}
    (hp : IsProperAnalyticBoundaryMap V W p) {u : S}
    (hu : u ∈ V \ criticalSet V p) :
    weightedRamification V p u =
      ENNReal.ofReal (weightedGreen V (poles hp) (ramificationOrder p) u) := by
  simpa only [pow_one, BranchdefsSpec.weightedRamification, LossGradientSpec.weightedGreen]
    using weighted_power_regular hp hu 1

private theorem regular_weight_nonneg {V W : Set S} {p : S → S}
    (hp : IsProperAnalyticBoundaryMap V W p) {u : S}
    (hu : u ∈ V \ criticalSet V p) :
    0 ≤ weightedGreen V (poles hp) (ramificationOrder p) u :=
  Finset.sum_nonneg fun _a ha => mul_nonneg (Nat.cast_nonneg _) (green_nonneg_regular hp hu ha)

private theorem lifted_harmonic_majorant {V : Set S} {p : S → S} {π : ℂ → S}
    (hp : IsProperAnalyticBoundaryMap V diskOnSphere p)
    (hπ : HolomorphicCover (E := .plane) (B := .sphere) unitDisk V π) :
    let L : ℂ → ℂ := finiteChart ∘ p ∘ π
    ∃ h : ℂ → ℝ, HarmonicOnNhd h unitDisk ∧
      ∀ z ∈ unitDisk, π z ∉ criticalSet V p →
        h z = Real.log ‖deriv L z‖ + (weightedRamification V p (π z)).toReal := by
  classical
  dsimp only
  let L : ℂ → ℂ := finiteChart ∘ p ∘ π
  let B := weightedGreen V (poles hp) (ramificationOrder p) ∘ π
  let raw := fun z => Real.log ‖deriv L z‖ + B z
  have hGreen := fun a (ha : a ∈ poles hp) => (pole_data hp a ha).2
  have hlocal (z : ℂ) (hz : z ∈ unitDisk) (hc : π z ∈ criticalSet V p) :
      ∃ H : ℂ → ℝ, HarmonicAt H z ∧
        ∀ᶠ w in 𝓝[≠] z, H w = raw w ∧ π w ∉ criticalSet V p := by
    obtain ⟨A, hA, hAeq⟩ := cover_lift_pole hp.1.2.1 hGreen hπ hz ((mem_poles hp).mpr hc)
      (n := ramificationOrder p)
    obtain ⟨ha, ho, _⟩ := disk_lift_order hp hπ hz
    obtain ⟨g, hg, hgne, hfactor⟩ := ha.deriv.analyticOrderAt_eq_natCast.mp ho
    refine ⟨fun w => Real.log ‖g w‖ + A w, (hg.harmonicAt_log_norm hgne).add hA, ?_⟩
    filter_upwards [hAeq, nhdsWithin_le_nhds hfactor,
      nhdsWithin_le_nhds (hg.continuousAt.eventually_ne hgne),
      nhdsWithin_le_nhds (disk_open.mem_nhds hz),
      self_mem_nhdsWithin (s := ({z} : Set ℂ)ᶜ)] with w hAw hfw hgw hw hne
    have hdiff : w - z ≠ 0 := sub_ne_zero.mpr hne
    have hfw' : deriv L w = (w - z) ^ ramificationOrder p (π z) * g w := by
      simpa only [smul_eq_mul] using hfw
    have hL' : deriv L w ≠ 0 := hfw'.symm ▸ mul_ne_zero (pow_ne_zero _ hdiff) hgw
    refine ⟨?_, fun hcw => hL' ((disk_lift_order hp hπ hw).2.2.mp hcw)⟩
    change A w = B w + _ at hAw
    dsimp only [raw]
    rw [hAw, hfw', norm_mul, norm_pow,
      Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.mpr hdiff)) (norm_ne_zero_iff.mpr hgw),
      Real.log_pow]
    ring
  let h (z : ℂ) : ℝ :=
    if hz : z ∈ unitDisk ∧ π z ∈ criticalSet V p then (hlocal z hz.1 hz.2).choose z
    else raw z
  have hraw (z : ℂ) (hz : π z ∉ criticalSet V p) : h z = raw z :=
    dite_eq_right (fun he => hz he.2)
  refine ⟨h, ?_, ?_⟩
  · intro z hz
    by_cases hc : π z ∈ criticalSet V p
    · let H := (hlocal z hz hc).choose
      have hH := (hlocal z hz hc).choose_spec
      apply (harmonicAt_congr_nhds (f₁ := H) ?_).mp hH.1
      change ∀ᶠ w in 𝓝 z, H w = h w
      rw [_root_.eventually_nhds_iff]
      obtain ⟨U, hU, ho, hzU⟩ := _root_.eventually_nhds_iff.mp
        (eventually_nhdsWithin_iff.mp hH.2)
      refine ⟨U, ?_, ho, hzU⟩
      intro w hw
      by_cases he : w = z
      · subst w
        simp only [h, H, dite_eq_left (show z ∈ unitDisk ∧ π z ∈ criticalSet V p from ⟨hz, hc⟩)]
      · obtain ⟨heq, hreg⟩ := hU w hw he
        exact heq.trans (hraw w hreg).symm
    · have ha := disk_lift_order hp hπ hz
      have hd : deriv L z ≠ 0 := fun he => hc (ha.2.2.mpr he)
      have hb : HarmonicAt B z :=
        cover_lift_harmonic hp.1.2.1 hGreen hπ hz (fun hm => hc ((mem_poles hp).mp hm))
      apply (harmonicAt_congr_nhds (f₁ := raw) ?_).mp
        ((ha.1.deriv.harmonicAt_log_norm hd).add hb)
      filter_upwards [disk_open.mem_nhds hz, ha.1.deriv.continuousAt.eventually_ne hd] with w hw hne
      exact (hraw w (fun hc => hne ((disk_lift_order hp hπ hw).2.2.mp hc))).symm
  · intro z hz hc
    rw [hraw z hc, regular_weight_value hp ⟨cover_mapsTo hπ hz, hc⟩,
      ENNReal.toReal_ofReal (regular_weight_nonneg hp ⟨cover_mapsTo hπ hz, hc⟩)]
    rfl

private theorem lift_loss_ratio {V : Set S} {p : S → S} {π : ℂ → S} {x : S}
    (hp : IsProperAnalyticBoundaryMap V diskOnSphere p)
    (hπ : PointedDiskCover (M := .sphere) V x π) {z : ℂ} (hz : z ∈ unitDisk) :
    let L : ℂ → ℂ := finiteChart ∘ p ∘ π
    DiskSpec.sphereSphericalDeriv p (π z) * coveringRadius V (π z) /
        coveringRadius diskOnSphere (p (π z)) =
      ‖deriv L z‖ * ((1 - ‖z‖ ^ 2) / (1 - ‖L z‖ ^ 2)) := by
  dsimp only
  let L : ℂ → ℂ := finiteChart ∘ p ∘ π
  obtain ⟨hm, _⟩ := hp.2.2.2.1
  have hπV : MapsTo π unitDisk V :=
    (cover_mapsTo hπ.2.1).mono_right (connectedComponentIn_subset V x)
  have ht := hm (hπV hz)
  have hcomp := Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .sphere) hπ.2.1.1 hp.2.2.1 hπV
  have hchain := Germs.derivative_norm_comp (M := .plane) (N := .sphere) (P := .sphere) hπ.2.1.1 hp.2.2.1 hπV hz
  have hchart := Germs.derivative_norm_in_charts (M := .plane) (N := .sphere)
    () .finite hcomp hz (mem_univ _) (finite_source_of_mem_disk ht)
  change derivativeNorm (M := .plane) (N := .sphere) (p ∘ π) z =
    ‖deriv L z‖ * sphericalDensity (L z) / 1 at hchart
  rw [div_one] at hchart
  rw [hchart] at hchain
  have hrad := cover_radius_formula hπ hz
  have htarget := spherical_disk_radius (LossCurvature.analyticBordered_hyperbolic hp.2.1) ht
  change coveringRadius V (π z) = _ at hrad
  change coveringRadius diskOnSphere (p (π z)) =
    sphericalDensity (L z) * (1 - ‖L z‖ ^ 2) at htarget
  change derivativeNorm (M := .sphere) (N := .sphere) p (π z) * coveringRadius V (π z) /
    coveringRadius diskOnSphere (p (π z)) =
      ‖deriv L z‖ * ((1 - ‖z‖ ^ 2) / (1 - ‖L z‖ ^ 2))
  rw [hrad, htarget, ← mul_assoc, ← hchain]
  have hpos : 0 < sphericalDensity (L z) := by
    change 0 < (1 + ‖L z‖ ^ 2 : ℝ)⁻¹
    positivity
  field_simp [(diskGap_pos (finite_maps_disk ht)).ne', hpos.ne']

private theorem diskSchwarz_logWeight {L : ℂ → ℂ}
    (hL : DiskSpec.HolomorphicOn unitDisk L) (hm : MapsTo L unitDisk unitDisk)
    (h0 : L 0 = 0) {z : ℂ} (hz : z ∈ unitDisk) :
    0 ≤ diskLogWeight L z := by
  have hle := Complex.norm_le_norm_of_mapsTo_ball
    (fun w hw => (hL.2 w hw).differentiableWithinAt)
    (hm.mono_right ball_subset_closedBall) h0 (unitDisk_norm.mp hz)
  apply Real.log_nonneg
  exact (le_div_iff₀ (diskGap_pos hz)).mpr (by
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) (add_nonneg (norm_nonneg z) (norm_nonneg (L z)))])

theorem diskWeight : diskWeight_type := by
  classical
  intro V p x π M hp hx hM hπ
  dsimp only
  let L : ℂ → ℂ := finiteChart ∘ p ∘ π
  have hπ' : HolomorphicCover (E := .plane) (B := .sphere) unitDisk V π := by
    have h := hπ.2.1
    rw [hp.1.2.1.isPreconnected.connectedComponentIn hπ.1] at h
    exact h
  obtain ⟨hm, _⟩ := hp.2.2.2.1
  have hLm : MapsTo L unitDisk unitDisk := fun z hz => finite_maps_disk (hm (cover_mapsTo hπ' hz))
  have hL0 : L 0 = 0 := by
    change finiteChart (p (π 0)) = 0
    rw [hπ.2.2, hx]
    rfl
  have hL : DiskSpec.HolomorphicOn unitDisk L :=
    ⟨disk_open, fun z hz => (disk_lift_order hp hπ' hz).1.differentiableAt⟩
  obtain ⟨h, hh, he⟩ := lifted_harmonic_majorant hp hπ'
  have hcWeight (z : ℂ) (hz : z ∈ unitDisk) : ContinuousAt (diskLogWeight L) z := by
    have hd : ContinuousAt (fun w : ℂ => 1 - ‖w‖ ^ 2) z := by fun_prop
    have hcont := (hL.2 z hz).continuousAt
    have hn : ContinuousAt (fun w => 1 - ‖L w‖ ^ 2) z := by fun_prop
    exact (hn.div hd (diskGap_pos hz).ne').log
      (div_ne_zero (diskGap_pos (hLm hz)).ne' (diskGap_pos hz).ne')
  have hregular (z : ℂ) (hz : z ∈ unitDisk) (hc : π z ∉ criticalSet V p) :
      diskLogWeight L z ≤ h z := by
    have hVz := cover_mapsTo hπ' hz
    have hB := regular_weight_value hp ⟨hVz, hc⟩
    have hBfinite : weightedRamification V p (π z) ≠ ⊤ := by rw [hB]; exact ENNReal.ofReal_ne_top
    have hloss := (loss_one hp (π z) hVz).2.1.trans
      ((loss_one hp (π z) hVz).2.2.trans (min_le_left _ _))
    simp only [BranchdefsSpec.hyperbolicDerivativeLoss,
      ite_eq_right (show π z ∉ DegreeDefsSpec.criticalSet V p from hc), ← EReal.coe_neg] at hloss
    rw [← EReal.coe_ennreal_toReal hBfinite, EReal.coe_le_coe_iff] at hloss
    change -Real.log (DiskSpec.sphereSphericalDeriv p (π z) * coveringRadius V (π z) /
      coveringRadius diskOnSphere (p (π z))) ≤ _ at hloss
    rw [lift_loss_ratio hp hπ hz] at hloss
    change -Real.log (‖deriv L z‖ * ((1 - ‖z‖ ^ 2) / (1 - ‖L z‖ ^ 2))) ≤ _ at hloss
    have hne : ‖deriv L z‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (fun hzero => hc ((disk_lift_order hp hπ' hz).2.2.mpr hzero))
    rw [Real.log_mul hne (div_ne_zero (diskGap_pos hz).ne' (diskGap_pos (hLm hz)).ne'),
      Real.log_div (diskGap_pos hz).ne' (diskGap_pos (hLm hz)).ne'] at hloss
    rw [he z hz hc]
    change Real.log ((1 - ‖L z‖ ^ 2) / (1 - ‖z‖ ^ 2)) ≤
      Real.log ‖deriv L z‖ + (weightedRamification V p (π z)).toReal
    rw [Real.log_div (diskGap_pos (hLm hz)).ne' (diskGap_pos hz).ne']
    linarith
  have hmajor (z : ℂ) (hz : z ∈ unitDisk) : diskLogWeight L z ≤ h z := by
    by_cases hc : π z ∈ criticalSet V p
    · have ha := disk_lift_order hp hπ' hz
      obtain ⟨g, hg, hgne, hfactor⟩ := ha.1.deriv.analyticOrderAt_eq_natCast.mp ha.2.1
      apply le_of_tendsto_of_tendsto (hcWeight z hz).continuousWithinAt (hh z hz).1.continuousAt.continuousWithinAt
        (b := 𝓝[≠] z)
      filter_upwards [nhdsWithin_le_nhds hfactor, nhdsWithin_le_nhds (hg.continuousAt.eventually_ne hgne),
        nhdsWithin_le_nhds (disk_open.mem_nhds hz), self_mem_nhdsWithin (s := ({z} : Set ℂ)ᶜ)]
        with w hfw hgw hw hne
      apply hregular w hw
      intro hc
      have hz' := (disk_lift_order hp hπ' hw).2.2.mp hc
      rw [hfw, smul_eq_mul] at hz'
      exact (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hne)) hgw) hz'
    · exact hregular z hz hc
  have hxreg : x ∉ criticalSet V p := by
    intro hc
    have htop : weightedRamification V p x = ⊤ := by
      simpa only [pow_one, BranchdefsSpec.weightedRamification] using
        weighted_power_pole hp hc (by decide : 1 ≠ 0)
    rw [htop, EReal.coe_ennreal_top] at hM
    exact (EReal.coe_lt_top M).not_ge hM
  have hBfinite : weightedRamification V p x ≠ ⊤ := by
    rw [regular_weight_value hp ⟨hπ.1, hxreg⟩]
    exact ENNReal.ofReal_ne_top
  rw [← EReal.coe_ennreal_toReal hBfinite, EReal.coe_le_coe_iff] at hM
  have hcenter : h 0 ≤ M := by
    have hderiv := (diskSchwarzPick L hL hLm 0 zero_mem_disk).2
    rw [hL0] at hderiv
    have hd : ‖deriv L 0‖ ≤ 1 := by
      simp [SchwarzSpec.diskDensity] at hderiv
      linarith
    rw [he 0 zero_mem_disk (by simpa only [hπ.2.2] using hxreg), hπ.2.2]
    linarith [Real.log_nonpos (norm_nonneg (deriv L 0)) hd]
  refine ⟨h, hh, he, fun z hz => ⟨diskSchwarz_logWeight hL hLm hL0 hz, hmajor z hz⟩, hcenter, ?_⟩
  intro r hr hr'
  have hsub : closedBall (0 : ℂ) |r| ⊆ unitDisk := closedBall_subset_ball (by rwa [abs_of_pos hr])
  have hH : HarmonicOnNhd h (closedBall (0 : ℂ) |r|) := fun z hz => hh z (hsub hz)
  have hcontW : ContinuousOn (diskLogWeight L) (closedBall (0 : ℂ) |r|) :=
    fun z hz => (hcWeight z (hsub hz)).continuousWithinAt
  calc
    Real.circleAverage (diskLogWeight L) 0 r ≤ Real.circleAverage h 0 r :=
      Real.circleAverage_mono (hcontW.mono sphere_subset_closedBall).circleIntegrable'
        (hH.continuousOn.mono sphere_subset_closedBall).circleIntegrable'
        (fun z hz => hmajor z (hsub (sphere_subset_closedBall hz)))
    _ = h 0 := hH.circleAverage_eq
    _ ≤ M := hcenter

end YeChenII
