import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Branching.LossOne
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Branching.Branch
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Branching.LossCurvature
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Branching.LossGradient
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Filter Function InnerProductSpace
open scoped Topology ENNReal ContDiff Laplacian BigOperators

namespace YeChenII

open DiskSpec (S)
open BranchdefsSpec (IsProperAnalyticBoundaryMap hyperbolicDerivativeLoss
  weightedRamification totalRamification ramificationOrder)
open LossOneSpec
open GermSpec MetricSpec
open D12Complex (SphereCoordinate sphereCoordinate)
open D12Complex.HarmonicFoundation (coordinateLaplacian_eq_laplacian)
open private finite_sum_subtype bordered_extended_symm bordered_green_positive from MathGenome.Internal.RationalMapsRigidity.YeChenII.Branching.Branch
open private weightedGreen_harmonicAt weightedGreen_pole from MathGenome.Internal.RationalMapsRigidity.YeChenII.Branching.LossGradient
open private ratio_in_charts from MathGenome.Internal.RationalMapsRigidity.YeChenII.Branching.LossCurvature
open private continuousOn_holomorphic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Proper
open private nonconstant_of_proper from MathGenome.Internal.RationalMapsRigidity.YeChenII.Branching.AnalyticBoundary
open private analytic_germ chart_open chart_continuous chart_inverse_open_preimage
  chart_nhdsNE from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs

private abbrev sc := chart (M := .sphere)
private abbrev region := chartRegion (M := .sphere)
private abbrev rho := chartDensity (M := .sphere)
private abbrev poles {V W : Set S} {p : S → S} (hp : IsProperAnalyticBoundaryMap V W p) :=
  (AnalyticBoundary.finite_critical_set hp).toFinset
private abbrev B {V W : Set S} {p : S → S} (hp : IsProperAnalyticBoundaryMap V W p) :=
  weightedGreen V (poles hp) (ramificationOrder p)
private abbrev H (V W : Set S) (p : S → S) := fun x => (hyperbolicDerivativeLoss V W p x).toReal
private abbrev L {V W : Set S} {p : S → S} (hp : IsProperAnalyticBoundaryMap V W p) :=
  fun x => Real.log (Real.cosh (B hp x))

private theorem mem_poles {V W : Set S} {p : S → S} (hp : IsProperAnalyticBoundaryMap V W p)
    {a : S} : a ∈ poles hp ↔ a ∈ DegreeDefsSpec.criticalSet V p := Set.Finite.mem_toFinset _

private theorem pole_data {V W : Set S} {p : S → S} (hp : IsProperAnalyticBoundaryMap V W p)
    (a : S) (ha : a ∈ poles hp) : 0 < ramificationOrder p a ∧ GreenSpec.HasSphereGreen V a := by
  obtain ⟨haV, haD⟩ := (mem_poles hp).mp ha
  exact ⟨Nat.sub_pos_of_lt haD, (analyticBordered_green hp.1 a haV).1⟩

private theorem green_nonneg_regular {V W : Set S} {p : S → S}
    (hp : IsProperAnalyticBoundaryMap V W p) {x a : S}
    (hx : x ∈ V \ DegreeDefsSpec.criticalSet V p) (ha : a ∈ poles hp) :
    0 ≤ GreenSpec.sphereGreen V a x :=
  ((bordered_green_positive hp.1 ((mem_poles hp).mp ha).1).2.2.2.2 x
    ⟨hx.1, fun e => hx.2 ((Set.mem_singleton_iff.mp e).symm ▸ (mem_poles hp).mp ha)⟩).le

private theorem bounds_on_logCosh (t : ℝ) (ht : 0 ≤ t) :
    Real.log (Real.cosh t) ≤ min t (t ^ 2 / 2) := by
  apply le_min
  · have h : Real.cosh t ≤ Real.exp t := by
      rw [Real.cosh_eq]
      linarith [Real.exp_le_exp.mpr (show -t ≤ t by linarith)]
    simpa only [Real.log_exp] using Real.log_le_log (Real.cosh_pos t) h
  · simpa only [Real.log_exp] using
      Real.log_le_log (Real.cosh_pos t) (Real.cosh_le_exp_half_sq t)

/-- The density terms and the nonvanishing factor of the coordinate derivative
provide the regular part of the loss at every point of the source. -/
private theorem H_regular_part {V W : Set S} {p : S → S}
    (hp : IsProperAnalyticBoundaryMap V W p) {a : S} (ha : a ∈ V)
    (c : SphereCoordinate) (hc : a ∈ (sc c).source) :
    let z := sc c a
    ∃ F : ℂ → ℝ, ContDiffAt ℝ 2 F z ∧
      ∀ᶠ w in 𝓝 z, (sc c).symm w ∉ DegreeDefsSpec.criticalSet V p →
        F w = H V W p ((sc c).symm w) + (ramificationOrder p a : ℝ) * Real.log ‖w - z‖ := by
  classical
  dsimp only
  let z := sc c a
  let d := chosenChart .sphere (p a)
  have hd := Germs.chart_valid .sphere (p a)
  let g : ℂ → ℂ := coordinateMap (M := .sphere) (N := .sphere) c d p
  have hhol : Holomorphic (M := .sphere) (N := .sphere) V p := hp.2.2.1
  have hn := nonconstant_of_proper hp.1 hp.2.2.2.1
  obtain ⟨hm, _⟩ := hp.2.2.2.1
  have hV := LossCurvature.analyticBordered_hyperbolic hp.1
  have hW := LossCurvature.analyticBordered_hyperbolic hp.2.1
  have hg : AnalyticAt ℂ g z :=
    analytic_germ.mp (((Germs.holomorphic_iff (M := .sphere) (N := .sphere) V p).mp hhol).2 a ha |>.2 c d hc hd)
  have hord : analyticOrderAt (deriv g) z = (ramificationOrder p a : ℕ∞) :=
    (Germs.derivative_order c d hhol hn ha hc hd).1
  obtain ⟨j, hj, hj0, hfact⟩ := hg.deriv.analyticOrderAt_eq_natCast.mp hord
  have hP : IsOpen (V ∩ p ⁻¹' (sc d).source) :=
    (continuousOn_holomorphic hhol).isOpen_inter_preimage hp.1.1 (chart_open d)
  have hz : z ∈ region V c := ⟨(sc c).map_source hc, by rwa [mem_preimage, (sc c).left_inv hc]⟩
  have hgW {w : ℂ} (hw : w ∈ region (V ∩ p ⁻¹' (sc d).source) c) :
      g w ∈ region W d := by
    refine ⟨(sc d).map_source hw.2.2, ?_⟩
    change (sc d).symm (sc d (p ((sc c).symm w))) ∈ W
    rw [(sc d).left_inv hw.2.2]
    exact hm hw.2.1
  have hgz := hgW (show z ∈ region (V ∩ p ⁻¹' (sc d).source) c from
    ⟨hz.1, by rw [mem_preimage, show (sc c).symm z = a from (sc c).left_inv hc]; exact ⟨ha, hd⟩⟩)
  have hCV := density_regularity (M := .sphere) hV c
  have hCW := density_regularity (M := .sphere) hW d
  let u := fun w => Real.log (rho V c w)
  let v := fun w => Real.log (rho W d w)
  have hu : ContDiffAt ℝ 2 u z :=
    ((hCV.1 z hz).contDiffAt ((chart_inverse_open_preimage (M := .sphere) c hp.1.1).mem_nhds hz)
      |>.of_le (by simp)).log (hCV.2 z hz).1.ne'
  have hv : ContDiffAt ℝ 2 v (g z) :=
    ((hCW.1 (g z) hgz).contDiffAt ((chart_inverse_open_preimage (M := .sphere) d hp.2.1.1).mem_nhds hgz)
      |>.of_le (by simp)).log (hCW.2 (g z) hgz).1.ne'
  have hjR : ContDiffAt ℝ 2 (fun w => Real.log ‖j w‖) z :=
    ((hj.contDiffAt (n := 2)).restrict_scalars ℝ |>.norm ℝ hj0).log (norm_ne_zero_iff.mpr hj0)
  refine ⟨fun w => u w - v (g w) - Real.log ‖j w‖,
    (hu.sub (hv.comp z (hg.contDiffAt.restrict_scalars ℝ))).sub hjR, ?_⟩
  filter_upwards [(chart_inverse_open_preimage (M := .sphere) c hP).mem_nhds
    (show z ∈ region (V ∩ p ⁻¹' (sc d).source) c from
      ⟨hz.1, by rw [mem_preimage, show (sc c).symm z = a from (sc c).left_inv hc]; exact ⟨ha, hd⟩⟩),
    hfact, hj.continuousAt (isClosed_singleton.isOpen_compl.mem_nhds hj0)] with w hw hwf hwj hreg
  have hder : deriv g w ≠ 0 := by
    have hh := (Germs.derivative_order c d hhol hn hw.2.1 ((sc c).map_target hw.1) hw.2.2).2
    rw [(sc c).right_inv hw.1] at hh
    exact fun he => hreg (hh.mpr he)
  have hr := ratio_in_charts hhol hV hW hm hw.2.1 c d ((sc c).map_target hw.1) hw.2.2
  rw [(sc c).right_inv hw.1] at hr
  change DiskSpec.sphereSphericalDeriv p ((sc c).symm w) *
    CoverdefsSpec.coveringRadius V ((sc c).symm w) /
    CoverdefsSpec.coveringRadius W (p ((sc c).symm w)) =
      rho W d (g w) * ‖deriv g w‖ / rho V c w at hr
  have hcoef : ‖w - z‖ ^ ramificationOrder p a ≠ 0 := by
    intro he
    apply hder
    apply norm_eq_zero.mp
    rw [hwf, smul_eq_mul, norm_mul, norm_pow, he, zero_mul]
  have hwf' : Real.log ‖deriv g w‖ =
      (ramificationOrder p a : ℝ) * Real.log ‖w - z‖ + Real.log ‖j w‖ := by
    rw [hwf, smul_eq_mul, norm_mul, norm_pow,
      Real.log_mul hcoef (norm_ne_zero_iff.mpr hwj), Real.log_pow]
  change u w - v (g w) - Real.log ‖j w‖ = _
  simp only [H, hyperbolicDerivativeLoss, ite_eq_right hreg, ← EReal.coe_neg, EReal.toReal_coe]
  rw [hr]
  rw [Real.log_div (mul_ne_zero (hCW.2 (g w) (hgW hw)).1.ne' (norm_ne_zero_iff.mpr hder))
      (hCV.2 w ⟨hw.1, hw.2.1⟩).1.ne',
    Real.log_mul (hCW.2 (g w) (hgW hw)).1.ne' (norm_ne_zero_iff.mpr hder), hwf']
  dsimp only [u, v]
  ring


private theorem second_deriv_nonpos {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hm : IsLocalMax f x) : deriv (deriv f) x ≤ 0 := by
  by_contra! hp
  have hd0 := hm.deriv_eq_zero
  have hd : DifferentiableAt ℝ (deriv f) x := (hf.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hsl := (hasDerivAt_iff_tendsto_slope_left_right.mp hd.hasDerivAt).2
  have hpos : ∀ᶠ y in 𝓝[>] x, 0 < deriv f y := by
    filter_upwards [hsl.eventually (Ioi_mem_nhds hp), self_mem_nhdsWithin] with y hy hyx
    have hyx' : x < y := hyx
    simpa [slope_def_field, hd0, sub_zero, div_pos_iff_of_pos_right (sub_pos.mpr hyx')] using hy
  have hdiff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by norm_num)).mono fun y hy => hy.differentiableAt (by norm_num)
  have he : ∀ᶠ y in 𝓝[>] x, 0 < deriv f y ∧ f y ≤ f x ∧ DifferentiableAt ℝ f y :=
    hpos.and (nhdsWithin_le_nhds (hm.and hdiff))
  obtain ⟨b, hb, hbound⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  obtain ⟨y, hy, hyb⟩ := exists_between (show x < b from hb)
  have hI : Ioc x y ⊆ Ioo x b := fun t ht => ⟨ht.1, ht.2.trans_lt hyb⟩
  have hcont : ContinuousOn f (Icc x y) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | hxt
    · exact (hf.continuousAt).continuousWithinAt
    · exact ((hbound (hI ⟨hxt, ht.2⟩)).2.2.continuousAt).continuousWithinAt
  obtain ⟨t, ht, ht'⟩ := exists_deriv_eq_slope f hy hcont
    (fun t ht => (hbound (hI ⟨ht.1, ht.2.le⟩)).2.2.differentiableWithinAt)
  have htpos := (hbound (hI ⟨ht.1, ht.2.le⟩)).1
  rw [ht'] at htpos
  exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hbound ⟨hy, hyb⟩).2.1) (sub_nonneg.mpr hy.le))) htpos

private theorem laplacian_nonpos_at_localMax {f : ℂ → ℝ} {z : ℂ}
    (hf : ContDiffAt ℝ 2 f z) (hm : IsLocalMax f z) : Δ f z ≤ 0 := by
  have hdir (v : ℂ) : fderiv ℝ (fderiv ℝ f) z v v ≤ 0 := by
    let l : ℝ → ℂ := fun t => z + t • v
    have hl : ∀ t, HasDerivAt l v t := fun t =>
      by simpa only [l, id, one_smul] using ((hasDerivAt_id t).smul_const v).const_add z
    have hl0 : l 0 = z := by simp [l]
    have hls : ContDiffAt ℝ 2 l 0 := contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
    have he : deriv (f ∘ l) =ᶠ[𝓝 0] fun t => fderiv ℝ f (l t) v := by
      have ht0 : Tendsto l (𝓝 0) (𝓝 z) := by simpa only [hl0] using (hl 0).continuousAt.tendsto
      filter_upwards [ht0 ((hf.eventually (by norm_num)).mono fun y hy => hy.differentiableAt (by norm_num))]
        with t ht
      exact (ht.hasFDerivAt.comp_hasDerivAt t (hl t)).deriv
    have hdr : HasDerivAt (fun t => fderiv ℝ f (l t) v)
        (fderiv ℝ (fderiv ℝ f) z v v) 0 := by
      have hh := (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
        (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
      have hhl : DifferentiableAt ℝ (fderiv ℝ f) (l 0) := by rwa [hl0]
      have h := (hhl.hasFDerivAt.comp_hasDerivAt 0 (hl 0)).clm_apply (hasDerivAt_const 0 v)
      simpa [hl0] using h
    have hfl : ContDiffAt ℝ 2 (f ∘ l) 0 := (show ContDiffAt ℝ 2 f (l 0) by rwa [hl0]).comp 0 hls
    have hml : IsLocalMax (f ∘ l) 0 := by
      change ∀ᶠ t in 𝓝 0, f (l t) ≤ f (l 0)
      have ht0 : Tendsto l (𝓝 0) (𝓝 z) := by simpa only [hl0] using (hl 0).continuousAt.tendsto
      have hme : ∀ᶠ y in 𝓝 z, f y ≤ f z := hm
      exact (ht0.eventually hme).mono fun t ht => by simpa only [hl0] using ht
    have h := second_deriv_nonpos hfl hml
    rwa [he.deriv_eq, hdr.deriv] at h
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simpa only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one] using
    add_nonpos (hdir 1) (hdir Complex.I)

private theorem H_smooth_regular {V W : Set S} {p : S → S} (hp : IsProperAnalyticBoundaryMap V W p)
    (c : SphereCoordinate) {z : ℂ} (hz : z ∈ region (V \ DegreeDefsSpec.criticalSet V p) c) :
    ContDiffAt ℝ 2 (H V W p ∘ (sc c).symm) z := by
  let a := (sc c).symm z
  have hca := (sc c).map_target hz.1
  have hcz : sc c a = z := (sc c).right_inv hz.1
  obtain ⟨F, hF, he⟩ := H_regular_part hp hz.2.1 c hca
  rw [hcz] at hF he
  have hn : ramificationOrder p a = 0 := by
    apply Nat.sub_eq_zero_of_le
    exact le_of_not_gt (fun hh => hz.2.2 ⟨hz.2.1, hh⟩)
  apply hF.congr_of_eventuallyEq
  have hop := chart_inverse_open_preimage (M := .sphere) c (hp.1.1.sdiff (AnalyticBoundary.finite_critical_set hp).isClosed)
  filter_upwards [he, hop.mem_nhds hz] with w hw hw'
  have hEq := (hw hw'.2.2).symm
  change H V W p ((sc c).symm w) + (ramificationOrder p a : ℝ) * Real.log ‖w - z‖ = F w at hEq
  simpa [Function.comp_apply, hn] using hEq

private theorem B_harmonic_regular {V W : Set S} {p : S → S} (hp : IsProperAnalyticBoundaryMap V W p)
    (c : SphereCoordinate) {z : ℂ} (hz : z ∈ region (V \ DegreeDefsSpec.criticalSet V p) c) :
    HarmonicAt (B hp ∘ (sc c).symm) z := by
  have he : (poles hp : Set S) = DegreeDefsSpec.criticalSet V p := (AnalyticBoundary.finite_critical_set hp).coe_toFinset
  exact weightedGreen_harmonicAt hp.1.2.1 (fun a ha => (pole_data hp a ha).2)
    (c := c) (z := z) (by rw [he]; exact hz)

private abbrev perturbed {V W : Set S} {p : S → S} (hp : IsProperAnalyticBoundaryMap V W p)
    (ε : ℝ) (x : S) : ℝ := H V W p x - L hp x - ε * B hp x

private theorem perturbed_smooth {V W : Set S} {p : S → S} (hp : IsProperAnalyticBoundaryMap V W p)
    (ε : ℝ) (c : SphereCoordinate) {z : ℂ} (hz : z ∈ region (V \ DegreeDefsSpec.criticalSet V p) c) :
    ContDiffAt ℝ 2 (perturbed hp ε ∘ (sc c).symm) z := by
  have hb := (B_harmonic_regular hp c hz).1
  have hl := hb.cosh.log (Real.cosh_pos _).ne'
  exact ((H_smooth_regular hp c hz).sub hl).sub (hb.const_smul ε)

private theorem perturbed_not_max {V W : Set S} {p : S → S}
    (hp : IsProperAnalyticBoundaryMap V W p) {ε : ℝ} (hε : 0 ≤ ε)
    (c : SphereCoordinate) {z : ℂ} (hz : z ∈ region (V \ DegreeDefsSpec.criticalSet V p) c)
    (hpos : 0 < perturbed hp ε ((sc c).symm z)) :
    ¬ IsLocalMax (perturbed hp ε ∘ (sc c).symm) z := by
  intro hmax
  have hΔmax := laplacian_nonpos_at_localMax (perturbed_smooth hp ε c hz) hmax
  let x := (sc c).symm z
  have hb0 : 0 ≤ B hp x := Finset.sum_nonneg fun a ha =>
    mul_nonneg (Nat.cast_nonneg _) (green_nonneg_regular hp hz.2 ha)
  have hHL : L hp x < H V W p x := by
    have hh : 0 ≤ ε * B hp x := mul_nonneg hε hb0
    change 0 < H V W p x - L hp x - ε * B hp x at hpos
    linarith
  have hΔH := LossCurvature.loss_curvature hp c z ⟨hz.1, hz.2.1⟩ hz.2.2
  have he : (poles hp : Set S) = DegreeDefsSpec.criticalSet V p := (AnalyticBoundary.finite_critical_set hp).coe_toFinset
  have hΔL := weightedGreen_logCosh_laplacian V (poles hp) (ramificationOrder p)
    hp.1.2.1 (LossCurvature.analyticBordered_hyperbolic hp.1) (pole_data hp) c z
    (by rw [he]; exact hz)
  have hden : 0 < rho V c z :=
    ((density_regularity (M := .sphere) (LossCurvature.analyticBordered_hyperbolic hp.1) c).2 z ⟨hz.1, hz.2.1⟩).1
  have hh : ContDiffAt ℝ 2 (H V W p ∘ (sc c).symm) z := H_smooth_regular hp c hz
  have hb := (B_harmonic_regular hp c hz)
  have hb₂ := hb.1
  have hl : ContDiffAt ℝ 2 (L hp ∘ (sc c).symm) z := hb₂.cosh.log (Real.cosh_pos _).ne'
  change D12Complex.coordinateLaplacian (L hp ∘ (sc c).symm) z ≤
    rho V c z ^ 2 * (1 - Real.exp (-2 * L hp x)) at hΔL
  rw [coordinateLaplacian_eq_laplacian _ _ hl] at hΔL
  have hzero : Δ (B hp ∘ (sc c).symm) z = 0 := hb.2.eq_of_nhds
  change Δ ((H V W p ∘ (sc c).symm) - (L hp ∘ (sc c).symm) -
    ε • (B hp ∘ (sc c).symm)) z ≤ 0 at hΔmax
  have hDiff : ContDiffAt ℝ 2 ((H V W p ∘ (sc c).symm) - (L hp ∘ (sc c).symm)) z :=
    hh.sub hl
  have hscale : ContDiffAt ℝ 2 (ε • (B hp ∘ (sc c).symm)) z := hb₂.const_smul ε
  rw [hDiff.laplacian_sub hscale, hh.laplacian_sub hl,
    InnerProductSpace.laplacian_smul ε hb₂, hzero, smul_zero, sub_zero] at hΔmax
  have hstrict : rho V c z ^ 2 * (1 - Real.exp (-2 * L hp x)) <
      rho V c z ^ 2 * (1 - Real.exp (-2 * H V W p x)) := by
    have hh' := Real.exp_lt_exp.mpr (show -2 * H V W p x < -2 * L hp x by linarith)
    exact mul_lt_mul_of_pos_left (by linarith) (pow_pos hden 2)
  change Δ (H V W p ∘ (sc c).symm) z =
    rho V c z ^ 2 * (1 - Real.exp (-2 * H V W p x)) at hΔH
  change Δ (L hp ∘ (sc c).symm) z ≤ rho V c z ^ 2 * (1 - Real.exp (-2 * L hp x)) at hΔL
  linarith


/-- Subtracting a positive multiple of the Green potential forces the
comparison function to tend to minus infinity at the pole. -/
private theorem perturbed_near_pole {V W : Set S} {p : S → S}
    (hp : IsProperAnalyticBoundaryMap V W p) {ε : ℝ} (hε : 0 < ε) {a : S}
    (ha : a ∈ DegreeDefsSpec.criticalSet V p) :
    ∀ᶠ y in 𝓝 a, y ∈ V \ DegreeDefsSpec.criticalSet V p → perturbed hp ε y < 0 := by
  let c := chosenChart .sphere a
  have hc := Germs.chart_valid .sphere a
  let z := sc c a
  have haP := (mem_poles hp).mpr ha
  obtain ⟨F, hF, hFe⟩ := H_regular_part hp ha.1 c hc
  obtain ⟨G, hG, hGe⟩ := weightedGreen_logCosh_regular V (poles hp) (ramificationOrder p)
    hp.1.2.1 (pole_data hp) a haP c hc
  obtain ⟨J, hJ, hJe⟩ := weightedGreen_pole hp.1.2.1
    (fun b hb => (pole_data hp b hb).2) haP hc (n := ramificationOrder p)
  have hk : 0 < ε * (ramificationOrder p a : ℝ) :=
    mul_pos hε (Nat.cast_pos.mpr (pole_data hp a haP).1)
  let R : ℂ → ℝ := fun w => F w - G w - ε * J w
  have hR : ContinuousAt R z :=
    (hF.continuousAt.sub hG.continuousAt).sub (hJ.1.continuousAt.const_mul ε)
  have hlog : Tendsto (fun w : ℂ => Real.log ‖w - z‖) (𝓝[≠] z) atBot := by
    apply Real.tendsto_log_nhdsGT_zero.comp
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have hh : ContinuousAt (fun w : ℂ => ‖w - z‖) z :=
        (continuousAt_id.sub continuousAt_const).norm
      simpa only [sub_self, norm_zero] using hh.tendsto.mono_left nhdsWithin_le_nhds
    · exact mem_of_superset self_mem_nhdsWithin fun w hw => norm_pos_iff.mpr (sub_ne_zero.mpr hw)
  have hlarge : ∀ᶠ w in 𝓝[≠] z, Real.log ‖w - z‖ ≤ -(R z + 2) / (ε * (ramificationOrder p a : ℝ)) :=
    tendsto_atBot.mp hlog _
  have hless : ∀ᶠ w in 𝓝[≠] z, (sc c).symm w ∉ DegreeDefsSpec.criticalSet V p →
      perturbed hp ε ((sc c).symm w) < 0 := by
    filter_upwards [nhdsWithin_le_nhds hFe, hGe, hJe, hlarge,
      nhdsWithin_le_nhds (hR (Iio_mem_nhds (show R z < R z + 1 by linarith)))] with
        w hwF hwG hwJ hwlog hwR hreg
    have he : perturbed hp ε ((sc c).symm w) =
        R w + (ε * (ramificationOrder p a : ℝ)) * Real.log ‖w - z‖ := by
      change H V W p ((sc c).symm w) - L hp ((sc c).symm w) - ε * B hp ((sc c).symm w) = _
      change G w = L hp ((sc c).symm w) +
        (ramificationOrder p a : ℝ) * Real.log ‖w - z‖ at hwG
      change J w = B hp ((sc c).symm w) +
        (ramificationOrder p a : ℝ) * Real.log ‖w - z‖ at hwJ
      rw [show R w = F w - G w - ε * J w from rfl, hwF hreg, hwG, hwJ]
      change _ = (_ - _ - _ : ℝ) + _ * Real.log ‖w - sc c a‖
      ring
    have hh := (le_div_iff₀ hk).mp hwlog
    rw [he]
    change R w < R z + 1 at hwR
    nlinarith only [hh, hwR]
  have hnear := (chart_nhdsNE c hc) hless
  have he : ∀ᶠ y in 𝓝[≠] a, y ∈ V \ DegreeDefsSpec.criticalSet V p → perturbed hp ε y < 0 := by
    filter_upwards [hnear, nhdsWithin_le_nhds ((chart_open c).mem_nhds hc)] with y hy hyc hyr
    simpa only [(sc c).left_inv hyc] using hy (by simpa only [(sc c).left_inv hyc] using hyr.2)
  rw [eventually_nhdsWithin_iff] at he
  exact he.mono fun y hy hyr => hy (fun h => hyr.2 (h ▸ ha)) hyr

private theorem perturbed_nonpos {V W : Set S} {p : S → S}
    (hp : IsProperAnalyticBoundaryMap V W p) {ε : ℝ} (hε : 0 < ε)
    {x : S} (hx : x ∈ V \ DegreeDefsSpec.criticalSet V p) :
    perturbed hp ε x ≤ 0 := by
  classical
  by_contra! hxpos
  let D := V \ DegreeDefsSpec.criticalSet V p
  let K : Set S := {y ∈ D | perturbed hp ε x ≤ perturbed hp ε y}
  have hK : K.Nonempty := ⟨x, hx, le_rfl⟩
  -- The boundary and pole estimates keep this positive superlevel in the regular domain.
  have hin : closure K ⊆ D := by
    intro a ha
    let : (𝓝[K] a).NeBot := mem_closure_iff_nhdsWithin_neBot.mp ha
    have hcl : a ∈ closure V := closure_mono (fun _ hy => hy.1.1) ha
    by_cases haV : a ∈ V
    · refine ⟨haV, fun hc => ?_⟩
      have he := nhdsWithin_le_nhds (s := K) (perturbed_near_pole hp hε hc)
      have hfalse : ∀ᶠ y in 𝓝[K] a, False := by
        filter_upwards [he, self_mem_nhdsWithin (s := K)] with y hy hyK
        exact (not_lt_of_ge (hxpos.le.trans hyK.2)) (hy hyK.1)
      exact hfalse.exists.elim (fun _ hf => hf)
    · exfalso
      have haf : a ∈ frontier V := ⟨hcl, by simpa only [hp.1.1.interior_eq] using haV⟩
      have hlim := (LossCurvature.loss_boundary hp a haf).mono_left
        (nhdsWithin_mono _ (fun _ (hy : _ ∈ K) => hy.1.1))
      have hlt : ∀ᶠ y in 𝓝[K] a, hyperbolicDerivativeLoss V W p y <
          (perturbed hp ε x : EReal) :=
        hlim.eventually (Iio_mem_nhds (EReal.coe_pos.mpr hxpos))
      have hfalse : ∀ᶠ y in 𝓝[K] a, False := by
        filter_upwards [hlt, self_mem_nhdsWithin (s := K)] with y hy hyK
        have hHy : H V W p y < perturbed hp ε x := by
          simpa only [H, hyperbolicDerivativeLoss, ite_eq_right hyK.1.2, ← EReal.coe_neg, EReal.toReal_coe,
            EReal.coe_lt_coe_iff] using hy
        have hb : 0 ≤ B hp y := Finset.sum_nonneg fun a ha =>
          mul_nonneg (Nat.cast_nonneg _) (green_nonneg_regular hp hyK.1 ha)
        have hl : 0 ≤ L hp y := Real.log_nonneg (Real.one_le_cosh _)
        have hεb := mul_nonneg hε.le hb
        have hh := hyK.2
        change perturbed hp ε x ≤ H V W p y - L hp y - ε * B hp y at hh
        linarith
      exact hfalse.exists.elim (fun _ hf => hf)
  have hopen : IsOpen D := hp.1.1.sdiff (AnalyticBoundary.finite_critical_set hp).isClosed
  have hcont : ContinuousOn (perturbed hp ε) D := by
    intro a ha
    let c := chosenChart .sphere a
    have hc := Germs.chart_valid .sphere a
    have hz : sc c a ∈ region D c := ⟨(sc c).map_source hc, by rwa [mem_preimage, (sc c).left_inv hc]⟩
    have hh := (perturbed_smooth hp ε c hz).continuousAt.comp (chart_continuous c hc)
    have he : ((perturbed hp ε ∘ (sc c).symm) ∘ sc c) =ᶠ[𝓝 a] perturbed hp ε := by
      filter_upwards [(chart_open c).mem_nhds hc] with y hy
      simp only [comp_apply, (sc c).left_inv hy]
    exact (hh.congr he).continuousWithinAt
  obtain ⟨a, ha, ham⟩ := isClosed_closure.isCompact.exists_isMaxOn
    (hK.mono subset_closure) (hcont.mono hin)
  have haD := hin ha
  have hap : 0 < perturbed hp ε a := hxpos.trans_le (ham (subset_closure ⟨hx, le_rfl⟩))
  let c := chosenChart .sphere a
  have hc := Germs.chart_valid .sphere a
  have hz : sc c a ∈ region D c := ⟨(sc c).map_source hc, by rwa [mem_preimage, (sc c).left_inv hc]⟩
  have hmax : IsLocalMax (perturbed hp ε ∘ (sc c).symm) (sc c a) := by
    filter_upwards [(chart_inverse_open_preimage (M := .sphere) c hopen).mem_nhds hz] with w hw
    change perturbed hp ε ((sc c).symm w) ≤ perturbed hp ε ((sc c).symm (sc c a))
    rw [(sc c).left_inv hc]
    by_cases hh : perturbed hp ε x ≤ perturbed hp ε ((sc c).symm w)
    · exact ham (subset_closure ⟨hw.2, hh⟩)
    · exact (le_of_not_ge hh).trans (ham (subset_closure ⟨hx, le_rfl⟩))
  apply perturbed_not_max hp hε.le c hz _ hmax
  rwa [(sc c).left_inv hc]

private theorem loss_le_logCosh_real {V W : Set S} {p : S → S}
    (hp : IsProperAnalyticBoundaryMap V W p) {x : S} (hx : x ∈ V \ DegreeDefsSpec.criticalSet V p) :
    H V W p x ≤ L hp x := by
  by_contra! hh
  let ε := (H V W p x - L hp x) / (2 * (B hp x + 1))
  have hb : 0 ≤ B hp x := Finset.sum_nonneg fun a ha =>
    mul_nonneg (Nat.cast_nonneg _) (green_nonneg_regular hp hx ha)
  have hd : 0 < 2 * (B hp x + 1) := by linarith
  have hε : 0 < ε := div_pos (sub_pos.mpr hh) hd
  have he := perturbed_nonpos hp hε hx
  change H V W p x - L hp x - ε * B hp x ≤ 0 at he
  have h' := (le_div_iff₀ hd).mp (show ε ≤ (H V W p x - L hp x) / (2 * (B hp x + 1)) from le_rfl)
  nlinarith only [he, h', hε, mul_nonneg hε.le hb]

private theorem weighted_power_regular {V W : Set S} {p : S → S}
    (hp : IsProperAnalyticBoundaryMap V W p) {x : S} (hx : x ∈ V \ DegreeDefsSpec.criticalSet V p) (m : ℕ) :
    (∑ᶠ a : DegreeDefsSpec.criticalSet V p, (ramificationOrder p a : ℝ≥0∞) * GreenSpec.sphereGreenExtended V x a ^ m) =
      ENNReal.ofReal (∑ a ∈ poles hp, (ramificationOrder p a : ℝ) * GreenSpec.sphereGreen V a x ^ m) := by
  rw [finite_sum_subtype (AnalyticBoundary.finite_critical_set hp)
    (fun a => (ramificationOrder p a : ℝ≥0∞) * GreenSpec.sphereGreenExtended V x a ^ m)]
  rw [ENNReal.ofReal_sum_of_nonneg (fun a ha =>
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (green_nonneg_regular hp hx ha) m))]
  apply Finset.sum_congr rfl
  intro a ha
  have hne : x ≠ a := fun h => hx.2 (h.symm ▸ (mem_poles hp).mp ha)
  have hg : GreenSpec.sphereGreenExtended V a x = ENNReal.ofReal (GreenSpec.sphereGreen V a x) :=
    sphereGreenExtended_of_ne hne
  rw [← bordered_extended_symm hp.1 ((mem_poles hp).mp ha).1 hx.1, hg,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (green_nonneg_regular hp hx ha)]

private theorem weighted_power_pole {V W : Set S} {p : S → S}
    (hp : IsProperAnalyticBoundaryMap V W p) {x : S} (hx : x ∈ DegreeDefsSpec.criticalSet V p) {m : ℕ} (hm : m ≠ 0) :
    (∑ᶠ a : DegreeDefsSpec.criticalSet V p, (ramificationOrder p a : ℝ≥0∞) * GreenSpec.sphereGreenExtended V x a ^ m) = ⊤ := by
  rw [finite_sum_subtype (AnalyticBoundary.finite_critical_set hp)
    (fun a => (ramificationOrder p a : ℝ≥0∞) * GreenSpec.sphereGreenExtended V x a ^ m),
    ENNReal.sum_eq_top]
  have hxP := (mem_poles hp).mpr hx
  refine ⟨x, hxP, ?_⟩
  have hg : GreenSpec.sphereGreenExtended V x x = ⊤ := sphereGreenExtended_pole (pole_data hp x hxP).2
  rw [hg]
  have hn : (ramificationOrder p x : ℝ≥0∞) ≠ 0 := by exact_mod_cast (pole_data hp x hxP).1.ne'
  simp [ENNReal.top_pow hm, hn]

/-- Linear and quadratic estimates for the proper-map hyperbolic loss. -/
theorem loss_one : loss_one_type := by
  classical
  intro V W p hp x hx
  dsimp only
  refine ⟨LossCurvature.loss_nonneg hp x hx, ?_⟩
  have hk : totalRamification V p = ∑ a ∈ poles hp, ramificationOrder p a :=
    finite_sum_subtype (AnalyticBoundary.finite_critical_set hp) (ramificationOrder p)
  by_cases hc : x ∈ DegreeDefsSpec.criticalSet V p
  · have hB : weightedRamification V p x = ⊤ := by
      simpa only [pow_one, weightedRamification, BranchdefsSpec.weightedRamification, B, weightedGreen, LossGradientSpec.weightedGreen] using weighted_power_pole hp hc (by decide : 1 ≠ 0)
    have hk0 : 0 < totalRamification V p := by
      rw [hk]
      exact (pole_data hp x ((mem_poles hp).mpr hc)).1.trans_le
        (Finset.single_le_sum (fun a _ => Nat.zero_le (ramificationOrder p a)) ((mem_poles hp).mpr hc))
    have hkdiv : (totalRamification V p : ℝ≥0∞) / 2 ≠ 0 := ENNReal.div_ne_zero.mpr
      ⟨by exact_mod_cast hk0.ne', ENNReal.ofNat_ne_top⟩
    rw [hB, weighted_power_pole hp hc (by decide : 2 ≠ 0), ENNReal.mul_top hkdiv]
    simp [logCoshExtended]
  · have hreg : x ∈ V \ DegreeDefsSpec.criticalSet V p := ⟨hx, hc⟩
    have hB : weightedRamification V p x = ENNReal.ofReal (B hp x) := by
      simpa only [pow_one, weightedRamification, BranchdefsSpec.weightedRamification, B, weightedGreen, LossGradientSpec.weightedGreen] using weighted_power_regular hp hreg 1
    let T := ∑ a ∈ poles hp, (ramificationOrder p a : ℝ) * GreenSpec.sphereGreen V a x ^ 2
    have hb : 0 ≤ B hp x := Finset.sum_nonneg fun a ha =>
      mul_nonneg (Nat.cast_nonneg _) (green_nonneg_regular hp hreg ha)
    have hQ : (totalRamification V p : ℝ≥0∞) / 2 * ENNReal.ofReal T =
        ENNReal.ofReal ((totalRamification V p : ℝ) / 2 * T) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
      norm_num
    have hCS : (B hp x) ^ 2 ≤ (totalRamification V p : ℝ) * T := by
      rw [hk, Nat.cast_sum]
      exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (poles hp)
        (fun a _ => Nat.cast_nonneg (ramificationOrder p a))
        (fun a _ => mul_nonneg (Nat.cast_nonneg (ramificationOrder p a)) (sq_nonneg _))
        (fun a _ => le_of_eq (by ring))
    have hL := bounds_on_logCosh (B hp x) hb
    have h0 : 0 ≤ (totalRamification V p : ℝ) / 2 * T := by
      have hT : 0 ≤ T := Finset.sum_nonneg fun a _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
      positivity
    rw [hB, weighted_power_regular hp hreg 2, hQ]
    simp only [logCoshExtended, ENNReal.ofReal_ne_top, ite_false, ENNReal.toReal_ofReal hb,
      EReal.coe_ennreal_ofReal, max_eq_left hb, max_eq_left h0]
    constructor
    · have h := loss_le_logCosh_real hp hreg
      simpa only [H, L, hyperbolicDerivativeLoss, ite_eq_right hc, ← EReal.coe_neg, EReal.toReal_coe, EReal.coe_le_coe_iff] using h
    · rw [le_min_iff, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
      exact ⟨le_trans hL (min_le_left _ _),
        (hL.trans (min_le_right _ _)).trans (by linarith only [hCS])⟩

end YeChenII
