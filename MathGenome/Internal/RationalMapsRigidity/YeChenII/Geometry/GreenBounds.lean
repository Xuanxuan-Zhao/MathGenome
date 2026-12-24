import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.GreenBounds
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnPower
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Potential
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch13.DiskDirichlet
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open Set Filter Metric MeasureTheory D12Complex D12Complex.Chordal InnerProductSpace
open scoped ENNReal Topology

noncomputable section

namespace YeChenII

open private sphericalSpace sphericalSpace_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
open private boundary_eq_infDist boundary_pos boundary_le_dist hyperbolic_of_triple
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Thickness
open private sphericalDist_le_half_pi chordal_le_one from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric

attribute [local instance] sphericalSpace

local notation "sphericalDist" => DiskSpec.sphericalDist
local notation "sphericalDisk" => DiskSpec.sphericalDisk
local notation "boundaryDistance" => CoverdefsSpec.boundaryDistance

private theorem spherical_dist (x y : S) : dist x y = DiskSpec.sphericalDist x y :=
  sphericalSpace_dist x y

private theorem chordal_pos_of_ne {z w : S} (h : z ≠ w) : 0 < chordal z w :=
  (chordal_nonneg z w).lt_of_ne (Ne.symm (chordal_eq_zero_iff z w |>.not.mpr h))

private theorem chordal_continuous : Continuous (fun p : S × S => chordal p.1 p.2) := by
  simp only [funext (fun (p : S × S) => (sphericalChordalBounds p.1 p.2).1),
    ← spherical_dist]
  exact Real.continuous_sin.comp (continuous_fst.dist continuous_snd)

private theorem log_moment_of_power_bound {μ : Measure S} {r s α K L : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hα : 0 < α) (hK : 0 < K) (hL : 0 < L)
    (hscale : (Real.pi / 2) * r / s ≤ L)
    (hμ : ∀ (z : S) (t : ℝ), 0 < t →
      μ (sphericalDisk z t) ≤ ENNReal.ofReal (K * (t / s) ^ α)) (z : S) :
    Integrable (fun w => max (Real.log (r / chordal z w)) 0) μ ∧
      (∫ w, max (Real.log (r / chordal z w)) 0 ∂μ) ≤ K * L ^ α / α := by
  let f (w : S) := max (Real.log (r / chordal z w)) 0
  let A := K * L ^ α
  have hA : 0 < A := mul_pos hK (Real.rpow_pos_of_pos hL _)
  have hf : Measurable f :=
    ((measurable_const.div
      (chordal_continuous.comp (continuous_const.prodMk continuous_id)).measurable).log).max
      measurable_const
  have hn : 0 ≤ᵐ[μ] f := Eventually.of_forall (fun w => le_max_right _ _)
  have htail (t : ℝ) (ht : 0 < t) :
      μ {w | t < f w} ≤ ENNReal.ofReal (A * Real.exp (-α * t)) := by
    let ρ := (Real.pi / 2) * r * Real.exp (-t)
    have hρ : 0 < ρ := by positivity
    calc
      μ {w | t < f w} ≤ μ (sphericalDisk z ρ) := by
        apply measure_mono
        intro w hw
        have htlog : t < Real.log (r / chordal z w) :=
          (lt_max_iff.mp hw).resolve_right ht.not_gt
        have hne : chordal z w ≠ 0 := by
          intro h
          simp [h] at htlog
          exact ht.not_gt htlog
        have hc := (chordal_nonneg z w).lt_of_ne hne.symm
        have hlt := (Real.lt_log_iff_exp_lt (div_pos hr hc)).mp htlog
        have hcd : chordal z w < r * Real.exp (-t) := by
          rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos t), mul_comm]
          exact (lt_div_iff₀ hc).mp hlt
        have hb := (sphericalChordalBounds z w).2.1.trans_lt hcd
        change sphericalDist z w < ρ
        have heq : (2 / Real.pi) * ρ = r * Real.exp (-t) := by
          dsimp [ρ]
          field_simp
        rw [← heq] at hb
        exact lt_of_mul_lt_mul_left hb (by positivity)
      _ ≤ ENNReal.ofReal (K * (ρ / s) ^ α) := hμ z ρ hρ
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have hρ' : ρ / s ≤ L * Real.exp (-t) := by
          calc
            ρ / s = ((Real.pi / 2) * r / s) * Real.exp (-t) := by dsimp [ρ]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_right hscale (Real.exp_pos _).le
        calc
          K * (ρ / s) ^ α ≤ K * (L * Real.exp (-t)) ^ α :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_nonneg hρ.le hs.le) hρ' hα.le) hK.le
          _ = _ := by
            rw [Real.mul_rpow hL.le (Real.exp_pos _).le, ← Real.exp_mul]
            simp only [A, mul_assoc, neg_mul, mul_comm t α]
  have hInt := (integrableOn_exp_mul_Ioi (a := -α) (neg_neg_of_pos hα) 0).const_mul A
  have hIntEq : (∫ t in Ioi (0 : ℝ), A * Real.exp (-α * t)) = A / α := by
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hα)]
    simp [div_eq_mul_inv]
  have hmass : (∫⁻ w, ENNReal.ofReal (f w) ∂μ) ≤ ENNReal.ofReal (A / α) := by
    rw [lintegral_eq_lintegral_meas_lt μ hn hf.aemeasurable, ← hIntEq,
      ofReal_integral_eq_lintegral_ofReal hInt
        (Eventually.of_forall (fun t => mul_nonneg hA.le (Real.exp_pos (-α * t)).le))]
    exact lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall (fun t ht => htail t ht)))
  have hfi : Integrable f μ := ⟨hf.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hn).mpr (hmass.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hfi, (ENNReal.ofReal_le_ofReal_iff (div_nonneg hA.le hα.le)).mp ?_⟩
  rwa [ofReal_integral_eq_lintegral_ofReal hfi hn]

theorem uniformlyThick_nearestLogMoment : GreenBoundsSpec.uniformlyThick_nearestLogMoment_type := by
  intro 𝒰 hthick
  obtain ⟨r₀, α, K, hr₀, hα, hα₁, hK, hF⟩ := uniformlyThick_complementFrostman hthick
  let L := (Real.pi / 2) * max 1 (Real.pi / r₀)
  have hL : 0 < L := mul_pos (by positivity) (zero_lt_one.trans_le (le_max_left _ _))
  refine ⟨r₀, α, K, K * L ^ α / α, hr₀, hα, hα₁, hK, by positivity, ?_⟩
  intro U hU x hx
  let r := boundaryDistance U x
  let s := min r (r₀ / 2)
  change ∃ a ∈ Uᶜ, sphericalDist x a = r ∧ _
  obtain ⟨σ, _, htriple⟩ := hthick.1
  obtain ⟨b, hb, _⟩ := htriple U hU
  obtain ⟨_, _, _, _, hopen⟩ := hthick.2
  have ho : IsOpen U := (hopen U hU).1
  have hne : Uᶜ.Nonempty := ⟨b, hb⟩
  have hr : 0 < r := boundary_pos ho hne hx
  have hrs : r ≤ Real.pi / 2 := (boundary_le_dist hb).trans (sphericalDist_le_half_pi x b)
  have hs : 0 < s := lt_min hr (half_pos hr₀)
  have hs₀ : s < r₀ := (min_le_right ..).trans_lt (by linarith)
  have hc : IsCompact Uᶜ := ho.isClosed_compl.isCompact
  obtain ⟨a, ha, har⟩ := hc.exists_infDist_eq_dist hne x
  rw [sphericalSpace_dist, ← boundary_eq_infDist] at har
  obtain ⟨μ, hm, hsupp, hmass⟩ := hF U hU a ha s hs hs₀
  refine ⟨a, ha, har.symm, μ, hm, hsupp, hmass, ?_⟩
  apply log_moment_of_power_bound hr hs hα hK hL _ hmass
  dsimp [L, s]
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  by_cases ht : r ≤ r₀ / 2
  · rw [min_eq_left ht, div_self hr.ne']
    exact le_max_left _ _
  · rw [min_eq_right (le_of_not_ge ht)]
    exact (div_le_div_of_nonneg_right hrs (half_pos hr₀).le).trans
      (by rw [div_div_div_cancel_right₀ (show (2 : ℝ) ≠ 0 by norm_num)]; exact le_max_right _ _)

open private exists_rotation_center dist_zero_finite from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric
open private sphere_positive_restrict from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Potential

private theorem boundary_lt_half_pi {U : Set S} {x b d : S}
    (hb : b ∈ Uᶜ) (hd : d ∈ Uᶜ) (hne : b ≠ d) :
    boundaryDistance U x < Real.pi / 2 := by
  obtain ⟨c, u, hc⟩ := exists_rotation_center x
  have hb' := (rotationAt_isometry c u x).1.2 b
  have hd' := (rotationAt_isometry c u x).1.2 d
  obtain ⟨p, rfl⟩ := hb'
  obtain ⟨q, rfl⟩ := hd'
  have hpq : p ≠ q := fun h => hne (congrArg _ h)
  have hfinite {w : ℂ} (hw : rotationAt c u x (sphereFinite w) ∈ Uᶜ) :
      boundaryDistance U x < Real.pi / 2 := by
    apply (boundary_le_dist hw).trans_lt
    nth_rw 1 [← hc.2]
    rw [(rotationAt_isometry c u x).2, dist_zero_finite]
    exact Real.arctan_lt_pi_div_two _
  induction p using OnePoint.rec with
  | coe w => exact hfinite hb
  | infty =>
    induction q using OnePoint.rec with
    | coe w => exact hfinite hd
    | infty => exact (hpq rfl).elim

private theorem chordal_triangle (z x w : S) : chordal z w ≤ chordal z x + chordal x w := by
  simp only [chordal_half_chord]
  linarith [dist_triangle (stereographic z) (stereographic x) (stereographic w)]

private theorem chordalLogRatio_bounds {U : Set S} {μ : Measure S} {r M : ℝ} {x : S}
    (hr : 0 < r) [IsProbabilityMeasure μ]
    (hs : ∀ᵐ w ∂μ, w ∈ Uᶜ ∧ sphericalDist x w ≤ 2 * r)
    (hm : ∀ z : S, Integrable (fun w => max (Real.log (r / chordal z w)) 0) μ ∧
       (∫ w, max (Real.log (r / chordal z w)) 0 ∂μ) ≤ M)
    {z : S} (hz : z ∈ U \ {x}) :
    0 < M + Real.log 4 + 1 + (∫ w, Real.log (chordal z w / chordal z x) ∂μ) ∧
    (∫ w, Real.log (chordal z w / chordal z x) ∂μ) ≤
      Real.log (1 + 2 * r / chordal z x) := by
  let D := chordal z x
  let F (w : S) := Real.log (chordal z w / D)
  let J (w : S) := max (Real.log (r / chordal z w)) 0
  have hD : 0 < D := chordal_pos_of_ne hz.2
  have hJ : Integrable J μ := (hm z).1
  have hupper : ∀ᵐ w ∂μ, F w ≤ Real.log (1 + 2 * r / D) := by
    filter_upwards [hs] with w hw
    have hzw : z ≠ w := fun h => hw.1 (h ▸ hz.1)
    have h := (chordal_triangle z x w).trans (add_le_add_right
      ((sphericalChordalBounds x w).2.2.trans hw.2) _)
    apply Real.log_le_log (div_pos (chordal_pos_of_ne hzw) hD)
    rw [← div_self hD.ne', ← add_div]
    exact div_le_div_of_nonneg_right h hD.le
  have hlower : ∀ᵐ w ∂μ, -(Real.log 4) - J w ≤ F w := by
    filter_upwards [hs] with w hw
    have hzw : z ≠ w := fun h => hw.1 (h ▸ hz.1)
    have hp := chordal_pos_of_ne hzw
    by_cases hsmall : D ≤ 4 * r
    · have hlog : Real.log (D / r) ≤ Real.log 4 := by
        apply Real.log_le_log (div_pos hD hr)
        exact (div_le_iff₀ hr).mpr hsmall
      have hid : F w = - Real.log (r / chordal z w) - Real.log (D / r) := by
        dsimp [F]
        rw [Real.log_div hp.ne' hD.ne', Real.log_div hr.ne' hp.ne',
          Real.log_div hD.ne' hr.ne']
        ring
      linarith [le_max_left (Real.log (r / chordal z w)) 0]
    · have htri := chordal_triangle z w x
      rw [chordal_comm w x] at htri
      have hw' := (sphericalChordalBounds x w).2.2.trans hw.2
      have hh : 1 / 4 ≤ chordal z w / D := by
        apply (le_div_iff₀ hD).mpr
        dsimp [D] at *
        linarith
      have hl := Real.log_le_log (by norm_num : 0 < (1 : ℝ) / 4) hh
      rw [Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub] at hl
      linarith [le_max_right (Real.log (r / chordal z w)) 0]
  have hmeas : Measurable F :=
    (((chordal_continuous.comp (continuous_const.prodMk continuous_id)).measurable).div
      measurable_const).log
  have hlowInt : Integrable (fun w => -Real.log 4 - J w) μ := (integrable_const _).sub hJ
  have hhiInt : Integrable (fun _ : S => Real.log (1 + 2 * r / D)) μ := integrable_const _
  have hF : Integrable F μ := by
    apply (hlowInt.norm.add hhiInt.norm).mono' hmeas.aestronglyMeasurable
    filter_upwards [hlower, hupper] with w hlo hhi
    simp only [Real.norm_eq_abs, Pi.add_apply]
    apply abs_le.mpr
    constructor
    · linarith [neg_abs_le (-Real.log 4 - J w), abs_nonneg (Real.log (1 + 2 * r / D))]
    · linarith [le_abs_self (Real.log (1 + 2 * r / D)), abs_nonneg (-Real.log 4 - J w)]
  have hlo := integral_mono_ae hlowInt hF hlower
  have hhi := integral_mono_ae hF hhiInt hupper
  rw [integral_sub (integrable_const _) hJ] at hlo
  simp only [integral_const, probReal_univ, one_smul] at hlo hhi
  exact ⟨by linarith [(hm z).2], hhi⟩

/-- On a plane domain, integrating a jointly continuous family of harmonic
functions against a finite measure on a compact set preserves harmonicity. -/
private theorem harmonic_integral_compact {U : Set ℂ} {E : Set S} {μ : Measure S}
    (hU : IsOpen U) (hE : IsCompact E) [IsFiniteMeasure μ]
    {F : ℂ → S → ℝ}
    (hF : ContinuousOn (Function.uncurry F) (U ×ˢ E))
    (hH : ∀ w ∈ E, HarmonicOn U (fun z => F z w)) :
    HarmonicOn U (fun z => ∫ w in E, F z w ∂μ) := by
  apply (HarmonicFoundation.harmonicOn_iff_harmonicOnNhd _ _ hU).mpr
  intro a ha
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU a ha
  let R := r / 2
  have hR : 0 < R := half_pos hr
  let T : ℂ → ℂ := fun z => a + z
  have hT : MapsTo T (closedBall 0 R) U := by
    intro z hz
    apply hsub
    have hz' : ‖z‖ ≤ R := by simpa using hz
    rw [mem_ball, show dist (T z) a = ‖z‖ by simp [T, dist_eq_norm]]
    exact hz'.trans_lt (half_lt_self hr)
  let f (z : ℂ) (w : S) := F (T z) w
  let ν := μ.restrict E
  let shift : ℂ × S → ℂ × S := fun p => (T p.1, p.2)
  have hshift : Continuous shift := by dsimp [shift, T]; fun_prop
  have hf : ContinuousOn (Function.uncurry f) (closedBall 0 R ×ˢ E) :=
    hF.comp hshift.continuousOn (fun p hp => ⟨hT hp.1, hp.2⟩)
  have hc (z : ℂ) (hz : z ∈ closedBall 0 R) : ContinuousOn (f z) E :=
    hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hw => ⟨hz, hw⟩)
  have hi (z : ℂ) (hz : z ∈ closedBall 0 R) : Integrable (f z) ν :=
    (hc z hz).integrableOn_compact hE
  have hwc (w : S) (hw : w ∈ E) : ContinuousOn (fun z => f z w) (closedBall 0 R) :=
    hf.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hz => ⟨hz, hw⟩)
  let g (z : ℂ) := ∫ w, f z w ∂ν
  have hg : ContinuousOn g (closedBall 0 R) := by
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R |>.prod hE).bddAbove_image
      hf.norm
    intro z hz
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => M)
    · filter_upwards [self_mem_nhdsWithin] with v hv
      exact (hi v hv).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with v hv
      exact (ae_restrict_iff' hE.measurableSet).mpr
        (Eventually.of_forall (fun w hw => hM ⟨(v, w), ⟨hv, hw⟩, rfl⟩))
    · exact integrable_const _
    · exact (ae_restrict_iff' hE.measurableSet).mpr
        (Eventually.of_forall (fun w hw => hwc w hw z hz))
  have hfh (w : S) (hw : w ∈ E) : HarmonicOn (ball 0 R) (fun z => f z w) :=
    HarmonicFoundation.harmonicOn_comp_holomorphic U (ball 0 R) _ T (hH w hw)
      ⟨isOpen_ball, fun _ _ => (differentiableAt_const a).add differentiableAt_id⟩
      (fun _ hz => hT (ball_subset_closedBall hz))
  have heq (z : ℂ) (hz : z ∈ ball 0 R) : PoissonHarmonic.poissonIntegral R g z = g z := by
    let k (t : ℝ) := PoissonHarmonic.kernel R z (circleMap 0 R t)
    have hs (t : ℝ) : circleMap (0 : ℂ) R t ∈ sphere 0 R :=
      circleMap_mem_sphere 0 hR.le t
    have hk : Continuous k := by
      dsimp [k, PoissonHarmonic.kernel]
      apply continuous_const.div (by fun_prop)
      intro t
      have hn : circleMap (0 : ℂ) R t ≠ z := fun he => by
        have h₁ := hs t
        rw [he, mem_sphere] at h₁
        exact (ne_of_lt (mem_ball.mp hz)) h₁
      exact pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hn))
    let P (t : ℝ) (w : S) := k t * f (circleMap 0 R t) w
    have hP : ContinuousOn (Function.uncurry P)
        (Icc (0 : ℝ) (2 * Real.pi) ×ˢ E) :=
      (hk.comp continuous_fst).continuousOn.mul
        (hf.comp ((continuous_circleMap 0 R).comp continuous_fst |>.prodMk continuous_snd).continuousOn
          (fun p hp => ⟨sphere_subset_closedBall (hs p.1), hp.2⟩))
    have hPos : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    have hIp : Integrable (Function.uncurry P)
        ((volume.restrict (uIoc 0 (2 * Real.pi))).prod ν) := by
      dsimp only [ν]
      rw [Measure.prod_restrict, uIoc_of_le hPos]
      exact (hP.integrableOn_compact (isCompact_Icc.prod hE)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Subset.rfl)
    have hswap := intervalIntegral_integral_swap hIp
    have hleft : PoissonHarmonic.poissonIntegral R g z =
        (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi, ∫ w, P t w ∂ν := by
      simp only [PoissonHarmonic.poissonIntegral, P, g, k, integral_const_mul]
    rw [hleft, hswap, ← integral_const_mul]
    apply integral_congr_ae
    exact (ae_restrict_iff' hE.measurableSet).mpr (Eventually.of_forall fun w hw =>
      DiskDirichlet.dirichlet_representation hR (hwc w hw) (hfh w hw) hz)
  have hpoisson := PoissonHarmonic.poissonIntegral_harmonic R g hR
    (hg.mono sphere_subset_closedBall)
  have htrans : HarmonicOn (ball a R)
      (fun z => PoissonHarmonic.poissonIntegral R g (z - a)) :=
    HarmonicFoundation.harmonicOn_comp_holomorphic (ball 0 R) (ball a R) _
      (fun z => z - a) hpoisson
      ⟨isOpen_ball, fun _ _ => differentiableAt_id.sub (differentiableAt_const a)⟩
      (fun z hz => by simpa [mem_ball, dist_eq_norm] using hz)
  have hlocal : (fun z => PoissonHarmonic.poissonIntegral R g (z - a)) =ᶠ[𝓝 a]
      (fun z => ∫ w in E, F z w ∂μ) := by
    filter_upwards [ball_mem_nhds a hR] with z hz
    simpa [g, f, T, add_comm a] using heq (z - a) (by simpa [mem_ball, dist_eq_norm] using hz)
  exact (harmonicAt_congr_nhds hlocal).mp
    ((HarmonicFoundation.harmonicOn_iff_harmonicOnNhd _ _ isOpen_ball).mp htrans a
      (mem_ball_self hR))

open private coordinate_inverse_continuous coordinate_exists
  from MathGenome.Internal.ComplexAnalysis.D12Complex.Ch07.SphereHolomorphic

private def chartLog (c : SphereCoordinate) (z : ℂ) (w : S) : ℝ :=
  Real.log (chordal ((sphereCoordinate c).symm z) w * weight z)

private theorem continuous_weight : Continuous weight := by
  unfold weight
  fun_prop

private theorem chartLog_continuousOn (c : SphereCoordinate) {U : Set S} :
    ContinuousOn (Function.uncurry (chartLog c)) (sphereChartRegion c U ×ˢ Uᶜ) := by
  apply ContinuousOn.log
  · exact ((chordal_continuous.comp
      (((coordinate_inverse_continuous c).comp continuous_fst).prodMk continuous_snd)).mul
        (continuous_weight.comp continuous_fst)).continuousOn
  · intro p hp
    have hne : (sphereCoordinate c).symm p.1 ≠ p.2 := by
      intro he
      have hU : (sphereCoordinate c).symm p.1 ∈ U := hp.1.2
      exact hp.2 (he ▸ hU)
    exact mul_ne_zero (chordal_pos_of_ne hne).ne' (weight_pos _).ne'

private theorem chartLog_in_chart {c : SphereCoordinate} {z a : ℂ} (hne : z ≠ a) :
    chartLog c z ((sphereCoordinate c).symm a) = Real.log ‖z - a‖ - Real.log (weight a) := by
  unfold chartLog
  have h :
      chordal ((sphereCoordinate c).symm z) ((sphereCoordinate c).symm a) =
        chordal (D12Complex.sphereFinite z) (D12Complex.sphereFinite a) := by
    cases c
    · rfl
    · change chordal (infinityParametrization z) (infinityParametrization a) = _
      rw [← SphericalDerivative.reciprocal_finite, ← SphericalDerivative.reciprocal_finite,
        reciprocal_chordal]
  rw [h]
  change Real.log ((‖z - a‖ / (weight z * weight a)) * weight z) = _
  rw [show (‖z - a‖ / (weight z * weight a)) * weight z = ‖z - a‖ / weight a by
    field_simp [(weight_pos z).ne', (weight_pos a).ne']]
  exact Real.log_div (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)) (weight_pos a).ne'

private theorem chartLog_omitted_point (c : SphereCoordinate) {w : S}
    (hw : w ∉ (sphereCoordinate c).source) (z : ℂ) : chartLog c z w = 0 := by
  cases c
  · have he : w = D12Complex.sphereInfty := by
      induction w using OnePoint.rec with
      | infty => rfl
      | coe v => exact (hw (by change (v : OnePoint ℂ) ≠ OnePoint.infty; simp)).elim
    subst w
    unfold chartLog
    change Real.log (chordal (D12Complex.sphereFinite z) D12Complex.sphereInfty * weight z) = 0
    change Real.log (1 / weight z * weight z) = 0
    rw [div_mul_cancel₀ _ (weight_pos z).ne', Real.log_one]
  · obtain ⟨q, rfl⟩ := reciprocal_bijective.2 w
    induction q using OnePoint.rec with
    | coe v =>
      exact (hw (by
        change reciprocal (D12Complex.sphereFinite v) ∈ _
        rw [SphericalDerivative.reciprocal_finite]
        exact (sphereCoordinate .reciprocal).map_target (mem_univ v))).elim
    | infty =>
      unfold chartLog
      change Real.log (chordal (infinityParametrization z) (reciprocal D12Complex.sphereInfty)
        * weight z) = 0
      rw [← SphericalDerivative.reciprocal_finite, reciprocal_chordal]
      change Real.log (1 / weight z * weight z) = 0
      rw [div_mul_cancel₀ _ (weight_pos z).ne', Real.log_one]

private theorem chartLog_harmonic (c : SphereCoordinate) {V : Set ℂ} (hV : IsOpen V)
    {w : S} (hVw : ∀ z ∈ V, (sphereCoordinate c).symm z ≠ w) :
    HarmonicOn V (fun z => chartLog c z w) := by
  apply (HarmonicFoundation.harmonicOn_iff_harmonicOnNhd _ _ hV).mpr
  intro z hz
  by_cases hw : w ∈ (sphereCoordinate c).source
  · let a := sphereCoordinate c w
    have hwa : (sphereCoordinate c).symm a = w := (sphereCoordinate c).left_inv hw
    have hza : z ≠ a := fun h => hVw z hz (h ▸ hwa)
    have he : (fun v => chartLog c v w) =ᶠ[𝓝 z]
        (fun v => Real.log ‖v - a‖ - Real.log (weight a)) := by
      filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds
        (show z ∈ ({a} : Set ℂ)ᶜ from hza)] with v hv
      rw [← hwa, chartLog_in_chart hv]
    exact (harmonicAt_congr_nhds he).mpr
      ((HarmonicRemovable.harmonicAt_log_norm a z hza).sub (harmonicAt_const _))
  · have he : (fun v => chartLog c v w) = fun _ => 0 :=
      funext (chartLog_omitted_point c hw)
    rw [he]
    exact harmonicAt_const _

private theorem chartLog_integral (c : SphereCoordinate) {U : Set S} (hU : IsOpen U)
    {μ : Measure S} [IsFiniteMeasure μ] (hμ : μ U = 0) :
    HarmonicOn (sphereChartRegion c U) (fun z => ∫ w, chartLog c z w ∂μ) := by
  have he : μ.restrict Uᶜ = μ := Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr (show μ (Uᶜ)ᶜ = 0 by rw [compl_compl]; exact hμ))
  have hset := Harmonic.chartRegionOpen U hU c
  have h := harmonic_integral_compact hset hU.isClosed_compl.isCompact
    (μ := μ) (chartLog_continuousOn c (U := U))
    (fun w hw => chartLog_harmonic c hset (fun _ hz e => hw (e ▸ hz.2)))
  simpa only [he] using h

theorem chordalLogRatio_harmonic : GreenBoundsSpec.chordalLogRatio_harmonic_type := by
  intro U μ x hU hx hprob hμ C
  let := hprob
  let B (z : S) := C + ∫ w, Real.log (chordal z w / chordal z x) ∂μ
  have ha : ∀ᵐ w ∂μ, w ∈ Uᶜ := mem_ae_iff.mpr (show μ (Uᶜ)ᶜ = 0 by rw [compl_compl]; exact hμ)
  have hmem (c : SphereCoordinate) (z : ℂ) (hz : z ∈ sphereChartRegion c (U \ {x})) :
      z ∈ sphereChartRegion c U := ⟨hz.1, hz.2.1⟩
  have hformula (c : SphereCoordinate) (z : ℂ) (hz : z ∈ sphereChartRegion c (U \ {x})) :
      B ((sphereCoordinate c).symm z) =
        C + (∫ w, chartLog c z w ∂μ) - chartLog c z x := by
    let p := (sphereCoordinate c).symm z
    have hp : p ∈ U \ {x} := hz.2
    have hi : Integrable (chartLog c z) μ := by
      have hc : ContinuousOn (chartLog c z) Uᶜ :=
        (chartLog_continuousOn c (U := U)).comp
          (continuous_const.prodMk continuous_id).continuousOn (fun w hw => ⟨hmem c z hz, hw⟩)
      have he : μ.restrict Uᶜ = μ := Measure.restrict_eq_self_of_ae_mem ha
      have hi : IntegrableOn (chartLog c z) Uᶜ μ :=
        hc.integrableOn_compact hU.isClosed_compl.isCompact
      rwa [IntegrableOn, he] at hi
    have he : (fun w => Real.log (chordal p w / chordal p x)) =ᵐ[μ]
        (fun w => chartLog c z w - chartLog c z x) := by
      filter_upwards [ha] with w hw
      have hpw : p ≠ w := fun h => hw (h ▸ hp.1)
      change Real.log (chordal p w / chordal p x) =
        Real.log (chordal p w * weight z) - Real.log (chordal p x * weight z)
      rw [Real.log_div (chordal_pos_of_ne hpw).ne' (chordal_pos_of_ne hp.2).ne',
        Real.log_mul (chordal_pos_of_ne hpw).ne' (weight_pos z).ne',
        Real.log_mul (chordal_pos_of_ne hp.2).ne' (weight_pos z).ne']
      ring
    change C + _ = _
    rw [integral_congr_ae he, integral_sub hi (integrable_const _)]
    simp only [integral_const, probReal_univ, one_smul]
    ring
  have hplus (c : SphereCoordinate) (k : ℝ) :
      HarmonicOn (sphereChartRegion c U) (fun z => k + ∫ w, chartLog c z w ∂μ) := by
    have ho := Harmonic.chartRegionOpen U hU c
    apply (HarmonicFoundation.harmonicOn_iff_harmonicOnNhd _ _ ho).mpr
    intro z hz
    exact (harmonicAt_const k).add ((HarmonicFoundation.harmonicOn_iff_harmonicOnNhd _ _ ho).mp
      (chartLog_integral c hU hμ) z hz)
  refine ⟨⟨hU.sdiff isClosed_singleton, fun c => ?_⟩, ?_⟩
  · let W := sphereChartRegion c (U \ {x})
    have hW := Harmonic.chartRegionOpen (U \ {x}) (hU.sdiff isClosed_singleton) c
    exact HarmonicRemovable.harmonicOn_congr
      (HarmonicRemovable.harmonicOn_sub
        (HarmonicRemovable.harmonicOn_mono (hplus c C) hW (fun z hz => hmem c z hz))
        (chartLog_harmonic c hW (w := x) (fun z hz => hz.2.2)))
      (fun z hz => (hformula c z hz).symm)
  · obtain ⟨c, hc⟩ := coordinate_exists x
    let a := sphereCoordinate c x
    have ha' : (sphereCoordinate c).symm a = x := (sphereCoordinate c).left_inv hc
    have haU : a ∈ sphereChartRegion c U := by
      refine ⟨(sphereCoordinate c).map_source hc, ?_⟩
      change (sphereCoordinate c).symm a ∈ U
      rwa [ha']
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (Harmonic.chartRegionOpen U hU c) a haU
    let H (z : ℂ) := (C + Real.log (weight a)) + ∫ w, chartLog c z w ∂μ
    refine ⟨c, hc, r, hr, hsub, H,
      HarmonicRemovable.harmonicOn_mono (hplus c _) isOpen_ball hsub, ?_⟩
    intro z hz
    have hzU : z ∈ sphereChartRegion c U := hsub hz.1
    have hne : (sphereCoordinate c).symm z ≠ x := by
      intro he
      apply hz.2
      exact ((sphereCoordinate c).right_inv hzU.1).symm.trans (congrArg (sphereCoordinate c) he)
    have hn := hformula c z ⟨hzU.1, hzU.2, hne⟩
    change H z = B ((sphereCoordinate c).symm z) + Real.log ‖z - a‖
    rw [hn, ← ha', chartLog_in_chart hz.2]
    dsimp [H]
    ring

theorem uniformlyThick_greenBounds : GreenBoundsSpec.uniformlyThick_greenBounds_type := by
  intro 𝒰 hthick
  obtain ⟨r₀, α, K, M, _, _, _, _, hM, hmass⟩ := uniformlyThick_nearestLogMoment hthick
  obtain ⟨σ, hσ, htriple⟩ := hthick.1
  obtain ⟨_, _, _, _, hUopen⟩ := hthick.2
  let C₀ := M + Real.log 4 + 1
  have hC₀ : 0 < C₀ := by dsimp [C₀]; linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
  have hkernel (U : Set S) (hU : U ∈ 𝒰) (x : S) (hx : x ∈ U) :
      let r := boundaryDistance U x
      0 < r ∧ r < Real.pi / 2 ∧ HasSphereGreen U x ∧
        (∀ z : S, z ≠ x →
          sphereGreen U x z ≤ C₀ + Real.log (1 + 2 * r / chordal z x)) ∧
        ∀ z : S, 0 < sphericalDist x z → sphericalDist x z < r →
          Real.log (Real.tan r / Real.tan (sphericalDist x z)) ≤ sphereGreen U x z := by
    let r := boundaryDistance U x
    let s := min r (r₀ / 2)
    have ho := (hUopen U hU).1
    have hhyper := hyperbolic_of_triple ho hσ (htriple U hU)
    obtain ⟨b, hb, d, hd, e, he, hbd, _, _⟩ := htriple U hU
    have hr : 0 < r := boundary_pos ho ⟨b, hb⟩ hx
    have hrs : r < Real.pi / 2 := boundary_lt_half_pi hb hd (by
      intro h
      subst d
      have hh : sphericalDist b b = 0 := by rw [← spherical_dist, dist_self]
      linarith)
    obtain ⟨a, ha, har, μ, hprob, hsupp, _, hm⟩ := hmass U hU x hx
    let := hprob
    have hμae : ∀ᵐ w ∂μ, w ∈ Uᶜ ∩ closure (sphericalDisk a s) := mem_ae_iff.mpr hsupp
    have hμU : μ U = 0 := measure_mono_null (show U ⊆ (Uᶜ ∩ closure (sphericalDisk a s))ᶜ from fun _ hw hh => hh.1 hw) hsupp
    have hμae' : ∀ᵐ w ∂μ, w ∈ Uᶜ ∧ sphericalDist x w ≤ 2 * r := by
      filter_upwards [hμae] with w hw
      refine ⟨hw.1, ?_⟩
      have hdisk : sphericalDisk a s = ball a s := by
        ext v
        simp [DiskSpec.sphericalDisk, Metric.mem_ball, sphericalSpace_dist, dist_comm v a]
      have hws := closure_ball_subset_closedBall (hdisk ▸ hw.2)
      rw [Metric.mem_closedBall, dist_comm w a, sphericalSpace_dist] at hws
      have htri := dist_triangle x a w
      rw [spherical_dist, spherical_dist, spherical_dist, har] at htri
      linarith [min_le_left r (r₀ / 2)]
    let B (z : S) := C₀ + ∫ w, Real.log (chordal z w / chordal z x) ∂μ
    have hBh := chordalLogRatio_harmonic ho hx hprob hμU C₀
    have hpos : IsSpherePositiveGreen U x B :=
      ⟨ho, hx, hBh.1, hBh.2, fun _ hz => (chordalLogRatio_bounds hr hμae' hm hz).1⟩
    obtain ⟨p, hp⟩ := hhyper.2 x hx
    have hxC := mem_connectedComponentIn hx
    have hBC := sphere_positive_restrict hpos hp.2.1.2.1 hxC (connectedComponentIn_subset U x)
    obtain ⟨g, hg, _⟩ := KernelSeries.green_eq_fiber_sum
      (isConnected_connectedComponentIn_iff.mpr hx) hxC hp.2.1
      (u := B) ⟨hBC.2.2.1, hBC.2.2.2.1, fun z hz => (hBC.2.2.2.2 z hz).le⟩
    have hcomp := (isConnected_connectedComponentIn_iff.mpr hx).2.connectedComponentIn hxC
    have hG : HasSphereGreen U x := ⟨ho, hx, hcomp ▸ g.2.2⟩
    refine ⟨hr, hrs, hG, ?_, ?_⟩
    · intro z hz
      by_cases hzC : z ∈ connectedComponentIn U x \ {x}
      · exact ((sphereGreen_isLeast hG).2 B hBC z hzC).trans
          (add_le_add_right (chordalLogRatio_bounds hr hμae' hm
            ⟨connectedComponentIn_subset U x hzC.1, hz⟩).2 _)
      · rw [sphereGreen_eq_zero hzC]
        have : 0 < chordal z x := chordal_pos_of_ne hz
        exact add_nonneg hC₀.le (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
    · intro z hz hzr
      obtain ⟨hD, hdisk⟩ := sphericalDiskGreen x r hr hrs
      have hsub : sphericalDisk x r ⊆ U := by
        intro y hy
        by_contra h
        exact (not_lt_of_ge (boundary_le_dist h)) hy
      have hxD : x ∈ sphericalDisk x r := by
        change sphericalDist x x < r
        simpa only [← spherical_dist, dist_self] using hr
      have hzD : z ∈ sphericalDisk x r \ {x} := ⟨hzr, by
        intro h
        rw [mem_singleton_iff.mp h, ← spherical_dist, dist_self] at hz
        exact (lt_irrefl 0) hz⟩
      have hmono := (sphereGreenMonotoneOfAmbient hD.1 hhyper hsub hxD hG).2 z
      rwa [hdisk z hzD] at hmono
  let C := Real.exp C₀ * (1 + Real.pi)
  refine ⟨C₀, 1 / 2, 1 / 2, C, hC₀, by norm_num, by norm_num, by dsimp [C]; positivity, ?_, ?_⟩
  · intro U hU x hx
    obtain ⟨hr, hrs, hG, hup, hlow⟩ := hkernel U hU x hx
    refine ⟨hG, hup, hlow, ?_⟩
    intro z hdz hnear
    let d := sphericalDist x z
    change 0 < d at hdz
    change d < 1 / 2 * boundaryDistance U x at hnear
    have hdr : d < boundaryDistance U x := by linarith
    have hdq : d < Real.pi / 4 := by
      change d < _ at hnear
      linarith
    have htan : Real.tan d ≤ 2 * d := by
      have hc := Real.cos_le_cos_of_nonneg_of_le_pi hdz.le
        (show Real.pi / 3 ≤ Real.pi by linarith [Real.pi_pos])
        (show d ≤ Real.pi / 3 by linarith [Real.pi_pos])
      rw [Real.cos_pi_div_three] at hc
      rw [Real.tan_eq_sin_div_cos, div_le_iff₀ (by linarith : 0 < Real.cos d)]
      exact (Real.sin_le hdz.le).trans (by nlinarith)
    have htpos := Real.tan_pos_of_pos_of_lt_pi_div_two hdz (hdr.trans hrs)
    constructor
    · apply le_trans _ (hlow z hdz hdr)
      apply Real.log_le_log (by positivity)
      calc
        (1 / 2) * boundaryDistance U x / d =
            boundaryDistance U x / (2 * d) := by ring
        _ ≤ boundaryDistance U x / Real.tan d :=
          div_le_div_of_nonneg_left hr.le htpos htan
        _ ≤ _ := div_le_div_of_nonneg_right (Real.le_tan hr.le hrs) htpos.le
    · have hne : z ≠ x := by
        intro h
        change 0 < sphericalDist x z at hdz
        rw [h, ← spherical_dist, dist_self] at hdz
        exact (lt_irrefl 0) hdz
      have hcd : 2 / Real.pi * d ≤ chordal z x := by
        rw [chordal_comm]
        exact (sphericalChordalBounds x z).2.1
      have hcp := chordal_pos_of_ne hne
      have hquot : 2 * boundaryDistance U x / chordal z x ≤
          Real.pi * boundaryDistance U x / d := by
        apply (div_le_div_iff₀ hcp hdz).mpr
        have h := mul_le_mul_of_nonneg_left hcd (mul_nonneg Real.pi_pos.le hr.le)
        convert h using 1
        field_simp
      have hsum : 1 + 2 * boundaryDistance U x / chordal z x ≤
          (1 + Real.pi) * boundaryDistance U x / d := by
        have h1 : 1 ≤ boundaryDistance U x / d := (one_le_div hdz).mpr hdr.le
        rw [add_mul, add_div, one_mul]
        exact add_le_add h1 hquot
      calc
        sphereGreen U x z ≤ C₀ + Real.log (1 + 2 * boundaryDistance U x / chordal z x) := hup z hne
        _ ≤ C₀ + Real.log ((1 + Real.pi) * boundaryDistance U x / d) :=
          add_le_add_right (Real.log_le_log (by positivity) hsum) _
        _ = Real.log (C * boundaryDistance U x / d) := by
          rw [show C * boundaryDistance U x / d =
            Real.exp C₀ * ((1 + Real.pi) * boundaryDistance U x / d) by dsimp [C]; ring,
            Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]
  · intro τ hτ
    refine ⟨C₀ + Real.log (1 + Real.pi / τ), add_pos_of_pos_of_nonneg hC₀
      (Real.log_nonneg (le_add_of_nonneg_right (by positivity))), ?_⟩
    intro U hU x hx z hz
    obtain ⟨hr, _, _, hup, _⟩ := hkernel U hU x hx
    have hne : z ≠ x := by
      intro he
      rw [he, ← spherical_dist, dist_self] at hz
      exact (not_le_of_gt (mul_pos hτ hr)) hz
    have hc := (mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 2 / Real.pi)).trans
      (sphericalChordalBounds x z).2.1
    rw [chordal_comm x z] at hc
    have hq : 2 * boundaryDistance U x / chordal z x ≤ Real.pi / τ := by
      apply (div_le_div_iff₀ (chordal_pos_of_ne hne) hτ).mpr
      have hh := mul_le_mul_of_nonneg_left hc Real.pi_pos.le
      convert hh using 1
      field_simp
    have hcp := chordal_pos_of_ne hne
    exact (hup z hne).trans (add_le_add_right
      (Real.log_le_log (by positivity) (add_le_add_right hq 1)) _)


end YeChenII
