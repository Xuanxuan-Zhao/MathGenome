import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MCapEnergy
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MImageLimits
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Area
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch11.ChordalMetric
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.MeanInequalities

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MImageLimits
noncomputable section

open Filter MeasureTheory Set Function Metric
open scoped ENNReal Topology
open Specs.YeChenExp Specs.YeChenExp.Base Specs.YeChenExp.MCapEnergy
open Specs.YeChenExp.MImages Specs.YeChenExp.MCap
open D12Complex

namespace YeChenExp

private theorem direction_continuous : Continuous direction :=
  Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)

private theorem norm_direction (θ : ℝ) : ‖direction θ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I θ

private theorem compact_arc {I : Set ℂ} (hI : IsClosedPositiveArc I) :
    IsCompact I := by
  obtain ⟨a, b, _, _, rfl⟩ := hI
  exact isCompact_Icc.image direction_continuous

private theorem arc_nonempty {I : Set ℂ} (hI : IsClosedPositiveArc I) :
    I.Nonempty := by
  obtain ⟨a, b, hab, _, rfl⟩ := hI
  exact ⟨_, mem_image_of_mem _ ⟨le_rfl, hab.le⟩⟩

theorem cap_has_radial_sector_conditional : cap_has_radial_sector_type := by
  intro ξ hξ s hs
  have hξn : ‖ξ‖ = 1 := by
    simpa [Specs.YeChenExp.Base.T, Metric.mem_sphere, dist_zero_right] using hξ
  let t := ξ.arg
  have ht : direction t = ξ := by
    simpa [direction, t, hξn] using Complex.norm_mul_exp_arg_mul_I ξ
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp
    (direction_continuous.continuousAt (x := t)) (s / 2) (by positivity)
  let ε := min (δ / 2) (Real.pi / 2)
  let d := min (s / 2) (1 / 2)
  have he : 0 < ε := lt_min (by positivity) (by positivity)
  have hd : 0 < d := lt_min (by positivity) (by norm_num)
  have hd₁ : d ≤ 1 / 2 := min_le_right ..
  have hds : d ≤ s / 2 := min_le_left ..
  have heδ : ε ≤ δ / 2 := min_le_left ..
  have heπ : ε ≤ Real.pi / 2 := min_le_right ..
  have hdirection (θ : ℝ) (hθ : θ ∈ Icc (t - ε) (t + ε)) :
      dist (direction θ) ξ < s / 2 := by
    rw [← ht]
    apply hnear
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  refine ⟨direction '' Icc (t - ε) (t + ε), 1 - d, ?_,
    ⟨t - ε, t + ε, by linarith, by linarith [Real.pi_pos], rfl⟩,
    by linarith, by linarith, ?_⟩
  · rintro _ ⟨θ, hθ, rfl⟩
    exact ⟨by simp [Specs.YeChenExp.Base.T, norm_direction],
      (hdirection θ hθ).trans (by linarith)⟩
  rintro _ ⟨θ, hθ, rfl⟩ ρ hρ
  have hρ₀ : 0 < ρ := by linarith [hρ.1]
  have hρ₁ := hρ.2
  have hθξ := hdirection θ hθ
  refine ⟨?_, ?_⟩
  · change dist ((ρ : ℂ) * direction θ) 0 < 1
    simpa [dist_zero_right, norm_mul, norm_direction, abs_of_pos hρ₀] using hρ₁
  · change dist ((ρ : ℂ) * direction θ) ξ < s
    calc
      _ ≤ dist ((ρ : ℂ) * direction θ) (direction θ) + dist (direction θ) ξ :=
        dist_triangle _ _ _
      _ = 1 - ρ + dist (direction θ) ξ := by
        rw [dist_eq_norm, ← sub_one_mul, norm_mul, norm_direction, mul_one]
        norm_cast
        rw [Real.norm_eq_abs, abs_of_neg (by linarith)]
        ring
      _ < s := by linarith [hρ.1]

private theorem finite_source_tendsto {c U r H i G}
    (hG : IsSourceImageLimit c U r H i (sphereFinite ∘ G)) {z : ℂ} (hz : z ∈ unitDisk) :
    Tendsto (fun n => sourceImage c r H n (i n) z) (Limits.freeFilter U) (𝓝 (G z)) := by
  obtain ⟨m, hm, hd, _, _⟩ := D12Complex.Chordal.chordal_metric
  apply (OnePoint.isOpenEmbedding_coe.isEmbedding.tendsto_nhds_iff).mpr
  change Tendsto (fun n => sphereFinite (sourceImage c r H n (i n) z))
    (Limits.freeFilter U) (𝓝 (sphereFinite (G z)))
  have hmetric : Tendsto (fun n => sphereFinite (sourceImage c r H n (i n) z))
      (Limits.freeFilter U) (@nhds _ m.toUniformSpace.toTopologicalSpace (sphereFinite (G z))) := by
    let : MetricSpace Base.Sphere := m
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hG.2 {z} isCompact_singleton (singleton_subset_iff.mpr hz) ε hε] with n hn
    rw [dist_comm, hd]
    exact hn z (mem_singleton z)
  exact Eq.mp (congrArg (fun τ : TopologicalSpace Base.Sphere =>
    Tendsto (fun n => sphereFinite (sourceImage c r H n (i n) z))
      (Limits.freeFilter U) (@nhds _ τ (sphereFinite (G z)))) hm) hmetric

theorem source_cap_lower_bound_conditional
    (limits : MImageLimits.source_image_limits_type) : source_cap_lower_bound_type := by
  intro c μ Γ U r m H G₀ hcap K hK hKD
  obtain ⟨a, ha, hbound⟩ := (limits c μ Γ U r m H hcap.1).2.2 K hK hKD
  refine ⟨a, ha, ?_⟩
  intro i G hi hG z hz
  let : NeBot (Limits.freeFilter U) := U.1.neBot
  apply ge_of_tendsto ((finite_source_tendsto hG (hKD hz)).norm)
  filter_upwards [hbound, hi] with n hn hin
  exact hn _ hin z hz

private theorem open_univalent_image {E : Set ℂ} {G : ℂ → ℂ}
    (hG : UnivalentOn E G) : IsOpen (G '' E) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hG.1.1 z hz
  have hb : IsDomain (Metric.ball z r) :=
    (isDomain_iff _).mpr ⟨Metric.isOpen_ball, isConnected_ball hr⟩
  have hO := UnivalentHolomorphicInverse.injective_holomorphic_image_open
    (Metric.ball z r) G hb ⟨Metric.isOpen_ball, fun w hw => hG.1.2 w (hball hw)⟩
    (hG.2.mono hball)
  exact mem_of_superset (hO.mem_nhds (mem_image_of_mem _ (Metric.mem_ball_self hr)))
    (image_mono hball)

private theorem countable_disjoint_images {ι : Type} {E : Set ℂ} {G : ι → ℂ → ℂ}
    (hE : E.Nonempty) (hG : ∀ i, UnivalentOn E (G i))
    (hdisj : Pairwise (fun i j => Disjoint (G i '' E) (G j '' E))) : Countable ι :=
  hdisj.countable_of_isOpen_disjoint (fun i => open_univalent_image (hG i))
    (fun _ => hE.image _)

private def logModulus (a : ℝ) (G : ℂ → ℂ) (z : ℂ) :=
  Real.log (a / ‖G z‖)

private def clamp (L x : ℝ) := min L (max 0 x)

private theorem clamp_bounds {L : ℝ} (hL : 0 ≤ L) (x : ℝ) :
    0 ≤ clamp L x ∧ clamp L x ≤ L :=
  ⟨le_min hL (le_max_left ..), min_le_left ..⟩

private theorem fderiv_clamp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {u : X → ℝ} {u' : X →L[ℝ] ℝ} {x : X} {L : ℝ} (hL : 0 < L)
    (hu : HasFDerivAt u u' x) :
    fderiv ℝ (clamp L ∘ u) x = if 0 < u x ∧ u x < L then u' else 0 := by
  split_ifs with h
  · have he : clamp L ∘ u =ᶠ[𝓝 x] u := by
      filter_upwards [(continuousAt_const (y := (0 : ℝ))).eventually_lt hu.continuousAt h.1,
        hu.continuousAt.eventually_lt (continuousAt_const (y := L)) h.2] with y hy hy'
      simp [clamp, max_eq_right hy.le, min_eq_right hy'.le]
    exact (hu.congr_of_eventuallyEq he).fderiv
  · push Not at h
    by_cases hpos : 0 < u x
    · have hx : clamp L (u x) = L := by
        simp [clamp, max_eq_right hpos.le, min_eq_left (h hpos)]
      apply IsLocalMax.fderiv_eq_zero
      exact Eventually.of_forall (fun y => by
        change clamp L (u y) ≤ clamp L (u x)
        rw [hx]
        exact (clamp_bounds hL.le _).2)
    · have hx : clamp L (u x) = 0 := by
        simp [clamp, max_eq_left (le_of_not_gt hpos), min_eq_right hL.le]
      apply IsLocalMin.fderiv_eq_zero
      exact Eventually.of_forall (fun y => by
        change clamp L (u x) ≤ clamp L (u y)
        rw [hx]
        exact (clamp_bounds hL.le _).1)

private theorem logModulus_hasFDerivAt {a : ℝ} {G : ℂ → ℂ} {z : ℂ}
    (ha : 0 < a) (hz : G z ≠ 0) (hG : DifferentiableAt ℂ G z) :
    ∃ B : ℂ →L[ℝ] ℝ, HasFDerivAt (logModulus a G) B z ∧
      ‖B‖ ≤ ‖deriv G z‖ / ‖G z‖ := by
  let D := (ContinuousLinearMap.id ℂ ℂ).smulRight (deriv G z)
  have hD : HasFDerivAt G D z := hG.hasDerivAt.hasFDerivAt
  let N := fderiv ℝ (fun w : ℂ => ‖w‖) (G z)
  have hn : DifferentiableAt ℝ (fun w : ℂ => ‖w‖) (G z) :=
    differentiableAt_id.norm ℝ hz
  have hr : 0 < ‖G z‖ := norm_pos_iff.mpr hz
  have hDn := (hn.hasFDerivAt.comp z (hD.restrictScalars ℝ)).log hr.ne'
  refine ⟨-((‖G z‖)⁻¹ • N.comp (D.restrictScalars ℝ)), ?_, ?_⟩
  · apply (hDn.const_sub (Real.log a)).congr_of_eventuallyEq
    filter_upwards [(hD.continuousAt.eventually_ne hz)] with w hw
    exact Real.log_div ha.ne' (norm_ne_zero_iff.mpr hw)
  · rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), div_eq_inv_mul]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hr.le)
    calc
      _ ≤ ‖N‖ * ‖D.restrictScalars ℝ‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖deriv G z‖ := by
        rw [show ‖N‖ = 1 from norm_fderiv_norm hn, one_mul, ContinuousLinearMap.norm_restrictScalars]
        simp [D, ContinuousLinearMap.norm_smulRight_apply]

private def annulusWeight (a L : ℝ) (w : ℂ) : ℝ≥0∞ :=
  {w : ℂ | ‖w‖ ∈ Ioo (a * Real.exp (-L)) a}.indicator
    (fun w => ENNReal.ofReal (‖w‖⁻¹ ^ 2)) w

private theorem weight_measurable (a L : ℝ) : Measurable (annulusWeight a L) :=
  ((measurable_norm.inv.pow_const _).ennreal_ofReal).indicator
    (measurableSet_Ioo.preimage measurable_norm)

private theorem log_active {a L b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (0 < Real.log (a / b) ∧ Real.log (a / b) < L) ↔
      b ∈ Ioo (a * Real.exp (-L)) a := by
  rw [← Real.exp_lt_exp, Real.exp_zero, ← Real.exp_lt_exp (y := L),
    Real.exp_log (div_pos ha hb), one_lt_div hb, div_lt_iff₀ hb]
  rw [show a * Real.exp (-L) = a / Real.exp L by rw [Real.exp_neg, div_eq_mul_inv],
    mem_Ioo, div_lt_iff₀ (Real.exp_pos L), mul_comm]
  exact and_comm

private theorem dirichletDensity_le {E : Set ℂ} {G : ℂ → ℂ} (hG : UnivalentOn E G)
    {a L : ℝ} (ha : 0 < a) (hL : 0 < L) {z : ℂ} (hz : z ∈ E) (h0 : G z ≠ 0) :
    dirichletDensity a L G z ≤ ENNReal.ofReal (‖deriv G z‖ ^ 2) * annulusWeight a L (G z) := by
  obtain ⟨B, hB, hnorm⟩ := logModulus_hasFDerivAt ha h0 (hG.1.2 z hz)
  unfold dirichletDensity
  change ENNReal.ofReal (‖fderiv ℝ (clamp L ∘ logModulus a G) z‖ ^ 2) ≤ _
  rw [fderiv_clamp hL hB]
  split_ifs with h
  · have hm := (log_active ha (norm_pos_iff.mpr h0)).mp h
    rw [annulusWeight, indicator_of_mem (show G z ∈ {w : ℂ | ‖w‖ ∈ Ioo (a * Real.exp (-L)) a} from hm), ← ENNReal.ofReal_mul (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    rw [← mul_pow, ← div_eq_mul_inv]
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm _
  · simp

private theorem integral_annulusWeight {a L : ℝ} (ha : 0 < a) (hL : 0 < L) :
    (∫⁻ w, annulusWeight a L w) = ENNReal.ofReal (2 * Real.pi * L) := by
  let b := a * Real.exp (-L)
  have hb : 0 < b := mul_pos ha (Real.exp_pos _)
  have hba : b < a := by
    dsimp [b]
    simpa using mul_lt_mul_of_pos_left (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hL)) ha
  let F (t : ℝ) : ℝ≥0∞ := (Ioo b a).indicator (fun t => ENNReal.ofReal t⁻¹) t
  have hF : Measurable F := measurable_inv.ennreal_ofReal.indicator measurableSet_Ioo
  rw [← Complex.lintegral_comp_polarCoord_symm, polarCoord_target]
  calc
    _ = ∫⁻ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, F p.1 := by
      apply setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      intro p hp
      have ht : 0 < p.1 := hp.1
      dsimp only
      rw [smul_eq_mul, annulusWeight]
      have hn : ‖Complex.polarCoord.symm p‖ = p.1 := by
        rw [Complex.norm_polarCoord_symm, abs_of_pos ht]
      by_cases h : p.1 ∈ Ioo b a
      · rw [indicator_of_mem (show Complex.polarCoord.symm p ∈
          {w : ℂ | ‖w‖ ∈ Ioo (a * Real.exp (-L)) a} by simpa only [mem_ofPred_eq, hn] using h), hn,
          show F p.1 = _ from indicator_of_mem h _, ← ENNReal.ofReal_mul ht.le]
        congr 1
        field_simp
      · rw [indicator_of_notMem (show Complex.polarCoord.symm p ∉
          {w : ℂ | ‖w‖ ∈ Ioo (a * Real.exp (-L)) a} by simpa only [mem_ofPred_eq, hn] using h), mul_zero,
          show F p.1 = _ from indicator_of_notMem h _]
    _ = (∫⁻ t in Ioo b a, ENNReal.ofReal t⁻¹) * ENNReal.ofReal (2 * Real.pi) := by
      change (∫⁻ p : ℝ × ℝ in Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi, F p.1
        ∂(volume : Measure ℝ).prod volume) = _
      rw [setLIntegral_prod (fun p : ℝ × ℝ => F p.1) (hF.comp measurable_fst).aemeasurable]
      simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
      rw [lintegral_mul_const'' _ hF.aemeasurable]
      rw [show Real.pi - -Real.pi = 2 * Real.pi by ring]
      congr 1
      dsimp only [F]
      rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_left.mpr (show Ioo b a ⊆ Ioi 0 from fun _ ht => hb.trans ht.1)]
    _ = _ := by
      have hInv : IntervalIntegrable (fun t : ℝ => t⁻¹) volume b a :=
        (continuousOn_inv₀.mono (fun t ht =>
          ne_of_gt (hb.trans_le ((uIcc_of_le hba.le ▸ ht).1)))).intervalIntegrable
      rw [restrict_Ioo_eq_restrict_Ioc, ← ofReal_integral_eq_lintegral_ofReal hInv.1,
        ← intervalIntegral.integral_of_le hba.le, integral_inv_of_pos hb ha]
      · dsimp [b]
        rw [Real.log_div ha.ne' (mul_pos ha (Real.exp_pos _)).ne', Real.log_mul ha.ne'
          (Real.exp_pos _).ne', Real.log_exp, show Real.log a - (Real.log a + -L) = L by ring,
          ← ENNReal.ofReal_mul hL.le, mul_comm]
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        exact inv_nonneg.mpr (hb.trans hx.1).le

private def modelEnergy (E : Set ℂ) (a L : ℝ) (G : ℂ → ℂ) (z : ℂ) : ℝ≥0∞ :=
  E.indicator (fun z => ENNReal.ofReal (‖deriv G z‖ ^ 2) * annulusWeight a L (G z)) z

private theorem modelEnergy_integral {ι : Type} [Countable ι] {E : Set ℂ}
    {G : ι → ℂ → ℂ} (hG : ∀ i, UnivalentOn E (G i))
    (hO : IsOpen E) (hdisj : Pairwise (fun i j => Disjoint (G i '' E) (G j '' E)))
    {a L : ℝ} (ha : 0 < a) (hL : 0 < L) :
    (∑' i, ∫⁻ z, modelEnergy E a L (G i) z) ≤ ENNReal.ofReal (2 * Real.pi * L) := by
  simp_rw [modelEnergy, lintegral_indicator hO.measurableSet,
    ← conformal_change E E _ (hG _).1 Subset.rfl hO.measurableSet.nullMeasurableSet (hG _).2]
  rw [← lintegral_iUnion (fun i => (open_univalent_image (hG i)).measurableSet) hdisj]
  exact (lintegral_mono_set (subset_univ _)).trans_eq (by simpa using integral_annulusWeight ha hL)

private theorem modelEnergy_measurable {E : Set ℂ} {G : ℂ → ℂ} (hG : UnivalentOn E G)
    (a L : ℝ) : Measurable (modelEnergy E a L G) := by
  classical
  have hO := hG.1.1
  have hd : DifferentiableOn ℂ G E := fun z hz => (hG.1.2 z hz).differentiableWithinAt
  have hdiff : ContDiffOn ℂ 1 G E := hd.contDiffOn hO
  have hD := hdiff.continuousOn_deriv_of_isOpen hO le_rfl
  have hmD : Measurable (E.piecewise (deriv G) (fun _ => 0)) :=
    hD.measurable_piecewise continuousOn_const hO.measurableSet
  have hmG : Measurable (E.piecewise G (fun _ => 0)) :=
    hdiff.continuousOn.measurable_piecewise continuousOn_const hO.measurableSet
  rw [show modelEnergy E a L G = E.indicator (fun z =>
    ENNReal.ofReal (‖E.piecewise (deriv G) (fun _ => 0) z‖ ^ 2) *
      annulusWeight a L (E.piecewise G (fun _ => 0) z)) by
    funext z
    by_cases hz : z ∈ E <;> simp [modelEnergy, hz]]
  exact ((hmD.norm.pow_const 2).ennreal_ofReal.mul ((weight_measurable a L).comp hmG)).indicator
    hO.measurableSet

private theorem arcAngles_measurable {I : Set ℂ} (hI : IsClosedPositiveArc I) :
    MeasurableSet (arcAngles I) :=
  measurableSet_Ioo.inter ((compact_arc hI).isClosed.measurableSet.preimage direction_continuous.measurable)

private theorem clamp_lipschitz (L : ℝ) : LipschitzWith 1 (clamp L) :=
  (LipschitzWith.id.const_max 0).const_min L

private theorem continuousOn_truncLog {E : Set ℂ} {G : ℂ → ℂ} (hG : UnivalentOn E G)
    (h0 : ∀ z ∈ E, G z ≠ 0) (a L : ℝ) (ha : 0 < a) :
    ContinuousOn (truncLog a L G) E := by
  have hGc : ContinuousOn G E := fun z hz => (hG.1.2 z hz).continuousAt.continuousWithinAt
  exact (clamp_lipschitz L).continuous.comp_continuousOn
    ((continuousOn_const.div hGc.norm (fun z hz => norm_ne_zero_iff.mpr (h0 z hz))).log
      (fun z hz => div_ne_zero ha.ne' (norm_ne_zero_iff.mpr (h0 z hz))))

private theorem radialSup_measurable {E I : Set ℂ} {ρ₀ a L : ℝ} {G : ℂ → ℂ}
    (hS : IsRadialSector E I ρ₀) (hG : UnivalentOn E G) (h0 : ∀ z ∈ E, G z ≠ 0)
    (ha : 0 < a) :
    AEMeasurable (radialSup a L ρ₀ G) (volume.restrict (arcAngles I)) := by
  apply (aemeasurable_restrict_iff_comap_subtype (arcAngles_measurable hS.1)).mpr
  apply Measurable.aemeasurable
  apply LowerSemicontinuous.measurable
  refine lowerSemicontinuous_iSup (fun ρ => Continuous.lowerSemicontinuous ?_)
  apply ENNReal.continuous_ofReal.comp
  refine Continuous.pow ((continuousOn_truncLog hG h0 a L ha).comp_continuous ?_ ?_) 2
  · exact (continuous_const.mul direction_continuous).comp continuous_subtype_val
  · exact fun θ => hS.2.2.2 _ θ.2.2 _ ρ.2

private theorem radial_deriv_sq_le {E : Set ℂ} {G : ℂ → ℂ}
    (hG : UnivalentOn E G) {a L t θ : ℝ} (ha : 0 < a) (hL : 0 < L)
    (hz : radialPoint t θ ∈ E) (h0 : G (radialPoint t θ) ≠ 0) :
    ‖deriv (fun u => truncLog a L G (radialPoint u θ)) t‖ₑ ^ 2 ≤
      modelEnergy E a L G (radialPoint t θ) := by
  let z := radialPoint t θ
  let D := (ContinuousLinearMap.id ℝ ℝ).smulRight (direction θ)
  have he : (fun u => radialPoint u θ) = (D : ℝ → ℂ) := by
    funext u
    simp [D, radialPoint, ContinuousLinearMap.smulRight_apply, Complex.real_smul]
  have hD : HasFDerivAt (fun u => radialPoint u θ) D t := he.symm ▸ D.hasFDerivAt
  obtain ⟨B, hB, hn⟩ := logModulus_hasFDerivAt ha h0 (hG.1.2 z hz)
  have hcomp := hB.comp t hD
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _) 2, norm_deriv_eq_norm_fderiv]
  change ENNReal.ofReal (‖fderiv ℝ (clamp L ∘ (logModulus a G ∘ fun u => radialPoint u θ)) t‖ ^ 2) ≤ _
  rw [fderiv_clamp hL hcomp]
  split_ifs with h
  · have hm := (log_active ha (norm_pos_iff.mpr h0)).mp h
    rw [modelEnergy, indicator_of_mem hz, annulusWeight,
      indicator_of_mem (show G z ∈ {w : ℂ | ‖w‖ ∈ Ioo (a * Real.exp (-L)) a} from hm),
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    rw [← mul_pow, ← div_eq_mul_inv]
    apply pow_le_pow_left₀ (norm_nonneg _) _ _
    calc
      _ ≤ ‖B‖ * ‖D‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖B‖ := by simp [D, ContinuousLinearMap.norm_smulRight_apply, norm_direction]
      _ ≤ _ := hn
  · simp

private theorem radial_absContinuous {E : Set ℂ} {a L s t θ : ℝ} {G : ℂ → ℂ}
    (hG : UnivalentOn E G) (h0 : ∀ z ∈ E, G z ≠ 0)
    (hst : s ≤ t) (hseg : MapsTo (fun u => radialPoint u θ) (Icc s t) E)
    (ha : 0 < a) :
    AbsolutelyContinuousOnInterval (fun u => truncLog a L G (radialPoint u θ)) s t := by
  apply (clamp_lipschitz L).comp_absolutelyContinuousOnInterval
  apply ContDiffOn.absolutelyContinuousOnInterval
  rw [uIcc_of_le hst]
  have hd : DifferentiableOn ℂ G E := fun z hz => (hG.1.2 z hz).differentiableWithinAt
  have hGc := (hd.contDiffOn hG.1.1 : ContDiffOn ℂ 1 G E).restrict_scalars ℝ
  have hgNorm : ContDiffOn ℝ 1 (fun z => ‖G z‖) E := hGc.norm ℝ h0
  have hgLog : ContDiffOn ℝ 1 (logModulus a G) E :=
    (contDiffOn_const.div hgNorm (fun z hz => norm_ne_zero_iff.mpr (h0 z hz))).log
      (fun z hz => div_ne_zero ha.ne' (norm_ne_zero_iff.mpr (h0 z hz)))
  apply hgLog.comp _ hseg
  let D := (ContinuousLinearMap.id ℝ ℝ).smulRight (direction θ)
  have he : (fun u => radialPoint u θ) = (D : ℝ → ℂ) := by
    funext u
    simp [D, radialPoint, ContinuousLinearMap.smulRight_apply, Complex.real_smul]
  rw [he]
  exact D.contDiff.contDiffOn

private theorem radial_cauchy_schwarz {s t : ℝ} {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ u in Ioc s t, f u) ^ 2 ≤
      (∫⁻ u in Ioc s t, f u ^ 2) * ENNReal.ofReal (t - s) := by
  have hp : Real.HolderConjugate 2 2 := by
    apply Real.holderConjugate_iff.mpr
    norm_num
  have hb := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioc s t))
    hp hf.aemeasurable (g := fun _ => 1) measurable_const.aemeasurable
  simp only [Pi.mul_apply, mul_one, lintegral_const, Measure.restrict_apply_univ,
    Real.volume_Ioc, ENNReal.rpow_two] at hb
  refine (pow_le_pow_left' hb 2).trans_eq ?_
  rw [mul_pow, ← ENNReal.rpow_mul_natCast, ← ENNReal.rpow_mul_natCast]
  norm_num

private theorem radialSup_le {E I : Set ℂ} {ρ₀ a L θ : ℝ} {G : ℂ → ℂ}
    (hS : IsRadialSector E I ρ₀) (hG : UnivalentOn E G) (h0 : ∀ z ∈ E, G z ≠ 0)
    (ha : 0 < a) (hL : 0 < L) (hθ : θ ∈ arcAngles I)
    (hbase : a ≤ ‖G (radialPoint ρ₀ θ)‖) :
    radialSup a L ρ₀ G θ ≤ ENNReal.ofReal (1 - ρ₀) *
      ∫⁻ t in Ico ρ₀ 1, modelEnergy E a L G (radialPoint t θ) := by
  unfold radialSup
  apply iSup_le
  intro ρ
  let v (t : ℝ) := truncLog a L G (radialPoint t θ)
  have hz (t : ℝ) (ht : t ∈ Ico ρ₀ 1) : radialPoint t θ ∈ E :=
    hS.2.2.2 _ hθ.2 _ ht
  have hρ := ρ.2
  have habs : AbsolutelyContinuousOnInterval v ρ₀ ρ :=
    radial_absContinuous hG h0 hρ.1 (fun t ht => hz t ⟨ht.1, ht.2.trans_lt hρ.2⟩) ha
  have hv0 : v ρ₀ = 0 := by
    have hpos : 0 < ‖G (radialPoint ρ₀ θ)‖ := ha.trans_le hbase
    have hlog := Real.log_nonpos (div_nonneg ha.le hpos.le) ((div_le_one hpos).mpr hbase)
    simp [v, truncLog, max_eq_left hlog, min_eq_right hL.le]
  have hvpos : 0 ≤ v ρ := (clamp_bounds hL.le _).1
  have hdisp : ENNReal.ofReal (v ρ) ≤ ∫⁻ t in Ioc ρ₀ (ρ : ℝ), ‖deriv v t‖ₑ := by
    rw [← Real.norm_of_nonneg hvpos, ← sub_zero (v ρ), ← hv0, ← habs.integral_deriv_eq_sub,
      intervalIntegral.integral_of_le hρ.1,
      ← ofReal_integral_norm_eq_lintegral_enorm habs.intervalIntegrable_deriv.1]
    exact ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)
  change ENNReal.ofReal (v ρ ^ 2) ≤ _
  rw [ENNReal.ofReal_pow hvpos]
  refine (pow_le_pow_left' hdisp 2).trans ((radial_cauchy_schwarz
    (measurable_deriv v).enorm).trans ?_)
  rw [mul_comm]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal (sub_le_sub_right hρ.2.le _)) ?_
  calc
      _ ≤ ∫⁻ t in Ioc ρ₀ (ρ : ℝ), modelEnergy E a L G (radialPoint t θ) := by
        apply setLIntegral_mono' measurableSet_Ioc
        intro t ht
        have ht' : t ∈ Ico ρ₀ 1 := ⟨ht.1.le, ht.2.trans_lt hρ.2⟩
        exact radial_deriv_sq_le hG ha hL (hz _ ht') (h0 _ (hz _ ht'))
      _ ≤ _ := lintegral_mono_set (show Ioc ρ₀ (ρ : ℝ) ⊆ Ico ρ₀ 1 from fun _ ht => ⟨ht.1.le, ht.2.trans_lt hρ.2⟩)

private theorem radialPoint_eq_polar (p : ℝ × ℝ) :
    radialPoint p.1 p.2 = Complex.polarCoord.symm p := by
  rw [radialPoint, direction, Complex.exp_mul_I, Complex.polarCoord_symm_apply, Complex.ofReal_cos, Complex.ofReal_sin]

private theorem radial_integral_le {E I : Set ℂ} {ρ₀ a L : ℝ} {G : ℂ → ℂ}
    (hS : IsRadialSector E I ρ₀) (hG : UnivalentOn E G) (h0 : ∀ z ∈ E, G z ≠ 0)
    (ha : 0 < a) (hL : 0 < L) (hbase : ∀ ξ ∈ I, a ≤ ‖G ((ρ₀ : ℂ) * ξ)‖) :
    (∫⁻ θ in arcAngles I, radialSup a L ρ₀ G θ) ≤
      ENNReal.ofReal ((1 - ρ₀) / ρ₀) * ∫⁻ z, modelEnergy E a L G z := by
  let H := modelEnergy E a L G
  let W (p : ℝ × ℝ) := ENNReal.ofReal p.1 * H (Complex.polarCoord.symm p)
  have hW : Measurable W := measurable_fst.ennreal_ofReal.mul
    ((modelEnergy_measurable hG a L).comp
      (by change Measurable (fun p : ℝ × ℝ => Complex.polarCoord.symm p)
          rw [show (fun p : ℝ × ℝ => Complex.polarCoord.symm p) =
          fun p => radialPoint p.1 p.2 from funext (fun p => (radialPoint_eq_polar p).symm)]
          exact ((Complex.continuous_ofReal.comp continuous_fst).mul
            (direction_continuous.comp continuous_snd)).measurable))
  let A := arcAngles I
  have hA := arcAngles_measurable hS.1
  have hρpos := hS.2.1
  have hρlt := hS.2.2.1
  calc
    _ ≤ ∫⁻ θ in A, ENNReal.ofReal ((1 - ρ₀) / ρ₀) *
          ∫⁻ t in Ico ρ₀ 1, W (t, θ) := by
      apply setLIntegral_mono' hA
      intro θ hθ
      refine (radialSup_le hS hG h0 ha hL hθ (hbase _ hθ.2)).trans ?_
      have hscale : ∀ t ∈ Ico ρ₀ (1 : ℝ), ENNReal.ofReal (1 - ρ₀) *
          H (radialPoint t θ) ≤ ENNReal.ofReal ((1 - ρ₀) / ρ₀) * W (t, θ) := by
        intro t ht
        dsimp [W]
        rw [← radialPoint_eq_polar (t, θ), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        apply mul_le_mul' _ le_rfl
        apply ENNReal.ofReal_le_ofReal
        calc
          1 - ρ₀ = (1 - ρ₀) / ρ₀ * ρ₀ := (div_mul_cancel₀ _ hρpos.ne').symm
          _ ≤ _ := mul_le_mul_of_nonneg_left ht.1 (by positivity)
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact setLIntegral_mono' measurableSet_Ico hscale
    _ = ENNReal.ofReal ((1 - ρ₀) / ρ₀) *
        ∫⁻ p in Ico ρ₀ 1 ×ˢ A, W p ∂(volume : Measure ℝ).prod volume := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        setLIntegral_prod_symm W hW.aemeasurable]
    _ ≤ _ := by
      apply mul_le_mul' le_rfl
      rw [← Complex.lintegral_comp_polarCoord_symm, polarCoord_target]
      exact lintegral_mono_set (prod_mono (show Ico ρ₀ (1 : ℝ) ⊆ Ioi 0 from fun _ ht => hρpos.trans_le ht.1) inter_subset_left)

theorem cap_family_energy_conditional : cap_family_energy_type := by
  intro ι E I ρ₀ a G hS ha hG h0 hbase hdisj
  obtain ⟨ξ, hξ⟩ := arc_nonempty hS.1
  have : Countable ι := countable_disjoint_images
    ⟨_, hS.2.2.2 ξ hξ ρ₀ ⟨le_rfl, hS.2.2.1⟩⟩ hG hdisj
  refine ⟨this, ?_⟩
  intro L hL
  have hO (i : ι) : IsOpen E := (hG i).1.1
  have hmeas i := radialSup_measurable hS (hG i) (h0 i) ha (L := L)
  refine ⟨hmeas, AEMeasurable.tsum hmeas, ?_, ?_⟩
  · by_cases hE : IsOpen E
    · apply le_trans _ (modelEnergy_integral hG hE hdisj ha hL)
      apply ENNReal.tsum_le_tsum
      intro i
      simp only [modelEnergy, lintegral_indicator hE.measurableSet]
      exact setLIntegral_mono' hE.measurableSet
        (fun z hz => dirichletDensity_le (hG i) ha hL hz (h0 i z hz))
    · have hi : IsEmpty ι := ⟨fun i => hE (hO i)⟩
      simp
  · rw [lintegral_tsum hmeas]
    have hr (i : ι) := radial_integral_le hS (hG i) (h0 i) ha hL (hbase i)
    apply le_trans (ENNReal.tsum_le_tsum hr)
    rw [ENNReal.tsum_mul_left]
    by_cases hE : IsOpen E
    · refine (mul_le_mul' le_rfl (modelEnergy_integral hG hE hdisj ha hL)).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by have := hS.2.1; have := hS.2.2.1; positivity)]
      congr 1
      unfold radialConstant
      ring
    · have hi : IsEmpty ι := ⟨fun i => hE (hO i)⟩
      simp

theorem cap_single_energy_conditional : cap_single_energy_type := by
  intro E I ρ₀ G hS hG h0
  have hmap : MapsTo (fun ξ : ℂ => (ρ₀ : ℂ) * ξ) I E :=
    fun ξ hξ => hS.2.2.2 ξ hξ _ ⟨le_rfl, hS.2.2.1⟩
  have hGc : ContinuousOn G E := fun z hz => (hG.1.2 z hz).continuousAt.continuousWithinAt
  have hc : ContinuousOn (fun ξ : ℂ => ‖G ((ρ₀ : ℂ) * ξ)‖) I :=
    (hGc.comp (continuous_const.mul continuous_id).continuousOn hmap).norm
  obtain ⟨ξ, hξ, hmin⟩ := (compact_arc hS.1).exists_isMinOn (arc_nonempty hS.1) hc
  let a := ‖G ((ρ₀ : ℂ) * ξ)‖
  have ha : 0 < a := norm_pos_iff.mpr (h0 _ (hmap hξ))
  have hb : ∀ ζ ∈ I, a ≤ ‖G ((ρ₀ : ℂ) * ζ)‖ := fun _ hz => hmin hz
  exact ⟨a, ha, hb, (cap_family_energy_conditional Unit E I ρ₀ a (fun _ => G)
    hS ha (fun _ => hG) (fun _ => h0) (fun _ => hb)
    (fun i j hij => (hij (Subsingleton.elim i j)).elim)).2⟩

private theorem sourceLag_representatives (c : ℂ) (U : Limits.FreeUltrafilter)
    (r : ℕ → ℝ) (H : SourceDiskData) :
    ∃ (i : NonconstantLags c U r H → ℕ → ℕ) (G : NonconstantLags c U r H → ℂ → ℂ),
      ∀ t, Germ.ofFun (i t) = t.val ∧ IsNonconstantEffectiveSourceImageLimit c U r H (i t) (G t) := by
  classical
  have hr (t : NonconstantLags c U r H) :
    ∃ i : ℕ → ℕ, ∃ G : ℂ → ℂ, Germ.ofFun i = t.val ∧
      IsNonconstantEffectiveSourceImageLimit c U r H i G := t.2
  choose i G h using hr
  exact ⟨i, G, h⟩

private theorem representatives_pairwise {c U r H E}
    {i : NonconstantLags c U r H → ℕ → ℕ} {G : NonconstantLags c U r H → ℂ → ℂ}
    (hr : ∀ t, Germ.ofFun (i t) = t.val ∧ IsNonconstantEffectiveSourceImageLimit c U r H (i t) (G t))
    (hdisj : ∀ i j G J, IsNonconstantEffectiveSourceImageLimit c U r H i G →
      IsNonconstantEffectiveSourceImageLimit c U r H j J →
      ¬ (i =ᶠ[Limits.freeFilter U] j) → Disjoint (G '' E) (J '' E)) :
    Pairwise (fun t u => Disjoint (G t '' E) (G u '' E)) := by
  intro t u htu
  apply hdisj _ _ _ _ (hr t).2 (hr u).2
  intro he
  exact htu (Subtype.ext ((hr t).1.symm.trans (he.germ_eq.trans (hr u).1)))

theorem source_cap_energy_conditional (limits : MImageLimits.source_image_limits_type) :
    source_cap_energy_type := by
  intro c μ Γ U r m H G₀ hcap
  obtain ⟨ξ₀, hξ₀, s₀, hs₀, _, hG₀, huni₀, hdisj₀⟩ := hcap.2.2
  obtain ⟨I₀, ρ₁, _, hS₀⟩ := cap_has_radial_sector_conditional ξ₀ hξ₀ s₀ hs₀
  obtain ⟨ζ, hζ⟩ := arc_nonempty hS₀.1
  let E₀ := unitDisk ∩ disk ξ₀ s₀
  let z := (ρ₁ : ℂ) * ζ
  have hz : z ∈ E₀ := hS₀.2.2.2 ζ hζ ρ₁ ⟨le_rfl, hS₀.2.2.1⟩
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨⟨1, zero_lt_one, Eventually.of_forall (fun n => by simp [Exp.b])⟩, ?_,
      hcap.2.1.2.1, ?_⟩
    · exact hcap.1.2.2.2.1.mono (fun _ hn => hn.1)
    · have hw : ∃ w ∈ E₀, w ≠ z := by
        by_contra! h
        have hEq : E₀ = {z} := eq_singleton_iff_unique_mem.mpr ⟨hz, h⟩
        exact not_isOpen_singleton z (hEq ▸ hG₀.1.1)
      obtain ⟨w, hw, hn⟩ := hw
      exact ⟨z, hz.1, w, hw.1, fun he => hn (hG₀.2 hw hz he.symm)⟩
  · obtain ⟨i, G, hr⟩ := sourceLag_representatives c U r H
    exact countable_disjoint_images ⟨z, hz⟩
      (fun t => huni₀ _ _ (hr t).2) (representatives_pairwise hr hdisj₀)
  · intro ξ hξ s hs hs₁ E huni hdisj I ρ₀ hS
    let K := (fun ζ : ℂ => (ρ₀ : ℂ) * ζ) '' I
    have hK : IsCompact K := (compact_arc hS.1).image (continuous_const.mul continuous_id)
    have hKD : K ⊆ unitDisk := by
      rintro _ ⟨ζ, hζ, rfl⟩
      exact (hS.2.2.2 ζ hζ ρ₀ ⟨le_rfl, hS.2.2.1⟩).1
    obtain ⟨a, ha, hbase⟩ := source_cap_lower_bound_conditional limits c μ Γ U r m H G₀
      hcap K hK hKD
    refine ⟨a, ha, fun i G hr => ?_⟩
    have hb t ζ (hζ : ζ ∈ I) : a ≤ ‖G t ((ρ₀ : ℂ) * ζ)‖ :=
      hbase (i t) (G t) (hr t).2.2.1 (hr t).2.2.2.1 _ (mem_image_of_mem _ hζ)
    have hn (t : NonconstantLags c U r H) z (hz : z ∈ E) : G t z ≠ 0 := by
      obtain ⟨b, hb, hbound⟩ := source_cap_lower_bound_conditional limits c μ Γ U r m H G₀
        hcap {z} isCompact_singleton (singleton_subset_iff.mpr hz.1)
      exact norm_pos_iff.mp (hb.trans_le (hbound (i t) (G t) (hr t).2.2.1
        (hr t).2.2.2.1 z (mem_singleton z)))
    exact ⟨hb, (cap_family_energy_conditional _ E I ρ₀ a G hS ha
      (fun t => huni _ _ (hr t).2) hn hb (representatives_pairwise hr hdisj)).2⟩

end YeChenExp

theorem _root_.«YeChenExp».«cap_family_energy» : _root_.«Specs».«YeChenExp».«MCapEnergy».«cap_family_energy_type» :=
  @_root_.«YeChenExp».«cap_family_energy_conditional»
theorem _root_.«YeChenExp».«cap_has_radial_sector» : _root_.«Specs».«YeChenExp».«MCapEnergy».«cap_has_radial_sector_type» :=
  @_root_.«YeChenExp».«cap_has_radial_sector_conditional»
theorem _root_.«YeChenExp».«cap_single_energy» : _root_.«Specs».«YeChenExp».«MCapEnergy».«cap_single_energy_type» :=
  @_root_.«YeChenExp».«cap_single_energy_conditional»
theorem _root_.«YeChenExp».«source_cap_energy» : _root_.«Specs».«YeChenExp».«MCapEnergy».«source_cap_energy_type» :=
  @_root_.«YeChenExp».«source_cap_energy_conditional» (@_root_.«YeChenExp».«source_image_limits»)
theorem _root_.«YeChenExp».«source_cap_lower_bound» : _root_.«Specs».«YeChenExp».«MCapEnergy».«source_cap_lower_bound_type» :=
  @_root_.«YeChenExp».«source_cap_lower_bound_conditional» (@_root_.«YeChenExp».«source_image_limits»)
