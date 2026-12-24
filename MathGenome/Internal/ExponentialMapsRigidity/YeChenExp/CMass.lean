import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CMass
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CWeightedDef
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Green
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Hyperbolic
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Area
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section

open Set MeasureTheory D12Complex
open scoped ENNReal
open Specs.YeChenExp.CMass

namespace YeChenExp

open private plane_cover_of_pair from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MetricLaws
open private unitDisk_hyperbolic disk_distance_zero_value density_disk from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Hyperbolic
open private ball_simplyConnected ball_proper from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Green

abbrev greenWeightedMass : greenWeightedMass_type := Specs.YeChenExp.CMass.greenWeightedMass

private theorem exp_neg_mem_unit {h : ℝ} (hh : 0 < h) :
    Real.exp (-h) ∈ Ioo (0 : ℝ) 1 :=
  ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hh)⟩

private theorem ell_formula {h : ℝ} (hh : 0 < h) :
    ell h = Real.log ((1 + Real.exp (-h)) / (1 - Real.exp (-h))) := by
  have he := exp_neg_mem_unit hh
  unfold ell Specs.YeChenExp.CWeightedDef.ell
  congr 1
  rw [Real.cosh_eq, Real.sinh_eq]
  have hprod : Real.exp (-(h / 2)) = Real.exp (h / 2) * Real.exp (-h) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hprod]
  have H : Real.exp (h / 2) ≠ 0 := (Real.exp_pos _).ne'
  have K : 1 - Real.exp (-h) ≠ 0 := sub_ne_zero.mpr he.2.ne'
  have L : Real.exp (h / 2) - Real.exp (h / 2) * Real.exp (-h) ≠ 0 := by
    rw [← mul_one_sub]
    exact mul_ne_zero H K
  field_simp

private theorem ell_artanh {h : ℝ} (hh : 0 < h) :
    ell h = 2 * Real.artanh (Real.exp (-h)) := by
  rw [ell_formula hh, Real.artanh_eq_half_log]
  · ring
  · exact ⟨by linarith [(exp_neg_mem_unit hh).1], (exp_neg_mem_unit hh).2.le⟩

theorem ell_strictAnti : ell_strictAnti_type := by
  intro a ha b hb hab
  have A := exp_neg_mem_unit ha
  have B := exp_neg_mem_unit hb
  change ell b < ell a
  rw [ell_artanh ha, ell_artanh hb]
  gcongr
  exact Real.strictMonoOn_artanh ⟨by linarith [B.1], B.2⟩
    ⟨by linarith [A.1], A.2⟩ (Real.exp_lt_exp.mpr (by linarith))

private theorem ell_positive {h : ℝ} (hh : 0 < h) : 0 < ell h := by
  have hr := exp_neg_mem_unit hh
  rw [ell_formula hh]
  exact Real.log_pos ((one_lt_div (sub_pos.mpr hr.2)).mpr (by linarith [hr.1]))

theorem ell_involutive : ell_involutive_type := by
  refine ⟨fun h hh => ell_positive hh, fun h hh => ?_⟩
  have hr := exp_neg_mem_unit hh
  have hp : 0 < (1 + Real.exp (-h)) / (1 - Real.exp (-h)) :=
    div_pos (by linarith [hr.1]) (sub_pos.mpr hr.2)
  have he : Real.exp (-ell h) = (1 - Real.exp (-h)) / (1 + Real.exp (-h)) := by
    rw [ell_formula hh, Real.exp_neg, Real.exp_log hp, inv_div]
  change ell (ell h) = h
  rw [ell_formula (ell_positive hh), he]
  apply Eq.trans (congrArg Real.log (a₂ := Real.exp h) ?_) (Real.log_exp h)
  have h₁ : 1 + Real.exp (-h) ≠ 0 := by linarith [hr.1]
  have h₂ : 1 - (1 - Real.exp (-h)) / (1 + Real.exp (-h)) ≠ 0 := by
    intro hz
    have hh' := (div_eq_iff h₁).mp (sub_eq_zero.mp hz).symm
    linarith [hr.1]
  have hp' : Real.exp (-h) * Real.exp h = 1 := by rw [← Real.exp_add]; simp
  field_simp
  linear_combination -2 * hp'

private theorem hyperbolic_of_proper_simplyConnected {U : Set ℂ} (ho : IsOpen U)
    (hs : IsSimplyConnected U) (hp : U ≠ univ) {x : ℂ} (hx : x ∈ U) :
    IsHyperbolicComponent U x := by
  obtain ⟨_, hab, h0, _⟩ := normalized_riemann_pair (isRiemannComponent_of_domain ho hs hp hx)
  exact ⟨ho, _, plane_cover_of_pair hab, h0⟩

theorem hyperbolicDistance_eq_ell_green : hyperbolicDistance_eq_ell_green_type := by
  intro U x z ho hs hp hx hz hne
  have hcomp := hs.isPathConnected.isConnected.2.connectedComponentIn hx
  have hR := isRiemannComponent_of_domain ho hs hp hx
  obtain ⟨_, hab, h0, _⟩ := normalized_riemann_pair hR
  let f := (normalizedRiemannPair U x).1
  let g := (normalizedRiemannPair U x).2
  change BiholomorphicPair unitDisk (connectedComponentIn U x) f g at hab
  change f 0 = x at h0
  have hz' : z ∈ connectedComponentIn U x := by rwa [hcomp]
  have hg : g z ∈ unitDisk := hab.2.2.2.1 hz'
  have hGreen := planeGreen_eq_riemann hR hab h0 hz' hne
  rw [hcomp] at hab
  have hzero : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self zero_lt_one
  have hg0 : g x = 0 := h0 ▸ hab.2.2.2.2.1 hzero
  have hgz : g z ≠ 0 := fun heq => hne (by
    rw [← hab.2.2.2.2.2 hz, heq, h0])
  have hd1 := hyperbolicDistance_contract hab.1 hab.2.2.1 unitDisk_hyperbolic
    (fun _ => hyperbolic_of_proper_simplyConnected ho hs hp) (x := 0) (y := g z)
  have hd2 := hyperbolicDistance_contract hab.2.1 hab.2.2.2.1
    (fun _ => hyperbolic_of_proper_simplyConnected ho hs hp) unitDisk_hyperbolic (x := x) (y := z)
  rw [h0, hab.2.2.2.2.2 hz] at hd1
  rw [hg0] at hd2
  change hyperbolicDistance U x z = ENNReal.ofReal (ell (planeGreen U x z))
  have hd : hyperbolicDistance U x z = hyperbolicDistance unitDisk 0 (g z) :=
    le_antisymm hd1 hd2
  rw [hd, disk_distance_zero_value hg]
  have hn := norm_pos_iff.mpr hgz
  have hlt : ‖g z‖ < 1 := by simpa [unitDisk, Specs.YeChenExp.Base.unitDisk,
    Specs.YeChenExp.Base.disk] using hg
  change planeGreen U x z = _ at hGreen
  rw [hGreen, ell_artanh (neg_pos.mpr (Real.log_neg hn hlt)), neg_neg, Real.exp_log hn]

private theorem weightedArea_compl (U : Set ℂ) (x : ℂ) (p : ℝ) (ho : IsOpen U) :
    greenWeightedArea U x p Uᶜ = 0 := by
  rw [greenWeightedArea_apply U x p Uᶜ ho]
  have he : Uᶜ ∩ (U \ {x}) = ∅ := by
    ext z
    simp
    tauto
  simp [he]

private theorem weightedArea_aemeasurable {V : Set ℂ} {f : ℂ → ℂ}
    (hVo : IsOpen V) (hcont : ContinuousOn f V) (y : ℂ) (p : ℝ) :
    AEMeasurable f (greenWeightedArea V y p) := by
  classical
  have hm : Measurable (V.piecewise f (fun _ => 0)) :=
    hcont.measurable_piecewise continuousOn_const hVo.measurableSet
  apply hm.aemeasurable.congr
  filter_upwards [ae_iff.mpr (weightedArea_compl V y p hVo)] with z hz
  exact piecewise_eq_of_mem V f (fun _ => 0) hz

theorem greenWeightedArea_map : greenWeightedArea_map_type := by
  intro V U y f p hVo hVs hVp hUo hUs hUp hy hf
  obtain ⟨g, h⟩ := hf
  have hmaps := h.2.2.1
  have hinj := h.2.2.2.2.1.injOn
  have hcont : ContinuousOn f V := fun z hz => (h.1.2 z hz).continuousAt.continuousWithinAt
  classical
  let f₀ := V.piecewise f (fun _ => 0)
  have hm : Measurable f₀ :=
    hcont.measurable_piecewise continuousOn_const hVo.measurableSet
  ext s hs
  rw [Measure.map_apply_of_aemeasurable (weightedArea_aemeasurable hVo hcont y p) hs,
    greenWeightedArea_apply V y p _ hVo, greenWeightedArea_apply U (f y) p _ hUo]
  let S := f ⁻¹' s ∩ (V \ {y})
  have hS : S ⊆ V := fun _ hz => hz.2.1
  have hSm : MeasurableSet S := by
    have he : S = f₀ ⁻¹' s ∩ (V \ {y}) := by
      ext z
      by_cases hz : z ∈ V <;> simp [S, f₀, hz]
    rw [he]
    exact (hm hs).inter (hVo.measurableSet.diff (measurableSet_singleton _))
  have him : f '' S = s ∩ (U \ {f y}) := by
    ext w
    refine ⟨?_, ?_⟩
    · rintro ⟨z, ⟨hzs, hzV, hzy⟩, rfl⟩
      exact ⟨hzs, hmaps hzV, fun hz => hzy (hinj hzV hy hz)⟩
    · rintro ⟨hws, hwU, hwy⟩
      have hg := h.2.2.2.2.2 hwU
      refine ⟨g w, ⟨?_, h.2.2.2.1 hwU, ?_⟩, hg⟩
      · change f (g w) ∈ s
        rwa [hg]
      · intro he
        exact hwy (by rw [← hg, mem_singleton_iff.mp he]; exact mem_singleton _)
  change (∫⁻ z in S, _ ∂planeArea) = _
  rw [← him, conformal_change V S f h.1 hS hSm.nullMeasurableSet (hinj.mono hS)]
  apply setLIntegral_congr_fun hSm
  intro z hz
  have hzV := hS hz
  have hV {a : ℂ} (ha : a ∈ V) := isRiemannComponent_of_domain hVo hVs hVp ha
  have hU {a : ℂ} (ha : a ∈ U) := isRiemannComponent_of_domain hUo hUs hUp ha
  have hvc (a : ℂ) (ha : a ∈ V) := hVs.isPathConnected.isConnected.2.connectedComponentIn ha
  have huc (a : ℂ) (ha : a ∈ U) := hUs.isPathConnected.isConnected.2.connectedComponentIn ha
  have hf' (a : ℂ) (ha : a ∈ V) :
      IsBiholomorphism (connectedComponentIn V a) (connectedComponentIn U (f a)) f := by
    rw [hvc a ha, huc _ (hmaps ha)]
    exact ⟨g, h⟩
  have hzc : z ∈ connectedComponentIn V y := by rwa [hvc y hy]
  have hG : planeGreen U (f y) (f z) = planeGreen V y z :=
    planeGreen_biholomorphic (hV hy) (hU (hmaps hy)) (hf' y hy) hzc
  have hR := conformalRadius_covariance (hV hzV) (hU (hmaps hzV)) (hf' z hzV)
  have hρ : hyperbolicDensity V z = ‖deriv f z‖ * hyperbolicDensity U (f z) := by
    change Specs.YeChenExp.Geometry.hyperbolicDensity V z =
      ‖deriv f z‖ * Specs.YeChenExp.Geometry.hyperbolicDensity U (f z)
    have hv := conformalRadius_pos (hV hzV)
    have hu := conformalRadius_pos (hU (hmaps hzV))
    have hn : ‖deriv f z‖ ≠ 0 := by
      intro he
      rw [he, zero_mul] at hR
      linarith
    rw [(coveringRadius_eq_conformalRadius (hV hzV)).2,
      (coveringRadius_eq_conformalRadius (hU (hmaps hzV))).2, hR]
    field_simp
  change ENNReal.ofReal (planeGreen V y z ^ p * hyperbolicDensity V z ^ 2) =
    ENNReal.ofReal (‖deriv f z‖ ^ 2) * ENNReal.ofReal
      (planeGreen U (f y) (f z) ^ p * hyperbolicDensity U (f z) ^ 2)
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  rw [hG, hρ]
  congr 1
  ring

private def radialWeight (p r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((-Real.log r) ^ p * (2 / (1 - r ^ 2)) ^ 2)

private theorem radial_disk_integral (p : ℝ) :
    greenWeightedArea unitDisk 0 p unitDisk =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ r in Ioo (0 : ℝ) 1,
        ENNReal.ofReal r * radialWeight p r := by
  have ho : IsOpen unitDisk := Metric.isOpen_ball
  let S := unitDisk \ ({0} : Set ℂ)
  have hS : MeasurableSet S := ho.measurableSet.diff (measurableSet_singleton 0)
  have hm (z : ℂ) : z ∈ S ↔ ‖z‖ ∈ Ioo (0 : ℝ) 1 := by
    simp [S, unitDisk, Specs.YeChenExp.Base.unitDisk, Specs.YeChenExp.Base.disk,
      norm_pos_iff, and_comm]
  rw [greenWeightedArea_apply unitDisk 0 p unitDisk ho, inter_eq_right.mpr sdiff_subset]
  change (∫⁻ z in S, ENNReal.ofReal (planeGreen unitDisk 0 z ^ p *
    hyperbolicDensity unitDisk z ^ 2)) = _
  calc
    _ = ∫⁻ z in S, radialWeight p ‖z‖ := by
      apply setLIntegral_congr_fun hS
      intro z hz
      have hG : planeGreen unitDisk 0 z = -Real.log ‖z‖ := by
        simpa using planeGreen_unitDisk (Metric.mem_ball_self zero_lt_one : (0 : ℂ) ∈ unitDisk)
          hz.1
      simp [radialWeight, hG, density_disk hz.1]
    _ = ∫⁻ t in Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal t.1 * radialWeight p t.1 := by
      rw [← lintegral_indicator hS, ← Complex.lintegral_comp_polarCoord_symm]
      let T := Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi
      have hmT : MeasurableSet T := measurableSet_Ioo.prod measurableSet_Ioo
      have hsub : T ⊆ polarCoord.target := fun _ ht => ⟨ht.1.1, ht.2⟩
      rw [← Measure.restrict_restrict_of_subset hsub, ← lintegral_indicator hmT]
      apply setLIntegral_congr_fun (polarCoord.open_target.measurableSet)
      intro t ht
      have ht' : t ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := ht
      have ht₀ : 0 < t.1 := ht'.1
      have hn : ‖Complex.polarCoord.symm t‖ = t.1 := by
        rw [Complex.norm_polarCoord_symm, abs_of_pos ht₀]
      have he : Complex.polarCoord.symm t ∈ S ↔ t ∈ T := by
        rw [hm, hn]
        exact ⟨fun h => ⟨h, ht'.2⟩, fun h => h.1⟩
      change ENNReal.ofReal t.1 • S.indicator (fun z => radialWeight p ‖z‖)
        (Complex.polarCoord.symm t) =
        T.indicator (fun x => ENNReal.ofReal x.1 * radialWeight p x.1) t
      by_cases htT : t ∈ T
      · rw [indicator_of_mem htT, indicator_of_mem (he.mpr htT)]
        rw [smul_eq_mul, hn]
      · rw [indicator_of_notMem htT, indicator_of_notMem (fun h => htT (he.mp h)), smul_zero]
    _ = _ := by
      have hmeas : Measurable (fun r : ℝ => ENNReal.ofReal r * radialWeight p r) := by
        unfold radialWeight
        fun_prop
      rw [Measure.volume_eq_prod, setLIntegral_prod (fun t : ℝ × ℝ =>
        ENNReal.ofReal t.1 * radialWeight p t.1) (by exact (hmeas.comp measurable_fst).aemeasurable)]
      simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
      rw [lintegral_mul_const _ hmeas, mul_comm]
      congr 2
      ring

private theorem radial_height_integral (p : ℝ) :
    (∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal r * radialWeight p r) =
      ∫⁻ h in Ioi (0 : ℝ), ENNReal.ofReal (h ^ p / Real.sinh h ^ 2) := by
  let f := fun h : ℝ => Real.exp (-h)
  have hImage : f '' Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := by
    ext r
    constructor
    · rintro ⟨h, hh, rfl⟩
      exact exp_neg_mem_unit hh
    · intro hr
      refine ⟨-Real.log r, neg_pos.mpr (Real.log_neg hr.1 hr.2), ?_⟩
      simp [f, Real.exp_log hr.1]
  have hd (x : ℝ) : HasDerivAt f (-f x) x := by
    simpa [f] using ((hasDerivAt_id x).neg.exp)
  have hi : InjOn f (Ioi 0) := fun a _ b _ h => by
    have := Real.exp_injective h
    linarith
  rw [← hImage, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (fun x _ => (hd x).hasDerivWithinAt) hi]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro h hh
  have hr := exp_neg_mem_unit hh
  have hs : Real.sinh h = (1 - f h ^ 2) / (2 * f h) := by
    rw [Real.sinh_eq]
    have H : Real.exp h = (f h)⁻¹ := by simp [f, Real.exp_neg]
    rw [H]
    change ((f h)⁻¹ - f h) / 2 = _
    have E : f h ≠ 0 := hr.1.ne'
    field_simp
  have H : 1 - f h ^ 2 ≠ 0 := by
    have A : 0 < f h := hr.1
    have B : f h < 1 := hr.2
    nlinarith
  simp only [abs_neg, abs_of_pos (show 0 < f h from hr.1), radialWeight]
  have hlog : -Real.log (f h) = h := by simp [f]
  rw [hlog, ← ENNReal.ofReal_mul hr.1.le, ← ENNReal.ofReal_mul hr.1.le, hs]
  congr 1
  field_simp
  ring

theorem greenWeightedArea_mass : greenWeightedArea_mass_type := by
  intro U x p ho hs hp hx
  have hcp := hs.isPathConnected.isConnected.2.connectedComponentIn hx
  obtain ⟨_, h, h0, _⟩ := normalized_riemann_pair (isRiemannComponent_of_domain ho hs hp hx)
  rw [hcp] at h
  have hd : IsOpen unitDisk := Metric.isOpen_ball
  have hz : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self zero_lt_one
  have hm := greenWeightedArea_map (F := (normalizedRiemannPair U x).1) (y := 0) p hd
    (ball_simplyConnected 0 zero_lt_one) (ball_proper 0 1) ho hs hp hz ⟨_, h⟩
  have hcont : ContinuousOn (normalizedRiemannPair U x).1 unitDisk :=
    fun z hz' => (h.1.2 z hz').continuousAt.continuousWithinAt
  have he := congrArg (fun m : Measure ℂ => m U) hm
  rw [Measure.map_apply_of_aemeasurable (weightedArea_aemeasurable hd hcont 0 p)
    ho.measurableSet, h0] at he
  rw [← he, greenWeightedArea_apply unitDisk 0 p _ hd]
  have hset : (normalizedRiemannPair U x).1 ⁻¹' U ∩ (unitDisk \ {0}) =
      unitDisk ∩ (unitDisk \ {0}) := by
    ext z
    exact ⟨fun hz' => ⟨hz'.2.1, hz'.2⟩, fun hz' => ⟨h.2.2.1 hz'.1, hz'.2⟩⟩
  rw [hset, ← greenWeightedArea_apply unitDisk 0 p unitDisk hd, radial_disk_integral,
    radial_height_integral]
  rfl

private def heightWeight (p h : ℝ) : ℝ := h ^ p / Real.sinh h ^ 2

private theorem measurable_heightWeight (p : ℝ) : Measurable (heightWeight p) := by
  unfold heightWeight
  fun_prop

private theorem heightWeight_nonneg (p : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    0 ≤ heightWeight p h := div_nonneg (Real.rpow_nonneg hh _) (sq_nonneg _)

private theorem sinh_le_cosh_one_mul {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) :
    Real.sinh h ≤ Real.cosh 1 * h := by
  obtain ⟨c, hc, he⟩ := exists_deriv_eq_slope Real.sinh hh Real.continuous_sinh.continuousOn
    (fun x _ => (Real.differentiableAt_sinh (x := x)).differentiableWithinAt)
  rw [Real.deriv_sinh, Real.sinh_zero, sub_zero, sub_zero, eq_div_iff hh.ne'] at he
  have hc' : Real.cosh c ≤ Real.cosh 1 := by
    apply Real.cosh_le_cosh.mpr
    rw [abs_of_pos hc.1, abs_one]
    exact hc.2.le.trans h1
  rw [← he]
  gcongr

private theorem heightWeight_bounds (p : ℝ) {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) :
    h ^ (p - 2) ≤ Real.cosh 1 ^ 2 * heightWeight p h ∧ heightWeight p h ≤ h ^ (p - 2) := by
  have hS := Real.sinh_pos_iff.mpr hh
  rw [Real.rpow_sub hh, Real.rpow_two]
  unfold heightWeight
  constructor
  · have hSq : Real.sinh h ^ 2 ≤ Real.cosh 1 ^ 2 * h ^ 2 := by
      rw [← mul_pow]
      gcongr
      exact sinh_le_cosh_one_mul hh h1
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ (sq_pos_of_pos hh) (sq_pos_of_pos hS)).mpr
    calc
      h ^ p * Real.sinh h ^ 2 ≤ h ^ p * (Real.cosh 1 ^ 2 * h ^ 2) :=
        mul_le_mul_of_nonneg_left hSq (Real.rpow_nonneg hh.le _)
      _ = _ := by ring
  · exact div_le_div_of_nonneg_left (Real.rpow_nonneg hh.le _) (sq_pos_of_pos hh)
      (by gcongr; exact Real.self_le_sinh_iff.mpr hh.le)

private theorem heightWeight_integrable_near_zero (p : ℝ) :
    IntegrableOn (heightWeight p) (Ioo 0 1) ↔ 1 < p := by
  rw [← show IntegrableOn (fun h : ℝ => h ^ (p - 2)) (Ioo 0 1) ↔ 1 < p by
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
    constructor <;> intro h <;> linarith]
  constructor
  · intro H
    refine (H.const_mul (Real.cosh 1 ^ 2)).mono'
      (by fun_prop) ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht.1.le _)]
    exact (heightWeight_bounds p ht.1 ht.2.le).1
  · intro H
    refine H.mono' (measurable_heightWeight p).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (heightWeight_nonneg p ht.1.le)]
    exact (heightWeight_bounds p ht.1 ht.2.le).2

private theorem heightWeight_integrable_tail (p : ℝ) :
    IntegrableOn (heightWeight p) (Ioi 1) := by
  let q := max p 0
  have hq : 0 ≤ q := le_max_right _ _
  have H := Real.GammaIntegral_convergent (s := q + 1) (by linarith)
  rw [add_sub_cancel_right] at H
  have HT := H.mono_set (Ioi_subset_Ioi (show (0 : ℝ) ≤ 1 by norm_num))
  refine (HT.const_mul 16).mono' (measurable_heightWeight p).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
  have ht' : 1 < t := ht
  have ht₀ : 0 < t := by linarith
  have E : 2 < Real.exp t := Real.exp_one_gt_two.trans (Real.exp_lt_exp.mpr ht')
  have N : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have L : Real.exp t / 4 ≤ Real.sinh t := by
    rw [Real.sinh_eq]
    linarith
  have LS : (Real.exp t / 4) ^ 2 ≤ Real.sinh t ^ 2 := by
    gcongr
  rw [Real.norm_eq_abs, abs_of_nonneg (heightWeight_nonneg p ht₀.le)]
  calc
    heightWeight p t ≤ t ^ p / (Real.exp t / 4) ^ 2 :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg ht₀.le _) (by positivity) LS
    _ = 16 * (Real.exp (-t) ^ 2 * t ^ p) := by
      rw [Real.exp_neg]
      field_simp [Real.exp_ne_zero]
      ring
    _ ≤ 16 * (Real.exp (-t) * t ^ q) := by
      gcongr
      · nlinarith [Real.exp_pos (-t)]
      · exact ht'.le
      · exact le_max_left _ _

theorem greenWeightedMass_lt_top : greenWeightedMass_lt_top_type := by
  intro p
  change ENNReal.ofReal (2 * Real.pi) *
    (∫⁻ h in Ioi (0 : ℝ), ENNReal.ofReal (heightWeight p h)) < ⊤ ↔ 1 < p
  have hc : ENNReal.ofReal (2 * Real.pi) ≠ 0 := by positivity
  have hn : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioi 0)] heightWeight p := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    exact heightWeight_nonneg p (mem_Ioi.mp ht).le
  rw [ENNReal.mul_lt_top_iff]
  simp only [ENNReal.ofReal_lt_top, hc, true_and, false_or]
  rw [or_iff_left_of_imp (fun h => h ▸ ENNReal.zero_lt_top), lt_top_iff_ne_top,
    lintegral_ofReal_ne_top_iff_integrable
      (measurable_heightWeight p).aestronglyMeasurable hn]
  change IntegrableOn (heightWeight p) (Ioi 0) ↔ _
  rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num), integrableOn_union,
    integrableOn_Ioc_iff_integrableOn_Ioo, heightWeight_integrable_near_zero,
    and_iff_left (heightWeight_integrable_tail p)]

theorem greenWeightedMass_log_divergence : greenWeightedMass_log_divergence_type := by
  let c := (Real.cosh 1 ^ 2)⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  have hsc : 0 < Real.cosh 1 ^ 2 := by positivity
  refine ⟨c, 1, hc, zero_lt_one, fun ε hε hε1 => ?_⟩
  have hInv (t : ℝ) (ht : t ∈ Ioo ε 1) :
      c * t⁻¹ ≤ heightWeight 1 t ∧ heightWeight 1 t ≤ t⁻¹ := by
    have ht₀ := hε.trans ht.1
    have H := heightWeight_bounds 1 ht₀ ht.2.le
    rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one] at H
    exact ⟨(inv_mul_le_iff₀ hsc).mpr H.1, H.2⟩
  have hL : (∫⁻ t in Ioo ε 1, ENNReal.ofReal t⁻¹) = ENNReal.ofReal (-Real.log ε) := by
    have H : IntervalIntegrable (fun t : ℝ => t⁻¹) volume ε 1 :=
      (continuousOn_id.inv₀ (fun t ht => (hε.trans_le ((mem_Icc.mp
        ((uIcc_of_le hε1.le) ▸ ht)).1)).ne')).intervalIntegrable
    have Hi := H.1.mono_set Ioo_subset_Ioc_self
    have Hn : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioo ε 1)] (fun t : ℝ => t⁻¹) := by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with t ht
      exact inv_nonneg.mpr (hε.trans ht.1).le
    rw [← ofReal_integral_eq_lintegral_ofReal Hi Hn, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hε1.le, integral_inv_of_pos hε zero_lt_one]
    simp
  simp only [heightWeight, Real.rpow_one] at hInv
  rw [one_mul, ENNReal.ofReal_mul hc.le, ← hL, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  constructor
  · apply setLIntegral_mono' measurableSet_Ioo
    intro t ht
    rw [← ENNReal.ofReal_mul hc.le]
    exact ENNReal.ofReal_le_ofReal (hInv t ht).1
  · exact setLIntegral_mono' measurableSet_Ioo fun t ht =>
      ENNReal.ofReal_le_ofReal (hInv t ht).2

end YeChenExp
