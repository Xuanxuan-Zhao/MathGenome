import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.D01_01
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.HardyNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.MeanInequalitiesPow

noncomputable section
open MeasureTheory Filter
open scoped Topology Real
namespace FourVolumeAnalysis.AN04.Hardy
open HardySpec (Disk disk extend)
local notation "Torus" => HardySpec.Circle

local notation "Radii" => Set.Ioo (0 : ℝ) 1
local instance : Nonempty Radii := ⟨⟨_, radius_mem 0⟩⟩
local instance : Nonempty Disk := ⟨⟨0, Metric.mem_ball_self one_pos⟩⟩
local instance : IsProbabilityMeasure dm := by
  unfold dm HardySpec.dm
  infer_instance
local instance : dm.IsOpenPosMeasure := by
  unfold dm HardySpec.dm
  infer_instance

variable {p r : ℝ} {f g : Disk → ℂ}

private lemma ext_zero : extend 0 = 0 := by
  funext z
  simp [HardySpec.extend, ExpandedFA.PartIV.HardyDiskSpec.zeroExtend]

private lemma ext_add : extend (f + g) = extend f + extend g := by
  funext z
  simp only [HardySpec.extend, ExpandedFA.PartIV.HardyDiskSpec.zeroExtend, Pi.add_apply]
  split <;> simp

private lemma ext_smul (c : ℂ) : extend (c • f) = c • extend f := by
  funext z
  simp only [HardySpec.extend, ExpandedFA.PartIV.HardyDiskSpec.zeroExtend, Pi.smul_apply]
  split <;> simp

private lemma holo_zero : holomorphic 0 := by
  change DifferentiableOn ℂ (extend 0) disk
  rw [ext_zero]
  exact differentiableOn_const _

private lemma holo_add (hf : holomorphic f) (hg : holomorphic g) : holomorphic (f + g) := by
  unfold holomorphic HardySpec.holomorphic at *
  rw [ext_add]
  exact hf.add hg

private lemma holo_smul (hf : holomorphic f) (c : ℂ) : holomorphic (c • f) := by
  unfold holomorphic HardySpec.holomorphic at *
  rw [ext_smul]
  exact hf.const_smul c

theorem radial_continuous (hf : holomorphic f) (hr : r ∈ Radii) :
    Continuous (radial f r) := by
  change DifferentiableOn ℂ (extend f) disk at hf
  apply hf.continuousOn.comp_continuous (continuous_const.mul (fourier 1).continuous)
  intro t
  change (r : ℂ) * fourier 1 t ∈ Metric.ball (0 : ℂ) 1
  simpa [Metric.mem_ball, dist_zero_right, norm_mul, abs_of_pos hr.1, fourier_one] using hr.2

theorem radial_memLp (hf : holomorphic f) (hr : r ∈ Radii) (q : ENNReal) :
    MemLp (radial f r) q dm :=
  (radial_continuous hf hr).memLp_of_hasCompactSupport (.of_compactSpace _)

private lemma int_pow {u : Torus → ℂ} (hp : 0 < p) (hu : MemLp u (ENNReal.ofReal p) dm) :
    Integrable (fun t => ‖u t‖ ^ p) dm := by
  simpa [ENNReal.toReal_ofReal hp.le] using
    hu.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top

theorem Mp_eq_lpNorm (hp : 0 < p) (hf : holomorphic f) (hr : r ∈ Radii) :
    Mp p f r = lpNorm (radial f r) (ENNReal.ofReal p) dm := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top (radial_continuous hf hr).aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le, ← one_div]
  rfl

private lemma mp_nn (p : ℝ) (f : Disk → ℂ) (r : ℝ) : 0 ≤ Mp p f r :=
  Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) _

private lemma bounded (hf : f ∈ Hp p) :
    BddAbove (Set.range fun r : Radii => Mp p f r) := by
  obtain ⟨C,hC⟩ := hf.2.2
  exact ⟨C, by rintro _ ⟨r,rfl⟩; exact hC r r.property⟩

theorem Mp_le_hpNorm (hf : f ∈ Hp p) (hr : r ∈ Radii) : Mp p f r ≤ hpNorm p f :=
  le_ciSup (bounded hf) (⟨r,hr⟩ : Radii)

private lemma hp_nn (hf : f ∈ Hp p) : 0 ≤ hpNorm p f :=
  (mp_nn _ _ _).trans (Mp_le_hpNorm hf (radius_mem 0))

private lemma scale_sup {ι : Type} [Nonempty ι] {u : ι → ℝ}
    (h : BddAbove (Set.range u)) (c : ℂ) :
    (⨆ i, ‖c‖ * u i) = ‖c‖ * ⨆ i, u i := by
  by_cases hc : c = 0
  · simp [hc]
  exact ((OrderIso.mulLeft₀ ‖c‖ (norm_pos_iff.mpr hc)).map_ciSup h).symm


private lemma zero_hp (hp : 0 < p) : (0 : Disk → ℂ) ∈ Hp p ∧ hpNorm p 0 = 0 := by
  have h (r : ℝ) (hr : r ∈ Radii) : Mp p 0 r = 0 := by
    have hz : radial 0 r = 0 := by
      funext t
      change extend 0 _ = _
      rw [ext_zero]
      rfl
    rw [Mp_eq_lpNorm hp holo_zero hr, hz, lpNorm_zero]
  refine ⟨⟨hp, holo_zero, 0, fun r hr => (h r hr).le⟩, ?_⟩
  change (⨆ r : Radii, Mp p 0 r) = 0
  exact (iSup_congr fun r : Radii => h r r.property).trans ciSup_const

private lemma hp_scale (hf : f ∈ Hp p) (c : ℂ) :
    c • f ∈ Hp p ∧ hpNorm p (c • f) = ‖c‖ * hpNorm p f := by
  have hc := holo_smul hf.2.1 c
  have h (r : ℝ) (hr : r ∈ Radii) : Mp p (c • f) r = ‖c‖ * Mp p f r := by
    have he : radial (c • f) r = c • radial f r := by
      funext t
      change extend (c • f) _ = _
      rw [ext_smul]
      rfl
    rw [Mp_eq_lpNorm hf.1 hc hr, Mp_eq_lpNorm hf.1 hf.2.1 hr, he, lpNorm_const_smul]
    rfl
  refine ⟨⟨hf.1,hc, ‖c‖ * hpNorm p f, fun r hr => ?_⟩, ?_⟩
  · change Mp p (c • f) r ≤ _
    rw [h r hr]
    exact mul_le_mul_of_nonneg_left (Mp_le_hpNorm hf hr) (norm_nonneg c)
  · exact (iSup_congr fun r : Radii => h r r.property).trans (scale_sup (bounded hf) c)

private lemma hp_definite (hf : f ∈ Hp p) (hz : hpNorm p f = 0) : f = 0 := by
  have hall (r : ℝ) (hr : r ∈ Radii) : radial f r = 0 := by
    have h := le_antisymm ((Mp_le_hpNorm hf hr).trans hz.le) (mp_nn _ _ _)
    rw [Mp_eq_lpNorm hf.1 hf.2.1 hr, lpNorm_eq_zero (radial_memLp hf.2.1 hr _)
      (ENNReal.ofReal_pos.mpr hf.1).ne'] at h
    exact Measure.eq_of_ae_eq h (radial_continuous hf.2.1 hr) continuous_const
  have hzero : extend f 0 = 0 := by
    have hc : ContinuousAt (extend f) 0 :=
      (show DifferentiableOn ℂ (extend f) disk from hf.2.1).continuousOn.continuousAt
        (Metric.ball_mem_nhds _ one_pos)
    have ht : Tendsto (fun r : ℝ => (r : ℂ) * η 0) (𝓝[>] 0) (𝓝 0) := by
      simpa using (Complex.continuous_ofReal.continuousWithinAt
        (x := 0) (s := Set.Ioi 0)).tendsto.mul_const (η 0)
    apply tendsto_nhds_unique (hc.tendsto.comp ht)
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with r hr
    exact (congrFun (hall r hr) 0).symm
  funext z
  suffices he : extend f z.val = 0 by
    simpa [HardySpec.extend, ExpandedFA.PartIV.HardyDiskSpec.zeroExtend, z.property] using he
  by_cases h : z.val = 0
  · rw [h, hzero]
  have hr : ‖z.val‖ ∈ Radii :=
    ⟨norm_pos_iff.mpr h, by simpa [disk, ExpandedFA.PartIV.HardyDiskSpec.disk,
      Metric.mem_ball] using z.property⟩
  have ht := congrFun (hall _ hr) (↑(Complex.arg z.val) : Torus)
  change extend f ((‖z.val‖ : ℂ) * fourier 1 (↑(Complex.arg z.val) : Torus)) = 0 at ht
  rw [fourier_coe_apply, show 2 * (π : ℂ) * Complex.I * ↑(1 : ℤ) * ↑(Complex.arg z.val) /
      ↑(2 * π : ℝ) = ↑(Complex.arg z.val) * Complex.I by
        push_cast
        field_simp, Complex.norm_mul_exp_arg_mul_I] at ht
  exact ht


private lemma hp_add_bound (hp : 0 < p) (hf : holomorphic f) (hg : holomorphic g)
    {B : ℝ} (h : ∀ r ∈ Radii, Mp p (f + g) r ≤ B) :
    f + g ∈ Hp p ∧ hpNorm p (f + g) ≤ B :=
  ⟨⟨hp, holo_add hf hg, B, h⟩, ciSup_le fun r : Radii => h r r.property⟩

private lemma rad_add (f g : Disk → ℂ) (r : ℝ) :
    radial (f + g) r = radial f r + radial g r := by
  funext t
  change extend (f + g) _ = _
  rw [ext_add]
  rfl

private lemma hp_triangle (hf : f ∈ Hp p) (hg : g ∈ Hp p) (hp : 1 ≤ p) :
    f + g ∈ Hp p ∧ hpNorm p (f + g) ≤ hpNorm p f + hpNorm p g := by
  apply hp_add_bound hf.1 hf.2.1 hg.2.1
  intro r hr
  refine le_trans ?_ (add_le_add (Mp_le_hpNorm hf hr) (Mp_le_hpNorm hg hr))
  rw [Mp_eq_lpNorm hf.1 (holo_add hf.2.1 hg.2.1) hr,
    Mp_eq_lpNorm hf.1 hf.2.1 hr, Mp_eq_lpNorm hf.1 hg.2.1 hr, rad_add]
  exact lpNorm_add_le (radial_memLp hf.2.1 hr _) (ENNReal.one_le_ofReal.mpr hp)

private lemma pow_triangle (hf : f ∈ Hp p) (hg : g ∈ Hp p) (hp : p < 1)
    (hr : r ∈ Radii) :
    Mp p (f + g) r ^ p ≤ Mp p f r ^ p + Mp p g r ^ p := by
  rw [Mp_rpow hf.1, Mp_rpow hf.1, Mp_rpow hf.1]
  change (∫ t, ‖radial (f + g) r t‖ ^ p ∂dm) ≤
    (∫ t, ‖radial f r t‖ ^ p ∂dm) + ∫ t, ‖radial g r t‖ ^ p ∂dm
  have h₁ := int_pow hf.1 (radial_memLp hf.2.1 hr _)
  have h₂ := int_pow hf.1 (radial_memLp hg.2.1 hr _)
  rw [← integral_add h₁ h₂]
  apply integral_mono (int_pow hf.1 (radial_memLp (holo_add hf.2.1 hg.2.1) hr _)) (h₁.add h₂)
  intro t
  rw [rad_add, Pi.add_apply]
  exact (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) hf.1.le).trans
    (Real.rpow_add_le_add_rpow (norm_nonneg _) (norm_nonneg _) hf.1.le hp.le)

private lemma two_bound {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 1 ≤ q) :
    (a + b) ^ q ≤ 2 ^ (q - 1) * (a ^ q + b ^ q) := by
  exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow ⟨a,ha⟩ ⟨b,hb⟩ hq

private lemma hp_quasi (hf : f ∈ Hp p) (hg : g ∈ Hp p) (hp : p < 1) :
    f + g ∈ Hp p ∧ hpNorm p (f + g) ^ p ≤ hpNorm p f ^ p + hpNorm p g ^ p ∧
    hpNorm p (f + g) ≤ (2 : ℝ) ^ (1 / p - 1) * (hpNorm p f + hpNorm p g) := by
  have hpos : 0 < p := hf.1
  have ha := hp_nn hf
  have hb := hp_nn hg
  have A := Real.rpow_nonneg ha p
  have B := Real.rpow_nonneg hb p
  have h : f + g ∈ Hp p ∧ hpNorm p (f + g) ≤ (hpNorm p f ^ p + hpNorm p g ^ p) ^ p⁻¹ := by
    apply hp_add_bound hpos hf.2.1 hg.2.1
    intro r hr
    apply (Real.rpow_le_rpow_iff (mp_nn _ _ _) (Real.rpow_nonneg (add_nonneg A B) _) hpos).mp
    rw [Real.rpow_inv_rpow (add_nonneg A B) hpos.ne']
    exact (pow_triangle hf hg hp hr).trans (add_le_add
      (Real.rpow_le_rpow (mp_nn _ _ _) (Mp_le_hpNorm hf hr) hpos.le)
      (Real.rpow_le_rpow (mp_nn _ _ _) (Mp_le_hpNorm hg hr) hpos.le))
  refine ⟨h.1, ?_, h.2.trans ?_⟩
  · simpa only [Real.rpow_inv_rpow (add_nonneg A B) hpos.ne'] using
      Real.rpow_le_rpow (hp_nn h.1) h.2 hpos.le
  · have hq : 1 ≤ p⁻¹ := by rw [← one_div]; exact (one_le_div hpos).mpr hp.le
    simpa only [one_div, Real.rpow_rpow_inv ha hpos.ne', Real.rpow_rpow_inv hb hpos.ne']
      using two_bound A B hq


theorem finiteNormLaws : HardySpec.finiteNormLaws := by
  intro p hp
  refine ⟨(zero_hp hp).1, ?_⟩
  intro f hf
  change f ∈ Hp p at hf
  refine ⟨hp_nn hf, ⟨hp_definite hf, ?_⟩, hp_scale hf, ?_⟩
  · rintro rfl
    exact (zero_hp hp).2
  intro g hg
  change g ∈ Hp p at hg
  refine ⟨?_, fun h => (hp_triangle hf hg h).2, fun h => (hp_quasi hf hg h).2⟩
  rcases le_or_gt 1 p with h | h
  · exact (hp_triangle hf hg h).1
  · exact (hp_quasi hf hg h).1

private lemma inf_bounded (hf : f ∈ HInf) : BddAbove (Set.range fun z => ‖f z‖) := by
  obtain ⟨C,hC⟩ := hf.2
  exact ⟨C, by rintro _ ⟨z,rfl⟩; exact hC z⟩

theorem norm_le_hInfNorm (hf : f ∈ HInf) (z : Disk) : ‖f z‖ ≤ hInfNorm f :=
  le_ciSup (inf_bounded hf) z

theorem infinityNormLaws : HardySpec.infinityNormLaws := by
  refine ⟨⟨holo_zero, 0, fun z => by simp⟩, ?_⟩
  intro f hf
  change f ∈ HInf at hf
  obtain ⟨z⟩ := (inferInstance : Nonempty Disk)
  refine ⟨(norm_nonneg _).trans (norm_le_hInfNorm hf z), ⟨?_, ?_⟩, ?_, ?_⟩
  · intro h
    funext w
    exact norm_le_zero_iff.mp ((norm_le_hInfNorm hf w).trans h.le)
  · rintro rfl
    change (⨆ w : Disk, ‖(0 : Disk → ℂ) w‖) = 0
    simp
  · intro c
    refine ⟨⟨holo_smul hf.1 c, ‖c‖ * hInfNorm f, ?_⟩, ?_⟩
    · intro w
      rw [Pi.smul_apply, norm_smul]
      exact mul_le_mul_of_nonneg_left (norm_le_hInfNorm hf w) (norm_nonneg _)
    · exact (iSup_congr fun w : Disk => norm_smul c (f w)).trans (scale_sup (inf_bounded hf) c)
  · intro g hg
    change g ∈ HInf at hg
    have h (w : Disk) : ‖(f + g) w‖ ≤ hInfNorm f + hInfNorm g :=
      (norm_add_le _ _).trans (add_le_add (norm_le_hInfNorm hf w) (norm_le_hInfNorm hg w))
    exact ⟨⟨holo_add hf.1 hg.1, _, h⟩, ciSup_le h⟩

theorem smallExponentConvergence : HardySpec.smallExponentConvergence := by
  intro p hp _ f hf g hg
  change f ∈ Hp p at hf
  change MemLp g (ENNReal.ofReal p) dm at hg
  refine ⟨fun h => h.2.2.2, fun h => ⟨hp, hg, ?_, h⟩⟩
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r hr
  exact int_pow hp ((radial_memLp hf.2.1 hr _).sub hg)

end FourVolumeAnalysis.AN04.Hardy

