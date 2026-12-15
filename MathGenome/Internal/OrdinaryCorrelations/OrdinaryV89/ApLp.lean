import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApLp
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

open MeasureTheory Filter Set
open scoped ENNReal NNReal BigOperators Topology

namespace OrdinaryV89.ApLp

theorem aeIdentification : Specs.OrdinaryV89.ApLp.aeIdentification := by
  intro Ω _ μ E _ f g hf hg
  exact AEEqFun.mk_eq_mk

theorem young : Specs.OrdinaryV89.ApLp.young :=
  fun hu hv hpq ↦ Real.young_inequality_of_nonneg hu hv hpq

theorem holder : Specs.OrdinaryV89.ApLp.holder := by
  intro Ω _ μ E F _ _ f g p q hpq hf hg
  let _ : ENNReal.HolderConjugate p q := hpq
  let u : Ω → ℝ := fun x ↦ ‖f x‖
  let v : Ω → ℝ := fun x ↦ ‖g x‖
  have huv : MemLp (u * v) 1 μ := hf.norm.mul hg.norm
  refine ⟨memLp_one_iff_integrable.mp huv, ?_⟩
  have hle : eLpNorm (u * v) 1 μ ≤ eLpNorm u p μ * eLpNorm v q μ :=
    eLpNorm_smul_le_mul_eLpNorm hf.norm.aestronglyMeasurable hg.norm.aestronglyMeasurable
  have hfin : eLpNorm u p μ * eLpNorm v q μ ≠ ∞ :=
    ENNReal.mul_ne_top hf.norm.eLpNorm_ne_top hg.norm.eLpNorm_ne_top
  have hreal := ENNReal.toReal_mono hfin hle
  rw [ENNReal.toReal_mul, toReal_eLpNorm, toReal_eLpNorm, toReal_eLpNorm,
    lpNorm_one_eq_integral_norm huv.aestronglyMeasurable] at hreal
  simpa [u, v, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
    hf.aestronglyMeasurable, hg.aestronglyMeasurable] using hreal

theorem cauchySchwarz : Specs.OrdinaryV89.ApLp.cauchySchwarz := by
  intro Ω _ μ E F _ _ f g hf hg
  have h22 : ENNReal.HolderConjugate 2 2 := by
    simpa using (NNReal.HolderConjugate.coe_ennreal NNReal.HolderConjugate.two_two)
  exact (holder h22 hf hg).2

theorem minkowski : Specs.OrdinaryV89.ApLp.minkowski := by
  intro Ω _ μ E _ f g p hp hf hg
  exact ⟨hf.add hg, lpNorm_add_le hf hp⟩

theorem normZero : Specs.OrdinaryV89.ApLp.normZero := by
  intro Ω _ μ E _ f p hp hf
  exact lpNorm_eq_zero hf (zero_lt_one.trans_le hp).ne'

theorem addRpow : Specs.OrdinaryV89.ApLp.addRpow := by
  intro u v p hu hv hp
  have hmid : ((1 / 2 : ℝ) * (u + v)) ^ p ≤ (1 / 2 : ℝ) * (u ^ p + v ^ p) := by
    have half_nonneg : 0 ≤ (1 / 2 : ℝ) := by norm_num
    have half_add : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
    have h := (convexOn_rpow hp).2 (show u ∈ Ici (0 : ℝ) from hu)
      (show v ∈ Ici (0 : ℝ) from hv) half_nonneg half_nonneg half_add
    simpa [smul_eq_mul, mul_add] using h
  calc
    (u + v) ^ p = (2 : ℝ) ^ p * ((1 / 2 : ℝ) * (u + v)) ^ p := by
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity)]
      congr 1
      ring
    _ ≤ (2 : ℝ) ^ p * ((1 / 2 : ℝ) * (u ^ p + v ^ p)) :=
      mul_le_mul_of_nonneg_left hmid (by positivity)
    _ = (2 : ℝ) ^ (p - 1) * (u ^ p + v ^ p) := by
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
      ring

theorem supportingLine : Specs.OrdinaryV89.ApLp.supportingLine := by
  intro s φ m hφ hm
  obtain ⟨l, r, ⟨hl, hr⟩, hI⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (mem_interior_iff_mem_nhds.mp hm)
  obtain ⟨a, ha, ham⟩ := exists_between hl
  obtain ⟨b, hmb, hb⟩ := exists_between hr
  have has : a ∈ s := hI ⟨ha, ham.trans hr⟩
  have hbs : b ∈ s := hI ⟨hl.trans hmb, hb⟩
  let slopes := (fun y ↦ (φ m - φ y) / (m - y)) '' (s ∩ Iio m)
  have hne : slopes.Nonempty := ⟨_, ⟨a, ⟨has, ham⟩, rfl⟩⟩
  have hupper {y : ℝ} (hy : y ∈ s) (hmy : m < y) :
      (φ y - φ m) / (y - m) ∈ upperBounds slopes := by
    rintro _ ⟨z, ⟨hz, hzm⟩, rfl⟩
    exact hφ.slope_mono_adjacent hz hy hzm hmy
  refine ⟨sSup slopes, fun y hy ↦ ?_⟩
  rcases lt_trichotomy y m with hym | rfl | hmy
  · have h := le_csSup ⟨_, hupper hbs hmb⟩
      (show (φ m - φ y) / (m - y) ∈ slopes from ⟨y, ⟨hy, hym⟩, rfl⟩)
    have h' := (div_le_iff₀ (sub_pos.mpr hym)).mp h
    linarith only [h']
  · simp
  · have h := csSup_le hne (hupper hy hmy)
    have h' := (le_div_iff₀ (sub_pos.mpr hmy)).mp h
    linarith only [h']

theorem jensenBoundary : Specs.OrdinaryV89.ApLp.jensenBoundary := by
  intro Ω _ μ _ s X hs hXs hX hm
  let m := ∫ x, X x ∂μ
  let C : Ω → ℝ := fun _ ↦ m
  have hC : Integrable C μ := integrable_const _
  have hmeans : (∫ x, X x ∂μ) = ∫ x, C x ∂μ := by simp [C, m]
  by_cases hbelow : ∃ a ∈ s, a < m
  · obtain ⟨a, ha, ham⟩ := hbelow
    have hle : X ≤ᵐ[μ] C := by
      filter_upwards [hXs] with x hx
      change X x ≤ m
      by_contra! hmx
      apply hm
      exact mem_interior_iff_mem_nhds.mpr <|
        mem_nhds_iff_exists_Ioo_subset.mpr
          ⟨a, X x, ⟨ham, hmx⟩, fun y hy ↦ hs.ordConnected.out ha hx ⟨hy.1.le, hy.2.le⟩⟩
    exact (integral_eq_iff_of_ae_le hX hC hle).mp hmeans
  · have hle : C ≤ᵐ[μ] X := by
      filter_upwards [hXs] with x hx
      exact le_of_not_gt fun h ↦ hbelow ⟨X x, hx, h⟩
    exact ((integral_eq_iff_of_ae_le hC hX hle).mp hmeans.symm).symm

theorem jensen : Specs.OrdinaryV89.ApLp.jensen := by
  intro Ω _ μ _ s φ X hφ hXs hX hφX
  let m := ∫ x, X x ∂μ
  change m ∈ s ∧ φ m ≤ ∫ x, φ (X x) ∂μ
  by_cases hm : m ∈ interior s
  · obtain ⟨c, hc⟩ := supportingLine hφ hm
    let L : Ω → ℝ := fun x ↦ φ m + c * (X x - m)
    have hdiff : Integrable (fun x ↦ X x - m) μ := hX.sub (integrable_const _)
    have hL : Integrable L μ := (integrable_const _).add (hdiff.const_mul c)
    have hmean : ∫ x, L x ∂μ = φ m := by
      simp [L, integral_add (integrable_const _) (hdiff.const_mul c),
        integral_const_mul, integral_sub hX (integrable_const _), m]
    refine ⟨interior_subset hm, ?_⟩
    rw [← hmean]
    exact integral_mono_ae hL hφX (hXs.mono fun x hx ↦ hc (X x) hx)
  · have heq : X =ᵐ[μ] fun _ ↦ m := jensenBoundary hφ.1 hXs hX hm
    obtain ⟨x, hx, hxm⟩ := (hXs.and heq).exists
    have hmem : m ∈ s := by
      simpa only [show X x = m from hxm] using hx
    refine ⟨hmem, le_of_eq ?_⟩
    have hconst : (∫ x, φ (X x) ∂μ) = ∫ _ : Ω, φ m ∂μ :=
      integral_congr_ae (heq.mono fun x hx ↦ congrArg φ hx)
    simpa using hconst.symm

theorem finiteJensen : Specs.OrdinaryV89.ApLp.finiteJensen := by
  intro ι E _ _ t s φ w x hφ hw hsum hx
  exact ⟨hφ.1.sum_mem hw hsum hx, hφ.map_sum_le hw hsum hx⟩

theorem markov : Specs.OrdinaryV89.ApLp.markov := by
  intro Ω _ μ _ Y a _ hY hYi
  exact mul_meas_ge_le_integral_of_nonneg hY hYi a

theorem markovExtended : Specs.OrdinaryV89.ApLp.markovExtended := by
  intro Ω _ μ _ Y a _ hY
  exact mul_meas_ge_le_lintegral₀ hY a

end OrdinaryV89.ApLp
