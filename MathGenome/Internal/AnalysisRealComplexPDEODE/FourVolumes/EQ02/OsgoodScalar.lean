import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.OsgoodScalar
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.ACVector
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.ACRules
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.Modulus

open Set MeasureTheory Filter
open scoped Topology
namespace FourVolumes.EQ02.OsgoodScalar

private theorem endpoint {a b u v σ x : ℝ} {d k ω : ℝ → ℝ}
    (hab : a ≤ b) (hw : OsgoodModulus ω)
    (hi : IntegrableOn k (Icc a b)) (hk : ∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ k t)
    (hd : AbsolutelyContinuousOnInterval d a b) (hn : ∀ t ∈ Icc a b, 0 ≤ d t)
    (hb : ∀ᵐ t ∂volume.restrict (Icc a b), σ * deriv d t ≤ k t * ω (d t))
    (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u ≤ v)
    (hx : 0 ≤ x)
    (he : (σ = 1 ∧ d u = 0 ∧ d v = x) ∨ (σ = -1 ∧ d v = 0 ∧ d u = x)) :
    x = 0 := by
  by_contra h
  have hp := lt_of_le_of_ne hx (Ne.symm h)
  have ev : ∀ᶠ c in 𝓝[>] (0 : ℝ), 0 < c ∧ c < x ∧ (∫ t in u..v, k t) < ∫ r in c..x, 1 / ω r := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hp),
      (hw.2.2.2.2 x hp).eventually (eventually_gt_atTop (∫ t in u..v, k t))] with c hc hc' hh
    exact ⟨hc, hc', hh⟩
  obtain ⟨c, hc, hcx, hlarge⟩ := ev.exists
  let f := fun r : ℝ => 1 / ω (max r c)
  have pos (r : ℝ) := hw.2.2.2.1 _ (lt_of_lt_of_le (show 0 < c from hc) (le_max_right r c))
  have cf : Continuous f := by
    have cw : Continuous (fun r : ℝ => ω (max r c)) :=
      hw.1.comp_continuous (continuous_id.max continuous_const)
        (fun r => le_trans (show 0 ≤ c from le_of_lt hc) (le_max_right r c))
    exact continuous_const.div cw fun r => (pos r).ne'
  let F := fun y : ℝ => σ * ∫ r in (0 : ℝ)..y, f r
  have df (y : ℝ) : HasDerivAt F (σ * f y) y :=
    (intervalIntegral.integral_hasDerivAt_right (cf.intervalIntegrable 0 y)
      cf.stronglyMeasurable.stronglyMeasurableAtFilter cf.continuousAt).const_mul σ
  have smooth : ContDiff ℝ 1 F := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun y => (df y).differentiableAt, ?_⟩
    rw [show deriv F = fun y => σ * f y from funext fun y => (df y).deriv]
    exact continuous_const.mul cf
  obtain ⟨w, dw, pw⟩ := ACVector.ac_recovery
    (ACRules.smoothComp hd (g := F) (fun _ _ => smooth.contDiffAt))
  obtain ⟨z, dz, _⟩ := ACVector.ac_recovery hd
  rw [uIcc_of_le hab] at dw pw dz
  have bound : w ≤ᵐ[volume.restrict (Icc a b)] k := by
    filter_upwards [dw, dz, hb, hk, ae_restrict_mem measurableSet_Icc] with t ht dt bt kt mt
    change w t ≤ k t
    rw [ht.unique ((df (d t)).comp t dt), ← dt.deriv]
    have m := hw.2.1 (hn t mt) (show max (d t) c ∈ Ici (0 : ℝ) from
      (hn t mt).trans (le_max_left _ _)) (le_max_left _ _)
    calc
      _ = σ * deriv d t / ω (max (d t) c) := by dsimp [f]; ring
      _ ≤ k t := (div_le_iff₀ (pos _)).mpr (bt.trans (mul_le_mul_of_nonneg_left m kt))
  obtain ⟨iw, ew⟩ := pw u hu v hv
  have sub : Icc u v ⊆ Icc a b := Icc_subset_Icc hu.1 hv.2
  have ik := (intervalIntegrable_iff_integrableOn_Icc_of_le huv).mpr (hi.mono_set sub)
  have less := intervalIntegral.integral_mono_ae_restrict huv iw ik
    (ae_restrict_of_ae_restrict_of_subset sub bound)
  have eq : (∫ r in c..x, 1 / ω r) = ∫ r in c..x, f r := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (show c ≤ x from le_of_lt hcx)]
    intro r hr
    simp [f, max_eq_left hr.1]
  have mono := intervalIntegral.integral_mono_interval (μ := volume) (f := f) (show 0 ≤ c from le_of_lt hc)
    (show c ≤ x from le_of_lt hcx) le_rfl
    (ae_of_all _ (fun r => (one_div_pos.mpr (pos r)).le)) (cf.intervalIntegrable 0 x)
  apply (not_le.mpr hlarge)
  rw [eq]
  refine mono.trans (le_trans ?_ less)
  change F (d v) = F (d u) + _ at ew
  rcases he with ⟨rfl, e, g⟩ | ⟨rfl, e, g⟩ <;> simp [F, e, g] at ew <;> linarith

theorem forward :
  ∀ {a b : ℝ} {d k ω : ℝ → ℝ}, a ≤ b → OsgoodModulus ω →
    IntegrableOn k (Icc a b) → (∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ k t) →
    AbsolutelyContinuousOnInterval d a b → (∀ t ∈ Icc a b, 0 ≤ d t) →
    d a = 0 → (∀ᵐ t ∂volume.restrict (Icc a b), deriv d t ≤ k t * ω (d t)) →
    ∀ t ∈ Icc a b, d t = 0 := by
  intro a b d k ω hab hw hi hk hd hn hz hb t ht
  apply endpoint (σ := 1) hab hw hi hk hd hn _ (left_mem_Icc.mpr hab) ht ht.1 (hn t ht)
  · exact Or.inl ⟨rfl, hz, rfl⟩
  · simpa using hb

theorem backward :
  ∀ {a b : ℝ} {d k ω : ℝ → ℝ}, a ≤ b → OsgoodModulus ω →
    IntegrableOn k (Icc a b) → (∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ k t) →
    AbsolutelyContinuousOnInterval d a b → (∀ t ∈ Icc a b, 0 ≤ d t) →
    d b = 0 → (∀ᵐ t ∂volume.restrict (Icc a b), -deriv d t ≤ k t * ω (d t)) →
    ∀ t ∈ Icc a b, d t = 0 := by
  intro a b d k ω hab hw hi hk hd hn hz hb t ht
  apply endpoint (σ := -1) hab hw hi hk hd hn _ ht (right_mem_Icc.mpr hab) ht.2 (hn t ht)
  · exact Or.inr ⟨rfl, hz, rfl⟩
  · simpa using hb

end FourVolumes.EQ02.OsgoodScalar
