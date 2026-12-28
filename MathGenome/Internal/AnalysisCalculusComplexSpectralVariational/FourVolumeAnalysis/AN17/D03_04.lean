import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.D03_04
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.BindingBounds

noncomputable section
open MeasureTheory TopologicalSpace VariationalNotes.Sobolev
open FourVolumeAnalysis.AN17.MassEnergy.Spec

namespace FourVolumeAnalysis.AN17.D03_04
open Spec (beta)
variable {d : ℕ} [NeZero d] {p m : ℝ}

private abbrev V (d : ℕ) := value (⊤ : Opens (Domain d)) 1 Exponent.two
private abbrev G (d : ℕ) := gradient (⊤ : Opens (Domain d)) 1 Exponent.two

omit [NeZero d] in
private lemma amplitude (u : Space d) (c : ℝ) (hc : 0 ≤ c) (p : ℝ) :
    (∫ x, ‖V d (c • u) x‖ ^ p) = c ^ p * ∫ x, ‖V d u x‖ ^ p := by
  rw [map_smul, ← integral_const_mul]
  apply integral_congr_ae
  have h := Lp.coeFn_smul c (V d u)
  simp only [domainMeasure, Opens.coe_top, Measure.restrict_univ] at h
  filter_upwards [h] with x hx
  rw [hx, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc,
    Real.mul_rpow hc (norm_nonneg _)]

private lemma factors {a : ℝ} (ha : a < 2) (hm : 0 < m) (p : ℝ) :
    let r := m ^ ((p / 2 - 1) / (2 - a))
    let b := 1 + (p - 2) / (2 - a)
    m * r ^ 2 = m ^ b ∧ (Real.sqrt m) ^ p * r ^ a = m ^ b := by
  have hn := (sub_pos.mpr ha).ne'
  dsimp
  constructor
  · rw [← Real.rpow_two, ← Real.rpow_mul hm.le,
      show 1 + (p - 2) / (2 - a) = 1 + (p / 2 - 1) / (2 - a) * 2 by ring,
      Real.rpow_add hm, Real.rpow_one]
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hm.le, ← Real.rpow_mul hm.le,
      ← Real.rpow_add hm]
    congr 1
    field_simp
    ring

set_option maxHeartbeats 800000 in
theorem mass_equiv (hp : p ∈ Set.Ioo 2 (2 + 4 / (d : ℝ))) (hm : 0 < m) :
    ∃ S : Space d ≃ Space d, ∀ u, (MassValue (S u) = m ↔ MassValue u = 1) ∧
      EnergyValue p hp (S u) = m ^ beta d p * EnergyValue p hp u := by
  let a := (d : ℝ) * (p - 2) / 2
  let r := m ^ ((p / 2 - 1) / (2 - a))
  have hr : 0 < r := Real.rpow_pos_of_pos hm _
  obtain ⟨T,hT⟩ := MassScaling.scaling r hr (0 : Domain d)
  have hs := Real.sqrt_pos.mpr hm
  let A : Space d ≃ Space d :=
    ⟨fun u => Real.sqrt m • u, fun u => (Real.sqrt m)⁻¹ • u,
      fun u => inv_smul_smul₀ hs.ne' u, fun u => smul_inv_smul₀ hs.ne' u⟩
  refine ⟨T.trans A, fun u => ?_⟩
  obtain ⟨_,_,ht,hg,hi⟩ := hT u
  constructor
  · change ‖V d (Real.sqrt m • T u)‖ ^ 2 = m ↔ _
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_pow, Real.sq_sqrt hm.le]
    change m * MassValue (T u) = m ↔ _
    rw [ht, mul_eq_left₀ hm.ne']
  · obtain ⟨h₁,h₂⟩ := factors (BindingBounds.exponent_bounds hp).2 hm p
    change m * r ^ 2 = m ^ beta d p at h₁
    change Real.sqrt m ^ p * r ^ a = m ^ beta d p at h₂
    change ‖G d (Real.sqrt m • T u)‖ ^ 2 / 2 -
      (∫ x, ‖V d (Real.sqrt m • T u) x‖ ^ p) / p = _
    rw [amplitude _ _ hs.le, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hs,
      mul_pow, Real.sq_sqrt hm.le]
    change ‖G d (T u)‖ ^ 2 = _ at hg
    have hi' : (∫ x, ‖V d (T u) x‖ ^ p) = r ^ a * ∫ x, ‖V d u x‖ ^ p := hi p
    rw [hg, hi', ← mul_assoc, h₁, ← mul_assoc, h₂]
    change _ = _ * (‖G d u‖ ^ 2 / 2 - (∫ x, ‖V d u x‖ ^ p) / p)
    ring

private lemma real_inf (hp : p ∈ Set.Ioo 2 (2 + 4 / (d : ℝ))) (hm : 0 < m) :
    ((InfimumValue p hp m).toReal : EReal) = InfimumValue p hp m := by
  obtain ⟨h₁,h₂⟩ := BindingBounds.finite_infimum p hp m hm
  exact EReal.coe_toReal h₂.ne h₁.ne'

private lemma lower (hp : p ∈ Set.Ioo 2 (2 + 4 / (d : ℝ))) (hm : 0 < m) (x : ℝ) :
    x ≤ (InfimumValue p hp m).toReal ↔
      ∀ u : Space d, MassValue u = m → x ≤ EnergyValue p hp u := by
  rw [← EReal.coe_le_coe_iff, real_inf hp hm]
  constructor
  · intro h u hu
    exact EReal.coe_le_coe_iff.mp (h.trans (sInf_le ⟨u,hu,rfl⟩))
  · intro h
    apply le_sInf
    rintro _ ⟨u, hu, rfl⟩
    exact EReal.coe_le_coe (h u hu)

theorem scaling_real (hp : p ∈ Set.Ioo 2 (2 + 4 / (d : ℝ))) (hm : 0 < m) :
    InfimumValue p hp m = ↑(m ^ beta d p * (InfimumValue p hp 1).toReal) := by
  obtain ⟨S,hS⟩ := mass_equiv hp hm
  have hpos := Real.rpow_pos_of_pos hm (beta d p)
  rw [← real_inf hp hm]
  apply congrArg (fun x : ℝ => (x : EReal))
  apply le_antisymm
  · rw [← div_le_iff₀' hpos, lower hp one_pos]
    intro u hu
    rw [div_le_iff₀' hpos, ← (hS u).2]
    exact (lower hp hm _).mp le_rfl _ ((hS u).1.mpr hu)
  · rw [lower hp hm]
    intro v hv
    obtain ⟨u,rfl⟩ := S.surjective v
    rw [(hS u).2]
    exact mul_le_mul_of_nonneg_left ((lower hp one_pos _).mp le_rfl u ((hS u).1.mp hv)) hpos.le

private lemma strict_power {b l : ℝ} (hb : 1 < b) (hl : 0 < l) (hlm : l < m) :
    l ^ b + (m - l) ^ b < m ^ b := by
  have h (x : ℝ) (hx : 0 < x) (hxm : x < m) : x ^ b < x * m ^ (b - 1) := by
    have hi := mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hx.le hxm (sub_pos.mpr hb)) hx
    rwa [Real.rpow_sub_one hx.ne', mul_div_cancel₀ _ hx.ne'] at hi
  calc
    _ < l * m ^ (b - 1) + (m - l) * m ^ (b - 1) :=
      add_lt_add (h l hl hlm) (h _ (sub_pos.mpr hlm) (by linarith))
    _ = _ := by
      rw [← add_mul, add_sub_cancel, Real.rpow_sub_one (hl.trans hlm).ne',
        mul_div_cancel₀ _ (hl.trans hlm).ne']

theorem negativity_and_binding : Spec.NegativityAndBinding := by
  intro d hd p hp
  have hn := BindingBounds.negative p hp
  have hb : 1 < beta d p := lt_add_of_pos_right _
    (div_pos (sub_pos.mpr hp.1) (sub_pos.mpr (BindingBounds.exponent_bounds hp).2))
  refine ⟨⟨(BindingBounds.finite_infimum p hp 1 one_pos).1, hn⟩, hb, ?_, ?_⟩
  · intro m hm
    refine ⟨BindingBounds.finite_infimum p hp m hm, ?_, ?_⟩
    · rw [scaling_real hp hm, EReal.coe_mul, real_inf hp one_pos]
    intro l hl hlm
    have hn' : (InfimumValue p hp 1).toReal < 0 := by
      rw [← EReal.coe_lt_coe_iff, real_inf hp one_pos, EReal.coe_zero]
      exact hn
    rw [scaling_real hp hm, scaling_real hp hl, scaling_real hp (sub_pos.mpr hlm),
      ← EReal.coe_add, EReal.coe_lt_coe_iff, ← add_mul]
    exact mul_lt_mul_of_neg_right (strict_power hb hl hlm) hn'
  · have hc : Continuous (fun x : ℝ => x ^ beta d p * (InfimumValue p hp 1).toReal) :=
      (continuous_id'.rpow_const fun _ => Or.inr (by linarith : 0 ≤ beta d p)).mul continuous_const
    exact (continuous_coe_real_ereal.comp hc).continuousOn.congr fun _ hm => scaling_real hp hm

theorem bounded_minimizing_sequences : Spec.BoundedMinimizers := BindingBounds.bounded

end FourVolumeAnalysis.AN17.D03_04
