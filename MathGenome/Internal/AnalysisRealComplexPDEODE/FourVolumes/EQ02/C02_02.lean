import Mathlib.MeasureTheory.Measure.Haar.Unique
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C06_05
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C02_02
import Batteries.Tactic.OpenPrivate

open Set MeasureTheory Filter
namespace FourVolumes.EQ02
open private primitiveBound from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C06_05

theorem gronwallSourceForward : Specs.FourVolumes.EQ02.gronwallSourceForwardType := by
  intro s T A u b c hu hb hc hn h t ht
  have hst := ht.1.trans ht.2
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hst).mpr hb
  have ci := (intervalIntegrable_iff_integrableOn_Icc_of_le hst).mpr hc
  have ui := hi.mul_continuousOn (g := u) (by rwa [uIcc_of_le hst])
  refine (h t ht).trans (primitiveBound ht hb hc (ui.add ci) ?_)
  filter_upwards [hn, ae_restrict_mem measurableSet_Icc] with r hr hr'
  exact add_le_add_left (mul_le_mul_of_nonneg_left (h r hr') hr) _

theorem gronwallAllowanceForward : Specs.FourVolumes.EQ02.gronwallAllowanceForwardType := by
  intro s T u a b hu ha hb hn h t ht
  refine ⟨(movingAllowance hu ha hb hn h t ht).1, fun hm => ?_⟩
  -- The constant path a(t) has derivative zero, bounded below the
  -- comparison field b(r) * (a(t) - a(r)) on the shorter interval.
  have sub := Icc_subset_Icc (le_refl s) ht.2
  have bi := hb.mono_set sub
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr bi
  have ai := hi.mul_continuousOn (g := a) (by
    rw [uIcc_of_le ht.1]
    exact ha.mono sub)
  have ci := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mp ai
  have H := primitiveBound (A := a t) (t := t) (f := fun _ => 0)
    (c := fun r => -(b r * a r)) ⟨ht.1, le_rfl⟩ bi ci.neg intervalIntegrable_const (by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset sub hn,
        ae_restrict_mem measurableSet_Icc] with r hr hr'
      rw [intervalIntegral.integral_zero, add_zero, ← sub_eq_add_neg]
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (hm (sub hr') ht hr'.2) hr))
  simp only [intervalIntegral.integral_zero, add_zero, mul_neg,
    intervalIntegral.integral_neg, ← sub_eq_add_neg] at H
  exact le_sub_iff_add_le.mp H

private lemma reflectMem {s T r : ℝ} (hr : r ∈ Icc (-T) (-s)) : -r ∈ Icc s T :=
  ⟨le_neg.mpr hr.2, neg_le.mpr hr.1⟩

private lemma reflectContinuous {s T : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc s T)) :
    ContinuousOn (fun r => f (-r)) (Icc (-T) (-s)) :=
  hf.comp continuous_neg.continuousOn (fun _ hr => reflectMem hr)

private lemma reflectIntegrable {s T : ℝ} {f : ℝ → ℝ} (hst : s ≤ T)
    (hf : IntegrableOn f (Icc s T)) : IntegrableOn (fun r => f (-r)) (Icc (-T) (-s)) := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le (neg_le_neg hst)).mp
  exact ((IntervalIntegrable.iff_comp_neg (by simp)).mp
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hst).mpr hf)).symm

private lemma reflectNonneg {s T : ℝ} {b : ℝ → ℝ}
    (hn : ∀ᵐ r ∂volume.restrict (Icc s T), 0 ≤ b r) :
    ∀ᵐ r ∂volume.restrict (Icc (-T) (-s)), 0 ≤ b (-r) := by
  have hp := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
    (measurableSet_Icc (a := s) (b := T))
  exact ae_restrict_of_ae_restrict_of_subset (fun _ hr => reflectMem hr)
    (hp.quasiMeasurePreserving.ae hn)

private lemma reflectWeighted (b c : ℝ → ℝ) (t T : ℝ) :
    (∫ r in -T..-t, Real.exp (∫ x in r..-t, b (-x)) * c (-r)) =
      ∫ r in t..T, Real.exp (∫ x in t..r, b x) * c r := by
  simp only [intervalIntegral.integral_comp_neg b, neg_neg]
  rw [intervalIntegral.integral_comp_neg
    (fun r => Real.exp (∫ x in t..r, b x) * c r), neg_neg, neg_neg]

theorem gronwallSourceBackward : Specs.FourVolumes.EQ02.gronwallSourceBackwardType := by
  intro s T A u b c hu hb hc hn h t ht
  have hst := ht.1.trans ht.2
  have H := gronwallSourceForward (A := A) (reflectContinuous hu)
    (reflectIntegrable hst hb) (reflectIntegrable hst hc) (reflectNonneg hn) (by
      intro r hr
      rw [intervalIntegral.integral_comp_neg (fun x => b x * u x + c x), neg_neg]
      exact h _ (reflectMem hr)) (-t) ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩
  rw [reflectWeighted b c, intervalIntegral.integral_comp_neg b, neg_neg, neg_neg] at H
  exact H

theorem gronwallAllowanceBackward : Specs.FourVolumes.EQ02.gronwallAllowanceBackwardType := by
  intro s T u a b hu ha hb hn h t ht
  have H := gronwallAllowanceForward (reflectContinuous hu) (reflectContinuous ha)
    (reflectIntegrable (ht.1.trans ht.2) hb) (reflectNonneg hn) (by
      intro r hr
      rw [intervalIntegral.integral_comp_neg (fun x => b x * u x), neg_neg]
      exact h _ (reflectMem hr)) (-t) ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩
  rw [reflectWeighted b (fun x => b x * a x)] at H
  simp only [intervalIntegral.integral_comp_neg b, neg_neg] at H
  refine ⟨H.1, fun hm => H.2 ?_⟩
  intro x hx y hy hxy
  exact hm (reflectMem hy) (reflectMem hx) (neg_le_neg hxy)

end FourVolumes.EQ02
