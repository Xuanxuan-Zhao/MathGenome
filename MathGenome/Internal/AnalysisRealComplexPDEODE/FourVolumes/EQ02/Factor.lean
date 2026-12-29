import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Factor
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.ACVector
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.ACRules

open Set MeasureTheory Filter
namespace FourVolumes.EQ02.Factor

private theorem weighted {s T t : ℝ} {v f : ℝ → ℝ}
    (hv : AbsolutelyContinuousOnInterval v s T)
    (hf : IntegrableOn f (Icc s T)) (ht : t ∈ Icc s T) :
    let w := fun r => Real.exp (∫ u in t..r, f u)
    ContinuousOn w (Icc s T) ∧
    ∃ g : ℝ → ℝ, PrimitiveOn (Icc s T) (fun r => w r * v r) g ∧
      ∀ᵐ r ∂volume.restrict (Icc s T), g r = w r * (f r * v r + deriv v r) := by
  let p := fun r => ∫ u in t..r, f u
  let w := Real.exp ∘ p
  have hst := ht.1.trans ht.2
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hst).mpr hf
  have hu := uIcc_of_le hst
  have hit : t ∈ uIcc s T := by rwa [hu]
  obtain ⟨hp, dp⟩ := ACVector.ac_of_primitive (x := p) hi (by
    intro r hr
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hi.mono_set (uIcc_subset_uIcc_left hit)).symm
      (hi.mono_set (uIcc_subset_uIcc_left hr))).symm)
  have hw : AbsolutelyContinuousOnInterval w s T :=
    ACRules.smoothComp hp (fun _ _ => Real.contDiff_exp.contDiffAt)
  obtain ⟨d, hd, _⟩ := ACVector.ac_recovery hv
  obtain ⟨g, hg, pg⟩ := ACVector.ac_recovery (hw.mul hv)
  have cw := hw.continuousOn
  rw [hu] at pg cw dp hd hg
  refine ⟨cw, g, pg, ?_⟩
  filter_upwards [dp, hd, hg] with r hr dr gr
  rw [dr.deriv, gr.unique (hr.exp.mul dr)]
  change Real.exp (p r) * f r * v r + Real.exp (p r) * d r =
    Real.exp (p r) * (f r * v r + d r)
  ring

theorem forward :
  ∀ {s T : ℝ} {v b c : ℝ → ℝ},
    AbsolutelyContinuousOnInterval v s T →
    IntegrableOn b (Icc s T) → IntegrableOn c (Icc s T) →
    (∀ᵐ r ∂volume.restrict (Icc s T), deriv v r ≤ b r * v r + c r) →
    ∀ t ∈ Icc s T, v t ≤ Real.exp (∫ u in s..t, b u) * v s +
      ∫ r in s..t, Real.exp (∫ u in r..t, b u) * c r := by
  intro s T v b c hv hb hc h t ht
  have H := weighted hv (f := fun u => -b u) hb.neg ht
  simp only [intervalIntegral.integral_neg, ← intervalIntegral.integral_symm] at H
  obtain ⟨cw, g, pg, hg⟩ := H
  have sub := Icc_subset_Icc (le_refl s) ht.2
  obtain ⟨gi, ge⟩ := pg s ⟨le_rfl, ht.1.trans ht.2⟩ t ht
  have ci := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hc.mono_set sub)
  have wi := ci.continuousOn_mul (cw.mono (by rw [uIcc_of_le ht.1]; exact sub))
  have bound : (∫ r in s..t, g r) ≤ ∫ r in s..t, Real.exp (∫ u in r..t, b u) * c r := by
    apply intervalIntegral.integral_mono_ae_restrict ht.1 gi wi
    apply ae_restrict_of_ae_restrict_of_subset sub
    filter_upwards [hg, h] with r gr hr
    rw [gr]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  simp only [intervalIntegral.integral_same, Real.exp_zero, one_mul] at ge
  exact ge.trans_le (add_le_add_right bound _)

theorem backward :
  ∀ {s T : ℝ} {v b c : ℝ → ℝ},
    AbsolutelyContinuousOnInterval v s T →
    IntegrableOn b (Icc s T) → IntegrableOn c (Icc s T) →
    (∀ᵐ r ∂volume.restrict (Icc s T), -deriv v r ≤ b r * v r + c r) →
    ∀ t ∈ Icc s T, v t ≤ Real.exp (∫ u in t..T, b u) * v T +
      ∫ r in t..T, Real.exp (∫ u in t..r, b u) * c r := by
  intro s T v b c hv hb hc h t ht
  obtain ⟨cw, g, pg, hg⟩ := weighted hv hb ht
  have sub := Icc_subset_Icc ht.1 (le_refl T)
  obtain ⟨gi, ge⟩ := pg t ht T ⟨ht.1.trans ht.2, le_rfl⟩
  have ci := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr (hc.mono_set sub)
  have wi := ci.continuousOn_mul (cw.mono (by rw [uIcc_of_le ht.2]; exact sub))
  have bound : (∫ r in t..T, -g r) ≤ ∫ r in t..T, Real.exp (∫ u in t..r, b u) * c r := by
    apply intervalIntegral.integral_mono_ae_restrict ht.2 gi.neg wi
    apply ae_restrict_of_ae_restrict_of_subset sub
    filter_upwards [hg, h] with r gr hr
    change -g r ≤ _
    rw [gr, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  simp only [intervalIntegral.integral_same, Real.exp_zero, one_mul] at ge
  rw [intervalIntegral.integral_neg] at bound
  linarith only [ge, bound]

end FourVolumes.EQ02.Factor
