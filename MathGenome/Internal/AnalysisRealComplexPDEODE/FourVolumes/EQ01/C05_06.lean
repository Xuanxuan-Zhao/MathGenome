import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C05_06
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

open MeasureTheory Set Real
namespace FourVolumes.EQ01

private lemma acWeight {A : ℝ → ℝ} {t : ℝ}
    (h : AbsolutelyContinuousOnInterval A 0 t) :
    AbsolutelyContinuousOnInterval (fun x => exp (A t - A x)) 0 t := by
  obtain ⟨M, hM⟩ := h.exists_bound
  have hd : ContDiff ℝ 1 (fun y : ℝ => exp (A t - y)) :=
    (contDiff_const.sub contDiff_id).exp
  obtain ⟨K, hK⟩ := (hd.contDiffOn (s := Icc (-M) M)).exists_lipschitzOnWith
    one_ne_zero (convex_Icc _ _) isCompact_Icc
  exact hK.comp_absolutelyContinuousOnInterval
    (fun x hx => abs_le.mp (by simpa only [Real.norm_eq_abs] using hM x hx)) h

theorem gronwallDissipation : gronwallDissipationStatement := by
  intro T hT E D a b hE hEn hD ha hb h
  let A := fun t => ∫ s in (0 : ℝ)..t, a s
  let L := ∫ s in Ioc 0 T, |a s|
  let B := ∫ s in Ioc 0 T, |b s|
  let C := exp L * (E 0 + B)
  have hmain (t : ℝ) (ht : t ∈ Icc 0 T) :
      (E t + (∫ s in (0 : ℝ)..t, exp (A t - A s) * D s) ≤
        exp (A t) * E 0 + ∫ s in (0 : ℝ)..t, exp (A t - A s) * b s) ∧
      E t + (∫ s in Ioc 0 t, D s) ≤ C := by
    have sub : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
    have hs := ae_restrict_of_ae_restrict_of_subset sub h
    have he := hE.mono (c := 0) (d := t) (by
      rw [uIcc_of_le ht.1, uIcc_of_le hT.le]
      exact Icc_subset_Icc_right ht.2)
    have ia := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).2 (ha.mono_set sub)
    have hA : AbsolutelyContinuousOnInterval A 0 t :=
      ia.absolutelyContinuousOnInterval_intervalIntegral (by simp)
    let w := fun x => exp (A t - A x)
    have hw : AbsolutelyContinuousOnInterval w 0 t := acWeight hA
    have iw (f : ℝ → ℝ) (hf : IntegrableOn f (Ioc 0 T)) :
        Integrable (fun x => w x * f x) (volume.restrict (Ioc 0 t)) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (μ := volume) ht.1).2
        (hf.mono_set sub) |>.continuousOn_mul hw.continuousOn).1
    have hp := hw.fun_mul he
    have hi := hp.intervalIntegrable_deriv.1
    have key : (∫ s in Ioc 0 t, deriv (fun x => w x * E x) s + w s * D s) ≤
        ∫ s in Ioc 0 t, w s * b s := by
      apply integral_mono_ae (hi.add (iw D hD)) (iw b hb)
      filter_upwards [hs, ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae ia.ae_hasDerivAt_integral,
        ae_restrict_of_ae he.ae_differentiableAt] with s hh hst hda hde
      have hm : s ∈ uIcc (0 : ℝ) t := by
        rw [uIcc_of_le ht.1]
        exact Ioc_subset_Icc_self hst
      have dw : HasDerivAt w (w s * -a s) s :=
        ((hda hm 0 (by simp)).const_sub (A t)).exp
      change deriv (fun x => w x * E x) s + w s * D s ≤ w s * b s
      rw [(dw.fun_mul (hde hm).hasDerivAt).deriv]
      linarith only [mul_le_mul_of_nonneg_left hh.2.2.2 (show 0 ≤ w s from (exp_pos _).le)]
    rw [integral_add hi (iw D hD), ← intervalIntegral.integral_of_le ht.1,
      hp.integral_deriv_eq_sub] at key
    have wt : w t = 1 := by simp [w]
    have w0 : w 0 = exp (A t) := by simp [w, A]
    rw [wt, w0, one_mul] at key
    have weighted : E t + (∫ s in Ioc 0 t, w s * D s) ≤
        exp (A t) * E 0 + ∫ s in Ioc 0 t, w s * b s := by linarith only [key]
    constructor
    · rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
      exact weighted
    · have hpos : 0 ≤ᵐ[volume.restrict (Ioc 0 t)] a := hs.mono fun _ hx => hx.2.1
      have hL : A t ≤ L := by
        unfold A L
        rw [intervalIntegral.integral_of_le ht.1]
        exact (integral_mono_ae ia.1 ((ha.mono_set sub).abs)
          (ae_of_all _ fun x => le_abs_self (a x))).trans
          (setIntegral_mono_set ha.abs (ae_of_all _ fun x => abs_nonneg (a x))
            (Filter.Eventually.of_forall sub))
      have hwBounds (s : ℝ) (hst : s ∈ Ioc 0 t) : 1 ≤ w s ∧ w s ≤ exp L := by
        have ss : Ioc 0 s ⊆ Ioc 0 t := Ioc_subset_Ioc_right hst.2
        have h0 : 0 ≤ A s := by
          unfold A
          rw [intervalIntegral.integral_of_le hst.1.le]
          exact integral_nonneg_of_ae (ae_restrict_of_ae_restrict_of_subset ss hpos)
        have hle : A s ≤ A t := by
          unfold A
          rw [intervalIntegral.integral_of_le hst.1.le, intervalIntegral.integral_of_le ht.1]
          exact setIntegral_mono_set ia.1 hpos (Filter.Eventually.of_forall ss)
        exact ⟨Real.one_le_exp (sub_nonneg.mpr hle),
          Real.exp_le_exp.mpr ((sub_le_self _ h0).trans hL)⟩
      have hd : (∫ s in Ioc 0 t, D s) ≤ ∫ s in Ioc 0 t, w s * D s := by
        apply integral_mono_ae (hD.mono_set sub) (iw D hD)
        filter_upwards [hs, ae_restrict_mem measurableSet_Ioc] with s hh hm
        exact le_mul_of_one_le_left hh.1 (hwBounds s hm).1
      have hf : (∫ s in Ioc 0 t, w s * b s) ≤ exp L * B := by
        calc
          _ ≤ ∫ s in Ioc 0 t, exp L * |b s| := by
            apply integral_mono_ae (iw b hb) ((hb.mono_set sub).abs.const_mul _)
            filter_upwards [hs, ae_restrict_mem measurableSet_Ioc] with s hh hm
            exact mul_le_mul (hwBounds s hm).2 (le_abs_self _) hh.2.2.1 (exp_pos _).le
          _ ≤ exp L * B := by
            rw [integral_const_mul]
            exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hb.abs
              (ae_of_all _ fun x => abs_nonneg (b x)) (Filter.Eventually.of_forall sub))
              (exp_pos _).le
      unfold C
      rw [mul_add]
      exact (add_le_add le_rfl hd).trans (weighted.trans (add_le_add
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hL) (hEn 0 ⟨le_rfl, hT.le⟩)) hf))
  have bound (t : ℝ) (ht : t ∈ Icc 0 T) : E t ≤ C := by
    have hd : 0 ≤ ∫ s in Ioc 0 t, D s :=
      integral_nonneg_of_ae ((ae_restrict_of_ae_restrict_of_subset
        (Ioc_subset_Ioc_right ht.2) h).mono fun _ hx => hx.1)
    exact (le_add_of_nonneg_right hd).trans (hmain t ht).2
  refine ⟨fun t ht => (hmain t ht).1, csSup_le
    (⟨E 0, 0, ⟨le_rfl, hT.le⟩, rfl⟩) ?_, ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact bound t ht
  · exact (le_add_of_nonneg_left (hEn T ⟨hT.le, le_rfl⟩)).trans
      (hmain T ⟨hT.le, le_rfl⟩).2
  · intro hz hzero t ht
    have bz : B = 0 := by
      unfold B
      calc
        _ = ∫ _s in Ioc 0 T, (0 : ℝ) := by
          apply integral_congr_ae
          filter_upwards [hzero] with s hs
          simp [hs]
        _ = 0 := by simp
    exact le_antisymm (by simpa [C, hz, bz] using bound t ht) (hEn t ht)

end FourVolumes.EQ01
