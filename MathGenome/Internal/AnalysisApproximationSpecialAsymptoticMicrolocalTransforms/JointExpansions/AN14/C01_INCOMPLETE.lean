import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C01_INCOMPLETE
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.GammaCut
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C01_BETA

open Complex MeasureTheory Set
namespace JointExpansions.AN14

theorem incompleteGamma_identities : Specs.incompleteGamma_identities :=
  ⟨upperGamma_integrable, upperGamma_entire, partialGamma_add_upperGamma,
    upperGamma_add_one, lowerGamma_add_one⟩

private lemma gamma_remainder (a : ℂ) (x : ℝ) (hx : 0 < x) (N : ℕ) :
    upperGamma a x - (Real.exp (-x) * (x : ℂ) ^ (a - 1)) *
        (∑ k ∈ Finset.range N, ((x : ℂ) ^ k)⁻¹ *
          ∏ j ∈ Finset.range k, (a - (j + 1 : ℂ))) =
      (∏ j ∈ Finset.range N, (a - (j + 1 : ℂ))) * upperGamma (a - N) x := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hr := upperGamma_add_one (a - (↑n + 1)) x hx
    rw [show a - ((n : ℂ) + 1) + 1 = a - n by ring] at hr
    rw [Finset.sum_range_succ, Finset.prod_range_succ, Nat.cast_succ, mul_add,
      ← sub_sub, ih, hr]
    rw [show a - ((n : ℂ) + 1) = a - 1 - n by ring,
      Complex.cpow_sub _ _ (ofReal_ne_zero.mpr hx.ne'), Complex.cpow_natCast, div_eq_mul_inv]
    ring

theorem upperGamma_expansion : Specs.upperGamma_expansion := by
  intro N _ K hK
  let P := fun a : ℂ => ∏ j ∈ Finset.range N, (a - (j + 1 : ℂ))
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (f := P) (by unfold P; fun_prop)
  obtain ⟨C, X, hC, hX, h⟩ := upperGamma_uniform_bound _ (hK.image
    (show Continuous (fun a : ℂ => a - N) by fun_prop))
  refine ⟨(max M 1) * C, X, by positivity, hX, ?_⟩
  intro x hx a ha
  have hx0 := hX.trans_le hx
  rw [gamma_remainder a x hx0, norm_mul]
  refine (mul_le_mul ((hM a ha).trans (le_max_left M 1))
    (h x hx _ ⟨a, ha, rfl⟩) (norm_nonneg _) (by positivity)).trans ?_
  rw [sub_re, natCast_re, show a.re - N - 1 = a.re - 1 - N by ring,
    Real.rpow_sub hx0, Real.rpow_natCast, div_eq_mul_inv]
  exact le_of_eq (by ring)

theorem incompleteBeta_identities : Specs.incompleteBeta_identities := by
  intro u v z hu hv hz hz'
  have sub : uIcc 0 z ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le hz.le, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_right hz'.le
  have hi := betaIntegral_convergent hu hv
  have hl := hi.mono_set sub
  refine ⟨hl, ?_, ?_, ?_⟩
  · have ht := hi.mono_set (show uIcc z 1 ⊆ uIcc (0 : ℝ) 1 by
      rw [uIcc_of_le hz'.le, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc_left hz.le)
    unfold incompleteBeta betaIntegral
    rw [← intervalIntegral.integral_add_adjacent_intervals hl ht]
    congr 1
    have he := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1-z)
      (fun t : ℝ => (t : ℂ) ^ (u-1) * (1 - (t : ℂ)) ^ (v-1)) 1
    simpa [mul_comm] using he
  · have hu' : 0 < (u+1).re := by simp; linarith
    have hv' : 0 < (v+1).re := by simp; linarith
    unfold incompleteBeta
    rw [← intervalIntegral.integral_add ((betaIntegral_convergent hu' hv).mono_set sub)
      ((betaIntegral_convergent hu hv').mono_set sub)]
    apply intervalIntegral.integral_congr_Ioo_of_le hz.le
    intro t ht
    have hn := ofReal_ne_zero.mpr ht.1.ne'
    have hm : 1 - (t : ℂ) ≠ 0 := by
      exact sub_ne_zero.mpr (by exact_mod_cast (ht.2.trans hz').ne')
    simp only [add_sub_cancel_right, cpow_sub _ _ hn, cpow_sub _ _ hm, cpow_one]
    field_simp
    ring
  -- Adapt the product derivative in Mathlib Complex.betaIntegral_recurrence to [0,z].
  · let F : ℝ → ℂ := fun x => (x : ℂ) ^ u * (1 - (x : ℂ)) ^ v
    have hu' : 0 < re (u + 1) := by rw [add_re, one_re]; positivity
    have hv' : 0 < re (v + 1) := by rw [add_re, one_re]; positivity
    have hc : ContinuousOn F (Icc 0 1) := by
      refine (continuousOn_of_forall_continuousAt fun x hx => ?_).mul
          (continuousOn_of_forall_continuousAt fun x hx => ?_)
      · refine (continuousAt_cpow_const_of_re_pos (Or.inl ?_) hu).comp continuous_ofReal.continuousAt
        rw [ofReal_re]; exact hx.1
      · refine (continuousAt_cpow_const_of_re_pos (Or.inl ?_) hv).comp (by fun_prop)
        rw [sub_re, one_re, ofReal_re, sub_nonneg]
        exact hx.2
    have hder : ∀ x : ℝ, x ∈ Ioo (0 : ℝ) 1 →
        HasDerivAt F (u * ((x : ℂ) ^ (u - 1) * (1 - (x : ℂ)) ^ v) -
          v * ((x : ℂ) ^ u * (1 - (x : ℂ)) ^ (v - 1))) x := by
      intro x hx
      have U : HasDerivAt (fun y : ℂ => y ^ u) (u * (x : ℂ) ^ (u - 1)) ↑x := by
        have := @HasDerivAt.cpow_const _ _ _ u (hasDerivAt_id (x : ℂ)) (Or.inl ?_)
        · simp only [id_eq, mul_one] at this
          exact this
        · rw [id_eq, ofReal_re]; exact hx.1
      have V : HasDerivAt (fun y : ℂ => (1 - y) ^ v) (-v * (1 - (x : ℂ)) ^ (v - 1)) ↑x := by
        have A := @HasDerivAt.cpow_const _ _ _ v (hasDerivAt_id (1 - (x : ℂ))) (Or.inl ?_)
        swap; · rw [id, sub_re, one_re, ofReal_re, sub_pos]; exact hx.2
        simp_rw [id] at A
        have B : HasDerivAt (fun y : ℂ => 1 - y) (-1) ↑x := by
          apply HasDerivAt.const_sub; apply hasDerivAt_id
        convert! HasDerivAt.comp (↑x) A B using 1
        ring
      convert (U.mul V).comp_ofReal using 1
      ring
    have h₁ := ((betaIntegral_convergent hu hv').mono_set sub).const_mul u
    have h₂ := ((betaIntegral_convergent hu' hv).mono_set sub).const_mul v
    rw [add_sub_cancel_right] at h₁ h₂
    have ev := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hz.le
      (hc.mono (Icc_subset_Icc_right hz'.le))
      (fun x hx => hder x ⟨hx.1, hx.2.trans hz'⟩) (h₁.sub h₂)
    have hF : F 0 = 0 := by
      have hne : u ≠ 0 := by rintro rfl; simp at hu
      simp [F, zero_cpow hne]
    rw [hF, sub_zero, intervalIntegral.integral_sub h₁ h₂,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at ev
    simpa only [incompleteBeta, add_sub_cancel_right, F] using ev

end JointExpansions.AN14
