import Mathlib.Analysis.Calculus.Deriv.Pow
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.D01_CUBIC_BOUND
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.C03_VANDER_CORPUT
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.CubicData
open Set MeasureTheory Filter intervalIntegral
namespace JointExpansions.AN15

private lemma cubicThird (ζ s x : ℝ) :
    iteratedDeriv 3 (fun y => s * realCubicPhase ζ y) x = s * 2 := by
  have d1 : deriv (fun y => s * realCubicPhase ζ y) = fun y => s * (y^2 - ζ) := by
    funext y
    have h := ((((hasDerivAt_id' y).pow 3).div_const 3).sub
      ((hasDerivAt_id' y).const_mul ζ)).const_mul s
    exact h.deriv.trans (by norm_num)
  have d2 : deriv (fun y : ℝ => s * (y^2 - ζ)) = fun y => s * (2*y) := by
    funext y
    convert ((((hasDerivAt_id' y).pow 2).sub_const ζ).const_mul s).deriv using 1
    ring
  rw [show 3 = 2 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_succ,
    iteratedDeriv_succ, iteratedDeriv_zero, d1, d2]
  simp

private lemma extendBound {A B K : ℝ} {f : ℝ → ℂ} (ab : A < B)
    (hf : IntegrableOn f (Icc A B))
    (h : ∀ u v, A < u → u < v → v < B → ‖∫ x in u..v, f x‖ ≤ K) :
    ‖∫ x in A..B, f x‖ ≤ K := by
  have left : ∀ u ∈ Ioo A B, ‖∫ x in u..B, f x‖ ≤ K := by
    intro u hu
    have hi : IntegrableOn f (uIcc u B) := by
      rw [uIcc_of_le hu.2.le]
      exact hf.mono_set (Icc_subset_Icc hu.1.le le_rfl)
    have hc := (continuousOn_primitive_interval hi).norm
    rw [uIcc_of_le hu.2.le, ← closure_Ioo hu.2.ne] at hc
    exact le_on_closure (fun v (hv : v ∈ Ioo u B) => h u v hu.1 hv.1 hv.2)
      hc continuousOn_const (by rw [closure_Ioo hu.2.ne]; exact ⟨hu.2.le, le_rfl⟩ : B ∈ closure (Ioo u B))
  rw [← uIcc_of_le ab.le] at hf
  have hc := (continuousOn_primitive_interval_left hf).norm
  rw [uIcc_of_le ab.le, ← closure_Ioo ab.ne] at hc
  exact le_on_closure left hc continuousOn_const
    (by rw [closure_Ioo ab.ne]; exact ⟨le_rfl, ab.le⟩ : A ∈ closure (Ioo A B))

theorem cubicBound : Specs.JointExpansions.AN15.cubicBound := by
  obtain ⟨C, hC, est⟩ := vanDerCorput 3 (by decide)
  refine ⟨C, hC, ?_⟩
  intro A B J b ζ L s hin hout hb hM hd hL hs
  have pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  let φ := fun x => s * realCubicPhase ζ x
  have hp : ContDiff ℝ 3 φ := by
    unfold φ realCubicPhase Specs.JointExpansions.AN15.realCubicPhase
    fun_prop
  let f := fun x => Complex.exp (Complex.I * L * φ x) * b x
  have ae : Ioo A B =ᵐ[volume] J := by
    have e : Ioo A B =ᵐ[volume] Icc A B := Ioo_ae_eq_Icc
    filter_upwards [e] with x hx
    exact propext ⟨fun h => hin h, fun h => hx.symm ▸ hout h⟩
  rw [setIntegral_congr_set ae.symm (f := f)]
  rcases lt_or_ge A B with ab | ba
  · have hf : ContinuousOn f (Ioo A B) :=
      (Complex.continuous_ofReal.comp_continuousOn hp.continuous.continuousOn
        |>.const_mul (Complex.I * L) |>.cexp).mul (hb.continuousOn.mono hin)
    have hi : IntegrableOn f (Ioo A B) := by
      obtain ⟨M, hm⟩ := hM
      refine IntegrableOn.of_bound (measure_Ioo_lt_top) (hf.aestronglyMeasurable
        measurableSet_Ioo) M ((ae_restrict_mem measurableSet_Ioo).mono ?_)
      intro x hx
      simpa [f, Complex.norm_exp] using
        (show ‖b x‖ ≤ M from hm (mem_image_of_mem _ (hin hx)))
    rw [setIntegral_congr_set Ioo_ae_eq_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le ab.le]
    refine extendBound ab (hi.congr_set_ae Ioo_ae_eq_Icc.symm) ?_
    intro u v hu uv hv
    have sub : Icc u v ⊆ J := fun x hx =>
      hin ⟨hu.trans_le hx.1, hx.2.trans_lt hv⟩
    have top : ∀ x ∈ Icc u v, 1 ≤ |iteratedDerivWithin 3 φ (Icc u v) x| := by
      intro x hx
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc uv) hp.contDiffAt hx,
        show iteratedDeriv 3 φ x = s * 2 from cubicThird ζ s x]
      rcases hs with rfl | rfl <;> norm_num
    have bound := est uv.le zero_lt_one pos hp.contDiffOn (hb.mono sub) top
    simp only [mul_one, Nat.cast_ofNat] at bound
    apply le_trans bound
    apply mul_le_mul_of_nonneg_left _ (show 0 ≤ C * L ^ (-1 / 3 : ℝ) by positivity)
    apply add_le_add
    · exact csSup_le ((nonempty_Icc.mpr uv.le).image _) fun _ hy =>
        le_csSup hM (image_mono sub hy)
    · have eq : (∫ x in u..v, ‖derivWithin b (Icc u v) x‖) =
          ∫ x in u..v, ‖derivWithin b J x‖ := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le uv.le]
        intro x hx
        exact congrArg norm (derivWithin_subset sub (uniqueDiffOn_Icc uv x hx)
          (hb.differentiableOn one_ne_zero x (sub hx)))
      rw [eq, intervalIntegral.integral_of_le uv.le]
      exact setIntegral_mono_set hd.norm (Eventually.of_forall fun _ => norm_nonneg _)
        (Eventually.of_forall fun _ hx => sub (Ioc_subset_Icc_self hx))
  · rw [Ioo_eq_empty_of_le ba, setIntegral_empty, norm_zero]
    have hn : 0 ≤ sSup ((fun x => ‖b x‖) '' J) :=
      Real.sSup_nonneg (by rintro _ ⟨x, _, rfl⟩; exact norm_nonneg _)
    exact mul_nonneg (by positivity) (add_nonneg hn
      (MeasureTheory.integral_nonneg fun x => norm_nonneg _))

end JointExpansions.AN15
