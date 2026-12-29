import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.C01_04
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.SineTail
import Mathlib.MeasureTheory.Function.JacobianOneDim

open Filter MeasureTheory Topology Set Real
namespace JointExpansions.AN16
noncomputable section

private def signal (t : ℝ) : ℂ := sin (exp t)
private def tailKernel (s : ℂ) (u : ℝ) := (u : ℂ) ^ (-s - 1) * (sin u : ℂ)

private lemma pullbackExp (s : ℂ) (t : ℝ) :
    |exp t| • tailKernel s (exp t) = Complex.exp (-s*t) * signal t := by
  have h : (exp t : ℂ) ≠ 0 := by exact_mod_cast (exp_pos t).ne'
  rw [abs_of_pos (exp_pos t), Complex.real_smul, tailKernel,
    Complex.cpow_def_of_ne_zero h, ← Complex.ofReal_log (exp_pos t).le, log_exp,
    ← mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
  rw [show (t : ℂ) + t * (-s - 1) = -s*t by ring]
  rfl

private lemma cutoffExp (s : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    laplacePartial signal s R = ∫ u in (1 : ℝ)..exp R, tailKernel s u := by
  have h := integral_image_eq_integral_abs_deriv_smul (f' := exp)
    (measurableSet_Ioc (a := 0) (b := R))
    (fun x _ => (hasDerivAt_exp x).hasDerivWithinAt) exp_injective.injOn (tailKernel s)
  rw [image_exp_Ioc, exp_zero] at h
  rw [laplacePartial, intervalIntegral.integral_of_le hR,
    intervalIntegral.integral_of_le (one_le_exp_iff.mpr hR), h]
  simp only [pullbackExp]

private lemma absoluteExp (s : ℂ) :
    Integrable (fun t : ℝ => Complex.exp (-s*t) * signal t) halfLine ↔ 0 < s.re := by
  have h := integrableOn_image_iff_integrableOn_abs_deriv_smul (f' := exp)
    (measurableSet_Ioi (a := 0))
    (fun x _ => (hasDerivAt_exp x).hasDerivWithinAt) exp_injective.injOn (tailKernel s)
  rw [image_exp_Ioi, exp_zero] at h
  simp only [pullbackExp] at h
  exact h.symm.trans (sineTail s).2

private lemma ordinaryExp (s : ℂ) : OrdinaryConvergent signal s ↔ -1 < s.re := by
  have hi : InitialIntegrable signal := fun R _ =>
    (show Continuous signal by unfold signal; fun_prop).integrableOn_Icc
  rw [← (sineTail s).1]
  constructor
  · rintro ⟨L, _, h⟩
    refine ⟨L, (h.comp tendsto_log_atTop).congr' ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    rw [Function.comp_apply, cutoffExp s (log_nonneg hR), exp_log (by linarith)]
    rfl
  · rintro ⟨L, h⟩
    refine ⟨L, hi, (h.comp tendsto_exp_atTop).congr' ?_⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    exact (cutoffExp s hR).symm

private lemma infRealParts {α : Type} (r : α → ℝ) (hr : Function.Surjective r)
    (P : α → Prop) (a : ℝ) (hp : ∀ x, P x ↔ a < r x) :
    sInf ((fun x => (r x : EReal)) '' {x | P x}) = (a : EReal) := by
  apply le_antisymm
  · by_contra! h
    obtain ⟨b, hab, hb⟩ := EReal.exists_between_coe_real h
    obtain ⟨x, rfl⟩ := hr b
    exact hb.not_ge (sInf_le ⟨x, (hp x).mpr (EReal.coe_lt_coe_iff.mp hab), rfl⟩)
  · apply le_sInf
    rintro _ ⟨x, hx, rfl⟩
    exact EReal.coe_le_coe_iff.mpr ((hp x).mp hx).le

theorem separateAbscissas : Expected.separateAbscissas := by
  refine ⟨fun s => ⟨ordinaryExp s, absoluteExp s⟩, ?_, ?_⟩
  · change laplaceAbscissa signal = 0
    refine infRealParts id Function.surjective_id
      (fun c => Integrable (laplaceWeight c signal) halfLine) 0 ?_
    intro c
    unfold laplaceWeight
    simpa [Complex.real_smul, Complex.ofReal_exp] using absoluteExp (c : ℂ)
  · change ordinaryAbscissa signal = -1
    exact infRealParts Complex.re (fun c => ⟨(c : ℂ), rfl⟩)
      (OrdinaryConvergent signal) (-1) ordinaryExp

end
end JointExpansions.AN16
