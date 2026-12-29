import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C05_BESSEL_K_INTEGRAL
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.CoshK
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.LaplaceDecay
import Batteries.Tactic.OpenPrivate

open Complex Filter Set MeasureTheory Asymptotics
open scoped Topology
noncomputable section
namespace JointExpansions.AN14
namespace CoshIdentification
open private H op sl Sol constantW W from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.CoshK
open private Joint Joint.arg iJoint kJoint from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.CylinderRemoval

private lemma small {f : ℂ → ℂ} (hf : laplaceDecay f) :
    Tendsto (fun x : ℝ => (Real.sqrt x : ℂ) * f x) atTop (𝓝 0) ∧
    Tendsto (fun x : ℝ => (Real.sqrt x : ℂ) * deriv f x) atTop (𝓝 0) := by
  have he : Tendsto (fun x : ℝ => Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  constructor
  · have ht := hf.1.mul (continuous_ofReal.continuousAt.tendsto.comp he)
    rw [ofReal_zero, mul_zero] at ht
    apply ht.congr'
    refine Eventually.of_forall fun x => ?_
    simp only [Function.comp_apply, ofReal_mul, Real.exp_neg, ofReal_inv]
    field_simp [show (Real.exp x : ℂ) ≠ 0 by exact_mod_cast (Real.exp_pos x).ne']
  · have hs : (fun x : ℝ => (Real.sqrt x : ℂ)) =O[atTop] Real.sqrt := by
      refine isBigO_iff.mpr ⟨1, Eventually.of_forall fun x => ?_⟩
      simp
    apply (hs.mul hf.2).trans_tendsto
    apply he.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    field_simp

private lemma vanishing {ν : ℂ} {f g : ℂ → ℂ} (hf : Sol ν f) (hg : Sol ν g)
    (df : laplaceDecay f) (dg : laplaceDecay g) :
    ∀ z ∈ H, z * wronskian f g z = 0 := by
  obtain ⟨c,hc⟩ := constantW hf hg
  have ht := ((small df).1.mul (small dg).2).sub ((small df).2.mul (small dg).1)
  simp only [zero_mul, sub_zero] at ht
  have lim : Tendsto (fun _ : ℝ => c) atTop (𝓝 0) := by
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [← hc x hx, wronskian]
    have e : (Real.sqrt x : ℂ)^2 = x := by exact_mod_cast Real.sq_sqrt hx.le
    linear_combination (f x * deriv g x - deriv f x * g x) * e
  exact fun z hz => (hc z hz).trans (tendsto_nhds_unique tendsto_const_nhds lim)

private lemma decayK (ν : ℂ) : laplaceDecay (besselK ν) := by
  obtain ⟨hl,hd⟩ := coshSolution_decay ν
  constructor
  · apply hl.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [besselK_cosh ν x hx]
  · refine hd.congr' ?_ (EventuallyEq.rfl)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    have he : coshSolution ν =ᶠ[𝓝 (x:ℂ)] besselK ν := by
      filter_upwards [op.mem_nhds (show (x:ℂ) ∈ H from hx)] with z hz
      exact (besselK_cosh ν z hz).symm
    exact he.deriv_eq

private lemma laplace_eq (ν : ℂ) (hν : -1/2 < ν.re) :
    ∀ z ∈ H, laplaceSolution ν z = besselK ν z := by
  have hi : Sol ν (besselI ν) := ⟨(Joint.arg iJoint ν).mono (fun _ => sl),
    fun z hz => (first_ode ν z (sl hz)).2⟩
  have hk : Sol ν (besselK ν) := ⟨(Joint.arg kJoint ν).mono (fun _ => sl),
    fun z hz => (second_ode ν z (sl hz)).2⟩
  have hl : Sol ν (laplaceSolution ν) := ⟨fun z hz =>
    (laplaceSolution_holomorphic ν z hν hz).differentiableWithinAt,
    fun z hz => laplaceSolution_equation ν z hν hz⟩
  have dk := decayK ν
  have dl := laplaceSolution_decay ν hν
  have hv := vanishing hk hl dk dl
  obtain ⟨b,hb⟩ := constantW hl hi
  have he (z : ℂ) (hz : z ∈ H) : laplaceSolution ν z = b * besselK ν z := by
    have hw := W ν z hz
    have ha := hv z hz
    rw [← hb z hz]
    unfold wronskian at *
    linear_combination laplaceSolution ν z * hw + besselI ν z * ha
  have ht : Tendsto (fun x : ℝ => ↑(Real.sqrt x * Real.exp x) * laplaceSolution ν x)
      atTop (𝓝 (b * (Real.sqrt (Real.pi/2) : ℂ))) := by
    apply (dk.1.const_mul b).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [he x hx]
    ring
  have hb1 : b = 1 := by
    apply mul_right_cancel₀ (show (Real.sqrt (Real.pi/2) : ℂ) ≠ 0 by exact_mod_cast (Real.sqrt_pos.2 (by positivity : 0 < Real.pi/2)).ne')
    rw [one_mul]
    exact tendsto_nhds_unique ht dl.1
  intro z hz
  rw [he z hz, hb1, one_mul]

end CoshIdentification

theorem besselK_integrals : Specs.besselK_integrals :=
  ⟨fun ν z hz => ⟨coshKernel_integrable ν z hz, besselK_cosh ν z hz⟩,
   fun ν z hz hν => ⟨laplaceKernel_integrable ν z hν hz,
     (CoshIdentification.laplace_eq ν hν z hz).symm⟩,
   besselK_pos⟩

end JointExpansions.AN14
