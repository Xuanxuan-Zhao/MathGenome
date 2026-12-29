import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C03_BESSEL_SECOND
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.CylinderRemoval
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C01_REFLECTION
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.PathConnected
import Batteries.Tactic.OpenPrivate

open Complex Filter Set
open scoped Topology Real ComplexConjugate
noncomputable section
namespace JointExpansions.AN14
open private Joint Joint.arg localConv regular jJoint iJoint yJoint kJoint realFirst from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.CylinderRemoval

private lemma scaled_const {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f slitPlane)
    (hg : DifferentiableOn ℂ g slitPlane)
    (he : ∀ z ∈ slitPlane, ∃ c : ℂ,
      z^2 * deriv (deriv f) z + z * deriv f z + c * f z = 0 ∧
      z^2 * deriv (deriv g) z + z * deriv g z + c * g z = 0) :
    ∃ a, ∀ z ∈ slitPlane, z * wronskian f g z = a := by
  have hd (z : ℂ) (hz : z ∈ slitPlane) :
      HasDerivAt (fun w => w * wronskian f g w) 0 z := by
    have hm := isOpen_slitPlane.mem_nhds hz
    have d := (hasDerivAt_id' z).mul
      ((((hf.differentiableAt hm).hasDerivAt).mul
        (((hg.deriv isOpen_slitPlane).differentiableAt hm).hasDerivAt)).sub
      ((((hf.deriv isOpen_slitPlane).differentiableAt hm).hasDerivAt).mul
        (hg.differentiableAt hm).hasDerivAt))
    obtain ⟨c,h,k⟩ := he z hz
    convert d using 1
    · rfl
    apply mul_left_cancel₀ (slitPlane_ne_zero hz)
    simp only [Pi.sub_apply, Pi.mul_apply]
    linear_combination g z * h - f z * k
  exact isOpen_slitPlane.exists_is_const_of_deriv_eq_zero
    (starConvex_one_slitPlane.isPathConnected one_mem_slitPlane).isConnected.isPreconnected
    (f := fun w => w * wronskian f g w)
    (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hd w hw).deriv)

private lemma scaled_deriv (ν : ℂ) {f u : ℂ → ℂ} (hu : Differentiable ℂ u)
    (hf : ∀ z ∈ slitPlane, f z = (z/2)^ν * u z) {z : ℂ} (hz : z ∈ slitPlane) :
    z * deriv f z = (z/2)^ν * (ν * u z + z * deriv u z) := by
  have e : f =ᶠ[𝓝 z] fun w => (w/2)^ν * u w := (isOpen_slitPlane.eventually_mem hz).mono hf
  have hh : z/2 ∈ slitPlane := by simpa [slitPlane] using hz
  have d := (((hasDerivAt_id' z).div_const 2).cpow_const (c := ν) hh).fun_mul (hu z).hasDerivAt
  have hn := slitPlane_ne_zero hz
  rw [e.deriv_eq, d.deriv, cpow_sub _ _ (div_ne_zero hn (by norm_num)), cpow_one]
  field_simp
  <;> ring

private lemma opposite (s ν : ℂ) (hn : orderSin ν ≠ 0)
    {F : ℂ → ℂ → ℂ} (hF : Joint F)
    (hf : ∀ a z : ℂ, z ∈ slitPlane → F a z = (z/2)^a * cylinderCore s a z)
    (he : ∀ a z : ℂ, z ∈ slitPlane →
      z^2 * deriv (deriv (F a)) z + z * deriv (F a) z + (-s*z^2 - a^2) * F a z = 0)
    (z : ℂ) (hz : z ∈ slitPlane) :
    z * wronskian (F ν) (F (-ν)) z = -2 * orderSin ν / π := by
  obtain ⟨a,ha⟩ := scaled_const (Joint.arg hF ν) (Joint.arg hF (-ν)) fun w hw =>
    ⟨-s*w^2 - ν^2, he ν w hw, by simpa using he (-ν) w hw⟩
  let u := cylinderCore s ν
  let v := cylinderCore s (-ν)
  have hu : Differentiable ℂ u := fun w =>
    ((cylinder_core s ν).1 w (mem_univ _)).differentiableAt
  have hv : Differentiable ℂ v := fun w =>
    ((cylinder_core s (-ν)).1 w (mem_univ _)).differentiableAt
  let B := fun w : ℂ => u w * (-ν * v w + w * deriv v w) -
    (ν * u w + w * deriv u w) * v w
  have hb (w : ℂ) (hw : w ∈ slitPlane) : B w = a := by
    rw [← ha w hw, wronskian, mul_sub, mul_left_comm w, ← mul_assoc w,
      scaled_deriv ν hu (hf ν) hw, scaled_deriv (-ν) hv (hf (-ν)) hw,
      hf ν w hw, hf (-ν) w hw]
    have hp : (w/2)^ν * (w/2)^(-ν) = 1 := by
      rw [← cpow_add _ _ (div_ne_zero (slitPlane_ne_zero hw) (by norm_num)), add_neg_cancel,
        cpow_zero]
    change B w = (w/2)^ν * u w * ((w/2)^(-ν) * (-ν * v w + w * deriv v w)) -
      (w/2)^ν * (ν * u w + w * deriv u w) * ((w/2)^(-ν) * v w)
    calc
      _ = ((w/2)^ν * (w/2)^(-ν)) * B w := by rw [hp, one_mul]
      _ = _ := by unfold B; ring
  have hc : Continuous B := by
    have := hu.continuous
    have hv' := hv.continuous
    have hud := hu.deriv.continuous
    have hvd := hv.deriv.continuous
    unfold B
    fun_prop
  have ht : Tendsto ofReal (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
    simpa using (continuous_ofReal.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  have h0 : B 0 = a := tendsto_nhds_unique_of_eventuallyEq
    (hc.continuousAt.tendsto.comp ht) tendsto_const_nhds
    (eventually_mem_nhdsWithin.mono fun x hx => hb x (ofReal_mem_slitPlane.mpr hx))
  have hn' : ν ≠ 0 := by rintro rfl; simp [orderSin] at hn
  rw [ha z hz, ← h0]
  unfold B u v
  rw [(cylinder_core s ν).2.1, (cylinder_core s (-ν)).2.1, add_comm 1 ν,
    Gamma_add_one ν hn', ← sub_eq_add_neg]
  calc
    _ = -2 * ν / (ν * (Gamma ν * Gamma (1 - ν))) := by ring
    _ = _ := by
      rw [Gamma_mul_Gamma_one_sub]
      unfold orderSin
      rw [← mul_div_assoc, div_div_eq_mul_div] <;> field_simp

private lemma extendW {F G : ℂ → ℂ → ℂ} (hf : Joint F) (hg : Joint G)
    (ν z c : ℂ) (hz : z ∈ slitPlane)
    (he : ∀ w, orderSin w ≠ 0 → wronskian (F w) (G w) z = c) :
    wronskian (F ν) (G ν) z = c := by
  have lim {U : ℂ → ℂ → ℂ} (h : Joint U) :
      Tendsto (fun w => U w z) (𝓝[≠] ν) (𝓝 (U ν z)) ∧
      Tendsto (fun w => deriv (U w) z) (𝓝[≠] ν) (𝓝 (deriv (U ν) z)) := by
    have hu := localConv (F := U) isOpen_slitPlane ν
      (nhdsWithin_le_nhds (s := {ν}ᶜ)) fun t ht => (h (ν,t) ht).continuousAt
    exact ⟨hu.tendsto_at hz,
      (hu.deriv (Eventually.of_forall (Joint.arg h)) isOpen_slitPlane).tendsto_at hz⟩
  exact tendsto_nhds_unique_of_eventuallyEq
    (((lim hf).1.mul (lim hg).2).sub ((lim hf).2.mul (lim hg).1))
    tendsto_const_nhds ((regular ν).mono he)

private lemma linearW {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℂ g z) (a b : ℂ) :
    wronskian f (fun w => a * f w + b * g w) z = b * wronskian f g z := by
  unfold wronskian
  rw [((hf.hasDerivAt.const_mul a).fun_add (hg.hasDerivAt.const_mul b)).deriv]
  ring

theorem bessel_second : Specs.bessel_second := by
  refine ⟨second_formula, second_limits, second_joint, second_ode, second_even, ?_, ?_⟩
  · intro ν z hz
    have hm := isOpen_slitPlane.mem_nhds hz
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have hZ := slitPlane_ne_zero hz
    have hj (a : ℂ) := (Joint.arg jJoint a).differentiableAt hm
    have hi (a : ℂ) := (Joint.arg iJoint a).differentiableAt hm
    have hy : wronskian (besselJ ν) (besselY ν) z = 2 / (π * z) := by
      apply extendW jJoint yJoint ν z _ hz
      intro w hw
      have ho := opposite (-1) w hw jJoint
        (fun a t ht => (cylinder_expansion a t ht).1)
        (fun a t ht => by simpa using (first_ode a t ht).1) z hz
      have e : besselY w = fun t => cos (π*w) / orderSin w * besselJ w t +
          (-1 / orderSin w) * besselJ (-w) t := by
        funext t
        simp only [besselY, orderQuot, ite_eq_right hw, yNum]
        ring
      rw [e, linearW (hj w) (hj (-w)), (eq_div_iff hZ).mpr
        (show wronskian (besselJ w) (besselJ (-w)) z * z = _ from (mul_comm _ _).trans ho)]
      field_simp
      <;> ring
    refine ⟨hy, ?_, ?_⟩
    · apply extendW iJoint kJoint ν z _ hz
      intro w hw
      have ho := opposite 1 w hw iJoint (fun _ _ _ => rfl)
        (fun a t ht => by linear_combination (first_ode a t ht).2) z hz
      have e : besselK w = fun t => (-(π/2 : ℂ) / orderSin w) * besselI w t +
          (π/2 : ℂ) / orderSin w * besselI (-w) t := by
        funext t
        simp only [besselK, orderQuot, ite_eq_right hw, kNum]
        ring
      rw [e, linearW (hi w) (hi (-w)), (eq_div_iff hZ).mpr
        (show wronskian (besselI w) (besselI (-w)) z * z = _ from (mul_comm _ _).trans ho)]
      field_simp
      <;> ring
    · have dy := ((Joint.arg yJoint ν).differentiableAt hm).hasDerivAt.const_mul I
      have dj := (hj ν).hasDerivAt
      calc
        _ = -2 * I * wronskian (besselJ ν) (besselY ν) z := by
          unfold wronskian hankelH1 hankelH2
          rw [(dj.fun_add dy).deriv, (dj.fun_sub dy).deriv]
          ring
        _ = _ := by rw [hy]; ring
  · intro ν x hx
    simp [hankelH1, hankelH2, (realFirst ν x hx).1, (second_real ν x hx).1, sub_eq_add_neg]

end JointExpansions.AN14
