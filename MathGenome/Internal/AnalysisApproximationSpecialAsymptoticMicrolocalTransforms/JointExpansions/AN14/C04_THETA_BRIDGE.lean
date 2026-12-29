import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C04_THETA_BRIDGE
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.JacobiTheta
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.ThetaWeierstrass

open Complex Filter Set D12Complex.Ch22
open Specs.D12Complex.Ch22.WeierstrassSeries (weierstrassP)
open Specs.D12Complex.Ch22.HalfPeriodValues (branchValue halfPeriod)
open Specs.JointExpansions.AN14.Legendre
open scoped Real Topology
namespace JointExpansions.AN14

private lemma atPoint {f g : ℂ → ℂ} {z : ℂ}
    (hf : ContinuousAt f z) (hg : ContinuousAt g z)
    (h : f =ᶠ[𝓝[≠] z] g) : f z = g z :=
  tendsto_nhds_unique ((hf.continuousWithinAt (s := {z}ᶜ)).tendsto.congr' h)
    hg.continuousWithinAt.tendsto

private lemma quotientCont {k A z : ℂ} {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (hn : g (k*z) ≠ 0) :
    ContinuousAt (fun w => A * (f (k*w) / g (k*w))) z := by
  have hc : ContinuousAt (fun w => k*w) z := continuousAt_const.mul continuousAt_id
  exact continuousAt_const.mul ((hf.continuous.continuousAt.comp hc).div
    (hg.continuous.continuousAt.comp hc) hn)

set_option maxHeartbeats 800000 in
theorem thetaModuli : Specs.thetaModuli := by
  intro m hm
  let a := K m
  let b := K (1-m)
  let u := 2 * (a : ℂ)
  let v := 2 * I * b
  let τ := v/u
  let k : ℂ := π / u
  let E := branchValue u v
  obtain ⟨ha,hb,he,hd⟩ := rectangleNormalization.2 m hm
  change 0 < a at ha
  change 0 < b at hb
  rw [hd, one_pow, div_one] at he
  have er := (rectangleOrder a b ha hb).2.2.2.1
  have gap : E 2 - E 1 = (m : ℂ) := by
    change (E 2).re - (E 1).re = m at he
    have realE (i : Fin 3) : ((E i).re : ℂ) = E i := er i
    simpa only [ofReal_sub, realE] using congrArg ofReal he
  have hu : u ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr ha.ne')
  have hv : 0 < τ.im := by
    unfold τ
    rw [show u = ((2*a : ℝ) : ℂ) by simp [u], div_ofReal_im]
    simp [v]
    positivity
  obtain ⟨⟨x,hx,ex⟩,⟨y,hy,ey⟩,_,⟨S,_,_,hs⟩,_,⟨D,_,rd,hsd⟩⟩ := jacobiTheta m hm
  have t₂ : theta2 τ 0 ≠ 0 := ex.trans_ne (ofReal_ne_zero.mpr hx.ne')
  have t₃ : theta3 τ 0 ≠ 0 := ey.trans_ne (ofReal_ne_zero.mpr hy.ne')
  obtain ⟨d₁,_,d₃,d₄⟩ := ThetaBridge.diffs hv
  have e₁ : theta1 τ (π/2) = theta2 τ 0 := by simp [theta2]
  have e₄ : theta4 τ (π/2) = theta3 τ 0 := by
    rw [theta4, add_halves]
    simpa using (theta_realPeriod τ hv 0).2.2.1
  constructor
  · let z := halfPeriod u v 2
    have hz : k*z = π/2 + π*τ/2 := by
      change (π:ℂ) / u * ((u+v)/2) = π/2 + π*(v/u)/2
      field_simp
      <;> ring
    let c := I * (quarterNome τ)⁻¹ * exp (-I * (π/2))
    have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero I_ne_zero
      (inv_ne_zero (exp_ne_zero _))) (exp_ne_zero _)
    have h₁ : theta1 τ (k*z) = c * theta3 τ 0 := by
      rw [hz, (theta_halfShift τ hv _).1, e₄]
    have h₄ : theta4 τ (k*z) = c * theta2 τ 0 := by
      rw [hz, (theta_halfShift τ hv _).2, e₁]
    have hn : theta4 τ (k*z) ≠ 0 := h₄.trans_ne (mul_ne_zero hc t₂)
    have hp : ContinuousAt (weierstrassP u v) z :=
      ((WeierstrassSeries.periodPair hu hv).analyticOnNhd_weierstrassP z
        ((HalfPeriodValues.classes u v hu hv).2.1 2)).continuousAt
    have hm0 : (m : ℂ) ≠ 0 := ofReal_ne_zero.mpr hm.1.ne'
    have hgap : weierstrassP u v z - E 1 ≠ 0 := gap.trans_ne hm0
    have eq : (theta3 τ 0 / theta2 τ 0 * (theta1 τ (k*z) / theta4 τ (k*z)))^2 =
        1 / (weierstrassP u v z - E 1) := by
      apply atPoint ((quotientCont (A := theta3 τ 0 / theta2 τ 0) d₁ d₄ hn).pow 2)
        (continuousAt_const.div (hp.sub continuousAt_const) hgap)
      filter_upwards [hs z] with w hw
      exact (congrArg (fun t : ℂ => t^2) hw.2.1.symm).trans hw.1
    change _ = 1 / (E 2 - E 1) at eq
    rw [gap, h₁, h₄, mul_div_mul_left _ _ hc] at eq
    change (m : ℂ) = theta2 τ 0 ^ 4 / theta3 τ 0 ^ 4
    field_simp at eq ⊢
    exact eq
  · have ha' : k*a = π/2 := by
      have hn := ofReal_ne_zero.mpr ha.ne'
      unfold k u
      field_simp
    have hn : theta4 τ (k*a) ≠ 0 := by rw [ha',e₄]; exact t₃
    have eq : D a = theta4 τ 0 / theta3 τ 0 * (theta3 τ (k*a) / theta4 τ (k*a)) := by
      apply atPoint (rd a).1.continuousAt
        (quotientCont (A := theta4 τ 0 / theta3 τ 0) d₃ d₄ hn)
      filter_upwards [hsd a] with w hw
      exact hw.2.1
    have hk := (Jacobi.realInversion m hm.1 hm.2).2.2.2.2.1.2.2
    have de : D a = (Real.sqrt (1-m) : ℂ) := (rd a).2.trans (congrArg ofReal hk)
    rw [de] at eq
    have sq := congrArg (fun t : ℂ => t^2) eq
    change ((Real.sqrt (1-m) : ℂ))^2 =
      (theta4 τ 0 / theta3 τ 0 * (theta3 τ (k*a) / theta4 τ (k*a)))^2 at sq
    rw [← ofReal_pow, Real.sq_sqrt (sub_nonneg.mpr hm.2.le), ofReal_sub, ofReal_one,
      ha', e₄, show theta3 τ (π/2) = theta4 τ 0 by simp [theta4]] at sq
    change 1 - (m : ℂ) = theta4 τ 0 ^ 4 / theta3 τ 0 ^ 4
    rw [← div_pow, show 4 = 2 * 2 by decide, pow_mul, pow_two (theta4 τ 0 / theta3 τ 0)]
    exact sq

theorem thetaBridge : Specs.thetaBridge :=
  ⟨jacobiTheta, thetaModuli, thetaWeierstrass⟩

end JointExpansions.AN14
