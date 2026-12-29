import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.TurningDerivative
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.BesselLocalization
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C03_AIRY
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.D01_UNIFORM_REAL
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

open Filter Metric Set MeasureTheory Complex
open scoped Topology ContDiff Real
noncomputable section
namespace JointExpansions.AN14
open _root_.Specs.JointExpansions.AN14 _root_.Specs.JointExpansions.AN15
open Division Transfer AN15.Airy
namespace Turning
set_option maxHeartbeats 1000000

private def c : ℂ := (2 * (π : ℂ))⁻¹

private def D (n : ℕ) (w : ℂ) := c * (∫ x : ℝ in -π..π,
  exp (I * (n * (x : ℂ) - w * Real.sin x)) * (-I * Real.sin x))

private lemma circle (n : ℕ) (w : ℝ) :
    HasDerivAt (fun u : ℝ => besselJ n u) (D n w) w := by
  let F := fun (u x : ℝ) => exp (I * (n * (x : ℂ) - (u : ℂ) * Real.sin x))
  let G := fun (u x : ℝ) => F u x * (-I * Real.sin x)
  have hf (u : ℝ) : Continuous (F u) := by unfold F; fun_prop
  have hg (u : ℝ) : Continuous (G u) := by unfold G F; fun_prop
  have bd (u x : ℝ) : ‖G u x‖ ≤ 1 := by
    simp [G,F,Complex.norm_exp,-Complex.ofReal_sin]
    exact Real.abs_sin_le_one x
  have hd (u x : ℝ) : HasDerivAt (fun v => F v x) (G u x) u := by
    have d := ((((hasDerivAt_id' u).ofReal_comp.mul_const (Real.sin x : ℂ)).const_sub
      (n * (x : ℂ))).const_mul I).cexp
    convert d using 1
    simp [G,F]
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := F) (F' := G) (bound := fun _ => (1 : ℝ)) (univ_mem : Set.univ ∈ 𝓝 w)
    (.of_forall fun u => (hf u).aestronglyMeasurable)
    ((hf w).intervalIntegrable (-π) π) (hg w).aestronglyMeasurable
    (.of_forall fun x _ u _ => bd u x) intervalIntegrable_const
    (.of_forall fun x _ u _ => hd u x)
  simp_rw [integerCircle n]
  exact h.2.const_mul c

private lemma scaled (n : ℕ) (q τ : ℝ) :
    HasDerivAt (fun u : ℝ => (q : ℂ) * besselJ n (n + (u : ℂ) * q))
      ((q : ℂ)^2 * D n (n + (τ : ℂ) * q)) τ := by
  have h := ((circle n (n + τ*q)).scomp τ
    (((hasDerivAt_id' τ).mul_const q).const_add (n : ℝ))).const_mul (q : ℂ)
  simp only [Function.comp_def, ofReal_add, ofReal_natCast, ofReal_mul, ofReal_one,Complex.real_smul] at h
  convert h using 1
  ring

private lemma profile {ζ B : ℂ → ℂ} (az : AnalyticAt ℂ ζ 0)
    (z : ζ 0 = 0) (dz : HasDerivAt ζ (besselScale : ℂ) 0)
    (ab : AnalyticAt ℂ B 0) (b : B 0 = -I * (besselScale : ℂ)^2)
    (T : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ s in 𝓝 (0 : ℂ), ∀ τ : ℂ, ‖τ‖ ≤ T →
      ∀ L : ℂ, L * s = τ →
        ‖B (ζ s) * (-I) * deriv Ai (-(L * ζ s)) -
          (-(besselScale : ℂ)^2 * deriv Ai (-(besselScale : ℂ) * τ))‖ ≤ K * ‖s‖ := by
  obtain ⟨F,aF,e⟩ := az.exists_eventuallyEq_sum_add_pow_mul 2
  let f := fun p : ℂ × ℂ => B (ζ p.1) * (-I) *
    deriv Ai (-(besselScale + p.1 * F p.1 : ℂ) * p.2)
  have a : AnalyticAt ℂ (B ∘ ζ) 0 := (show AnalyticAt ℂ B (ζ 0) by rwa [z]).comp az
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp
    (a.eventually_analyticAt.and aF.eventually_analyticAt)
  let S := closedBall (0 : ℂ) (r/2) ×ˢ closedBall (0 : ℂ) T
  have hf : LocallyLipschitzOn S f := by
    intro p hp
    obtain ⟨a₁,a₂⟩ := h (show p.1 ∈ ball (0 : ℂ) r from
      lt_of_le_of_lt (mem_closedBall.mp hp.1) (by linarith))
    have ai := airyNormalization.2.2.1.1.deriv.analyticAt
    have af : AnalyticAt ℂ f p :=
      ((a₁.comp analyticAt_fst).mul analyticAt_const).mul
        ((ai _).comp (((analyticAt_const.add
          (analyticAt_fst.mul (a₂.comp analyticAt_fst))).neg).mul analyticAt_snd))
    obtain ⟨k,t,ht,hk⟩ := (af.contDiffAt (n := 1)).exists_lipschitzOnWith
    exact ⟨k,t,mem_nhdsWithin_of_mem_nhds ht,hk⟩
  obtain ⟨K,hK⟩ := hf.exists_lipschitzOnWith_of_compact
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  refine ⟨K,K.coe_nonneg,?_⟩
  filter_upwards [e, closedBall_mem_nhds (0 : ℂ) (half_pos hr)] with s hs hsr
  intro τ hτ L hL
  have ht : τ ∈ closedBall (0 : ℂ) T := by simpa using hτ
  have H := hK.dist_le_mul (s,τ) ⟨hsr,ht⟩ (0,τ)
    ⟨mem_closedBall_self (by positivity),ht⟩
  norm_num [Finset.sum_range_succ, Nat.factorial, iteratedDeriv_one, z, dz.deriv, smul_eq_mul] at hs
  have E : -(L * ζ s) = -(besselScale + s * F s : ℂ) * τ := by
    rw [hs,← hL]; ring
  have E' : B (ζ 0) * -I = -(besselScale : ℂ)^2 := by
    rw [z,b]; linear_combination (besselScale : ℂ)^2 * I_sq
  rw [E]
  simp only [f,E'] at H
  simpa [Prod.dist_eq,dist_eq_norm_sub] using H

private lemma oddZero {R d η : ℝ} {a H : Hol} {A B : ℂ → ℂ}
    (hR : 0 < R) (hdR : d < R^2) (he : d < η)
    (odd : ∀ p ∈ domain R η, a (-p.1,p.2) = -a p)
    (h : step R d a A B H) (z : ℂ) (hz : ‖z‖ < d) : A z = 0 := by
  have aux (u : ℂ) (hu : ‖u‖ < R) : a (-u,z) = -a (u,z) :=
    odd (u,z) ⟨by simpa using hu,by simpa using hz.trans he⟩
  by_cases h0 : z = 0
  · subst z
    rw [h.2.2.2.1]
    have t := aux 0 (by simpa)
    rw [neg_zero] at t
    linear_combination t / 2
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq z zero_lt_two
  have hr : ‖u‖ < R := by
    have hsq := hz.trans hdR
    rw [← hu, norm_pow] at hsq
    nlinarith [norm_nonneg u]
  rw [(h.2.2.1 z u hz h0 hu).1,aux u hr]
  simp

private lemma linearCoeff {X : Hol} {g : ℂ → ℂ} (hg : g 0 = 0)
    (ax : AnalyticAt ℂ X (0,0)) (x : X (0,0) = 0)
    (j : inverseJacobian X (0,0) = besselScale) :
    deriv (fun u => -I * sin (X (u,g 0)) * inverseJacobian X (u,g 0)) 0 =
      -I * (besselScale : ℂ)^2 := by
  have a : AnalyticAt ℂ (fun u => X (u,0)) 0 := ax.comp₂ (f := fun u : ℂ => u) (g := fun _ => 0) analyticAt_id analyticAt_const
  have dx : HasDerivAt (fun u => X (u,0)) (besselScale : ℂ) 0 :=
    j ▸ a.differentiableAt.hasDerivAt
  have dj := a.deriv.differentiableAt.hasDerivAt
  rw [hg]
  have H := (((Complex.hasDerivAt_sin _).comp 0 dx).const_mul (-I)).mul dj
  simp only [Function.comp_def] at H
  unfold inverseJacobian at *
  refine H.deriv.trans ?_
  rw [x,dx.deriv]
  simp
  ring

private lemma combine {q U V : ℝ} {x y w : ℂ} (hq : 1 ≤ q) (hu : 0 ≤ U)
    (hx : ‖x - c*y‖ ≤ U / (q^3)^2)
    (hy : ‖y - w‖ ≤ V / q^3 * q⁻¹) :
    ‖(q : ℂ)^2 * x - (q : ℂ)^2 * (c*w)‖ ≤ (U + ‖c‖*V) * (q^2)⁻¹ := by
  have qp : 0 < q := by linarith
  have h1 : U / (q^3)^2 ≤ U / q^4 :=
    div_le_div_of_nonneg_left hu (by positivity)
      (by rw [← pow_mul]; exact pow_le_pow_right₀ hq (by decide))
  have h2 : V / q^3 * q⁻¹ = V / q^4 := by field_simp
  rw [h2] at hy
  rw [← mul_sub,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg qp.le]
  calc
    _ ≤ q^2 * (U / q^4 + ‖c‖ * (V / q^4)) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      refine (norm_sub_le_norm_sub_add_norm_sub x (c*y) (c*w)).trans
        (add_le_add (hx.trans h1) ?_)
      rw [← mul_sub,norm_mul]
      exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)
    _ = _ := by field_simp

private lemma pair {n q z : ℝ} (b : ℂ) (hq : 0 < q) (hn : 0 < n)
    (h : n ^ (2/3 : ℝ) = q^2) :
    (q : ℂ)^2 * (c * airyPair 0 b z n) =
    b * (-I) * deriv Ai (-((q : ℂ)^2 * z)) := by
  unfold c airyPair
  rw [Real.rpow_neg hn.le (2/3), h]
  push_cast
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  field_simp
  ring

end Turning
open Turning

set_option maxHeartbeats 1800000 in
theorem turningDerivative : turningDerivativeType := by
  intro T hT
  obtain ⟨A,ζ,g,t,X,χ,R,η,r,Z,δ,chart,_,dz,_,oddX,_,jac,inv,_,hr,hrR,hZ,hZη,hη,hδ,
    sm,supp,one,real,loc⟩ := besselLocalization
  let a : Hol := fun p => inverseJacobian X (p.1,g p.2)
  let b : Hol := fun p => -I * sin (X (p.1,g p.2)) * a p
  obtain ⟨_,ab,odd,ext⟩ := loc
  obtain ⟨d,hZd,hdη,hdR,f,α,β,H,f0,steps,expansion,_⟩ :=
    AN15.uniformReal R η r Z b χ hr hrR hZ.le hZη (hZη.trans hη) ab sm supp one
  have st : step R d b (α 0) (β 0) (H 0) := f0 ▸ (steps 0).2.1
  have z0 := chart.2.2.1
  have g0 := inv.self_of_nhds
  rw [z0] at g0
  obtain ⟨_,_,_,_,hp,he,_,az,_,ax,_⟩ := chart.2.2.2.2.2
  have x0 : X (0,0) = 0 := by
    have h := oddX.self_of_nhds.2
    simp only [neg_zero] at h
    linear_combination h / 2
  have b0 : β 0 0 = -I * (besselScale : ℂ)^2 := by
    rw [st.2.2.2.2.1]
    exact linearCoeff g0 (ax _ ⟨mem_ball_self hp,mem_ball_self he⟩) x0 jac
  obtain ⟨K,hK,prof⟩ := profile (az _ (mem_ball_self he)) z0 dz
    (st.1.2.1 _ (mem_ball_self (hZ.trans hZd))) b0 T
  obtain ⟨U,hU,ex⟩ := ext 2
  obtain ⟨V,hV,app⟩ := expansion 1 le_rfl
  obtain ⟨ε,hε,hsmall⟩ := Metric.mem_nhds_iff.mp prof
  have tend : Tendsto (fun n : ℕ => T * (n : ℝ)^(-(2/3 : ℝ))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 2/3 by norm_num)).comp
      tendsto_natCast_atTop_atTop).const_mul T
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((eventually_ge_atTop (1 : ℕ)).and
    (tend.eventually (gt_mem_nhds (lt_min hε hδ))))
  refine ⟨U + ‖c‖*V + K*T, by positivity, N, ?_⟩
  intro n hn τ hτ
  obtain ⟨hn1,small⟩ := hN n hn
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn1
  have np : 0 < (n : ℝ) := by linarith
  let q := (n : ℝ) ^ (1/3 : ℝ)
  have hq : 1 ≤ q := Real.one_le_rpow hn' (by norm_num)
  have qp : 0 < q := by linarith
  have q3 : q^3 = n := by
    unfold q
    rw [← Real.rpow_mul_natCast np.le]
    norm_num
  have q2 : (n : ℝ)^(2/3 : ℝ) = q^2 := by
    unfold q
    rw [← Real.rpow_mul_natCast np.le]
    norm_num
    <;> ring_nf
  have iq : (n : ℝ)^(-(2/3 : ℝ)) = (q^2)⁻¹ := by rw [Real.rpow_neg np.le,q2]
  let s := τ * (q^2)⁻¹
  have hs : ‖(s : ℂ)‖ ≤ T * (q^2)⁻¹ := by
    rw [norm_real,Real.norm_eq_abs,show s = τ * (q^2)⁻¹ from rfl,abs_mul,abs_of_pos (by positivity : 0 < (q^2)⁻¹)]
    gcongr
  rw [iq] at small
  have sd : |s| ≤ δ := by simpa using (hs.trans (small.le.trans (min_le_right _ _)))
  have stau : (q : ℂ)^2 * s = (τ : ℂ) := by
    unfold s
    push_cast
    have : (q : ℂ) ≠ 0 := by exact_mod_cast qp.ne'
    field_simp
  have est := hsmall (show (s : ℂ) ∈ ball 0 ε by
    simpa using hs.trans_lt (lt_min_iff.mp small).1)
    τ (by simpa using hτ) _ stau
  obtain ⟨ez,hz,_⟩ := real s sd
  let z := (ζ s).re
  have hz' : ‖(z : ℂ)‖ < d := by simpa [z] using hz.trans_lt hZd
  have zero := oddZero (hr.trans hrR) hdR hdη (fun p hp => (odd p hp).2) st z hz'
  have hy := app z n hz hn'
  simp only [Finset.sum_range_one,pow_zero,one_mul,zero,pow_one] at hy
  rw [neg_div,Real.rpow_neg np.le (1/3)] at hy
  have hx := (ex n s hn1 sd).2
  change ‖D n (n * (1 + (s : ℂ))) - c * (∫ u : ℝ,
    wave z n u * (χ u * b (u,ζ s)))‖ ≤ U / (n : ℝ)^2 at hx
  have wz : ζ s = (z : ℂ) := ez
  rw [wz] at hx
  have q3c : (n : ℂ) = (q : ℂ)^3 := by exact_mod_cast q3.symm
  have arg : (n : ℂ) + τ * (q : ℂ) = n * (1 + (s : ℂ)) := by
    rw [q3c,← stau]; ring
  have der := scaled n q τ
  refine ⟨der.differentiableAt,?_⟩
  rw [der.deriv,arg,iq]
  rw [wz] at est
  rw [← pair _ qp np q2] at est
  rw [add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((q : ℂ)^2 * (c * airyPair 0 (β 0 z) z n)) _).trans (add_le_add ?_ ?_)
  · have eq : U / (n : ℝ)^2 = U / (q^3)^2 := by rw [q3]
    rw [eq] at hx
    have eq2 : V / (n : ℝ) = V / q^3 := by rw [q3]
    rw [eq2] at hy
    exact combine hq hU hx hy
  · exact est.trans (by rw [mul_assoc]; gcongr)
end JointExpansions.AN14
