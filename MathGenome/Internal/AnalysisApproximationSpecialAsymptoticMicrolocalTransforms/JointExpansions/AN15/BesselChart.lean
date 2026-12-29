import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.D01_FOLD
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.BesselChart
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Batteries.Tactic.OpenPrivate

open Filter Metric Asymptotics
open scoped Topology ComplexConjugate
noncomputable section
namespace JointExpansions.AN15
open Specs.JointExpansions.AN15 (besselPhase besselScale inverseJacobian mixedFold foldOdd foldReal)
open private afst asnd dx dxAnalytic dxDeriv slice small from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.D01_FOLD
local notation "P" => ℂ × ℂ
local notation "O" => ((0,0) : P)

private lemma scale_pos : 0 < besselScale := Real.rpow_pos_of_pos (by norm_num) _

private lemma phaseD (s : ℂ) :
    deriv (fun x => besselPhase (x,s)) = fun x => 1 - (1+s)*Complex.cos x :=
  funext fun x => ((hasDerivAt_id' x).sub ((Complex.hasDerivAt_sin x).const_mul (1+s))).deriv

private lemma phaseInput : foldInput besselPhase (besselScale : ℂ)⁻¹ := by
  have h : deriv (deriv (fun x => besselPhase (x,0))) = Complex.sin := by
    rw [phaseD]
    ext1 x
    simp
  have d : iteratedDeriv 3 (fun x => besselPhase (x,0)) 0 = 1 := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,h]
    simp
  refine ⟨?_, by simp [phaseD], ?_, by simp [d], ?_⟩
  · unfold besselPhase
    exact afst.sub ((analyticAt_const.add asnd).mul (Complex.analyticAt_sin.comp afst))
  · rw [iteratedDeriv_succ, iteratedDeriv_one,h,Complex.sin_zero]
  · have e : besselScale ^ 3 = 2 := by
      unfold besselScale
      rw [← Real.rpow_mul_natCast (by norm_num)]
      norm_num
    rw [d,inv_pow,← Complex.ofReal_pow,e]
    simp

private lemma phaseMixed : mixedFold besselPhase = -1 := by
  simp [mixedFold,phaseD]

private lemma remainder {ζ : ℂ → ℂ} {b : ℂ} (a : AnalyticAt ℂ ζ 0)
    (z : ζ 0 = 0) (d : HasDerivAt ζ b 0) :
    (fun s => ζ s - b*s) =O[𝓝 (0 : ℂ)] (fun s => s^2) := by
  obtain ⟨F,hF,e⟩ := a.exists_eventuallyEq_sum_add_pow_mul 2
  have H := (isBigO_refl (fun s : ℂ => s^2) (𝓝 0)).mul (hF.continuousAt.tendsto.isBigO_one ℂ)
  simp only [mul_one] at H
  refine H.congr' ?_ (EventuallyEq.refl ..)
  filter_upwards [e] with s hs
  norm_num [Finset.sum_range_succ, Nat.factorial, iteratedDeriv_one, z, d.deriv, smul_eq_mul] at hs
  rw [hs]
  ring

private lemma realDerivative {f : ℂ → ℂ} {x d : ℂ} (hd : HasDerivAt f d x)
    (hx : conj x = x) (h : ∀ᶠ y in 𝓝 x, conj y = y → conj (f y) = f y) :
    conj d = d := by
  have H := hd.mul_const Complex.I
  rw [← Complex.conj_eq_iff_re.mp hx] at H
  have ht : Tendsto Complex.ofReal (𝓝 x.re) (𝓝 x) := by
    simpa only [Complex.conj_eq_iff_re.mp hx] using Complex.continuous_ofReal.tendsto x.re
  have e : (fun y : ℝ => (f y * Complex.I).re) =ᶠ[𝓝 x.re] fun _ => 0 := by
    filter_upwards [ht.eventually h] with y hy
    simp [Complex.conj_eq_iff_im.mp (hy (Complex.conj_ofReal y))]
  have he := H.real_of_complex.deriv.symm.trans e.deriv_eq
  simpa [Complex.conj_eq_iff_im] using he

private lemma jacD {X : P → ℂ} {p : P} (a : AnalyticAt ℂ X p) :
    HasDerivAt (fun u => X (u,p.2)) (inverseJacobian X p) p.1 :=
  (dxDeriv a).differentiableAt.hasDerivAt

private lemma jacAnalytic {X : P → ℂ} (a : AnalyticAt ℂ X O) :
    AnalyticAt ℂ (inverseJacobian X) O := by
  apply (dxAnalytic a).congr
  filter_upwards [a.eventually_analyticAt] with p hp
  exact (dxDeriv hp).deriv.symm

private lemma jacEven {X : P → ℂ} (a : AnalyticAt ℂ X O)
    (odd : ∀ᶠ p in 𝓝 O, X (-p.1,p.2) = -X p) :
    ∀ᶠ p in 𝓝 O, inverseJacobian X (-p.1,p.2) = inverseJacobian X p := by
  have ht : Tendsto (fun p : P => (-p.1,p.2)) (𝓝 O) (𝓝 O) := by
    simpa using (continuous_fst.neg.prodMk continuous_snd : Continuous
      (fun p : P => (-p.1,p.2))).tendsto O
  filter_upwards [a.eventually_analyticAt, ht.eventually a.eventually_analyticAt,
    odd.eventually_nhds] with p hp hn ho
  have d := (jacD hn).comp p.1 (hasDerivAt_id' p.1).neg
  have e := (d.congr_of_eventuallyEq (Filter.EventuallyEq.symm (slice ho))).unique (jacD hp).neg
  simpa using e

theorem besselChart : Specs.JointExpansions.AN15.besselChartType := by
  have hr : foldReal besselPhase (besselScale : ℂ)⁻¹ := by
    refine ⟨by simp, Eventually.of_forall ?_⟩
    intro p x s
    simp [besselPhase, ← Complex.sin_conj, x, s]
  have ho : foldOdd besselPhase := by
    apply Eventually.of_forall
    intro p
    simp [besselPhase]
    ring
  obtain ⟨A,ζ,t,X,h,d,i,_,_,real,odd⟩ := analyticFold _ _ phaseInput
  obtain ⟨g,ag,gl,gr⟩ := i (by simp [phaseMixed])
  obtain ⟨rz,rt,_⟩ := real hr
  obtain ⟨az,ot⟩ := odd ho
  simp only [phaseMixed,neg_neg,one_div,inv_inv] at d
  have chart := h
  obtain ⟨_,_,z,t0,dt,r,ρ,δ,hR,hρ,hδ,_,aζ,_,aX,H⟩ := h
  have a : AnalyticAt ℂ X O := aX O ⟨mem_ball_self hρ,mem_ball_self hδ⟩
  have x0 : X O = 0 := by
    obtain ⟨_,inj,right⟩ := H 0 (by simpa)
    obtain ⟨m,e⟩ := right 0 (by simpa)
    exact inj (by simpa [mem_ball] using m) (mem_ball_self hR) (e.trans t0.symm)
  have ox : ∀ᶠ p in 𝓝 O, X (-p.1,p.2) = -X p := by
    have T : Tendsto (fun p : P => (X p,p.2)) (𝓝 O) (𝓝 O) := by
      simpa only [x0] using a.continuousAt.tendsto.prodMk_nhds
        (continuous_snd.tendsto O)
    filter_upwards [T.eventually ot,(small hρ).prod_inl_nhds (0 : ℂ),
      (small hδ).prod_inr_nhds (0 : ℂ)] with p hp hu hs
    obtain ⟨_,inj,right⟩ := H _ hs
    obtain ⟨m,e⟩ := right _ hu
    obtain ⟨n,f⟩ := right (-p.1) (by simpa using hu)
    apply inj (by simpa [mem_ball] using n) (by simpa [mem_ball] using m)
    exact f.trans ((congrArg Neg.neg e.symm).trans hp.symm)
  have j : inverseJacobian X O = besselScale := by
    have D : HasDerivAt (fun x => t (x,0)) (besselScale : ℂ)⁻¹ (X O) := by
      rwa [x0]
    have e : (fun u : ℂ => t (X (u,0),0)) =ᶠ[𝓝 0] fun u => u := by
      filter_upwards [small hρ] with u hu
      exact ((H 0 (by simpa)).2.2 u hu).2
    have E := (D.comp (h := fun u : ℂ => X (u,0)) 0 (jacD a)).deriv.symm.trans e.deriv_eq
    have ne : (besselScale : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr scale_pos.ne'
    simpa [← mul_assoc,mul_inv_cancel₀ ne] using congrArg (fun z : ℂ => (besselScale : ℂ) * z) E
  refine ⟨A,ζ,g,t,X,chart,az,d,remainder (aζ _ (mem_ball_self hδ)) z d,ag,gl,gr,?_,
    ot.and ox,jacAnalytic a,j,jacEven a ox,?_⟩
  · filter_upwards [rz] with s hs e
    exact (hs e).2
  · have pos := (Complex.continuous_re.continuousAt.comp
        (jacAnalytic a).continuousAt).eventually
        (lt_mem_nhds (show 0 < (inverseJacobian X O).re by simpa [j] using scale_pos))
    filter_upwards [pos,rt.eventually_nhds,a.eventually_analyticAt] with p hp hq ap x s
    obtain ⟨u,v⟩ := hq.self_of_nhds x s
    refine ⟨u,v,realDerivative (jacD ap) x ?_,hp⟩
    filter_upwards [slice hq] with y hy ey
    exact (hy ey s).2

end JointExpansions.AN15
