import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.BesselChart
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.BesselAction
import Batteries.Tactic.OpenPrivate

open Filter Metric
open scoped Topology ComplexConjugate
noncomputable section
namespace JointExpansions.AN14
open Specs.JointExpansions.AN15
open AN15
open private dx dxAnalytic dxDeriv slice small alongParam from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.D01_FOLD
open private phaseD scale_pos from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.BesselChart
local notation "P" => ℂ × ℂ
local notation "O" => ((0,0) : P)

private lemma estimate {t : P → ℂ} {c : ℝ} (hc : 0 < c)
    (a : AnalyticAt ℂ t O) (d : HasDerivAt (fun x => t (x,0)) (c : ℂ) 0)
    (odd : ∀ᶠ p in 𝓝 O, t (-p.1,p.2) = -t p) :
    ∀ᶠ p in 𝓝 O, ‖t p - p.1 * (c : ℂ)‖ ≤ c/2 * ‖p.1‖ := by
  have h := a.hasStrictFDerivAt.isLittleO.bound (half_pos hc)
  have T : Tendsto (fun p : P => (p,((0,p.2) : P))) (𝓝 O) (𝓝 (O,O)) :=
    (continuous_id.prodMk (continuous_const.prodMk continuous_snd)).tendsto O
  have e : fderiv ℂ t O (1,0) = c := (dxDeriv a).unique d
  filter_upwards [T.eventually h, (alongParam odd).prod_inr_nhds (0 : ℂ)] with p hp ho
  have z : t (0,p.2) = 0 := by
    simp only [neg_zero] at ho
    exact neg_eq_self.mp ho.symm
  have m : p - ((0,p.2) : P) = p.1 • ((1,0) : P) := by ext <;> simp
  simp only [z,sub_zero,m,map_smul,smul_eq_mul,e,norm_smul] at hp
  simpa [Prod.norm_def] using hp

private lemma branch {u w : ℂ} {c x y : ℝ} (hc : 0 < c) (hx : 0 < x)
    (hw : ‖w‖ = 1) (hs : u^2 = w^2 * ↑y)
    (he : ‖u - w * ↑x * ↑c‖ ≤ c/2 * ‖w * ↑x‖) :
    0 < y ∧ u = w * ↑(Real.sqrt y) := by
  have hn : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; norm_num)
  let v := u / w
  have h : ‖v - ↑x * ↑c‖ ≤ c/2*x := by
    rw [← one_mul ‖_‖, ← hw, ← norm_mul]
    rw [mul_sub,show w * v = u by exact mul_div_cancel₀ _ hn,← mul_assoc]
    simpa [norm_mul,hw,abs_of_pos hx] using he
  have hp := (abs_le.mp ((Complex.abs_re_le_norm _).trans h)).1
  simp at hp
  have hv : 0 < v.re := by nlinarith [mul_pos hx hc]
  have q : v^2 = ↑y := by
    unfold v
    rw [div_pow,hs,mul_div_cancel_left₀ _ (pow_ne_zero _ hn)]
  have hi := congrArg Complex.im q
  simp [pow_two] at hi
  have vi : v.im = 0 := by
    apply (mul_eq_zero.mp (show v.re * v.im = 0 by nlinarith)).resolve_left hv.ne'
  have hr := congrArg Complex.re q
  simp [pow_two,vi] at hr
  have E : y = v.re^2 := by nlinarith
  rw [E,Real.sqrt_sq hv.le,show (v.re : ℂ) = v by apply Complex.ext <;> simp [vi]]
  exact ⟨pow_pos hv _, (mul_div_cancel₀ _ hn).symm⟩

private lemma critical {t : P → ℂ} {ζ : ℂ → ℂ} {c : ℝ}
    (hc : 0 < c) (a : AnalyticAt ℂ t O)
    (d : HasDerivAt (fun x => t (x,0)) (c : ℂ) 0)
    (odd : ∀ᶠ p in 𝓝 O, t (-p.1,p.2) = -t p)
    (eq : ∀ᶠ p in 𝓝 O, besselPhase p = t p ^ 3 / 3 - ζ p.2 * t p) :
    ∀ᶠ p in 𝓝 O, (1+p.2)*Complex.cos p.1 = 1 →
      t p ^ 2 = ζ p.2 ∧ besselPhase p = -(2/3) * t p ^ 3 ∧
      ‖t p - p.1 * (c : ℂ)‖ ≤ c/2 * ‖p.1‖ := by
  have dc : dx t O = c := (dxDeriv a).unique d
  have ne := (dxAnalytic a).continuousAt.eventually_ne
    (show dx t O ≠ 0 by rw [dc]; exact Complex.ofReal_ne_zero.mpr hc.ne')
  filter_upwards [estimate hc a d odd,ne,eq.eventually_nhds,a.eventually_analyticAt]
    with p hp hn e ap h
  have D := dxDeriv ap
  have E : (fun x => besselPhase (x,p.2)) =ᶠ[𝓝 p.1]
      (fun x => t (x,p.2)^3 / 3 - ζ p.2 * t (x,p.2)) := slice e
  have F := E.deriv_eq.trans (((D.pow 3).div_const 3).sub (D.const_mul (ζ p.2))).deriv
  simp only [phaseD,h,sub_self] at F
  have q : t p ^ 2 = ζ p.2 := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (t p ^ 2 - ζ p.2) * dx t p = 0 from ?_)).resolve_right hn
    rw [F]
    norm_num
    ring
  refine ⟨q,?_,hp⟩
  rw [e.self_of_nhds,← q]
  ring

private lemma rightPhase {z : ℝ} (hz : 1 < z) :
    let x := Real.arccos (1/z)
    (1 + (↑(z-1) : ℂ)) * Complex.cos ↑x = 1 ∧
    besselPhase (↑x,↑(z-1)) = ↑(x - Real.sqrt (z^2-1)) := by
  dsimp only
  have h : 0 < z := by linarith
  have e : z * Real.sqrt (1-(1/z)^2) = Real.sqrt (z^2-1) := by
    calc
      _ = Real.sqrt (z^2) * Real.sqrt (1-(1/z)^2) := by rw [Real.sqrt_sq h.le]
      _ = _ := by rw [← Real.sqrt_mul (sq_nonneg _)]; congr 1; field_simp
  unfold besselPhase
  simp only [← Complex.ofReal_cos,← Complex.ofReal_sin,Real.sin_arccos,
    Real.cos_arccos (by linarith [show 0 < 1/z by positivity] : -1 ≤ 1/z) (div_le_one_of_le₀ hz.le h.le),
    show 1 + ((z : ℂ)-1) = ↑z by ring,← Complex.ofReal_mul,e,
    mul_one_div_cancel h.ne',Complex.ofReal_one,Complex.ofReal_sub,and_self,eq_self]

private lemma leftPhase {z : ℝ} (h : 0 < z) (hz : z < 1) :
    let x := Real.arcosh (1/z)
    (1 + (↑(z-1) : ℂ)) * Complex.cos (Complex.I * ↑x) = 1 ∧
    besselPhase (Complex.I * ↑x,↑(z-1)) = Complex.I * ↑(x - Real.sqrt (1-z^2)) := by
  dsimp only
  have k := (one_lt_div h).mpr hz
  have e : z * Real.sqrt ((1/z)^2-1) = Real.sqrt (1-z^2) := by
    calc
      _ = Real.sqrt (z^2) * Real.sqrt ((1/z)^2-1) := by rw [Real.sqrt_sq h.le]
      _ = _ := by rw [← Real.sqrt_mul (sq_nonneg _)]; congr 1; field_simp
  unfold besselPhase
  simp only [mul_comm Complex.I,Complex.cos_mul_I,Complex.sin_mul_I,
    ← Complex.ofReal_cosh,← Complex.ofReal_sinh,Real.cosh_arcosh k.le,Real.sinh_arcosh k.le,
    show 1 + ((z : ℂ)-1) = ↑z by ring,← mul_assoc,← Complex.ofReal_mul,
    e,mul_one_div_cancel h.ne',Complex.ofReal_one,Complex.ofReal_sub,eq_self,true_and]
  ring

private lemma upperAction {x r u : ℝ}
    (h : Complex.I * ↑(x-r) = -(2/3) * (Complex.I * ↑u)^3) :
    2/3*u^3 = x-r := by
  rw [mul_pow,pow_succ Complex.I 2,Complex.I_sq] at h
  apply Complex.ofReal_injective
  apply mul_left_cancel₀ Complex.I_ne_zero
  rw [h]
  push_cast
  ring

theorem besselAction : Specs.JointExpansions.AN14.besselActionType := by
  intro A ζ t X chart az d real odd Z
  obtain ⟨_,_,z0,_,dt,r,ρ,δ,hr,_,hδ,_,aζ,atChart,_,H⟩ := chart
  have a : AnalyticAt ℂ t O := atChart O ⟨mem_ball_self hr, mem_ball_self hδ⟩
  have eq : ∀ᶠ p in 𝓝 O, besselPhase p = t p ^ 3 / 3 - ζ p.2 * t p := by
    filter_upwards [(small hr).prod_inl_nhds (0 : ℂ), (small hδ).prod_inr_nhds (0 : ℂ),
      az.prod_inr_nhds (0 : ℂ)] with p hp hs ha
    exact ((H _ hs).1 _ hp).trans (by rw [ha,zero_add]; rfl)
  rw [← Complex.ofReal_inv] at dt
  have hc := inv_pos.mpr scale_pos
  have C := critical hc a dt odd eq
  have D : HasDerivAt ζ (besselScale : ℂ) (↑((1:ℝ)-1)) := by simpa using d
  have an : AnalyticAt ℝ Z 1 := by
    have inner : AnalyticAt ℝ (fun z : ℝ => (↑(z-1) : ℂ)) 1 :=
      (Complex.ofRealCLM.analyticAt _).comp (analyticAt_id.sub analyticAt_const)
    have aq : AnalyticAt ℂ ζ (↑((1:ℝ)-1)) := aζ _ (by simpa using hδ)
    exact (Complex.reCLM.analyticAt _).comp (aq.restrictScalars.comp (f := fun z : ℝ => (↑(z-1) : ℂ)) inner)
  refine ⟨by simp [Z,z0],?_,?_⟩
  · simpa [Function.comp_def,Z] using D.real_of_complex.comp (h := fun x : ℝ => x-1)
      1 ((hasDerivAt_id' (1 : ℝ)).sub_const 1)
  have ts : Tendsto (fun z : ℝ => (↑(z-1) : ℂ)) (𝓝 1) (𝓝 0) := by
    simpa using (show Continuous (fun z : ℝ => (↑(z-1) : ℂ)) by fun_prop).tendsto 1
  have tr : Tendsto (fun z : ℝ => (↑(Real.arccos (1/z)) : ℂ)) (𝓝 1) (𝓝 0) := by
    have h : ContinuousAt (fun z : ℝ => (↑(Real.arccos (1/z)) : ℂ)) 1 := by fun_prop (disch := norm_num)
    simpa using h.tendsto
  have tl : Tendsto (fun z : ℝ => Complex.I * ↑(Real.arcosh (1/z))) (𝓝 1) (𝓝 0) := by
    have h : ContinuousAt (fun z : ℝ => Complex.I * ↑(Real.arcosh (1/z))) 1 := by
      unfold Real.arcosh
      fun_prop (disch := norm_num)
    simpa [Real.arcosh_zero] using h.tendsto
  have B := (an.eventually_analyticAt.and (ts.eventually real)).and
    (((tr.prodMk_nhds ts).eventually C).and
      (((tl.prodMk_nhds ts).eventually C).and (lt_mem_nhds (show (0:ℝ) < 1 by norm_num))))
  obtain ⟨ε,hε,b⟩ := Metric.mem_nhds_iff.mp B
  refine ⟨ε/2,half_pos hε,fun z hz => ?_⟩
  obtain ⟨⟨az',rz⟩,R,L,hz0⟩ := b (show z ∈ ball (1:ℝ) ε by
    rw [mem_ball,Real.dist_eq]; linarith)
  have ez : ζ ↑(z-1) = ↑(Z z) := (Complex.conj_eq_iff_re.mp (rz (Complex.conj_ofReal _))).symm
  refine ⟨az',ez,?_,?_⟩
  · intro h
    obtain ⟨cosx,f⟩ := rightPhase h
    obtain ⟨q,v,e⟩ := R cosx
    have xp := Real.arccos_pos.mpr ((div_lt_one hz0).mpr h)
    obtain ⟨pos,u⟩ := branch (u := t (↑(Real.arccos (1/z)),↑(z-1))) (w := 1)
      (y := Z z) hc xp (norm_one) (by simpa using q.trans ez) (by simpa using e)
    rw [one_mul] at u
    refine ⟨pos,u,?_⟩
    have E := f.symm.trans v
    rw [u] at E
    apply Complex.ofReal_injective
    push_cast at E ⊢
    linear_combination E
  · intro h
    obtain ⟨cosx,f⟩ := leftPhase hz0 h
    obtain ⟨q,v,e⟩ := L cosx
    have xp := Real.arcosh_pos ((one_lt_div hz0).mpr h)
    obtain ⟨pos,u⟩ := branch (y := -Z z) hc xp Complex.norm_I
      (by rw [Complex.I_sq,Complex.ofReal_neg,neg_one_mul,neg_neg]; exact q.trans ez) e
    refine ⟨neg_pos.mp pos,u,?_⟩
    have E := f.symm.trans v
    rw [u] at E
    exact upperAction E

end JointExpansions.AN14
