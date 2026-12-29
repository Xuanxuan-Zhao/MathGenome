import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.KummerRight
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C02_KUMMER
import Batteries.Tactic.OpenPrivate

open Complex Filter Topology Set MeasureTheory
namespace JointExpansions.AN14
noncomputable section
open private abel wt H opH from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C02_KUMMER
open private jd J from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.TricomiIntegral

private def L (a c : ℂ) (x t : ℝ) :=
  exp (-(t:ℂ)) * (t:ℂ)^(a-1) * ((x+t : ℝ):ℂ)^c

-- Scale the unnormalized integral on a strip where the last power decreases.
private lemma limitJ (a c : ℂ) (hc : c.re ≤ 0) (hs : 0 < (a+c).re) :
    Tendsto (fun x : ℝ => (x:ℂ)^(a+c) * J a c x) (𝓝[>] 0) (𝓝 (Gamma (a+c))) := by
  have h : Tendsto (fun x => ∫ t in Ioi (0:ℝ), L a c x t) (𝓝[>] 0)
      (𝓝 (Gamma (a+c))) := by
    rw [Gamma_eq_integral hs, GammaIntegral]
    apply tendsto_integral_filter_of_dominated_convergence _ _ _ (Real.GammaIntegral_convergent hs)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : 0 < t := ht
      have ht0 := ofReal_ne_zero.mpr ht'.ne'
      have hh : Tendsto (fun x : ℝ => ((x+t : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (t:ℂ)) := by
        simpa [Function.comp_def] using (continuous_ofReal.tendsto (0+t)).comp
          ((tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)).add_const t)
      rw [show a+c-1 = a-1+c by ring, cpow_add _ _ ht0, ofReal_exp, ofReal_neg, ← mul_assoc]
      exact (hh.cpow (tendsto_const_nhds (x := c)) (Or.inl ht')).const_mul _
    · exact Eventually.of_forall fun x => by unfold L; fun_prop
    · filter_upwards [self_mem_nhdsWithin] with x hx
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : 0 < t := ht
      have hx' : 0 < x := hx
      simp only [L, norm_mul, norm_exp, neg_re, ofReal_re, norm_cpow_eq_rpow_re_of_pos ht',
        norm_cpow_eq_rpow_re_of_pos (add_pos hx' ht'), sub_re, one_re, add_re]
      rw [show a.re+c.re-1 = a.re-1+c.re by ring, Real.rpow_add ht', ← mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos ht' (by linarith) hc) (by positivity)
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : 0 < x := hx
  have e := integral_comp_mul_left_Ioi (L a c x) 0 hx'
  rw [mul_zero, Complex.real_smul, ofReal_inv, ← div_eq_inv_mul, eq_div_iff
    (ofReal_ne_zero.mpr hx'.ne')] at e
  unfold J
  rw [← e, ← integral_mul_const, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht' : 0 < t := ht
  change L a c x (x*t) * x = _ * (exp (-(x:ℂ)*t) * (t:ℂ)^(a-1) * ((1+t : ℝ):ℂ)^c)
  unfold L
  have hn := ofReal_ne_zero.mpr hx'.ne'
  rw [show x+x*t = x*(1+t) by ring, ofReal_mul, ofReal_mul, mul_cpow_ofReal_nonneg hx'.le (by positivity : 0 ≤ 1+t),
    mul_cpow_ofReal_nonneg hx'.le ht'.le, cpow_sub a 1 hn, cpow_one,
    cpow_add _ _ hn, neg_mul]
  field_simp

private lemma ud {a z : ℂ} (b : ℂ) (ha : 0 < a.re) (hz : 0 < z.re) :
    HasDerivAt (tricomiU a b) ((Gamma a)⁻¹ * -J (a+1) (b-a-1) z) z :=
  (jd (b-a-1) ha hz).const_mul (Gamma a)⁻¹

private lemma uDiff {a : ℂ} (b : ℂ) (ha : 0 < a.re) :
    DifferentiableOn ℂ (tricomiU a b) H :=
  fun _ hz => (ud b ha hz).differentiableAt.differentiableWithinAt

private lemma nz {z : ℂ} (hz : 0 < z.re) : z ≠ 0 := by rintro rfl; simp at hz

private lemma stripW {a b : ℂ} (ha : 0 < a.re) (hb : 1 < b.re) (hc : b.re < a.re+1)
    (h : allowed b) (z : ℂ) (hz : 0 < z.re) :
    wt b z * wronskian (kummerM a b) (tricomiU a b) z = -Gamma b / Gamma a := by
  obtain ⟨dm,m0,em⟩ := kummer_solution a b h
  obtain ⟨d,hd⟩ := abel (a := a) (b := b) dm.differentiableOn (uDiff b ha)
    (fun w _ => em w) (fun w hw => tricomi_equation a b w ha hw)
  rw [hd z hz]
  have ht : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hn : (b-a-1).re ≤ 0 := by simp; linarith
  have h1 := limitJ a (b-a-1) hn (by simp; linarith)
  have h2 := limitJ (a+1) (b-a-1) hn (by simp; linarith)
  rw [show a+1+(b-a-1) = b by ring] at h2
  have hm := (dm.continuous.tendsto 0).comp ht
  rw [m0] at hm
  have hd' := (dm.deriv.continuous.tendsto 0).comp ht
  have he := ht.neg.cexp.mul ((hm.mul (h2.neg.const_mul (Gamma a)⁻¹)).sub
    (hd'.mul ((ht.mul h1).const_mul (Gamma a)⁻¹)))
  simp only [neg_zero, exp_zero, one_mul, zero_mul, mul_zero, sub_zero,
    mul_neg, inv_mul_eq_div, ← neg_div] at he
  apply tendsto_nhds_unique (tendsto_const_nhds (x := d) (f := 𝓝[>] (0:ℝ)))
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : 0 < (x:ℂ).re := hx
  rw [← hd x hx', wt, wronskian, (ud b ha hx').deriv]
  change exp _ * (_ * _ - _ * _) = _ * (_ * _ - _ * ((Gamma a)⁻¹ * J a (b-a-1) x))
  simp only [Function.comp_apply, show a+(b-a-1) = b-1 by ring, cpow_sub _ _ (nz hx'), cpow_one]
  field_simp [nz hx']

open private m_jet germ_eq rise_succ from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.KummerSeries

private lemma riseShift (a : ℂ) (n : ℕ) : rising a (n+1) = a * rising (a+1) n := by
  induction n with
  | zero => simp [rising_eq_prod]
  | succ n ih => rw [rise_succ, ih, rise_succ (a+1)]; push_cast; ring

private lemma allowNext {b : ℂ} (h : allowed b) : allowed (b+1) := by
  intro n e
  apply h (n+1)
  push_cast
  linear_combination e

private lemma mShift (a b z : ℂ) (h : allowed b) :
    deriv (kummerM a b) z / Gamma b = a * regularizedKummerM (a+1) (b+1) z := by
  have h' := allowNext h
  have d := (kummer_solution a b h).1.deriv
  have d' := (kummer_solution (a+1) (b+1) h').1
  have dg : Differentiable ℂ (fun w => a/b * kummerM (a+1) (b+1) w) :=
    d'.const_mul _
  have e : deriv (kummerM a b) =ᶠ[𝓝 0] fun w => a/b * kummerM (a+1) (b+1) w := by
    apply germ_eq (d.analyticAt _) (dg.analyticAt _)
    intro n
    rw [← iteratedDeriv_succ', iteratedDeriv_const_mul_field, m_jet _ _ h, m_jet _ _ h',
      riseShift, riseShift, mul_div_mul_comm]
  have eq := (d.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_eventuallyEq
    (dg.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ (mem_univ _) e (mem_univ z)
  rw [eq, kummer_regularized_eq _ _ _ h', Gamma_add_one _ (by simpa using h 0)]
  simp only [div_eq_mul_inv, mul_inv]
  ring

private lemma duParam {a z : ℂ} (ha : 0 < a.re) (hz : 0 < z.re) :
    Differentiable ℂ (fun b => tricomiU a b z) := by
  intro b
  have h : DifferentiableAt ℂ (fun w : ℂ => (a,w,z)) b := by fun_prop
  exact (tricomi_holomorphic a b z ha hz).comp (f := fun w : ℂ => (a,w,z)) b h

private lemma duDeriv {a z : ℂ} (ha : 0 < a.re) (hz : 0 < z.re) :
    Differentiable ℂ (fun b => deriv (tricomiU a b) z) := by
  have ha' : 0 < (a+1).re := by simp; linarith
  have e : (fun b => deriv (tricomiU a b) z) =
      fun b => -a * tricomiU (a+1) (b+1) z := by
    funext b
    rw [(ud b ha hz).deriv]
    change _ = -a * ((Gamma (a+1))⁻¹ * J (a+1) (b+1-(a+1)-1) z)
    rw [show b+1-(a+1)-1 = b-a-1 by ring, Gamma_add_one _ (nz ha)]
    field_simp [nz ha]
  rw [e]
  exact ((duParam ha' hz).comp (differentiable_id.add_const 1)).const_mul _

private lemma dr {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (z : ℂ) :
    Differentiable ℂ (fun b => regularizedKummerM (f b) (g b) z) :=
  kummer_regularized_entire.comp (f := fun b => (f b,g b,z))
    (hf.prodMk (hg.prodMk (differentiable_const z)))

private lemma extendEq {f g : ℂ → ℂ} {x : ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (he : f =ᶠ[𝓝 x] g) (b : ℂ) : f b = g b :=
  (hf.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_eventuallyEq
    (hg.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ (mem_univ _) he (mem_univ b)

private lemma allowInt {b : ℂ} (h : ∀ n : ℤ, b ≠ n) : allowed b := by
  intro n
  simpa using h (-(n:ℤ))

private lemma allowPos {b : ℂ} (h : 0 < b.re) : allowed b := by
  rintro n rfl
  simp at h
  exact (Nat.cast_nonneg n) |>.not_gt h

theorem kummer_wronskian_right : Specs.kummer_wronskian_right := by
  intro a b z ha hb hz
  let f := fun w => wt w z * (regularizedKummerM a w z * deriv (tricomiU a w) z -
      a * regularizedKummerM (a+1) (w+1) z * tricomiU a w z)
  have df : Differentiable ℂ f := by
    have dp : Differentiable ℂ (fun w : ℂ => wt w z) := by
      simp only [wt, cpow_def_of_ne_zero (nz hz)]
      fun_prop
    exact dp.mul (((dr (differentiable_const a) differentiable_id z).mul (duDeriv ha hz)).sub
      (((dr (differentiable_const (a+1)) (differentiable_id.add_const 1) z).const_mul a).mul
        (duParam ha hz)))
  have ef (w : ℂ) (hw : allowed w) :
      f w = wt w z * wronskian (kummerM a w) (tricomiU a w) z / Gamma w := by
    unfold f wronskian
    rw [kummer_regularized_eq _ _ _ hw, ← mShift _ _ _ hw]
    ring
  have e : f b = -1 / Gamma a := by
    apply extendEq (x := 1+a/2) df (differentiable_const _)
    filter_upwards [continuous_re.continuousAt (Ioo_mem_nhds
      (show 1 < (1+a/2).re by simp; linarith)
      (show (1+a/2).re < a.re+1 by simp; linarith))] with w hw
    have h := allowPos (lt_trans zero_lt_one hw.1)
    rw [ef w h, stripW ha hw.1 hw.2 h z hz]
    field_simp [Gamma_ne_zero h]
  rw [ef b (allowInt hb), div_eq_iff (Gamma_ne_zero (allowInt hb)), wt, exp_neg] at e
  rw [cpow_neg]
  have hp : z^b ≠ 0 := cpow_ne_zero_iff.mpr (.inl (nz hz))
  field_simp [hp, exp_ne_zero, Gamma_ne_zero_of_re_pos ha] at e ⊢
  linear_combination e

private def twist (b : ℂ) (y : ℂ → ℂ) (z : ℂ) := z^(1-b) * y z

private lemma dt {z : ℂ} (b : ℂ) {y : ℂ → ℂ} (hy : DifferentiableAt ℂ y z)
    (hz : 0 < z.re) :
    HasDerivAt (twist b y) ((1-b) * z^(-b) * y z + z^(1-b) * deriv y z) z := by
  simpa only [sub_right_comm (1:ℂ) b 1, sub_self, zero_sub, mul_one] using!
    ((hasDerivAt_id' z).cpow_const (c := 1-b) (Or.inl hz)).mul hy.hasDerivAt

private lemma twistSol {a b : ℂ} {y : ℂ → ℂ} (hy : DifferentiableOn ℂ y H)
    (ey : ∀ z ∈ H, kummerOperator (1+a-b) (2-b) y z = 0) :
    DifferentiableOn ℂ (twist b y) H ∧ ∀ z ∈ H, kummerOperator a b (twist b y) z = 0 := by
  have dy := fun z hz => (hy z hz).differentiableAt (opH.mem_nhds hz)
  refine ⟨fun z hz => (dt b (dy z hz) hz).differentiableAt.differentiableWithinAt, ?_⟩
  intro z hz
  have de : deriv (twist b y) =ᶠ[𝓝 z] fun w =>
      (1-b) * w^(-b) * y w + w^(1-b) * deriv y w := by
    filter_upwards [opH.mem_nhds hz] with w hw using (dt b (dy w hw) hw).deriv
  have dy' := ((hy.deriv opH) z hz).differentiableAt (opH.mem_nhds hz)
  have dp (c : ℂ) := (hasDerivAt_id' z).cpow_const (c := c) (Or.inl hz)
  have dd := ((((dp (-b)).const_mul (1-b)).mul (dy z hz).hasDerivAt).add
    ((dp (1-b)).mul dy'.hasDerivAt)).congr_of_eventuallyEq de
  have e := ey z hz
  unfold kummerOperator at e ⊢
  rw [dd.deriv, de.eq_of_nhds]
  simp only [twist, show 1-b-1 = -b by ring, cpow_sub _ _ (nz hz),
    cpow_neg, cpow_one]
  have hn : z^b ≠ 0 := cpow_ne_zero_iff.mpr (.inl (nz hz))
  field_simp [hn, nz hz]
  linear_combination z * e

private lemma transform {a b : ℂ} (ha : 0 < a.re) (hc : 0 < (1+a-b).re) :
    EqOn (twist b (tricomiU (1+a-b) (2-b))) (tricomiU a b) H := by
  obtain ⟨hd,he⟩ := twistSol (a := a) (b := b) (uDiff (2-b) hc)
    (fun z hz => tricomi_equation _ _ z hc hz)
  apply tricomi_unique a b ha _ hd he
  refine (tricomi_normalization _ (2-b) hc).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [show 1+a-b = a+(1-b) by ring, cpow_add _ _ (ofReal_ne_zero.mpr hx.ne'), mul_assoc]
  rfl

private lemma basisW {a b z : ℂ} (hb : allowed b) (hc : allowed (2-b)) (hz : 0 < z.re) :
    wronskian (kummerM a b) (twist b (kummerM (1+a-b) (2-b))) z =
      (1-b) * exp z * z^(-b) := by
  let m := kummerM a b
  let n := kummerM (1+a-b) (2-b)
  obtain ⟨dm,m0,em⟩ := kummer_solution a b hb
  obtain ⟨dn,n0,en⟩ := kummer_solution (1+a-b) (2-b) hc
  obtain ⟨dt',et⟩ := twistSol (a := a) (b := b) dn.differentiableOn (fun z _ => en z)
  obtain ⟨d,hd⟩ := abel (a := a) (b := b) dm.differentiableOn dt' (fun w _ => em w) et
  let f := fun w => exp (-w) * (m w * ((1-b)*n w + w * deriv n w) - deriv m w * (w*n w))
  have hf : Continuous f := by
    have hm : Continuous m := dm.continuous
    have hn : Continuous n := dn.continuous
    have hm' : Continuous (deriv m) := dm.deriv.continuous
    have hn' : Continuous (deriv n) := dn.deriv.continuous
    unfold f
    fun_prop
  have ed : f 0 = d := by
    have ht : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    apply tendsto_nhds_unique ((hf.tendsto 0).comp ht)
    refine (tendsto_const_nhds (x := d)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : 0 < (x:ℂ).re := hx
    rw [← hd x hx', wt, wronskian, (dt b (dn _) hx').deriv]
    simp only [Function.comp_apply, f, m, n, twist, cpow_sub _ _ (nz hx'), cpow_one, cpow_neg]
    have hn : (x:ℂ)^b ≠ 0 := cpow_ne_zero_iff.mpr (.inl (nz hx'))
    field_simp [hn]
  simp [f,m,n,m0,n0] at ed
  have h := hd z hz
  rw [← ed, wt, exp_neg] at h
  rw [cpow_neg]
  have hp : z^b ≠ 0 := cpow_ne_zero_iff.mpr (.inl (nz hz))
  field_simp [hp, exp_ne_zero] at h ⊢
  linear_combination h

private lemma nonintTwo {b : ℂ} (hb : ∀ n : ℤ, b ≠ n) : ∀ n : ℤ, 2-b ≠ n := by
  intro n e
  apply hb (2-n)
  push_cast
  linear_combination -e

private lemma otherW {a b z : ℂ} (ha : 0 < a.re) (hb : ∀ n : ℤ, b ≠ n)
    (hc : 0 < (1+a-b).re) (hz : 0 < z.re) :
    wronskian (twist b (kummerM (1+a-b) (2-b))) (tricomiU a b) z =
      -Gamma (2-b) * exp z * z^(-b) / Gamma (1+a-b) := by
  have he : tricomiU a b =ᶠ[𝓝 z] twist b (tricomiU (1+a-b) (2-b)) := by
    filter_upwards [opH.mem_nhds hz] with w hw using (transform ha hc hw).symm
  have h := nonintTwo hb
  have dm := (kummer_solution (1+a-b) (2-b) (allowInt h)).1
  have e := kummer_wronskian_right _ _ z hc h hz
  have du := (ud (2-b) hc hz).differentiableAt
  unfold wronskian at e ⊢
  rw [he.deriv_eq, he.eq_of_nhds, (dt b (dm z) hz).deriv, (dt b du hz).deriv]
  unfold twist
  rw [show -(2-b) = b-1-1 by ring, cpow_sub _ _ (nz hz), cpow_sub _ _ (nz hz), cpow_one] at e
  rw [cpow_sub _ _ (nz hz), cpow_one, cpow_neg]
  have hp : z^b ≠ 0 := cpow_ne_zero_iff.mpr (.inl (nz hz))
  field_simp [hp, nz hz, Gamma_ne_zero_of_re_pos hc] at e ⊢
  linear_combination e

private lemma recGamma (b : ℂ) (h : b ≠ 1) : Gamma b = (b-1) * Gamma (b-1) := by
  simpa using Gamma_add_one (b-1) (sub_ne_zero.mpr h)

private lemma connLocal {a b z : ℂ} (ha : 0 < a.re) (hb : ∀ n : ℤ, b ≠ n)
    (hc : 0 < (1+a-b).re) (hz : 0 < z.re) :
    tricomiU a b z =
      Gamma (1-b) / Gamma (1+a-b) * kummerM a b z +
      Gamma (b-1) / Gamma a * z ^ (1-b) * kummerM (1+a-b) (2-b) z := by
  have h1 : b ≠ 1 := by simpa using hb 1
  have e := basisW (a := a) (allowInt hb) (allowInt (nonintTwo hb)) hz
  have g := kummer_wronskian_right a b z ha hb hz
  have k := otherW ha hb hc hz
  rw [recGamma b h1] at g
  rw [show Gamma (2-b) = (1-b)*Gamma (1-b) by
    simpa only [show 1-b+1 = 2-b by ring] using Gamma_add_one (1-b) (sub_ne_zero.mpr h1.symm)] at k
  let m := kummerM a b
  let n := twist b (kummerM (1+a-b) (2-b))
  let u := tricomiU a b
  have hn : (1-b)*exp z*z^(-b) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h1.symm) (exp_ne_zero _))
      (cpow_ne_zero_iff.mpr (.inl (nz hz)))
  apply mul_left_cancel₀ hn
  rw [mul_assoc (Gamma (b-1) / Gamma a)]
  change _ * u z = _ * (_ * m z + _ * n z)
  change wronskian m n z = _ at e
  change wronskian m u z = _ at g
  change wronskian n u z = _ at k
  unfold wronskian at e g k
  linear_combination -u z * e + n z * g - m z * k

-- Clear the poles in b without dividing by the reciprocal Gamma at 1+a-b.
private lemma clearConn {a b z : ℂ} (hb : ∀ n : ℤ, b ≠ n) :
    tricomiU a b z * (Gamma b)⁻¹ * (Gamma (1-b))⁻¹ =
      regularizedKummerM a b z * (Gamma (1+a-b))⁻¹ -
      z^(1-b) * regularizedKummerM (1+a-b) (2-b) z * (Gamma a)⁻¹ ↔
    tricomiU a b z =
      Gamma (1-b) / Gamma (1+a-b) * kummerM a b z +
      Gamma (b-1) / Gamma a * z ^ (1-b) * kummerM (1+a-b) (2-b) z := by
  have h1 : b ≠ 1 := by simpa using hb 1
  have h2 := allowInt (nonintTwo hb)
  have h3 : allowed (1-b) := by
    apply allowInt
    intro n e
    apply hb (1-n)
    push_cast
    linear_combination -e
  have e : Gamma b * Gamma (1-b) = -Gamma (b-1) * Gamma (2-b) := by
    rw [recGamma b h1, show Gamma (2-b) = (1-b)*Gamma (1-b) by
      simpa only [show 1-b+1 = 2-b by ring] using Gamma_add_one (1-b) (sub_ne_zero.mpr h1.symm)]
    ring
  rw [kummer_regularized_eq _ _ _ (allowInt hb), kummer_regularized_eq _ _ _ h2,
    mul_assoc (tricomiU a b z), ← mul_inv, ← div_eq_mul_inv,
    div_eq_iff (mul_ne_zero (Gamma_ne_zero (allowInt hb)) (Gamma_ne_zero h3)), sub_mul]
  apply iff_of_eq
  congr 1
  conv_lhs =>
    rhs
    rw [e]
  field_simp [Gamma_ne_zero (allowInt hb), Gamma_ne_zero h2]
  <;> ring

theorem kummer_connection_right : Specs.kummer_connection_right := by
  intro a b z ha hb hz
  apply (clearConn hb).mp
  have dg := Gamma_reciprocal.2.1
  have d1 : Differentiable ℂ (fun w : ℂ => 1-w) := by fun_prop
  have d2 : Differentiable ℂ (fun w : ℂ => 2-w) := by fun_prop
  have dc : Differentiable ℂ (fun w : ℂ => 1+a-w) := by fun_prop
  have dp : Differentiable ℂ (fun w : ℂ => z^(1-w)) := by
    simp only [cpow_def_of_ne_zero (nz hz)]
    fun_prop
  refine extendEq (x := 1/2) (((duParam ha hz).mul dg).mul (dg.comp d1))
    (((dr (differentiable_const a) differentiable_id z).mul (dg.comp dc)).sub
      ((dp.mul (dr dc d2 z)).mul_const (Gamma a)⁻¹)) ?_ b
  filter_upwards [continuous_re.continuousAt (Ioo_mem_nhds
    (show 0 < ((1:ℂ)/2).re by norm_num)
    (show ((1:ℂ)/2).re < 1 by norm_num))] with w hw
  have h0 : 0 < w.re := hw.1
  have h1 : w.re < 1 := hw.2
  have hn : ∀ n : ℤ, w ≠ n := by
    rintro n rfl
    simp only [intCast_re] at h0 h1
    have h : 0 < n := by exact_mod_cast h0
    have h' : n < 1 := by exact_mod_cast h1
    omega
  exact (clearConn hn).mpr (connLocal ha hn (by simp; linarith) hz)

end
end JointExpansions.AN14
