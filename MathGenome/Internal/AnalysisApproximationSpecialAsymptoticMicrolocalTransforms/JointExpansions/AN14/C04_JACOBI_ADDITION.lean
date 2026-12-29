import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C04_JACOBI_ADDITION
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C04_JACOBI_REAL
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C04_JACOBI_ELLIPTIC
import Mathlib.Tactic.LinearCombination

open Filter Complex Set
open scoped Topology
namespace JointExpansions.AN14.Jacobi

private lemma denom {m : ℝ} (hm : m ∈ Ioo (0:ℝ) 1) (x y : ℝ) :
    1 - m * sn m x ^ 2 * sn m y ^ 2 ≠ 0 := by
  have h (z : ℝ) : sn m z ^ 2 ≤ 1 := Real.sin_sq_le_one _
  exact (sub_pos.mpr ((mul_le_of_le_one_right (mul_nonneg hm.1.le (sq_nonneg _)) (h y)).trans_lt
    ((mul_le_of_le_one_right hm.1.le (h x)).trans_lt hm.2))).ne'

private lemma flat {f : ℝ → ℝ} (h : ∀ x, HasDerivAt f 0 x) (u : ℝ) : f u = f 0 :=
  is_const_of_deriv_eq_zero (fun x => (h x).differentiableAt) (fun x => (h x).deriv) u 0

-- Differentiate along the line (x,t-x). The four algebraic constraints
-- eliminate all square terms in the quotient rule numerators.
set_option maxHeartbeats 1800000 in
private lemma realAdd {m : ℝ} (hm : m ∈ Ioo (0:ℝ) 1) (u v : ℝ) :
    let H := 1 - m * sn m u ^ 2 * sn m v ^ 2
    sn m (u+v) * H = sn m u * cn m v * dn m v + sn m v * cn m u * dn m u ∧
    cn m (u+v) * H = cn m u * cn m v - sn m u * sn m v * dn m u * dn m v ∧
    dn m (u+v) * H = dn m u * dn m v - m * sn m u * sn m v * cn m u * cn m v := by
  let t := u+v
  let H := fun x => 1 - m * sn m x ^ 2 * sn m (t-x) ^ 2
  let N := fun x => sn m x * cn m (t-x) * dn m (t-x) + sn m (t-x) * cn m x * dn m x
  let P := fun x => cn m x * cn m (t-x) - sn m x * sn m (t-x) * dn m x * dn m (t-x)
  let Q := fun x => dn m x * dn m (t-x) - m * sn m x * sn m (t-x) * cn m x * cn m (t-x)
  obtain ⟨_,_,_,⟨s0,c0,d0⟩,_,der⟩ := realInversion m hm.1 hm.2
  have dh (x : ℝ) : HasDerivAt (N / H) 0 x ∧ HasDerivAt (P / H) 0 x ∧
      HasDerivAt (Q / H) 0 x := by
    obtain ⟨_,hc,hd,ds,dc,dd,_⟩ := der x
    obtain ⟨_,hb,he,da',db',de',_⟩ := der (t-x)
    have dy := (hasDerivAt_id' x).const_sub t
    have da := da'.comp x dy
    have db := db'.comp x dy
    have de := de'.comp x dy
    have dH := ((((ds.pow 2).const_mul m).mul (da.pow 2))).const_sub 1
    have dN := (((ds.mul db).mul de).add ((da.mul dc).mul dd)).div dH (denom hm x (t-x))
    have dP := ((dc.mul db).sub (((ds.mul da).mul dd).mul de)).div dH (denom hm x (t-x))
    have dQ := ((dd.mul de).sub ((((ds.const_mul m).mul da).mul dc).mul db)).div dH (denom hm x (t-x))
    let s := sn m x
    let c := cn m x
    let d := dn m x
    let a := sn m (t-x)
    let b := cn m (t-x)
    let e := dn m (t-x)
    refine ⟨?_,?_,?_⟩
    · convert! dN using 1
      simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Function.comp_apply]
      symm
      apply div_eq_zero_iff.mpr
      left
      linear_combination (a*m*s*(2*a^2*d^2 + a^2*m*s^2 - 1)) * hc +
        (-a*s*(a^2*m*s^2 - 2*a^2*m + 1)) * hd +
        (-a*m*s*(a^2*m*s^2 + 2*e^2*s^2 - 1)) * hb +
        (a*s*(a^2*m*s^2 - 2*m*s^2 + 1)) * he
    · convert! dP using 1
      simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Function.comp_apply]
      symm
      apply div_eq_zero_iff.mpr
      left
      linear_combination (2*a^2*b*d*m*s) * hc +
        (-a*c*e*(a^2*m*s^2 + 1)) * hd +
        (-2*a*c*e*m*s^2) * hb +
        (b*d*s*(a^2*m*s^2 + 1)) * he
    · convert! dQ using 1
      simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Function.comp_apply]
      symm
      apply div_eq_zero_iff.mpr
      left
      linear_combination (-a*b*d*m*(a^2*m*s^2 + 1)) * hc +
        (2*a^2*c*e*m*s) * hd +
        (c*e*m*s*(a^2*m*s^2 + 1)) * hb +
        (-2*a*b*d*m*s^2) * he
  have n := flat (fun x => (dh x).1) u
  have p := flat (fun x => (dh x).2.1) u
  have q := flat (fun x => (dh x).2.2) u
  simp [N,P,Q,H,t,s0,c0,d0] at n p q
  exact ⟨(eq_div_iff (denom hm u v)).mp n.symm, (eq_div_iff (denom hm u v)).mp p.symm,
    (eq_div_iff (denom hm u v)).mp q.symm⟩

private lemma lineZero (f : ℂ → ℂ) (hf : Meromorphic f) (hi : AnalyticAt ℂ f I)
    (h : ∀ x : ℝ, f x = 0) : f I = 0 := by
  have lim : Tendsto ofReal (𝓝[>] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa using (continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact ofReal_ne_zero.mpr (ne_of_gt hx)
  have h₀ : meromorphicOrderAt f 0 = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    apply (hf 0).frequently_zero_iff_eventuallyEq_zero.mp
    intro hx
    obtain ⟨x,hx'⟩ := (lim.eventually hx).exists
    exact hx' (h x)
  have hi' : meromorphicOrderAt f I = ⊤ :=
    hf.meromorphicOn.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ
      (mem_univ _) (mem_univ _) h₀
  exact tendsto_nhds_unique (hi.continuousAt.continuousWithinAt (s := {I}ᶜ))
    (tendsto_const_nhds.congr' (EventuallyEq.symm (meromorphicOrderAt_eq_top_iff.mp hi')))

private noncomputable def line (u z : ℂ) : ℂ := u.re + u.im * z

private lemma lineI (u : ℂ) : line u I = u := by
  exact Complex.re_add_im u

private def Good (f : ℂ → ℂ) : Prop := Meromorphic f ∧ AnalyticAt ℂ f I

private lemma Good.mul {f g} (hf : Good f) (hg : Good g) : Good (f * g) :=
  ⟨hf.1.mul hg.1, hf.2.mul hg.2⟩
private lemma Good.add {f g} (hf : Good f) (hg : Good g) : Good (f + g) :=
  ⟨hf.1.add hg.1, hf.2.add hg.2⟩
private lemma Good.sub {f g} (hf : Good f) (hg : Good g) : Good (f - g) :=
  ⟨hf.1.sub hg.1, hf.2.sub hg.2⟩
private lemma Good.sq {f} (hf : Good f) : Good (f ^ 2) :=
  ⟨hf.1.pow, hf.2.pow 2⟩
private lemma Good.const (x : ℂ) : Good (fun _ => x) :=
  ⟨.const _, analyticAt_const⟩
private lemma Good.comp {f g : ℂ → ℂ} (hf : Meromorphic f)
    (hg : ∀ z, AnalyticAt ℂ g z) (h : AnalyticAt ℂ f (g I)) : Good (f ∘ g) :=
  ⟨fun z => (hf _).comp_analyticAt (hg z), h.comp (hg I)⟩
private lemma Good.eq {f g} (hf : Good f) (hg : Good g)
    (h : ∀ x : ℝ, f x = g x) : f I = g I :=
  sub_eq_zero.mp (lineZero (f-g) (hf.sub hg).1 (hf.sub hg).2 (fun x => sub_eq_zero.mpr (h x)))

-- A single complex affine line through the target pair suffices:
-- all its real parameters give real argument pairs.
theorem addition : Specs.JointExpansions.AN14.Jacobi.addition := by
  intro m hm S C D hs hc hd u v regular hu hv hw
  have au (z : ℂ) : AnalyticAt ℂ (line u) z := by unfold line; fun_prop
  have av (z : ℂ) : AnalyticAt ℂ (line v) z := by unfold line; fun_prop
  have aw (z : ℂ) : AnalyticAt ℂ (line u + line v) z := (au z).add (av z)
  have s := Good.comp hs.1 au (by rw [lineI]; exact hu.1)
  have c := Good.comp hc.1 au (by rw [lineI]; exact hu.2.1)
  have d := Good.comp hd.1 au (by rw [lineI]; exact hu.2.2)
  have a := Good.comp hs.1 av (by rw [lineI]; exact hv.1)
  have b := Good.comp hc.1 av (by rw [lineI]; exact hv.2.1)
  have e := Good.comp hd.1 av (by rw [lineI]; exact hv.2.2)
  have sw := Good.comp hs.1 aw (by rw [Pi.add_apply,lineI,lineI]; exact hw.1)
  have cw := Good.comp hc.1 aw (by rw [Pi.add_apply,lineI,lineI]; exact hw.2.1)
  have dw := Good.comp hd.1 aw (by rw [Pi.add_apply,lineI,lineI]; exact hw.2.2)
  have M := Good.const m
  have H := (Good.const 1).sub ((M.mul s.sq).mul a.sq)
  have N := ((s.mul b).mul e).add ((a.mul c).mul d)
  have P := (c.mul b).sub (((s.mul a).mul d).mul e)
  have Q := (d.mul e).sub ((((M.mul s).mul a).mul c).mul b)
  have lr (w : ℂ) (x : ℝ) : line w x = ↑(w.re + w.im*x) := by simp [line]
  have rs (x : ℝ) : S x = ↑(sn m x) := (hs.2 x).2
  have rc (x : ℝ) : C x = ↑(cn m x) := (hc.2 x).2
  have rd (x : ℝ) : D x = ↑(dn m x) := (hd.2 x).2
  have hn := (sw.mul H).eq N (by
    intro x
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, Pi.add_apply, Function.comp_apply,
      lr, ← ofReal_add, rs, rc, rd]
    exact_mod_cast (realAdd hm (u.re + u.im*x) (v.re + v.im*x)).1)
  have hp := (cw.mul H).eq P (by
    intro x
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, Pi.add_apply, Function.comp_apply,
      lr, ← ofReal_add, rs, rc, rd]
    exact_mod_cast (realAdd hm (u.re + u.im*x) (v.re + v.im*x)).2.1)
  have hq := (dw.mul H).eq Q (by
    intro x
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, Pi.add_apply, Function.comp_apply,
      lr, ← ofReal_add, rs, rc, rd]
    exact_mod_cast (realAdd hm (u.re + u.im*x) (v.re + v.im*x)).2.2)
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, Pi.add_apply, Function.comp_apply,
    lineI] at hn hp hq
  exact ⟨hn,hp,hq,fun h => ⟨(eq_div_iff h).mpr hn, (eq_div_iff h).mpr hp,
    (eq_div_iff h).mpr hq⟩⟩

end JointExpansions.AN14.Jacobi
