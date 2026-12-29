import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.C05_TURNING_CONNECT
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.C05_TURNING_NORMAL_FORM
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.AiryPerturb
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Batteries.Tactic.OpenPrivate

noncomputable section
open scoped Real
open Set Filter Topology
namespace JointExpansions.AN15
open Airy Airy.Green
namespace Connection
open private A B from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.AiryGreen
set_option maxHeartbeats 1200000

private lemma positiveError {f k p w b : ℝ} {e : ℂ} (hk : 0 < k) (hp : 0 < p)
    (hw : 0 < w) (he : ‖e‖ ≤ b)
    (hf : (f:ℂ) = (p:ℂ) / k * w * (1 + e)) :
    |k*f - p*w| ≤ b*(p*w) := by
  have kn : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have eq : ((k*f - p*w : ℝ) : ℂ) = ↑(p*w : ℝ) * e := by
    push_cast
    rw [hf]
    field_simp
    ring
  have t := congrArg norm eq
  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (mul_pos hp hw)] at t
  rw [t, mul_comm]
  exact mul_le_mul_of_nonneg_right he (by positivity)

private lemma negativeError {f k p t b : ℝ} (hp : 0 < p)
    (hf : ‖(k:ℂ) * ↑p⁻¹ * f - (t:ℂ)‖ ≤ b) :
    |k*f - p*t| ≤ b*p := by
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at hf
  have g := mul_le_mul_of_nonneg_right hf hp.le
  rw [← abs_of_pos hp] at g
  rw [← abs_mul, abs_of_pos hp, show (k*p⁻¹*f-t)*p = k*f-p*t by field_simp] at g
  exact g

open Complex in
private lemma realAxes : ∃ C T : ℝ, 0 < C ∧ 0 < T ∧ ∀ r : ℝ, T ≤ r →
    let p := r ^ (-(1/4) : ℝ)
    let b := C*r ^ (-(3/2) : ℝ)
    let θ := 2*r^(3/2 : ℝ)/3 + π/4
    |2*Real.sqrt π*AiReal r - p*(E r)⁻¹| ≤ b*(p*(E r)⁻¹) ∧
    |Real.sqrt π*BiReal r - p*E r| ≤ b*(p*E r) ∧
    |Real.sqrt π*AiReal (-r) - p*Real.sin θ| ≤ b*p ∧
    |Real.sqrt π*BiReal (-r) - p*Real.cos θ| ≤ b*p := by
  obtain ⟨c,R,hc,hR,ax⟩ := asymptotics.1 (π/3) (by positivity) (by linarith [Real.pi_pos])
  obtain ⟨b,T,hb,hT,bx⟩ := asymptotics.2.1
  refine ⟨c+b,max R T,by positivity,by positivity,?_⟩
  intro r hr p d θ
  obtain ⟨hr₁,hr₂⟩ := max_le_iff.mp hr
  have h := hR.trans_le hr₁
  have nr : ‖(r:ℂ)‖ = r := by rw [norm_real, Real.norm_eq_abs, abs_of_pos h]
  have ar := ax r (by rw [arg_ofReal_of_nonneg h.le, abs_zero]; linarith [Real.pi_pos])
    (nr.symm ▸ hr₁)
  rw [nr] at ar
  obtain ⟨e,_,he,_,fa,_⟩ := ar
  obtain ⟨i,_,j,_,u,_,hu,_,fb,_⟩ := bx r hr₂
  have hp : 0 < p := by unfold p; positivity
  have hd : b*r^(-(3/2):ℝ) ≤ d := by unfold d; gcongr; linarith
  have hc' : c*r^(-(3/2):ℝ) ≤ d := by unfold d; gcongr; linarith
  have cq : (r:ℂ)^(-(1/4):ℂ) = ↑p := by unfold p; rw [ofReal_cpow h.le]; norm_num
  have cp : (r:ℂ)^(1/4:ℂ) = ↑(p⁻¹) := by rw [ofReal_inv, ← cq, cpow_neg, inv_inv]
  have ct : 2*(r:ℂ)^(3/2:ℂ)/3 + π/4 = ↑θ := by
    unfold θ
    push_cast [ofReal_cpow h.le]
    rfl
  have ce : exp (2*(r:ℂ)^(3/2:ℂ)/3) = ↑(E r) := by
    unfold E
    rw [max_eq_left h.le, ofReal_exp]
    push_cast [ofReal_cpow h.le]
    rfl
  have ci : exp (-2*(r:ℂ)^(3/2:ℂ)/3) = ↑((E r)⁻¹) := by
    rw [neg_mul, neg_div, exp_neg, ce, ofReal_inv]
  rw [← (A r).1, cq, ci, ← ofReal_ofNat, ← ofReal_mul] at fa
  rw [← (B r).1, cq, ce] at fb
  have hw : 0 < E r := Real.exp_pos _
  simp only [cp,ct, ← ofReal_neg, ← (A (-r)).1, ← (B (-r)).1,
    ← ofReal_sin, ← ofReal_cos] at i j
  exact ⟨positiveError (by positivity) hp (by positivity) (he.trans hc') fa,
    positiveError (by positivity) hp hw (hu.trans hd) fb,
    negativeError hp (i.trans hd), negativeError hp (j.trans hd)⟩

private lemma scaleAmp {z d h q : ℝ} (hd : 0 < d) (hh : 0 < h) (he : z*d^2 = q) :
    d ^ (-(1/2) : ℝ) * |z * h ^ (-(2/3) : ℝ)| ^ (-(1/4) : ℝ) =
    h ^ (1/6 : ℝ) * |q| ^ (-(1/4) : ℝ) := by
  rw [← he, abs_mul, abs_mul, abs_of_pos (pow_pos hd 2),
    abs_of_pos (Real.rpow_pos_of_pos hh _), Real.mul_rpow (abs_nonneg _) (by positivity),
    Real.mul_rpow (abs_nonneg _) (by positivity), ← Real.rpow_mul hh.le,
    ← Real.rpow_natCast_mul hd.le]
  norm_num
  ring

private lemma phase {a x h : ℝ} (q : ℝ → ℝ) (hx : x ≠ a) (hh : 0 < h) :
    2 * |turningCoordinate q a x * h ^ (-(2/3) : ℝ)| ^ (3/2 : ℝ) / 3 =
      |(∫ t in a..x, Real.sqrt |q t|)| / h := by
  have hs : |Real.sign (x-a)| = 1 := by
    rcases hx.lt_or_gt with h'|h'
    · simp [Real.sign_of_neg (sub_neg.mpr h')]
    · simp [Real.sign_of_pos (sub_pos.mpr h')]
  unfold turningCoordinate
  rw [abs_mul, abs_mul, hs, one_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
    abs_of_pos (Real.rpow_pos_of_pos hh _), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul hh.le,
    show (2/3:ℝ)*(3/2) = 1 by norm_num, show -(2/3:ℝ)*(3/2) = -1 by norm_num,
    Real.rpow_one, Real.rpow_neg_one]
  ring

private lemma combine {C H K h k μ p w f y t b : ℝ}
    (hk : 0 < k) (hk' : k ≤ K)
    (hu : 0 < μ) (hp : 0 < p) (hw : 0 < w)
    (hb : b ≤ H*h)
    (hy : |y-f| ≤ C*h*(p*w))
    (hf : |k*f - p*w*t| ≤ b*(p*w)) :
    |k*(μ*y) - μ*p*w*t| ≤ (K*C+H)*h*(μ*p*w) := by
  rw [show k*(μ*y) - μ*p*w*t = μ*(k*(y-f) + (k*f-p*w*t)) by ring,
    abs_mul, abs_of_pos hu]
  apply le_trans (mul_le_mul_of_nonneg_left (abs_add_le _ _) hu.le)
  rw [abs_mul, abs_of_pos hk]
  calc
    _ ≤ μ*(K*(C*h*(p*w)) + H*h*(p*w)) := by
      apply mul_le_mul_of_nonneg_left _ hu.le
      exact add_le_add (mul_le_mul hk' hy (abs_nonneg _) (hk.le.trans hk'))
        (hf.trans (mul_le_mul_of_nonneg_right hb (by positivity)))
    _ = _ := by ring

private lemma cutoff {d T : ℝ} (hd : 0 < d) :
    ∃ η : ℝ, 0 < η ∧ ∀ h : ℝ, 0 < h → h < η → T ≤ d * h^(-(2/3):ℝ) := by
  have ev := (tendsto_rpow_neg_nhdsGT_zero (by norm_num : -(2/3:ℝ) < 0)).eventually
    (eventually_ge_atTop (T/d))
  obtain ⟨η,hη,g⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ev
  exact ⟨η,hη,fun h hh h' => (div_le_iff₀' hd).mp (g ⟨hh,h'⟩)⟩

private lemma small {d z h : ℝ} (hd : 0 < d) (hz : d ≤ |z|) (hh : 0 < h) :
    |z * h ^ (-(2/3):ℝ)| ^ (-(3/2):ℝ) ≤ d ^ (-(3/2):ℝ) * h := by
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hh _),
    Real.mul_rpow (abs_nonneg _) (by positivity), ← Real.rpow_mul hh.le,
    show -(2/3:ℝ) * -(3/2) = 1 by norm_num, Real.rpow_one]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hd hz (by norm_num)) hh.le

theorem onChart (q : ℝ → ℝ) (a l r : ℝ) (R : ℝ → ℝ)
    (hl : l < a) (hr : a < r) :
    let z := turningCoordinate q a
    z a = 0 → StrictMonoOn z (Icc l r) → ContinuousOn R (z '' Icc l r) →
    (∀ x ∈ Icc l r, ContDiffAt ℝ 4 z x ∧ 0 < deriv z x ∧ z x * deriv z x ^ 2 = q x) →
    TurningConnection q a l r R := by
  intro z ha mono cr hz
  have cz : ContinuousOn z (Icc l r) := fun x hx =>
    (hz x hx).1.continuousAt.continuousWithinAt
  have lr := (hl.trans hr).le
  have ml := left_mem_Icc.mpr lr
  have mr := right_mem_Icc.mpr lr
  have ma : a ∈ Icc l r := ⟨hl.le,hr.le⟩
  rw [cz.image_Icc_of_monotoneOn lr mono.monotoneOn] at cr
  obtain ⟨C,δ,hc,hδ,sol⟩ := perturb (z l) (z r) R
    ((mono ml ma hl).trans_eq ha) (ha.symm.trans_lt (mono ma mr hr)) cr
  dsimp only at sol
  choose! X Y hxy using sol
  refine ⟨C,δ,hc,hδ,X,Y,hxy,?_⟩
  intro b mb hba
  have hd : 0 < |z b| := abs_pos.mpr (fun e => hba (mono.injOn mb ma (e.trans ha.symm)))
  obtain ⟨J,T,hj,ht,axes⟩ := realAxes
  obtain ⟨η,hη,large⟩ := cutoff (T := T) hd
  let H := J * |z b| ^ (-(3/2) : ℝ)
  have hH : 0 < H := by unfold H; positivity
  let K := 2 * Real.sqrt π
  have hk : 0 < K := by unfold K; positivity
  have hk' : Real.sqrt π ≤ K := by unfold K; linarith [Real.sqrt_nonneg π]
  refine ⟨K*C+H,min η δ,by positivity,by positivity,min_le_right _ _,?_⟩
  intro h hh h' x mx s u v S P
  have hw := Real.rpow_pos_of_pos hh (-(2/3):ℝ)
  have ms : s ∈ Icc (z l * h^(-(2/3):ℝ)) (z r * h^(-(2/3):ℝ)) :=
    ⟨mul_le_mul_of_nonneg_right (mono.monotoneOn ml mx mx.1) hw.le,
      mul_le_mul_of_nonneg_right (mono.monotoneOn mx mr mx.2) hw.le⟩
  obtain ⟨ex,_,ey,_⟩ := (hxy h hh (lt_min_iff.mp h').2).2.2.1 s ms
  obtain ⟨_,dx,qx⟩ := hz x mx
  let μ := deriv z x ^ (-(1/2):ℝ)
  have hu : 0 < μ := Real.rpow_pos_of_pos dx _
  let p := |s| ^ (-(1/4):ℝ)
  have amp : μ*p = P := scaleAmp dx hh qx
  have ep : 0 < E s := Real.exp_pos _
  have aux (le : |z b| ≤ |z x|) :
      T ≤ |s| ∧ J*|s|^(-(3/2):ℝ) ≤ H*h ∧ m s ≤ p := by
    have ts : T ≤ |s| := by
      change T ≤ |z x * h^(-(2/3):ℝ)|
      rw [abs_mul, abs_of_pos hw]
      exact (large h hh (lt_min_iff.mp h').1).trans (mul_le_mul_of_nonneg_right le hw.le)
    refine ⟨ts,?_,Real.rpow_le_rpow_of_nonpos (ht.trans_le ts) (by linarith) (by norm_num)⟩
    unfold H
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (small hd le hh) hj.le
  have transfer (le : |z b| ≤ |z x|) :
      T ≤ |s| ∧ J*|s|^(-(3/2):ℝ) ≤ H*h ∧ 0 < p ∧
      |(X h s).1 - AiReal s| ≤ C*h*(p*(E s)⁻¹) ∧
      |(Y h s).1 - BiReal s| ≤ C*h*(p*E s) := by
    obtain ⟨ts,jb,mp⟩ := aux le
    rw [div_eq_mul_inv] at ex
    exact ⟨ts,jb,Real.rpow_pos_of_pos (ht.trans_le ts) _,ex.trans (by gcongr),
      ey.trans (by gcongr)⟩
  constructor
  · intro ab bx
    have zb := ha.symm.trans_lt (mono ma mb ab)
    have zx := mono.monotoneOn mb mx bx
    have sp : 0 < s := mul_pos (zb.trans_le zx) hw
    obtain ⟨ts,jb,hp,xx,yy⟩ := transfer (by
      rw [abs_of_pos zb, abs_of_pos (zb.trans_le zx)]
      exact zx)
    obtain ⟨fa,fb,_,_⟩ := axes |s| ts
    have eq : E |s| = E s := by rw [abs_of_pos sp]
    have aa : AiReal |s| = AiReal s := by rw [abs_of_pos sp]
    have bb : BiReal |s| = BiReal s := by rw [abs_of_pos sp]
    rw [eq,aa] at fa
    rw [eq,bb] at fb
    have es : E s = Real.exp (S/h) := by
      have ph : 2*|s|^(3/2:ℝ)/3 = S/h := phase q (ab.trans_le bx).ne' hh
      rw [abs_of_pos sp] at ph
      unfold E
      rw [max_eq_left sp.le, ph]
    have f := combine (t := 1) hk le_rfl hu hp (inv_pos.mpr ep) jb xx
      (by rw [mul_one]; exact fa)
    have g := combine (t := 1) (Real.sqrt_pos.mpr Real.pi_pos) hk' hu hp ep jb yy
      (by rw [mul_one]; exact fb)
    rw [mul_one, amp, es, ← Real.exp_neg] at f
    rw [mul_one, amp, es] at g
    exact ⟨f,g⟩
  · intro ba xb
    have zb := (mono mb ma ba).trans_eq ha
    have zx := mono.monotoneOn mx mb xb
    have sn : s < 0 := mul_neg_of_neg_of_pos (zx.trans_lt zb) hw
    obtain ⟨ts,jb,hp,xx,yy⟩ := transfer (by
      rw [abs_of_neg zb, abs_of_neg (zx.trans_lt zb)]
      exact neg_le_neg zx)
    obtain ⟨_,_,fa,fb⟩ := axes |s| ts
    have ph : 2*|s|^(3/2:ℝ)/3 = S/h := phase q (xb.trans_lt ba).ne hh
    have neg : -|s| = s := by rw [abs_of_neg sn,neg_neg]
    rw [neg,ph] at fa fb
    have es : E s = 1 := by
      unfold E
      rw [max_eq_right sn.le, Real.zero_rpow (by norm_num : (3/2:ℝ) ≠ 0)]
      simp
    rw [es,inv_one] at xx
    rw [es] at yy
    have f := combine (t := Real.sin (S/h+π/4)) (Real.sqrt_pos.mpr Real.pi_pos)
      hk' hu hp one_pos jb xx (by rw [mul_one]; exact fa)
    have g := combine (t := Real.cos (S/h+π/4)) (Real.sqrt_pos.mpr Real.pi_pos)
      hk' hu hp one_pos jb yy (by rw [mul_one]; exact fb)
    simp only [mul_one,amp] at f g
    exact ⟨f,g⟩

end Connection

theorem turningConnect : TurningConnectStatement := by
  intro q a hq hzero hp z μ
  obtain ⟨l,r,R,hl,hr,ha,mono,cr,_,hz⟩ := turningNormalForm q a hq hzero hp
  refine ⟨l,r,R,hl,hr,ha,mono,cr,?_,Connection.onChart q a l r R hl hr ha mono cr ?_⟩
  · intro x hx
    obtain ⟨c,d,e,f,_⟩ := hz x hx
    exact ⟨c,d,e,f⟩
  · intro x hx
    obtain ⟨c,d,e,_⟩ := hz x hx
    exact ⟨c,d,e⟩

end JointExpansions.AN15
