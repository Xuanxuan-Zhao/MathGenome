import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SQuadraticTransport
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SQuadraticTrace
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add

import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SAttachTransport
noncomputable section
namespace JointTopology.QuadraticTransport
open HandleData SurgeryData QuadraticData AttachTransport Set Quadratic Filter Topology
open scoped ContDiff
universe u
variable {d k q : ℕ} {L M : Closed.{u} d}

private theorem flow {z : Plane k q} {b : ℝ} (hx : 0 < ‖z.1‖)
    (hf : f z ∈ Icc (-1:ℝ) 1) (hb : r z ≤ b) :
    Travels b z (slide z (-1)) := by
  refine ⟨hf.1,hf.2,slide z,slide_self (norm_pos_iff.mp hx),rfl,?_⟩
  intro t ht
  have hr := r_nonneg z
  have h : t < 0 ∨ 0 < r z := by
    by_cases hy : z.2 = 0
    · left
      apply lt_of_le_of_lt ht.2
      simp [f,hy]; positivity
    · right
      exact mul_pos (sq_pos_of_pos hx) (sq_pos_of_pos (norm_pos_iff.mpr hy))
  have hd : 0 < (-t)^2 + 4*r z := by
    rcases h with h|h
    · have := neg_pos.mpr h
      positivity
    · positivity
  have ha : 0 < (Real.sqrt ((-t)^2 + 4*r z) + -t)/2 := by
    rcases h with h|h
    · have := neg_pos.mpr h
      positivity
    · exact radicand_pos _ h
  let l := radius (-t) (r z)
  have hl : 0 < l := Real.sqrt_pos.mpr ha
  have he : l^2 = (Real.sqrt ((-t)^2 + 4*r z) + -t)/2 := Real.sq_sqrt ha.le
  have hn : ‖(slide z t).1‖ = l := by
    change ‖(l / ‖z.1‖) • z.1‖ = _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),div_mul_cancel₀ _ hx.ne']
  have H : r (slide z t) = r z := by
    rw [r,hn]
    change l^2 * ‖(‖z.1‖ / l) • z.2‖ ^ 2 = _
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,div_pow,← mul_assoc,
      mul_div_cancel₀ _ (pow_ne_zero 2 hl.ne')]
    rfl
  have T : f (slide z t) = t := by
    have e : l^2 * (l^2 + t) = r z := by
      rw [he]
      linear_combination Real.sq_sqrt hd.le / 4
    have H' := H
    rw [r,hn] at H'
    rw [f,hn,mul_left_cancel₀ (pow_ne_zero 2 hl.ne') (H'.trans e.symm)]
    ring
  refine ⟨⟨T.symm ▸ (show t ∈ Icc (-1:ℝ) 1 from ⟨ht.1,ht.2.trans hf.2⟩), H.le.trans hb⟩,
    T,H,?_,hn.symm ▸ hl,?_⟩
  · have dir {n : ℕ} (v : V n) (a : ℝ) (ha : 0 < a) :
        ‖a • v‖⁻¹ • (a • v) = ‖v‖⁻¹ • v := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha,smul_smul,mul_inv_rev,
        mul_assoc,inv_mul_cancel₀ ha.ne',mul_one]
    exact Prod.ext (dir z.1 (l / ‖z.1‖) (by positivity)) (dir z.2 (‖z.1‖ / l) (by positivity))
  · let R := Real.sqrt ((-t)^2 + 4*r z)
    have hR : 0 < R := Real.sqrt_pos.mpr hd
    have eq : ‖(slide z t).1‖^2 + ‖(slide z t).2‖^2 = R := by
      rw [← discriminant,T,H,← neg_sq t]
    have dl : HasDerivAt (fun s => radius (-s) (r z)) (-l / (2*R)) t := by
      have m : HasDerivAt (fun x : ℝ => -x) (-1) t := HasDerivAt.neg (hasDerivAt_id' t)
      have j := HasDerivAt.sqrt (HasDerivAt.div_const (HasDerivAt.add (HasDerivAt.sqrt (HasDerivAt.add_const (4*r z) (m.pow 2)) hd.ne') m) 2) ha.ne'
      convert j using 1 <;> try rfl
      change -l / (2*R) = ((↑(2:ℕ) * (-t)^(2-1) * -1 / (2*R) + -1) / 2) / (2*l)
      change l^2 = (R + -t)/2 at he
      norm_num
      field_simp
      nlinarith
    rw [eq]
    have j := ((dl.div_const ‖z.1‖).smul_const z.1).prodMk
      (((hasDerivAt_const t ‖z.1‖).div dl hl.ne').smul_const z.2)
    convert j using 1 <;> try rfl
    apply Prod.ext
    · change (2*R)⁻¹ • -((l / ‖z.1‖) • z.1) = (-l / (2*R) / ‖z.1‖) • z.1
      rw [smul_neg,smul_smul,← neg_smul]
      congr 1
      field_simp
    · change (2*R)⁻¹ • ((‖z.1‖ / l) • z.2) = ((0*l - ‖z.1‖ * (-l / (2*R))) / l^2) • z.2
      rw [smul_smul]
      congr 1
      field_simp
      ring

private def productR (A B D s : ℝ) := D^2 * s * (A+B*s)
private def scale (b A B D s : ℝ) :=
  Real.sqrt (A+B*s) * D / radius 1 (productR A B D s) / radius (-1) b

private theorem radial {b A B D : ℝ} (ha : 0 < A) (hc : 0 ≤ B) (hd : 0 < D)
    (hb : D^2 * (A+B) < b) :
    Radial (scale b A B D) ∧
    ∀ s ∈ Icc (0:ℝ) 1, let v := (radius (-1) b * scale b A B D s)^2 * s;
                         v * (1 + v) = D^2 * s * (A + B*s) := by
  let R := productR A B D
  let g := scale b A B D
  let c := radius (-1) b
  have bp : 0 < b := lt_trans (by positivity) hb
  have cp : 0 < c := radius_pos _ bp
  let U : Set ℝ := {s | 0 < A+B*s ∧ 0 < (1:ℝ)^2+4*R s}
  have op : IsOpen U := by
    unfold U R productR
    exact (isOpen_lt continuous_const (show Continuous (fun s : ℝ => A+B*s) by fun_prop)).inter (isOpen_lt continuous_const (show Continuous (fun s : ℝ => (1:ℝ)^2+4*(D^2*s*(A+B*s))) by fun_prop))
  have sub : Icc (0:ℝ) 1 ⊆ U := by
    intro s hs
    have := hs.1
    change 0 < A+B*s ∧ 0 < (1:ℝ)^2+4*(D^2*s*(A+B*s))
    constructor <;> positivity
  have lp (s : ℝ) : 0 < radius 1 (R s) := by unfold radius; positivity
  have gp (s : ℝ) (hs : s ∈ U) : 0 < g s := by
    exact div_pos (div_pos (mul_pos (Real.sqrt_pos.mpr hs.1) hd) (lp s)) cp
  have sm : ContDiffOn ℝ ∞ g U := by
    have m : ContDiffOn ℝ ∞ (fun s => A+B*s) U := by fun_prop
    have n : ContDiffOn ℝ ∞ (fun s => (1:ℝ)^2+4*R s) U := by unfold R productR; fun_prop
    have l : ContDiffOn ℝ ∞ (fun s => radius 1 (R s)) U :=
      (((n.sqrt (fun _ h => h.2.ne')).add contDiffOn_const).div_const 2).sqrt
        (fun _ _ => by positivity)
    exact ((((m.sqrt (fun _ h => h.1.ne')).mul contDiffOn_const).div l
      (fun s _ => (lp s).ne')).div_const c)
  let v := fun s => (c * g s)^2 * s
  have eq (s : ℝ) (hs : s ∈ U) : v s * (1 + v s) = R s := by
    let l := radius 1 (R s)
    have hl : 0 < l := lp s
    have e : l^2 * (l^2 - 1) = R s := by
      have e' : l^2 = (Real.sqrt ((1:ℝ)^2+4*R s)+1)/2 := Real.sq_sqrt (by positivity)
      rw [e']
      linear_combination Real.sq_sqrt hs.2.le / 4
    have V : v s = l^2 - 1 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hl.ne')
      rw [e]
      change l^2 * ((c * (Real.sqrt (A+B*s)*D/l/c))^2*s) = D^2*s*(A+B*s)
      rw [mul_div_cancel₀ _ cp.ne', div_pow,mul_pow,Real.sq_sqrt hs.1.le]
      field_simp
    rw [V]
    linear_combination e
  refine ⟨⟨⟨U,op,sub,sm⟩,?_,?_⟩,fun s hs => eq s (sub hs)⟩
  · have h := eq 1 (sub ⟨zero_le_one,le_rfl⟩)
    have h' : R 1 < b := by simpa [R,productR] using hb
    have h'' := radius_equation bp
    change (1+c^2)*c^2 = b at h''
    by_contra! bad
    change 1 < g 1 at bad
    have h1 : c^2 < v 1 := by
      simp only [v,mul_one]
      exact pow_lt_pow_left₀ (by nlinarith : c < c * g 1) cp.le (by decide)
    nlinarith [sq_lt_sq' (by nlinarith : -(v 1) < c^2) h1]
  · intro s hs
    have hu := sub hs
    refine ⟨gp s hu,?_⟩
    have dg := ((sm.contDiffAt (op.mem_nhds hu)).differentiableAt (by simp)).hasDerivAt
    have ds := hasDerivAt_id' s
    have dv := (((dg.const_mul c).pow 2).mul ds)
    have dr := (ds.const_mul (D^2)).mul ((ds.const_mul B).const_add A)
    have de := (dv.mul (dv.const_add 1)).congr_of_eventuallyEq (f₁ := R)
      (by filter_upwards [op.mem_nhds hu] with t ht using (eq t ht).symm)
    have E := de.unique dr
    have sn := hs.1
    have vp : 0 ≤ v s := mul_nonneg (sq_nonneg _) sn
    have pos : 0 < (1+2*v s)*c^2*g s*(g s + 2*s*deriv g s) := by
      have e : (1+2*v s)*c^2*g s*(g s + 2*s*deriv g s) =
          D^2*(A+B*s)+D^2*s*B := by
        simp only [Pi.mul_apply,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one] at E
        unfold v
        linear_combination E
      rw [e]
      positivity
    exact pos_of_mul_pos_right pos (by have := gp s hu; positivity)

private theorem matchFace (rad : radialType.{u}) {X : Type u} (a : Framing L k q)
    {b A B D : ℝ} (endPoint : L.X → X) (placed : Plane k q → X → Prop)
    (onEnd : ∀ p, placed (bottom b p) (endPoint (a.a p)))
    (ha : 0 < A) (hc : 0 ≤ B) (hd : 0 < D) (hb : D^2 * (A+B) < b)
    (ht : ∀ s ∈ Icc (0:ℝ) 1, D^2*s - (A+B*s) ∈ Icc (-1:ℝ) 1) :
    FaceMatch a b A B D endPoint placed := by
  obtain ⟨hg,he⟩ := radial ha hc hd hb
  obtain ⟨h,iso,h0,endh⟩ := rad a _ hg
  refine ⟨_,hg,he,h,iso,h0,?_⟩
  intro p
  obtain ⟨y,hy,ey⟩ := endh 1 p
  simp only [show (1 : unitInterval).val = 1 from rfl,sub_self,one_mul,zero_add] at hy
  refine ⟨y,hy,ey,by rw [ey]; exact onEnd _,?_⟩
  let s := ‖p.2.val‖^2
  have sn : 0 ≤ s := sq_nonneg _
  have su : s ≤ 1 := by
    unfold s
    nlinarith [p.2.property,norm_nonneg p.2.val]
  let P := Real.sqrt (A+B*s)
  have hp : 0 < P := by unfold P; positivity
  let z : Plane k q := (P • p.1.val,D • p.2.val)
  have nx : ‖z.1‖ = P := by
    change ‖P • p.1.val‖ = _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp,p.1.property,mul_one]
  have ny : ‖z.2‖^2 = D^2*s := by
    change ‖D • p.2.val‖^2 = _
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  have ps : P^2 = A+B*s := Real.sq_sqrt (by positivity)
  have rz : r z = productR A B D s := by rw [r,nx,ny,ps,mul_comm]; rfl
  have fz : f z ∈ Icc (-1:ℝ) 1 := by rw [f,nx,ny,ps]; exact ht s ⟨sn,su⟩
  have rb : r z ≤ b := by
    rw [rz,productR]
    exact le_trans (mul_le_mul (mul_le_of_le_one_right (sq_nonneg D) su)
      (add_le_add_right (mul_le_of_le_one_right hc su) A) (by positivity) (by positivity)) hb.le
  have hx : 0 < ‖z.1‖ := nx.symm ▸ hp
  have c := radius_pos (-1) (lt_trans (by positivity) hb)
  have ey' : (slide z (-1)).2 = radius (-1) b • y.val := by
    change (‖z.1‖ / radius (- -1) (r z)) • (D • p.2.val) = _
    rw [nx,rz,neg_neg,hy,smul_smul,smul_smul,scale,mul_div_cancel₀ _ c.ne']
    rw [div_mul_eq_mul_div]
  have ex : (slide z (-1)).1 = Real.sqrt (1 + ‖radius (-1) b • y.val‖^2) • p.1.val := by
    have hm := slide_norm (norm_pos_iff.mp hx) (show (-1:ℝ) < 0 by norm_num)
    have H := slide_f (norm_pos_iff.mp hx) (show (-1:ℝ) < 0 by norm_num)
    rw [f,ey'] at H
    rw [show 1 + ‖radius (-1) b • y.val‖^2 = ‖(slide z (-1)).1‖^2 by linarith,
      Real.sqrt_sq (norm_nonneg _),hm]
    change (radius (- -1) (r z) / ‖z.1‖) • (P • p.1.val) = _
    rw [nx,smul_smul,div_mul_cancel₀ _ hp.ne']
  have e : slide z (-1) = bottom b (p.1,y) := Prod.ext ex ey'
  rw [← e]
  exact flow hx fz rb

end JointTopology.QuadraticTransport

namespace JointTopology.Surgery
open QuadraticTransport AttachTransport Set
universe u

theorem quadraticTransport_conditional (rad : radialType.{u}) :
    QuadraticTransport.transportType.{u} := by
  intro d k q L M a C b G ε δ hd he hu hb
  have ep : 0 < ε := lt_of_le_of_lt (sq_nonneg _) he
  refine ⟨matchFace rad a _ _ G.low ep (sq_nonneg _) hd hb ?_,
    matchFace rad (exchanged G.replacement) _ _ G.high (by positivity) le_rfl
      (by positivity) ?_ ?_,fun x => ⟨fun t => G.onCylinder (x,t),G.left x,G.right x⟩⟩
  · intro s hs
    constructor <;> linarith
  · rw [Real.sq_sqrt (by positivity),add_zero,mul_comm]
    exact hb
  · intro s hs
    rw [Real.sq_sqrt (by positivity),zero_mul,add_zero]
    have := mul_le_of_le_one_right (show 0 ≤ ε+δ^2 by positivity) hs.2
    have := mul_nonneg (show 0 ≤ ε+δ^2 by positivity) hs.1
    constructor <;> linarith

theorem quadraticTransport : QuadraticTransport.transportType.{u} :=
  quadraticTransport_conditional.{u} radialAttachment.{u}

end JointTopology.Surgery
