import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.SplineZeroBound
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.SplineBlocks
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.C05_KNOT_INSERTION
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Algebra.Polynomial.Roots
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointExpansions.AN13.KnotData
open Set Filter Topology
open private valid width rightMono leftMono findSpan restrictSum nonzeroSpan from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.SplineBlocks
open private altBound from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.C05_KNOT_INSERTION

private lemma rise {f g : ℝ → ℝ} (E : Finset ℝ) {a b w : ℝ} (ab : a < b)
    (hf : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, x ∉ E → HasDerivAt f (g x) x)
    (h : w * (f b - f a) > 0) :
    ∃ x ∈ Ioo a b, x ∉ E ∧ w * g x > 0 := by
  induction E using Finset.induction_on generalizing a b with
  | empty =>
    obtain ⟨x,hx,e⟩ := exists_hasDerivAt_eq_slope f g ab hf (fun x hx => hd x hx (by simp))
    refine ⟨x,hx,by simp,?_⟩
    rw [e,← mul_div_assoc]
    exact div_pos h (sub_pos.mpr ab)
  | @insert y E _ ih =>
    by_cases hy : y ∈ Ioo a b
    · by_cases h' : w * (f y - f a) > 0
      · obtain ⟨x,hx,ne,p⟩ := ih hy.1 (hf.mono (Icc_subset_Icc_right hy.2.le))
          (fun x hx ne => hd x ⟨hx.1,hx.2.trans hy.2⟩ (by simp [hx.2.ne,ne])) h'
        exact ⟨x,⟨hx.1,hx.2.trans hy.2⟩,by simp [hx.2.ne,ne],p⟩
      · obtain ⟨x,hx,ne,p⟩ := ih hy.2 (hf.mono (Icc_subset_Icc_left hy.1.le))
          (fun x hx ne => hd x ⟨hy.1.trans hx.1,hx.2⟩ (by simp [hx.1.ne',ne])) (by linarith)
        exact ⟨x,⟨hy.1.trans hx.1,hx.2⟩,by simp [hx.1.ne',ne],p⟩
    · have ne (x) (hx : x ∈ Ioo a b) : x ≠ y := fun e => hy (e ▸ hx)
      obtain ⟨x,hx,n,p⟩ := ih ab hf (fun x hx n => hd x hx (by simp [ne x hx,n])) h
      exact ⟨x,hx,by simp [ne x hx,n],p⟩

private lemma opposite {f g : ℝ → ℝ} (E : Finset ℝ) {u v : ℝ}
    (hf : ContinuousOn f (Icc u v))
    (hd : ∀ x ∈ Ioo u v, x ∉ E → HasDerivAt f (g x) x)
    (dense : ∀ a b, u ≤ a → a < b → b ≤ v → ∃ y ∈ Ioo a b, f y ≠ 0)
    (a b : ℝ) (ua : u ≤ a) (ab : a < b) (bv : b ≤ v) (ha : f a = 0) (hb : f b = 0) :
    ∃ x y, a < x ∧ x < y ∧ y < b ∧ x ∉ E ∧ y ∉ E ∧ g x * g y < 0 := by
  obtain ⟨z,⟨az,zb⟩,hz⟩ := dense a b ua ab bv
  obtain ⟨x,⟨ax,xz⟩,nx,px⟩ := rise (g := g) (w := f z) E az
    (hf.mono (Icc_subset_Icc ua (zb.le.trans bv)))
    (fun x hx => hd x (Ioo_subset_Ioo ua (zb.le.trans bv) hx))
    (by rw [ha,sub_zero]; exact mul_self_pos.mpr hz)
  obtain ⟨y,⟨zy,yb⟩,ny,py⟩ := rise (g := g) (w := -f z) E zb
    (hf.mono (Icc_subset_Icc (ua.trans az.le) bv))
    (fun y hy => hd y (Ioo_subset_Ioo (ua.trans az.le) bv hy))
    (by rw [hb,zero_sub,neg_mul_neg]; exact mul_self_pos.mpr hz)
  refine ⟨x,y,ax,xz.trans zy,yb,nx,ny,?_⟩
  rcases mul_pos_iff.mp px with H|H <;> rcases mul_pos_iff.mp py with K|K
  · linarith
  · exact mul_neg_of_pos_of_neg H.2 K.2
  · exact mul_neg_of_neg_of_pos H.2 K.2
  · linarith

private lemma samples {g : ℝ → ℝ} {A : Set ℝ} {E : Finset ℝ} {v : ℝ}
    (pair : ∀ a ∈ A, ∀ b ∈ A, a < b →
      ∃ x y, a < x ∧ x < y ∧ y < b ∧ x ∉ E ∧ y ∉ E ∧ g x * g y < 0)
    (S : Finset ℝ) (a : ℝ) (ha : a ∈ A)
    (hs : ∀ b ∈ S, b ∈ A ∧ a < b ∧ b ≤ v) (ne : S.Nonempty) :
    ∃ X : ℕ → ℝ, (∀ i ≤ S.card, X i ∈ Ioo a v ∧ X i ∉ E ∧ g (X i) ≠ 0) ∧
      ∀ i < S.card, X i < X (i+1) ∧ g (X i) * g (X (i+1)) < 0 := by
  induction S using Finset.induction_on_min generalizing a with
  | empty => simp at ne
  | insert b S lt ih =>
    obtain ⟨hb,ab,bv⟩ := hs b (Finset.mem_insert_self ..)
    obtain ⟨x,y,ax,xy,yb,nx,ny,p⟩ := pair a ha b hb ab
    have nz := left_ne_zero_of_mul p.ne
    have nz' := right_ne_zero_of_mul p.ne
    rw [Finset.card_insert_of_notMem (fun h => (lt b h).false)]
    rcases S.eq_empty_or_nonempty with e|h
    · subst S
      simp only [Finset.card_empty]
      refine ⟨fun i => if i = 0 then x else y,?_,?_⟩
      · rintro (_|i) _
        · exact ⟨⟨ax,xy.trans (yb.trans_le bv)⟩,nx,nz⟩
        · exact ⟨⟨ax.trans xy,yb.trans_le bv⟩,ny,nz'⟩
      · intro i hi
        have : i = 0 := by omega
        subst i
        exact ⟨xy,p⟩
    obtain ⟨X,H,K⟩ := ih b hb (fun z hz => by
      have ht := hs z (Finset.mem_insert_of_mem hz)
      exact ⟨ht.1,lt z hz,ht.2.2⟩) h
    have sel : ∃ z ∈ Ioo a b, z ∉ E ∧ g z * g (X 0) < 0 := by
      by_cases q : g x * g (X 0) < 0
      · exact ⟨x,⟨ax,xy.trans yb⟩,nx,q⟩
      refine ⟨y,⟨ax.trans xy,yb⟩,ny,?_⟩
      have pos := lt_of_le_of_ne (not_lt.mp q) (mul_ne_zero nz (H 0 (by omega)).2.2).symm
      rcases mul_pos_iff.mp pos with h|h <;> rcases mul_neg_iff.mp p with k|k
      all_goals first | exact mul_neg_of_neg_of_pos k.2 h.2 | exact mul_neg_of_pos_of_neg k.2 h.2 | linarith
    obtain ⟨z,hz,nz,q⟩ := sel
    refine ⟨fun i => Nat.casesOn i z X,?_,?_⟩
    · rintro (_|i) hi
      · exact ⟨⟨hz.1,hz.2.trans_le bv⟩,nz,left_ne_zero_of_mul q.ne⟩
      · obtain ⟨hh,rest⟩ := H i (by omega)
        exact ⟨⟨ab.trans hh.1,hh.2⟩,rest⟩
    · rintro (_|i) hi
      · exact ⟨hz.2.trans (H 0 (by omega)).1.1,q⟩
      · exact K i (by omega)

private lemma changesBound (n : ℕ) (c : ℕ → ℝ) :
    signChanges n c ≤ ((Finset.range n).filter fun i => c i ≠ 0).card - 1 := by
  apply csSup_le'
  rintro k ⟨u,h,g⟩
  have step (i j : ℕ) (ij : i < j) (jk : j ≤ k) : u i < u j := by
    induction j with
    | zero => omega
    | succ j ih =>
      rcases (show i ≤ j by omega).eq_or_lt with e|lt
      · subst i; exact (g j jk).1
      exact (ih lt (by omega)).trans (g j jk).1
  have H : (Finset.range (k+1)).card ≤ ((Finset.range n).filter fun i => c i ≠ 0).card := by
    apply Finset.card_le_card_of_injOn u
    · intro i hi
      have m := h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr m.1,m.2⟩
    · intro i hi j hj e
      rcases lt_trichotomy i j with lt|eq|gt
      · exact ((step i j lt (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).ne e).elim
      · exact eq
      · exact ((step j i gt (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).ne e.symm).elim
  rw [Finset.card_range] at H
  omega

variable (d : KnotData) (c : Fin d.n → ℝ) (l r : Fin d.n)
private lemma derivativeSum (hp : 1 ≤ d.p) (x : ℝ) (j : ℕ) (hj : j+1 < d.knots.length)
    (hx : x ∈ Ioo (knot d.knots j) (knot d.knots (j+1))) :
    HasDerivAt (fun y => ∑ i ∈ Finset.Icc l r, c i * bspline d.knots d.p i.val y)
      (splineValue d.knots (d.p-1) (d.blockDerivative c l r) x) x := by
  let a := d.blockCoeff c l r
  let B := fun i => bspline d.knots (d.p-1) i x / (knot d.knots (i+d.p) - knot d.knots i)
  have rep (y : ℝ) :
      (∑ i ∈ Finset.range d.n, a i * bspline d.knots d.p i y) =
      ∑ i ∈ Finset.Icc l r, c i * bspline d.knots d.p i.val y := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [a,blockCoeff,dite_eq_left (Fin.isLt _),ite_mul,zero_mul,← Finset.sum_filter]
    congr 1
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Icc,Fin.le_def]
  have h (i : ℕ) (hi : i ∈ Finset.range d.n) :
      HasDerivAt (fun y => a i * bspline d.knots d.p i y)
        (a i * (d.p * (B i - B (i+1)))) x := by
    apply HasDerivAt.const_mul
    have vi : validIndex d.knots (d.p-1+1) i := by
      unfold validIndex
      rw [knots_length]
      have := Finset.mem_range.mp hi
      omega
    have e := bspline_hasDerivAt d.knots j (d.p-1) i d.knots_ordered hj vi x hx
    rw [show d.p-1+1 = d.p by omega,show i+(d.p-1)+1 = i+d.p by omega,
      show i+(d.p-1)+2 = i+1+d.p by omega] at e
    exact e
  have H := HasDerivAt.fun_sum h
  simp only [rep] at H
  convert H using 1
  let A := fun i => a i * (d.p * B i)
  let D := fun i => (if i = 0 then 0 else a (i-1)) * (d.p * B i)
  unfold splineValue
  rw [knots_length,show d.n+(d.p+1)-(d.p-1+1) = d.n+1 by omega]
  calc
    _ = ∑ i ∈ Finset.range (d.n+1), (A i - D i) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [A,D,B,a,blockDerivative,div_eq_mul_inv]
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib,Finset.sum_range_succ A,Finset.sum_range_succ' D,
        show A d.n = 0 by simp [A,a,blockCoeff],show D 0 = 0 by simp [D],
        add_zero,add_zero,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp [A,D,mul_sub]

open Polynomial in
private lemma somewhere (sub : Ioo (d.supportLeft l) (d.supportRight r) ⊆ d.activeUnion c)
    (a b : ℝ) (ua : d.supportLeft l ≤ a) (ab : a < b) (bv : b ≤ d.supportRight r) :
    ∃ y ∈ Ioo a b, d.splineSum c y ≠ 0 := by
  have C := clamped_knots d d.p le_rfl
  have len := d.knots_length
  have L : d.a ≤ a := by
    rw [← C.first 0 (by omega)]
    exact (C.mono (Nat.zero_le l.val) (by omega)).trans ua
  obtain ⟨j,hj,lj,rj⟩ := findSpan d (· ≤ a) L (ab.trans_le (bv.trans (C.upper (valid d r)))).not_ge
  simp only [not_le] at rj
  have lo : l.val ≤ j := by
    by_contra! h
    exact rj.not_ge ((C.mono h (by omega)).trans ua)
  have hi : j+1 ≤ r.val+d.p+1 := by
    by_contra! h
    exact ab.not_ge (bv.trans ((C.mono (by omega : r.val+d.p+1 ≤ j) (by omega)).trans lj))
  have gap := lj.trans_lt rj
  obtain ⟨x,hx,hn⟩ := nonzeroSpan d c j hj gap ((Ioo_subset_Ioo
    (C.mono lo (by omega)) (C.mono hi (valid d r))).trans sub)
  choose P _ e using fun i => bspline_pieces C (valid d i) j hj gap
  let Q : ℝ[X] := ∑ i, Polynomial.C (c i) * P i
  have rep (z : ℝ) (hz : z ∈ Ioo (knot d.knots j) (knot d.knots (j+1))) :
      Q.eval z = d.splineSum c z := by
    simp [Q,eval_finsetSum,splineSum,fun i => e i z ⟨hz.1.le,.inl hz.2⟩]
  by_contra! h
  have zero : Q = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Ioo_infinite (lt_min ab rj)).mono
    intro z hz
    obtain ⟨zb,zt⟩ := lt_min_iff.mp hz.2
    exact (rep z ⟨lj.trans_lt hz.1,zt⟩).trans ((h z ⟨hz.1,zb⟩).trans eval_zero.symm)
  apply hn
  rw [← rep x hx,zero,eval_zero]

private lemma leftZero (i : Fin d.n) (li : l ≤ i)
    (h : d.supportLeft l < knot d.knots (l.val+d.p)) :
    Tendsto (bspline d.knots d.p i.val) (𝓝[>] (d.supportLeft l)) (𝓝 0) := by
  have C := clamped_knots d d.p le_rfl
  have len := d.knots_length
  rcases (leftMono d li).eq_or_lt with e|lt
  · rw [e] at h ⊢
    have hi := h.trans_le (C.mono (by omega : l.val+d.p ≤ i.val+d.p) (by omega))
    obtain ⟨j,hj,lj,rj⟩ := findSpan d (· ≤ d.supportLeft i)
      (by rw [← C.first 0 (by omega)]; exact C.mono (Nat.zero_le i.val) (by omega))
      (hi.trans_le (C.upper (by omega))).not_ge
    simp only [not_le] at rj
    have lo : i.val ≤ j := by
      by_contra! h'
      exact rj.not_ge (C.mono h' (by omega))
    have up : j < i.val+d.p := by
      by_contra! h'
      exact hi.not_ge ((C.mono h' (by omega)).trans lj)
    let m := j+1-i.val
    have em : i.val+m = j+1 := by unfold m; omega
    obtain ⟨P,_,_,H⟩ := bspline_leftOrder C (valid d i) m (by omega) (by omega)
      (by rw [em,Nat.add_sub_cancel]; exact le_antisymm lj (C.mono lo (by omega)))
      (by rw [em]; exact rj)
    rw [em] at H
    have T := (((tendsto_id.mono_left nhdsWithin_le_nhds).sub
      (tendsto_const_nhds (x := d.supportLeft i))).pow (d.p+1-m)).mul
      ((P.hasDerivAt (d.supportLeft i)).continuousAt.continuousWithinAt.tendsto (s := Ioi (d.supportLeft i)))
    simp only [id_eq,sub_self,zero_pow (by omega : d.p+1-m ≠ 0),zero_mul] at T
    apply T.congr'
    filter_upwards [Ioo_mem_nhdsGT rj] with x hx using (H x hx.1.le hx.2).symm
  · apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT lt] with x hx
    exact ((bspline_basic C (valid d i)).2.1 x (.inl hx.2)).symm

private lemma rightZero (i : Fin d.n) (ir : i ≤ r)
    (h : knot d.knots (r.val+1) < d.supportRight r) :
    Tendsto (bspline d.knots d.p i.val) (𝓝[<] (d.supportRight r)) (𝓝 0) := by
  have C := clamped_knots d d.p le_rfl
  have len := d.knots_length
  rcases (rightMono d ir).eq_or_lt with e|lt
  · rw [← e] at h ⊢
    have hi := (C.mono (by omega : i.val+1 ≤ r.val+1) (by omega)).trans_lt h
    obtain ⟨j,hj,lj,rj⟩ := findSpan d (· < d.supportRight i)
      (by rw [← C.first 0 (by omega)]; exact (C.mono (Nat.zero_le (i.val+1)) (by omega)).trans_lt hi)
      (C.upper (valid d i)).not_gt
    simp only [not_lt] at rj
    have lo : i.val+1 ≤ j := by
      by_contra! h'
      exact hi.not_ge (rj.trans (C.mono h' (by omega)))
    have up : j < i.val+d.p+1 := by
      by_contra! h'
      exact lj.not_ge (C.mono h' (by omega))
    let m := i.val+d.p+1-j
    have em : i.val+d.p+1-m = j := by unfold m; omega
    obtain ⟨P,_,_,H⟩ := bspline_rightOrder C (valid d i) m (by omega) (by omega)
      (by rw [show i.val+d.p+2-m = j+1 by omega]; exact le_antisymm (C.mono up (valid d i)) rj)
      (by rw [em]; exact lj)
    rw [em] at H
    have T := (((tendsto_const_nhds (x := d.supportRight i)).sub
      (tendsto_id.mono_left nhdsWithin_le_nhds)).pow (d.p+1-m)).mul
      ((P.hasDerivAt (d.supportRight i)).continuousAt.continuousWithinAt.tendsto (s := Iio (d.supportRight i)))
    simp only [id_eq,sub_self,zero_pow (by omega : d.p+1-m ≠ 0),zero_mul] at T
    apply T.congr'
    filter_upwards [Ioo_mem_nhdsLT lj] with x hx using (H x hx.1 hx.2).symm
  · apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsLT lt] with x hx
    exact ((bspline_basic C (valid d i)).2.1 x (.inr (.inl hx.1))).symm

private lemma countDerivative (lr : l ≤ r) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Icc (d.supportLeft l) (d.supportRight r)))
    (rep : ∀ x ∈ Ioo (d.supportLeft l) (d.supportRight r),
      f x = ∑ i ∈ Finset.Icc l r, c i * bspline d.knots d.p i.val x) :
    ((Finset.range (d.n+1)).filter (fun i => d.blockDerivative c l r i ≠ 0)).card ≤
      r.val - l.val + ((if f (d.supportLeft l) = 0 then 1 else 0) +
        (if f (d.supportRight r) = 0 then 1 else 0)) := by
  let u := d.supportLeft l
  let v := d.supportRight r
  have uv : u < v := (width d l).trans_le (rightMono d lr)
  have vanish (x : ℝ) (s : Set ℝ) [NeBot (𝓝[s] x)] (hx : x ∈ Icc u v)
      (hs : Ioo u v ∈ 𝓝[s] x) (h : ∀ i ∈ Finset.Icc l r,
        Tendsto (bspline d.knots d.p i.val) (𝓝[s] x) (𝓝 0)) : f x = 0 := by
    have T : Tendsto f (𝓝[s] x) (𝓝 (f x)) :=
      ((hf x hx).mono_of_mem_nhdsWithin (mem_of_superset hs Ioo_subset_Icc_self)).tendsto
    have S : Tendsto (fun y => ∑ i ∈ Finset.Icc l r, c i * bspline d.knots d.p i.val y)
        (𝓝[s] x) (𝓝 (∑ i ∈ Finset.Icc l r, c i * (0 : ℝ))) :=
      tendsto_finsetSum _ fun i hi => tendsto_const_nhds.mul (h i hi)
    simp only [mul_zero,Finset.sum_const_zero] at S
    apply tendsto_nhds_unique T
    apply S.congr'
    filter_upwards [hs] with y hy using (rep y hy).symm
  have C := clamped_knots d d.p le_rfl
  have len := d.knots_length
  have L (h : d.blockDerivative c l r l.val ≠ 0) : f u = 0 := by
    apply vanish u (Ioi u) (left_mem_Icc.mpr uv.le) (Ioo_mem_nhdsGT uv)
    intro i hi
    apply d.leftZero l i (Finset.mem_Icc.mp hi).1
    apply (C.mono (by omega : l.val ≤ l.val+d.p) (by omega)).lt_of_ne
    intro e
    exact h (by simp [blockDerivative,e])
  have R (h : d.blockDerivative c l r (r.val+1) ≠ 0) : f v = 0 := by
    apply vanish v (Iio v) (right_mem_Icc.mpr uv.le) (Ioo_mem_nhdsLT uv)
    intro i hi
    apply d.rightZero r i (Finset.mem_Icc.mp hi).2
    apply (C.mono (by omega : r.val+1 ≤ r.val+d.p+1) (valid d r)).lt_of_ne
    intro e
    exact h (by simp [blockDerivative,show r.val+1+d.p = r.val+d.p+1 by omega,e])
  let S := Finset.Ico (l.val + if f u = 0 then 0 else 1)
    (r.val+1 + if f v = 0 then 1 else 0)
  apply le_trans (b := S.card)
  · apply Finset.card_le_card
    intro i hi
    have hn := (Finset.mem_filter.mp hi).2
    have mem (j) (h : d.blockCoeff c l r j ≠ 0) : l.val ≤ j ∧ j ≤ r.val := by
      unfold blockCoeff at h
      split_ifs at h <;> first | assumption | contradiction
    have range : l.val ≤ i ∧ i ≤ r.val+1 := by
      by_cases h : d.blockCoeff c l r i = 0
      · have ho : i ≠ 0 := by intro e; subst i; simp [blockDerivative,h] at hn
        have H := mem (i-1) (by intro e; simp [blockDerivative,e,h,ho] at hn)
        omega
      have := mem i h
      omega
    have le : i = l.val → f u = 0 := by rintro rfl; exact L hn
    have re : i = r.val+1 → f v = 0 := by rintro rfl; exact R hn
    unfold S
    rw [Finset.mem_Ico]
    constructor
    · split
      · omega
      · rename_i h; have := mt le h; omega
    · split
      · omega
      · rename_i h; have := mt re h; omega
  · unfold S u v
    rw [Nat.card_Ico]
    split_ifs <;> omega

private lemma variation {u v : ℝ} (hu : d.a ≤ u) (hv : v ≤ d.b)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Icc u v)) (E : Finset ℝ)
    (w : ℕ → ℝ)
    (hd : ∀ x ∈ Ioo u v, x ∉ E →
      HasDerivAt f (splineValue d.knots (d.p-1) w x) x)
    (dense : ∀ a b, u ≤ a → a < b → b ≤ v → ∃ y ∈ Ioo a b, f y ≠ 0)
    (hp : 1 ≤ d.p) (Z : Finset ℝ) (hz : ∀ x ∈ Z, x ∈ Icc u v ∧ f x = 0)
    (one : ∃ x ∈ Ioo u v, f x = 0) :
    Z.card ≤ ((Finset.range (d.n+1)).filter fun i => w i ≠ 0).card := by
  let g := splineValue d.knots (d.p-1) w
  have len : d.knots.length - (d.p-1+1) = d.n+1 := by rw [knots_length]; omega
  have pos : 0 < ((Finset.range (d.n+1)).filter fun i => w i ≠ 0).card := by
    obtain ⟨z,hz,ez⟩ := one
    obtain ⟨y,hy,ny⟩ := dense z v hz.1.le hz.2 le_rfl
    obtain ⟨x,_,_,p⟩ := rise (g := g) (w := f y) E hy.1
      (hf.mono (Icc_subset_Icc hz.1.le hy.2.le))
      (fun x hx => hd x (Ioo_subset_Ioo hz.1.le hy.2.le hx))
      (by rw [ez,sub_zero]; exact mul_self_pos.mpr ny)
    apply Finset.card_pos.mpr
    by_contra h
    apply (right_ne_zero_of_mul p.ne')
    unfold g splineValue
    rw [len]
    apply Finset.sum_eq_zero
    intro i hi
    have : w i = 0 := by
      by_contra ne
      exact h ⟨i,Finset.mem_filter.mpr ⟨hi,ne⟩⟩
    rw [this,zero_mul]
  by_cases small : Z.card ≤ 1
  · omega
  have ne := Finset.card_pos.mp (show 0 < Z.card by omega)
  let a := Z.min' ne
  have ha : a ∈ Z := Z.min'_mem ne
  have card := Finset.card_erase_add_one ha
  have pair : ∀ x ∈ (Z : Set ℝ), ∀ y ∈ (Z : Set ℝ), x < y →
      ∃ t s, x < t ∧ t < s ∧ s < y ∧ t ∉ E ∧ s ∉ E ∧ g t * g s < 0 := by
    intro x hx y hy xy
    exact opposite E hf hd dense x y (hz x hx).1.1 xy (hz y hy).1.2 (hz x hx).2 (hz y hy).2
  obtain ⟨X,H,K⟩ := samples (v := v) pair (Z.erase a) a ha (fun b hb => by
    obtain ⟨ne',h⟩ := Finset.mem_erase.mp hb
    exact ⟨h,(Z.min'_le b h).lt_of_ne ne'.symm,(hz b h).1.2⟩)
    (Finset.card_pos.mp (by omega))
  have mono (i j : ℕ) (ij : i < j) (hj : j < Z.card) : X i ≤ X j := by
    induction j with
    | zero => omega
    | succ j ih =>
      have h := (K j (by omega)).1.le
      rcases (show i ≤ j by omega).eq_or_lt with e|lt
      · subst i; exact h
      exact (ih lt (by omega)).trans h
  have upper := splineSampling (clamped_knots d (d.p-1) (by omega)) w Z.card X
    (fun i hi => ⟨(hu.trans (hz a ha).1.1).trans_lt (H i (by omega)).1.1,
      (H i (by omega)).1.2.trans_le hv⟩) mono
  rw [len] at upper
  have lower : (Z.erase a).card ≤ signChanges Z.card (fun i => g (X i)) := by
    apply le_csSup (altBound _ _)
    exact ⟨id,fun i hi => ⟨by simp; omega,(H i hi).2.2⟩,fun i hi => ⟨by simp,(K i hi).2⟩⟩
  have := lower.trans (upper.trans (changesBound _ _))
  omega

theorem splineZeroBound : splineZeroBoundSpec := by
  intro D hp c l r lr u v sub block f hf eq b₀
  have rep (x : ℝ) (hx : x ∈ Ioo u v) :=
    (eq hx).trans (restrictSum D c l r block x hx)
  have bound := D.countDerivative c l r lr f hf rep
  refine ⟨bound,?_⟩
  intro Z hz
  rcases Z.eq_empty_or_nonempty with e|ne
  · simp [e]
  have C := clamped_knots D D.p le_rfl
  have len := D.knots_length
  have hu : D.a ≤ u := by
    rw [← C.first 0 (by omega)]
    exact C.mono (Nat.zero_le l.val) (by omega)
  have hv : v ≤ D.b := C.upper (valid D r)
  have uv : u < v := (width D l).trans_le (rightMono D lr)
  let E := (Finset.range D.knots.length).image (knot D.knots)
  have hd (x : ℝ) (hx : x ∈ Ioo u v) (nx : x ∉ E) :
      HasDerivAt f (splineValue D.knots (D.p-1) (D.blockDerivative c l r) x) x := by
    obtain ⟨j,hj,lj,rj⟩ := findSpan D (· ≤ x) (hu.trans hx.1.le) (hx.2.trans_le hv).not_ge
    have lt : knot D.knots j < x := lj.lt_of_ne fun e =>
      nx (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (by omega),e⟩)
    apply (D.derivativeSum c l r hp x j hj ⟨lt,not_le.mp rj⟩).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using rep y hy
  have dense (a b : ℝ) (ua : u ≤ a) (ab : a < b) (bv : b ≤ v) :
      ∃ y ∈ Ioo a b, f y ≠ 0 := by
    obtain ⟨y,hy,h⟩ := D.somewhere c l r sub a b ua ab bv
    exact ⟨y,hy,by rw [eq (Ioo_subset_Ioo ua bv hy)]; exact h⟩
  have zeros (x) (hx : x ∈ Z) : x ∈ Ioo u v ∧ f x = 0 :=
    ⟨(hz x hx).1,(eq (hz x hx).1).trans (hz x hx).2⟩
  have one : ∃ x ∈ Ioo u v, f x = 0 := by
    obtain ⟨x,hx⟩ := ne
    exact ⟨x,zeros x hx⟩
  let T := if f u = 0 then insert u Z else Z
  let W := if f v = 0 then insert v T else T
  have ht (x) (hx : x ∈ T) : x ∈ Ico u v ∧ f x = 0 := by
    by_cases h : x ∈ Z
    · obtain ⟨⟨a,b⟩,e⟩ := zeros x h
      exact ⟨⟨a.le,b⟩,e⟩
    simp [T,h] at hx
    grind [Set.mem_Ico]
  have hw (x) (hx : x ∈ W) : x ∈ Icc u v ∧ f x = 0 := by
    by_cases h : x ∈ T
    · obtain ⟨⟨a,b⟩,e⟩ := ht x h
      exact ⟨⟨a,b.le⟩,e⟩
    simp [W,h] at hx
    grind [Set.mem_Icc]
  have nun : u ∉ Z := fun h => (zeros u h).1.1.false
  have nvn : v ∉ T := fun h => (ht v h).1.2.false
  have ct : T.card = Z.card + if f u = 0 then 1 else 0 := by
    unfold T
    split <;> simp [nun]
  have cw : W.card = Z.card + b₀ := by
    unfold W b₀
    split <;> simp [nvn,ct,add_assoc]
  have H := (D.variation hu hv f hf E _ hd dense hp W hw one).trans bound
  rw [cw] at H
  exact Nat.le_of_add_le_add_right H

end JointExpansions.AN13.KnotData
