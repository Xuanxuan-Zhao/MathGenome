import Mathlib.Tactic.LinearCombination
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.KnotData
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.SplineSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.Degree.Operations

noncomputable section
namespace JointExpansions.AN13
open Polynomial
variable {t : List ℝ} {r i : ℕ} {a b : ℝ}

theorem Clamped.down (c : Clamped t (r+1) a b) : Clamped t r a b :=
  ⟨c.lt, by have := c.size; omega, c.mono, fun j h => c.first j (by omega),
    fun j h h' => c.last j h (by omega), c.end_eq⟩

theorem Clamped.upper (c : Clamped t r a b) {j : ℕ} (h : j < t.length) :
    knot t j ≤ b :=
  (c.mono (show j ≤ t.length-1 by omega) (by omega)).trans
    (c.last _ (by omega) (by omega)).le

private theorem children (h : validIndex t (r+1) i) :
    validIndex t r i ∧ validIndex t r (i+1) := by
  unfold validIndex at *
  omega

private theorem bounds (c : Clamped t r a b) (h : validIndex t r i) (x : ℝ) :
    0 ≤ bspline t r i x ∧
    (bspline t r i x ≠ 0 → knot t i ≤ x ∧ x ≤ knot t (i+r+1) ∧
      knot t i < knot t (i+r+1)) := by
  induction r generalizing i with
  | zero =>
    rw [bspline]
    split_ifs <;> simp_all only [Nat.add_zero, zero_le_one, ne_eq, one_ne_zero,
      not_false_eq_true, true_implies, le_refl, not_true_eq_false, false_implies, and_self,
      true_and] <;> grind
  | succ r ih =>
    obtain ⟨hl,hr⟩ := children h
    obtain ⟨nl,sl⟩ := ih c.down hl
    obtain ⟨nr,sr⟩ := ih c.down hr
    unfold validIndex at h
    rw [Nat.add_succ i r, bspline]
    have L := c.mono (show i+r+1 ≤ i+r+2 by omega) (by omega)
    have R := c.mono (show i ≤ i+1 by omega) (by omega)
    rw [show i+1+r+1 = i+r+2 by omega] at sr
    constructor
    · apply add_nonneg
      · by_cases z : bspline t r i x = 0
        · simp [z]
        exact mul_nonneg (div_nonneg (sub_nonneg.mpr (sl z).1)
          (sub_nonneg.mpr (sl z).2.2.le)) nl
      · by_cases z : bspline t r (i+1) x = 0
        · simp [z]
        exact mul_nonneg (div_nonneg (sub_nonneg.mpr (sr z).2.1)
          (sub_nonneg.mpr (sr z).2.2.le)) nr
    · intro ne
      by_cases z : bspline t r i x = 0
      · have w : bspline t r (i+1) x ≠ 0 := fun e => ne (by simp [z,e])
        exact ⟨R.trans (sr w).1, (sr w).2.1, R.trans_lt (sr w).2.2⟩
      exact ⟨(sl z).1, (sl z).2.1.trans L, (sl z).2.2.trans_le L⟩

private theorem off (c : Clamped t r a b) (h : validIndex t r i) (x : ℝ)
    (hx : x < knot t i ∨ knot t (i+r+1) < x ∨ knot t i = knot t (i+r+1)) :
    bspline t r i x = 0 := by
  by_contra ne
  obtain ⟨u,v,w⟩ := (bounds c h x).2 ne
  rcases hx with hx|hx|hx <;> linarith


private theorem telescope (f : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, (f i - f (i+1))) = f 0 - f n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

theorem bspline_partition : SupportSpec.partition := by
  intro t r a b c x hx
  induction r with
  | zero =>
    let f : ℕ → ℝ := fun i => if x = b then (if knot t i < x then 1 else 0)
      else (if knot t i ≤ x then 1 else 0)
    have sz := c.size
    have h0 : f 0 = 1 := by
      simp only [f, c.first 0 le_rfl]
      split
      · subst x; exact ite_eq_left c.lt
      · exact ite_eq_left hx.1
    have hn : f (t.length-1) = 0 := by
      simp only [f, c.last (t.length-1) (by omega) (by omega)]
      split
      · subst x; simp
      · exact ite_eq_right (not_le.mpr (lt_of_le_of_ne hx.2 ‹x ≠ b›))
    rw [Nat.sub_zero, ← sub_zero (1 : ℝ), ← h0, ← hn, ← telescope]
    apply Finset.sum_congr rfl
    intro i hi
    have m := c.mono (show i ≤ i+1 by omega) (by simp at hi; omega)
    simp only [bspline, c.end_eq, Option.some.injEq, f]
    split_ifs <;> first | ring1 | grind
  | succ r ih =>
    let n := t.length-(r+1)-1
    have sz := c.size
    have en : t.length-r-1 = n+1 := by unfold n; omega
    let f := fun i => (knot t (i+r+1) - x) / (knot t (i+r+1) - knot t i) * bspline t r i x
    have z0 : f 0 = 0 := by simp [f, c.first 0 (by omega), c.first (r+1) le_rfl]
    have idx : validIndex t r n := by unfold validIndex n; omega
    have zn : bspline t r n x = 0 := by
      apply off c.down idx x
      right; right
      unfold n
      rw [c.last _ (by omega) (by omega), c.last _ (by omega) (by omega)]
    have fn : f n = 0 := by simp [f,zn]
    specialize ih c.down
    rw [en, Finset.sum_range_succ, zn, add_zero] at ih
    change (∑ i ∈ Finset.range n, bspline t (r+1) i x) = 1
    calc
      _ = ∑ i ∈ Finset.range n, (bspline t r i x - (f i - f (i+1))) := by
        apply Finset.sum_congr rfl
        intro i hi
        have vi : validIndex t r i := by
          simp only [Finset.mem_range,n] at hi
          unfold validIndex; omega
        simp only [bspline, f, show i+1+r+1 = i+r+2 by omega]
        by_cases e : bspline t r i x = 0
        · rw [e]; ring
        have d := sub_ne_zero.mpr ((bounds c.down vi x).2 e).2.2.ne'
        generalize bspline t r (i+1) x = y
        have E : (x - knot t i) / (knot t (i+r+1) - knot t i) +
            (knot t (i+r+1) - x) / (knot t (i+r+1) - knot t i) = 1 := by
          rw [← add_div, sub_add_sub_cancel', div_self d]
        linear_combination bspline t r i x * E
      _ = 1 := by rw [Finset.sum_sub_distrib,telescope,z0,fn,ih]; ring

theorem bspline_pieces : SupportSpec.pieces := by
  intro t r i a b c h j hj gap
  induction r generalizing i with
  | zero =>
    unfold validIndex at h
    have u := c.upper hj
    have v := c.upper h
    by_cases e : i = j
    · subst i
      refine ⟨1, by simp, ?_⟩
      intro x hx
      unfold knotSpan at hx
      simp only [bspline,c.end_eq,Option.some.injEq,eval_one]
      split_ifs <;> grind
    refine ⟨0, by simp, ?_⟩
    intro x hx
    unfold knotSpan at hx
    have m : knot t (i+1) ≤ knot t j ∨ knot t (j+1) ≤ knot t i := by
      rcases lt_or_gt_of_ne e with l|l
      · exact .inl (c.mono l (by omega))
      · exact .inr (c.mono l (by omega))
    simp only [bspline,c.end_eq,Option.some.injEq,eval_zero]
    split_ifs <;> grind
  | succ r ih =>
    obtain ⟨hl,hr⟩ := children h
    obtain ⟨P,hP,p⟩ := ih c.down hl
    obtain ⟨Q,hQ,q⟩ := ih c.down hr
    refine ⟨(X - C (knot t i)) * (C (knot t (i+r+1) - knot t i)⁻¹ * P) +
      (C (knot t (i+r+2)) - X) * (C (knot t (i+r+2) - knot t (i+1))⁻¹ * Q), ?_, ?_⟩
    · rw [Nat.add_comm r 1]
      apply (natDegree_add_le _ _).trans
      apply max_le
      · apply (natDegree_mul_le).trans
        exact Nat.add_le_add ((natDegree_sub_le _ _).trans (by simp))
          ((natDegree_mul_le).trans (by simpa using hP))
      · apply (natDegree_mul_le).trans
        exact Nat.add_le_add ((natDegree_sub_le _ _).trans (by simp))
          ((natDegree_mul_le).trans (by simpa using hQ))
    · intro x hx
      rw [bspline,p x hx,q x hx]
      simp only [eval_add,eval_mul,eval_sub,eval_C,eval_X,div_eq_mul_inv]
      ring

theorem bspline_leftOrder : SupportSpec.leftOrder := by
  intro t r i a b c h
  induction r generalizing i with
  | zero =>
    intro l lo hi _ gap
    obtain rfl : l = 1 := by omega
    refine ⟨1, by simp, by simp, ?_⟩
    intro x hx hy
    have ne := (hy.trans_le (c.upper (j := i+1) h)).ne'
    simp [bspline,c.end_eq,ne,hx,hy]
  | succ r ih =>
    intro l lo hi eq gap
    obtain ⟨hl,hr⟩ := children h
    unfold validIndex at h
    have top := gap.trans_le (c.mono (show i+l ≤ i+r+2 by omega) (by omega))
    have rightPart (hl' : 2 ≤ l) :
        ∃ Q : ℝ[X], 0 < Q.eval (knot t i) ∧ (l = r+2 → Q.eval (knot t i) = 1) ∧
          ∀ x, knot t i ≤ x → x < knot t (i+l) →
          (knot t (i+r+2) - x) / (knot t (i+r+2) - knot t (i+1)) *
            bspline t r (i+1) x = (x - knot t i)^(r+2-l) * Q.eval x := by
      have e : knot t (i+1) = knot t i :=
        le_antisymm ((c.mono (show i+1 ≤ i+l-1 by omega) (by omega)).trans eq.le)
          (c.mono (by omega) (by omega))
      have H := ih c.down hr (l-1) (by omega) (by omega)
      rw [show i+1+(l-1) = i+l by omega, e,
        show r+1-(l-1) = r+2-l by omega] at H
      obtain ⟨Q,hQ,q1,q⟩ := H eq gap
      have d := sub_ne_zero.mpr top.ne'
      refine ⟨(C (knot t (i+r+2)) - X) * C (knot t (i+r+2) - knot t i)⁻¹ * Q,
        ?_, ?_, ?_⟩
      · simpa only [eval_mul,eval_sub,eval_C,eval_X,mul_inv_cancel₀ d,one_mul] using hQ
      · intro he
        simp only [eval_mul,eval_sub,eval_C,eval_X,mul_inv_cancel₀ d,one_mul,q1 (by omega)]
      · intro x hx hy
        rw [q x hx hy,e]
        simp only [eval_mul,eval_sub,eval_C,eval_X,div_eq_mul_inv]
        ring
    by_cases full : l = r+2
    · obtain ⟨Q,hQ,q1,q⟩ := rightPart (by omega)
      refine ⟨Q,hQ,q1,?_⟩
      intro x hx hy
      have E : knot t (i+r+1) = knot t i := by
        rwa [show i+l-1 = i+r+1 by omega] at eq
      rw [bspline,q x hx hy,E,sub_self,div_zero,zero_mul,zero_add]
    obtain ⟨P,hP,_,p⟩ := ih c.down hl l lo (by omega) eq gap
    have dp := sub_pos.mpr (gap.trans_le
      (c.mono (show i+l ≤ i+r+1 by omega) (by omega)))
    let R := C (knot t (i+r+1) - knot t i)⁻¹ * P
    have rp : 0 < R.eval (knot t i) := by
      simp only [R,eval_mul,eval_C]
      exact mul_pos (inv_pos.mpr dp) hP
    have re (x : ℝ) (hx : knot t i ≤ x) (hy : x < knot t (i+l)) :
        (x - knot t i) / (knot t (i+r+1) - knot t i) * bspline t r i x =
          (x - knot t i)^(r+2-l) * R.eval x := by
      rw [p x hx hy,show r+2-l = r+1-l+1 by omega,pow_succ]
      simp only [R,eval_mul,eval_C,div_eq_mul_inv]
      ring
    by_cases one : l = 1
    · refine ⟨R,rp,fun e => (full e).elim,?_⟩
      intro x hx hy
      subst l
      rw [bspline,re x hx hy,off c.down hr x (.inl hy),mul_zero,add_zero]
    obtain ⟨Q,hQ,_,q⟩ := rightPart (by omega)
    refine ⟨R+Q,by rw [eval_add]; exact add_pos rp hQ,fun e => (full e).elim,?_⟩
    intro x hx hy
    rw [bspline,re x hx hy,q x hx hy,eval_add,mul_add]

theorem bspline_rightOrder : SupportSpec.rightOrder := by
  intro t r i a b c h
  induction r generalizing i with
  | zero =>
    intro l lo hi _ gap
    obtain rfl : l = 1 := by omega
    refine ⟨1, by simp, by simp, ?_⟩
    intro x hx hy
    simp only [Nat.add_zero,Nat.add_sub_cancel] at hx hy
    have ne := (hy.trans_le (c.upper (j := i+1) h)).ne'
    simp [bspline,c.end_eq,ne,hx.le,hy]
  | succ r ih =>
    intro l lo hi eq gap
    obtain ⟨hl,hr⟩ := children h
    unfold validIndex at h
    rw [Nat.add_succ i r] at eq gap ⊢
    have top := (c.mono (show i ≤ i+r+2-l by omega) (by omega)).trans_lt gap
    have leftPart (hl' : 2 ≤ l) :
        ∃ Q : ℝ[X], 0 < Q.eval (knot t (i+r+2)) ∧
          (l = r+2 → Q.eval (knot t (i+r+2)) = 1) ∧
          ∀ x, knot t (i+r+2-l) < x → x < knot t (i+r+2) →
          (x - knot t i) / (knot t (i+r+1) - knot t i) *
            bspline t r i x = (knot t (i+r+2) - x)^(r+2-l) * Q.eval x := by
      have e : knot t (i+r+1) = knot t (i+r+2) :=
        le_antisymm (c.mono (by omega) (by omega))
          (eq.ge.trans (c.mono (by omega) (by omega)))
      have H := ih c.down hl (l-1) (by omega) (by omega)
      rw [show i+r+2-(l-1) = i+r+1+2-l by omega,
          show i+r+1-(l-1) = i+r+2-l by omega, e,
          show r+1-(l-1) = r+2-l by omega] at H
      obtain ⟨Q,hQ,q1,q⟩ := H eq gap
      have d := sub_ne_zero.mpr top.ne'
      refine ⟨(X - C (knot t i)) * C (knot t (i+r+2) - knot t i)⁻¹ * Q,
        ?_, ?_, ?_⟩
      · simpa only [eval_mul,eval_sub,eval_C,eval_X,mul_inv_cancel₀ d,one_mul] using hQ
      · intro he
        simp only [eval_mul,eval_sub,eval_C,eval_X,mul_inv_cancel₀ d,one_mul,q1 (by omega)]
      · intro x hx hy
        rw [q x hx hy,e]
        simp only [eval_mul,eval_sub,eval_C,eval_X,div_eq_mul_inv]
        ring
    by_cases full : l = r+2
    · obtain ⟨Q,hQ,q1,q⟩ := leftPart (by omega)
      refine ⟨Q,hQ,q1,?_⟩
      intro x hx hy
      have E : knot t (i+1) = knot t (i+r+2) := by
        rwa [show i+r+1+2-l = i+1 by omega] at eq
      rw [bspline,q x hx hy,E,sub_self,div_zero,zero_mul,add_zero]
    have H := ih c.down hr l lo (by omega)
    rw [show i+1+r = i+r+1 by omega] at H
    obtain ⟨P,hP,_,p⟩ := H eq gap
    have dp := sub_pos.mpr ((c.mono (show i+1 ≤ i+r+2-l by omega) (by omega)).trans_lt gap)
    let R := C (knot t (i+r+2) - knot t (i+1))⁻¹ * P
    have rp : 0 < R.eval (knot t (i+r+2)) := by
      simp only [R,eval_mul,eval_C]
      exact mul_pos (inv_pos.mpr dp) hP
    have re (x : ℝ) (hx : knot t (i+r+2-l) < x) (hy : x < knot t (i+r+2)) :
        (knot t (i+r+2) - x) / (knot t (i+r+2) - knot t (i+1)) *
          bspline t r (i+1) x = (knot t (i+r+2) - x)^(r+2-l) * R.eval x := by
      rw [p x hx hy,show r+2-l = r+1-l+1 by omega,pow_succ]
      simp only [R,eval_mul,eval_C,div_eq_mul_inv]
      ring
    by_cases one : l = 1
    · refine ⟨R,rp,fun e => (full e).elim,?_⟩
      intro x hx hy
      rw [bspline,re x hx hy]
      rw [show i+r+2-l = i+r+1 by omega] at hx
      rw [off c.down hl x (.inr (.inl hx)),mul_zero,zero_add]
    obtain ⟨Q,hQ,_,q⟩ := leftPart (by omega)
    refine ⟨Q+R,by rw [eval_add]; exact add_pos hQ rp,fun e => (full e).elim,?_⟩
    intro x hx hy
    rw [bspline,re x hx hy,q x hx hy,eval_add,mul_add]

theorem bspline_basic : SupportSpec.basic := by
  intro t r i a b c h
  refine ⟨fun x => (bounds c h x).1, off c h, ?_⟩
  induction r generalizing i with
  | zero =>
    intro x u v
    have ne := (v.trans_le (c.upper h)).ne'
    simp [bspline,c.end_eq,ne,u.le,v]
  | succ r ih =>
    intro x u v
    obtain ⟨hl,hr⟩ := children h
    unfold validIndex at h
    rw [Nat.add_succ i r] at v
    have m := c.mono (show i+1 ≤ i+r+1 by omega) (by omega)
    have z := c.mono (show i ≤ i+r+1 by omega) (by omega)
    have y := c.mono (show i+1 ≤ i+r+2 by omega) (by omega)
    rw [bspline]
    rcases lt_or_ge x (knot t (i+r+1)) with l|l
    · exact add_pos_of_pos_of_nonneg
        (mul_pos (div_pos (sub_pos.mpr u) (sub_pos.mpr (u.trans l))) (ih c.down hl x u l))
        (mul_nonneg (div_nonneg (sub_nonneg.mpr v.le) (sub_nonneg.mpr y))
          (bounds c.down hr x).1)
    have vx : x < knot t (i+1+r+1) := by rwa [show i+1+r+1 = i+r+2 by omega]
    apply add_pos_of_nonneg_of_pos
      (mul_nonneg (div_nonneg (sub_nonneg.mpr u.le) (sub_nonneg.mpr z)) (bounds c.down hl x).1)
    apply mul_pos (div_pos (sub_pos.mpr v) (sub_pos.mpr ((m.trans l).trans_lt v)))
    rcases (m.trans l).lt_or_eq with w|w
    · exact ih c.down hr x w vx
    have E : knot t (i+1+(r+1)-1) = knot t (i+1) := by
      rw [show i+1+(r+1)-1 = i+r+1 by omega]
      exact le_antisymm (l.trans w.ge) m
    have G : knot t (i+1) < knot t (i+1+(r+1)) := w.trans_lt vx
    obtain ⟨P,_,one,p⟩ := bspline_leftOrder c.down hr (r+1) (by omega) le_rfl E G
    subst x
    rw [p _ le_rfl G, one rfl, Nat.sub_self, pow_zero, one_mul]
    exact zero_lt_one

end JointExpansions.AN13
