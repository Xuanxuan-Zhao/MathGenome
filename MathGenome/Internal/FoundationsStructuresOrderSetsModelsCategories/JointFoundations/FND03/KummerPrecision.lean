import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.KummerPrecision
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Values
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace JointFoundations.FND03.Valued
open Finset Polynomial
variable {F : Type*} [Field F] (A : ValuationSubring F)

private theorem vp (x : F) (n : ℕ) : value A (x^n) = n • value A x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, value_mul, ih, succ_nsmul]

private theorem divPos {x y : F} (hy : y ≠ 0) (h : value A y < value A x) :
    0 < value A (x/y) := by
  by_contra! hn
  apply h.not_ge
  calc
    _ = value A (x/y) + value A y := by rw [← value_mul, div_mul_cancel₀ _ hy]
    _ ≤ 0 + value A y := add_le_add_left hn _
    _ = _ := zero_add _

private theorem high {t : WithTop (Gamma A)} {x y : F}
    (hx : t < value A x) (hy : t < value A y) : t < value A (x+y) :=
  (lt_min hx hy).trans_le (value_add_ge A x y)

private theorem binom (x : F) {p : ℕ} (hp : 2 ≤ p) :
    (1+x)^p = 1+x^p+(p : F)*x + ∑ j ∈ Ico 2 p, (p.choose j : F)*x^j := by
  rw [add_comm 1 x, add_pow, sum_range_succ, ← sum_range_add_sum_Ico _ hp]
  simp [sum_range_succ, mul_comm (x ^ _) (_ : F)]
  ring

private theorem liftRoot (hA : Henselian A) {p : ℕ} (hp : 2 ≤ p)
    (a : ℕ → F) (ha : ∀ j ∈ Ico 2 p, 0 < value A (a j))
    (d : F) (hd : 0 < value A d) :
    ∃ y : F, y^p-y + ∑ j ∈ Ico 2 p, a j*y^j = d := by
  let s := Ico 2 p
  let f : s → A := fun j => ⟨a j, (mem_iff_value_nonneg A _).mpr (ha j j.property).le⟩
  let e : A := ⟨d, (mem_iff_value_nonneg A _).mpr hd.le⟩
  let P : A[X] := X^p-X + ∑ j ∈ s.attach, C (f j)*X^(j : ℕ) - C e
  have hf (j : s) : IsLocalRing.residue A (f j) = 0 :=
    (IsLocalRing.residue_eq_zero_iff _).mpr ((mem_maximalIdeal_iff_value_pos A _).mpr (ha j j.property))
  have he : IsLocalRing.residue A e = 0 :=
    (IsLocalRing.residue_eq_zero_iff _).mpr ((mem_maximalIdeal_iff_value_pos A _).mpr hd)
  have hP : P.map (IsLocalRing.residue A) = X^p-X := by
    simp [P, Polynomial.map_sum, hf, he]
  obtain ⟨y, -, hy⟩ := hA P 0 (by simp [hP, zero_pow (show p ≠ 0 by omega)])
    (by simp [hP, derivative_X_pow, zero_pow (show p-1 ≠ 0 by omega)])
  refine ⟨y, ?_⟩
  simp only [P, eval_sub, eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C,
    sub_eq_zero] at hy
  have h := congrArg A.subtype hy
  simp only [map_add, map_sub, map_pow, _root_.map_sum, map_mul] at h
  rw [← sum_attach s (fun j => a j * (y : F)^j)]
  exact h

private theorem transform {p : ℕ} (hp : 2 ≤ p) {c : F} (hc : c ≠ 0)
    (eq : c^p = -(p : F)*c) (b y : F) :
    (1+c*y)^p = 1+b ↔
      y^p-y + ∑ j ∈ Ico 2 p, (p.choose j : F)*c^j/c^p*y^j = b/c^p := by
  rw [binom _ hp, eq_div_iff (pow_ne_zero p hc), add_mul, sum_mul]
  have aux (j : ℕ) : (p.choose j : F)*c^j/c^p*y^j*c^p = (p.choose j : F)*(c*y)^j := by
    rw [mul_right_comm, div_mul_cancel₀ _ (pow_ne_zero p hc), mul_pow, mul_assoc]
  simp_rw [aux]
  rw [mul_pow, eq]
  constructor <;> intro h <;> linear_combination h

private theorem termHigh {p : ℕ} (hp : p.Prime) {x c : F}
    (hl : value A (p : F) ≠ ⊤) (hx : 0 < value A x)
    (h2 : value A c < 2 • value A x) (j : ℕ) (hj : j ∈ Ico 2 p) :
    value A (p : F) + value A c < value A ((p.choose j : F)*x^j) := by
  obtain ⟨lo, hi⟩ := mem_Ico.mp hj
  obtain ⟨k, hk⟩ := hp.dvd_choose_self (by omega) hi
  have hnat : 0 ≤ value A (k : F) := (mem_iff_value_nonneg A _).mp (by rw [← map_natCast A.subtype k]; exact (k : A).property)
  rw [hk, Nat.cast_mul, value_mul, value_mul, vp]
  apply (WithTop.add_lt_add_left hl (h2.trans_le (nsmul_le_nsmul_left hx.le lo))).trans_le
  exact add_le_add (le_add_of_nonneg_right hnat) le_rfl

private theorem principal {x : F} (hx : 0 < value A x) : value A (1+x) = 0 := by
  rw [value_add_eq_min _ _ _ (by simpa using hx.ne), value_one, min_eq_left hx.le]

private theorem nonzero {x : F} (hx : value A x = 0) : x ≠ 0 := by
  intro he
  simp [he] at hx

set_option maxHeartbeats 800000 in
theorem kummerPrecision : Laws.kummerPrecision := by
  intro F _ _ A p hp _ hA c hc
  let l := value A (p : F)
  let t := value A (c^p)
  let a := fun j : ℕ => (p.choose j : F)*c^j/c^p
  have h2 := hp.two_le
  have hn : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have cn : c ≠ 0 := by
    intro e
    rw [e, zero_pow (show p-1 ≠ 0 by omega)] at hc
    exact hn (neg_eq_zero.mp hc.symm)
  have cp : c^p = -(p : F)*c := by
    rw [← hc, ← pow_succ, Nat.sub_add_cancel hp.pos]
  have hl : 0 < l := by
    have h : IsLocalRing.residue A (p : A) = 0 := by
      rw [map_natCast]
      exact CharP.cast_eq_zero (Residue A) p
    have h' := (mem_maximalIdeal_iff_value_pos A _).mp
      ((IsLocalRing.residue_eq_zero_iff _).mp h)
    change 0 < value A (A.subtype (p : A)) at h'
    rwa [map_natCast] at h'
  have lf : l ≠ ⊤ := mt (value_eq_top_iff A _).mp hn
  have tf : t ≠ ⊤ := mt (value_eq_top_iff A _).mp (pow_ne_zero p cn)
  have el : l = (p-1) • value A c := by rw [← vp, hc, value_neg]
  have et : t = l + value A c := by unfold t; rw [cp, value_mul, value_neg]
  have cv : 0 < value A c := by
    by_contra! h
    rw [el] at hl
    exact hl.not_ge (by simpa using nsmul_le_nsmul_right h (p-1))
  have tc : t ≤ l+l := by
    rw [et]
    apply add_le_add le_rfl
    rw [el]
    simpa using nsmul_le_nsmul_left cv.le (show 1 ≤ p-1 by omega)
  have ht : 0 < t := by rw [et]; exact hl.trans_le (le_add_of_nonneg_right cv.le)
  have ha : ∀ j ∈ Ico 2 p, 0 < value A (a j) := by
    intro j hj
    apply divPos A (pow_ne_zero p cn)
    rw [show value A (c^p) = _ from et]
    apply termHigh A hp lf cv _ j hj
    rw [two_nsmul]
    simpa using WithTop.add_lt_add_left (mt (value_eq_top_iff A c).mp cn) cv
  have root : ∀ b : F, t < value A b → ∃ z : F, z ≠ 0 ∧ z^p = 1+b := by
    intro b hb
    obtain ⟨y,hy⟩ := liftRoot A hA h2 a ha _ (divPos A (pow_ne_zero p cn) hb)
    have he := (transform h2 cn cp b y).mpr hy
    refine ⟨_, ?_, he⟩
    intro hz
    rw [hz, zero_pow hp.ne_zero] at he
    exact nonzero A (principal A (ht.trans hb)) he.symm
  have same (x y : F) (hy : value A y = 0) (h : t < value A (x-y)) :
      ∃ z : F, z ≠ 0 ∧ x = z^p*y := by
    obtain ⟨z,hz,e⟩ := root ((x-y)/y) (by rw [value_div, hy, sub_zero]; exact h)
    exact ⟨z,hz,by rw [e, add_mul, one_mul, div_mul_cancel₀ _ (nonzero A hy), add_sub_cancel]⟩
  refine ⟨⟨hl, ?_, tc⟩, ha, transform h2 cn cp, root, ?_, ?_⟩
  · change (p-1) • t = p • l
    unfold t
    rw [vp, el, smul_comm]
  · intro x y _ hy h
    exact same _ _ (principal A hy) (by rwa [add_sub_add_left_eq_sub])
  · intro u B hu hB
    have uv : 0 < value A u := by
      by_contra! h
      have h' := hl.trans hu
      rw [vp] at h'
      exact h'.not_ge (by simpa using nsmul_le_nsmul_right h p)
    have uc : value A c < 2 • value A u := by
      by_contra! h
      apply hu.not_ge
      change value A (u^p) ≤ l
      rw [vp, el]
      apply le_trans _ (nsmul_le_nsmul_right h (p-1))
      rw [← mul_smul]
      exact nsmul_le_nsmul_left uv.le (by omega)
    have pu : l < value A ((p : F)*u) := by
      rw [value_mul]
      simpa using WithTop.add_lt_add_left lf uv
    have err : t < value A ((1+u)^p - (1+u^p+(p : F)*u)) := by
      rw [binom _ h2, add_sub_cancel_left]
      apply sum_induction _ (fun x => t < value A x) (fun _ _ => high A)
      · rw [value_zero]; exact lt_top_iff_ne_top.mpr tf
      · rw [et]
        exact termHigh A hp lf uv uc
    have hb : l < value A (B-(p : F)*u) := by
      rw [sub_eq_add_neg]
      exact high A hB (by rwa [value_neg])
    have he : l < value A ((1+u)^p-1) := by
      rw [show (1+u)^p-1 = ((1+u)^p-(1+u^p+(p : F)*u)) + (u^p+(p : F)*u) by ring]
      exact high A (lt_of_le_of_lt (by rw [et]; exact le_add_of_nonneg_right cv.le) err)
        (high A hu pu)
    have diff : t < value A ((1+B+u^p) - (1+u)^p * (1+B-(p : F)*u)) := by
      rw [show (1+B+u^p) - (1+u)^p * (1+B-(p : F)*u) =
        -((1+u)^p-(1+u^p+(p : F)*u)) + -(((1+u)^p-1)*(B-(p : F)*u)) by ring]
      apply high A
      · rwa [value_neg]
      · rw [value_neg, value_mul]
        exact tc.trans_lt (WithTop.add_lt_add he hb)
    refine ⟨by rwa [neg_mul, value_neg], by rw [value_mul, value_neg], err, diff, ?_⟩
    have hm : value A ((1+u)^p * (1+B-(p : F)*u)) = 0 := by
      rw [value_mul, vp, principal A uv, smul_zero, zero_add, add_sub_assoc]
      exact principal A (hl.trans hb)
    obtain ⟨z,hz,ez⟩ := same _ _ hm diff
    exact ⟨z*(1+u), mul_ne_zero hz (nonzero A (principal A uv)), by rw [mul_pow, mul_assoc]; exact ez⟩

end JointFoundations.FND03.Valued
