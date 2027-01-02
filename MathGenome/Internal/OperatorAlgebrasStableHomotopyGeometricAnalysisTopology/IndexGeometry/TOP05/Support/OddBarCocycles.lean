import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.OddBarCocycles
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin

open CategoryTheory Simplicial
namespace IndexGeometry.TOP05.OddBarCocycles
open OddBarCocyclesSpec
noncomputable section
variable {p : ℕ}

private def Lab (p n : ℕ) := {v : Fin (n+1) → ZMod p // v 0 = 0}

private def normLab {n : ℕ} (v : Fin (n+1) → ZMod p) : Lab p n :=
  ⟨fun i => v i - v 0, sub_self _⟩

private def bar (p : ℕ) : SSet.{0} where
  obj n := Lab p n.unop.len
  map f := TypeCat.ofHom fun v => normLab (fun i => v.val (f.unop.toOrderHom i))
  map_id n := by
    ext v : 3
    apply Subtype.ext
    funext i
    change v.val i - v.val 0 = v.val i
    rw [v.property, sub_zero]
  map_comp f g := by
    ext v : 3
    apply Subtype.ext
    funext i
    exact (sub_sub_sub_cancel_right (v.val (f.unop.toOrderHom (g.unop.toOrderHom i)))
      (v.val (f.unop.toOrderHom (g.unop.toOrderHom 0))) (v.val (f.unop.toOrderHom 0))).symm

private def x (s : (bar p) _⦋1⦌) : ZMod p := (show Lab p 1 from s).val 1
private def liftX (s : (bar p) _⦋1⦌) : ZMod (p^2) := (x s).val
private def carry (a b : ZMod p) : ℕ := if a.val + b.val < p then 0 else 1
private def y (s : (bar p) _⦋2⦌) : ZMod p :=
  let v := (show Lab p 2 from s).val
  carry (v 1) (v 2 - v 1)

variable [Fact p.Prime]

private lemma carry_eq (a b : ZMod p) :
    (a+b).val + p * carry a b = a.val + b.val := by
  rw [ZMod.val_add]
  unfold carry
  split
  · rename_i h
    simp [Nat.mod_eq_of_lt h]
  · rename_i h
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by have := a.val_lt; have := b.val_lt; omega)]
    simp
    omega

private lemma carry_assoc (a b c : ZMod p) :
    carry b c + carry a (b+c) = carry (a+b) c + carry a b := by
  apply Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos
  rw [Nat.mul_add, Nat.mul_add]
  have h := carry_eq a (b+c)
  rw [← add_assoc] at h
  have := carry_eq (a+b) c
  have hab := carry_eq a b
  have hbc := carry_eq b c
  omega

omit [Fact p.Prime] in
private lemma dx : delta (x (p := p)) = 0 := by
  funext s
  simp [delta, Fin.sum_univ_succ]
  let v := (show Lab p 2 from s).val
  change v 2 - v 1 + (-(v 2 - v 0) + (v 1 - v 0)) = 0
  abel

private lemma dy : delta (y (p := p)) = 0 := by
  funext s
  norm_num [delta, Fin.sum_univ_succ]
  let v := (show Lab p 3 from s).val
  have hv : v 0 = 0 := (show Lab p 3 from s).property
  change (carry (v 2 - v 1) (v 3 - v 1 - (v 2 - v 1)) : ZMod p) +
    (-↑(carry (v 2 - v 0) (v 3 - v 0 - (v 2 - v 0))) +
    (↑(carry (v 1 - v 0) (v 3 - v 0 - (v 1 - v 0))) +
    -↑(carry (v 1 - v 0) (v 2 - v 0 - (v 1 - v 0))))) = 0
  have h := congrArg (Nat.cast (R := ZMod p)) (carry_assoc (v 1) (v 2 - v 1) (v 3 - v 2))
  rw [show v 2 - v 1 + (v 3 - v 2) = v 3 - v 1 by abel, add_sub_cancel, Nat.cast_add, Nat.cast_add] at h
  simp only [hv, sub_zero, sub_sub_sub_cancel_right]
  linear_combination h

private lemma dl (s : (bar p) _⦋2⦌) : delta liftX s = ↑(p * (y s).val) := by
  let v := (show Lab p 2 from s).val
  have hv : v 0 = 0 := (show Lab p 2 from s).property
  simp [-Nat.cast_mul, -ZMod.natCast_val, delta, Fin.sum_univ_succ]
  change ((v 2 - v 1).val : ZMod (p^2)) + (-↑(v 2 - v 0).val + ↑(v 1 - v 0).val) =
    ↑(p * (↑(carry (v 1) (v 2 - v 1)) : ZMod p).val)
  have ht : carry (v 1) (v 2 - v 1) < p := by
    have := (Fact.out : p.Prime).one_lt
    unfold carry
    split <;> omega
  rw [hv, sub_zero, sub_zero, ZMod.val_natCast_of_lt ht]
  have h := congrArg (Nat.cast (R := ZMod (p^2))) (carry_eq (v 1) (v 2 - v 1))
  rw [add_sub_cancel, Nat.cast_add, Nat.cast_add] at h
  linear_combination -h

-- The successive homogeneous labels are 0, a₀, a₀+1, a₁, a₁+1, ...
private def lab {r : ℕ} (a : Fin r → ZMod p) (i : Fin (2*r+1)) : ZMod p :=
  if h : i.val = 0 then 0 else
    a ⟨(i.val-1)/2, by omega⟩ + ↑((i.val-1)%2)

private def test {r : ℕ} (a : Fin r → ZMod p) : (bar p) _⦋2*r⦌ :=
  (⟨lab a, by simp [lab]⟩ : Lab p (2*r))

omit [Fact p.Prime] in
private lemma face_eq {n : ℕ} (s t : (bar p) _⦋n+1⦌) (i j : Fin (n+2)) (c : ZMod p)
    (h : ∀ u : Fin (n+1), (show Lab p (n+1) from s).val (i.succAbove u) =
      (show Lab p (n+1) from t).val (j.succAbove u) + c) :
    (bar p).δ i s = (bar p).δ j t := by
  apply Subtype.ext
  funext u
  let v := (show Lab p (n+1) from s).val
  let w := (show Lab p (n+1) from t).val
  change v (i.succAbove u) - v (i.succAbove 0) = w (j.succAbove u) - w (j.succAbove 0)
  unfold v w
  rw [h, h, add_sub_add_right_eq_sub]

private lemma sum_zero {r : ℕ} (g : (Fin (r+1) → ZMod p) → ZMod p)
    (hg : ∀ a (b : ZMod p), g (fun i => a i + b) = g a) :
    ∑ a, g a = 0 := by
  let S := fun b : ZMod p => ∑ a : Fin (r+1) → ZMod p, if a 0 = b then g a else 0
  have hs (b : ZMod p) : S 0 = S b := by
    apply Fintype.sum_equiv (Equiv.addRight (fun _ => b))
    intro a
    change (if a 0 = 0 then g a else 0) =
      if a 0 + b = b then g (fun i => a i + b) else 0
    simp [hg]
  rw [← Finset.sum_fiberwise Finset.univ (fun a : Fin (r+1) → ZMod p => a 0)]
  simp_rw [Finset.sum_filter]
  change ∑ b, S b = 0
  simp_rw [← hs]
  simp [ZMod.card, nsmul_eq_mul]

omit [Fact p.Prime] in
private lemma pair_sum (r : ℕ) (g : Fin (2*r) → ZMod p)
    (h : ∀ i : Fin r, g ⟨2*i.val, by omega⟩ + g ⟨2*i.val+1, by omega⟩ = 0) :
    ∑ j, g j = 0 := by
  induction r with
  | zero => simp
  | succ r ih =>
    change ∑ j : Fin (2*r+2), g j = 0
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ← add_assoc, show g 0 + g (Fin.succ 0) = 0 from h 0, zero_add]
    apply ih
    intro i
    convert h i.succ using 2 <;> congr 1

omit [Fact p.Prime] in
private lemma shifted {r : ℕ} (a : Fin (r+1) → ZMod p) (i : Fin (r+1)) :
    (bar p).δ (n := 2*r+1) ⟨2*i.val+1, by omega⟩ (test a) =
    (bar p).δ (n := 2*r+1) ⟨2*i.val+2, by omega⟩
      (test (a + fun j => if j = i then 1 else 0)) := by
  apply face_eq _ _ _ _ 0
  intro u
  change lab a (Fin.succAbove _ u) =
    lab (a + fun j => if j = i then 1 else 0) (Fin.succAbove _ u) + 0
  rw [add_zero]
  rcases lt_trichotomy u.val (2*i.val+1) with hl|he|hg
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by simp only [Fin.lt_def, Fin.val_castSucc]; omega), Fin.succAbove_of_castSucc_lt _ _ (by simp only [Fin.lt_def, Fin.val_castSucc]; omega)]
    simp only [lab, Fin.val_castSucc, Pi.add_apply]
    split
    · rfl
    · rw [ite_eq_right (by intro h; have := congrArg Fin.val h; simp at this; omega), add_zero]
  · rw [Fin.succAbove_of_le_castSucc _ _ (by simp only [Fin.le_def, Fin.val_castSucc]; omega), Fin.succAbove_of_castSucc_lt _ _ (by simp only [Fin.lt_def, Fin.val_castSucc]; omega)]
    simp only [lab, Fin.val_castSucc, Fin.val_succ, Pi.add_apply, dite_eq_right (show u.val ≠ 0 by omega),
      dite_eq_right (show u.val+1 ≠ 0 by omega)]
    rw [ite_eq_left (by ext; simp; omega), show (u.val+1-1)%2 = 1 by omega,
      show (u.val-1)%2 = 0 by omega, Nat.cast_one, Nat.cast_zero, add_zero]
    congr 2
    ext
    simp
    omega
  · rw [Fin.succAbove_of_le_castSucc _ _ (by simp only [Fin.le_def, Fin.val_castSucc]; omega), Fin.succAbove_of_le_castSucc _ _ (by simp only [Fin.le_def, Fin.val_castSucc]; omega)]
    simp only [lab, Fin.val_succ, Pi.add_apply]
    split
    · rfl
    · rw [ite_eq_right (by intro h; have := congrArg Fin.val h; simp at this; omega), add_zero]

private lemma cycle (r : ℕ) (f : (bar p) _⦋2*r+1⦌ → ZMod p) :
    ∑ a : Fin (r+1) → ZMod p, delta f (test a) = 0 := by
  unfold delta
  rw [Finset.sum_comm, Fin.sum_univ_succ]
  apply add_eq_zero_iff_eq_neg.mpr
  have hz : ∑ a : Fin (r+1) → ZMod p, f ((bar p).δ 0 (test a)) = 0 := by
    apply sum_zero
    intro a b
    apply congrArg f
    apply face_eq _ _ _ _ b
    intro u
    change lab (fun i => a i + b) (Fin.succAbove 0 u) = lab a (Fin.succAbove 0 u) + b
    rw [Fin.succAbove_of_le_castSucc _ _ (Fin.zero_le _)]
    simp [lab, add_right_comm]
  simp only [Fin.val_zero, pow_zero, one_mul, hz, zero_eq_neg]
  apply pair_sum (r+1)
  intro i
  simp only [Fin.val_succ, pow_succ, mul_neg, mul_one, neg_neg, ← Finset.mul_sum]
  have he : ∑ a : Fin (r+1) → ZMod p, f ((bar p).δ ⟨2*i.val+1, by omega⟩ (test a)) =
      ∑ a : Fin (r+1) → ZMod p, f ((bar p).δ ⟨2*i.val+2, by omega⟩ (test a)) :=
    Fintype.sum_equiv (Equiv.addRight (fun j => if j = i then 1 else 0)) _ _
      (fun a => congrArg f (shifted a i))
  rw [neg_mul]
  exact neg_add_eq_zero.mpr (congrArg (fun z => (-1 : ZMod p)^(2*i.val) * z) he)

omit [Fact p.Prime] in
private lemma front_test {r : ℕ} (a : Fin (r+1) → ZMod p) :
    (bar p).map (front (2*r)).op (test a) = test (fun i : Fin r => a i.castSucc) := by
  apply Subtype.ext
  funext i
  change Fin (2*r+1) at i
  change lab a ⟨i.val, by omega⟩ - lab a 0 = lab (fun j : Fin r => a j.castSucc) i
  simp [lab]

private lemma carry_one (b : ZMod p) : (carry b 1 : ZMod p) = if b = -1 then 1 else 0 := by
  have h : b.val + 1 < p ↔ b ≠ -1 := by
    have hb := b.val_lt
    have hp := (Fact.out : p.Prime).one_lt
    cases p with
    | zero => omega
    | succ n => rw [Ne, ← (ZMod.val_injective (n+1)).eq_iff, ZMod.val_neg_one]; omega
  simp [carry, ZMod.val_one, h]

omit [Fact p.Prime] in
private lemma last_pair {r : ℕ} (a : Fin (r+1) → ZMod p) :
    lab a ⟨2*r+1, by omega⟩ = a (Fin.last r) ∧
    lab a ⟨2*r+2, by omega⟩ = a (Fin.last r) + 1 := by
  simp only [lab, dite_eq_right (show 2*r+1 ≠ 0 by omega), dite_eq_right (show 2*r+2 ≠ 0 by omega)]
  rw [show (2*r+1-1)%2 = 0 by omega, show (2*r+2-1)%2 = 1 by omega]
  simp [Fin.last, show (2*r+1)/2 = r by omega]

private lemma eval_test (r : ℕ) (a : Fin (r+1) → ZMod p) :
    cupPow y r (test a) = if a = (fun _ => -1) then 1 else 0 := by
  induction r with
  | zero =>
    change (carry (lab a 1) (lab a 2 - lab a 1) : ZMod p) = _
    have h1 : lab a 1 = a 0 := (last_pair a).1
    have h2 : lab a 2 = a 0 + 1 := (last_pair a).2
    rw [h1, h2, add_sub_cancel_left, carry_one]
    simp [funext_iff, Fin.forall_fin_one]
  | succ r ih =>
    simp only [cupPow, front_test, ih]
    split
    next h =>
      rw [one_mul]
      let n := 2*(r+1)
      have h0 : lab a ⟨n, by unfold n; omega⟩ = 0 := by
        have e := (last_pair (fun i : Fin (r+1) => a i.castSucc)).2
        rw [show a (Fin.last r).castSucc = -1 from congrFun h (Fin.last r), neg_add_cancel] at e
        exact e
      change (carry (lab a ⟨n+1, by unfold n; omega⟩ - lab a ⟨n, by unfold n; omega⟩)
        (lab a ⟨n+2, by unfold n; omega⟩ - lab a ⟨n, by unfold n; omega⟩ -
        (lab a ⟨n+1, by unfold n; omega⟩ - lab a ⟨n, by unfold n; omega⟩)) : ZMod p) = _
      unfold n at *
      rw [h0, sub_zero, sub_zero, (last_pair a).1, (last_pair a).2, add_sub_cancel_left, carry_one]
      have iffLast : a = (fun _ => -1) ↔ a (Fin.last (r+1)) = -1 := by
        constructor
        · exact fun e => congrFun e _
        · intro e
          funext i
          refine Fin.lastCases e (fun j => congrFun h j) i
      simp only [iffLast]
    next h =>
      rw [zero_mul, ite_eq_right]
      intro e
      apply h
      rw [e]

private lemma not_exact_x (a : (bar p) _⦋0⦌ → ZMod p) : delta a ≠ x := by
  intro h
  let s : (bar p) _⦋1⦌ := (⟨fun i => ↑i.val, by simp⟩ : Lab p 1)
  have he : (bar p).δ 0 s = (bar p).δ 1 s := by
    apply Subtype.ext
    funext i
    change Fin 1 at i
    rw [Subsingleton.elim i 0]
    exact (show Lab p 0 from (bar p).δ 0 s).property.trans
      (show Lab p 0 from (bar p).δ 1 s).property.symm
  have hx : x s = 1 := by change (↑(1 : ℕ) : ZMod p) = 1; simp
  have := congrFun h s
  simp [delta, Fin.sum_univ_succ, he, hx] at this

private lemma not_exact_pow (r : ℕ) (a : (bar p) _⦋2*r+1⦌ → ZMod p) :
    delta a ≠ cupPow y r := by
  intro h
  have hz := cycle r a
  simp_rw [h, eval_test] at hz
  simp at hz

theorem exists_model : OddBarCocyclesSpec.exists_model := by
  intro p hp _
  let : Fact p.Prime := ⟨hp⟩
  refine ⟨bar p, (⟨0, rfl⟩ : Lab p 0), x, liftX, y, dx, dy, ?_, dl, not_exact_x, ?_⟩
  · intro s
    have ht : (x s).val < p^2 := (x s).val_lt.trans_le (Nat.le_self_pow (by decide) p)
    unfold liftX
    rw [ZMod.val_natCast_of_lt ht, ZMod.natCast_zmod_val]
  · intro r a
    exact not_exact_pow r a

end
end IndexGeometry.TOP05.OddBarCocycles
