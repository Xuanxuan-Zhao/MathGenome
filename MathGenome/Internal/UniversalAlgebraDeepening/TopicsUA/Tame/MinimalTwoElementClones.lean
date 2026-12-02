import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Tame.MinimalTwoElementClones
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Tame.CloneSections
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Tame.PolynomialTypes
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Fin

/-! Classification of polynomial clones on two elements. -/

universe s t u v

namespace TopicsUA.Tame

open UniversalAlgebra Function
open scoped BigOperators

open private tuple_induction from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Tame.CloneSections

private theorem eq_of_agree_on_essential {A : Type u} {n : Nat} {f : (Fin n → A) → A}
    (x y : Fin n → A) (h : ∀ i, EssentialCoordinate f i → x i = y i) :
    f x = f y := by
  classical
  let mix (z : Fin n → A) (i : Fin n) := if EssentialCoordinate f i then x i else z i
  have hm : ∀ z, f (mix z) = f x := by
    intro z
    refine tuple_induction (fun z => f (mix z) = f x) x z ?_ ?_
    · simp [mix]
    · intro w i a hw
      by_cases hi : EssentialCoordinate f i
      · convert hw using 2
        funext j
        by_cases hji : j = i
        · subst j
          simp [mix, hi]
        · simp [mix, update_of_ne hji]
      · have he : mix (update w i a) = update (mix w) i a := by
          funext j
          by_cases hji : j = i
          · subst j
            simp [mix, hi]
          · simp [mix, update_of_ne hji]
        rw [he]
        by_contra hne
        apply hi
        exact ⟨mix w, a, mix w i, by simpa [hw] using hne⟩
  have he : mix y = y := by
    funext i
    by_cases hi : EssentialCoordinate f i <;> simp [mix, hi, h]
  rw [← he]
  exact (hm y).symm

/-- The essentially unary case of the finite minimal algebra classification. -/
theorem hasPolynomialType1_of_essentiallyUnary {S : Signature.{s}} {A : Type u}
    (M : Algebra S A) (hM : IsMinimalPolynomialAlgebra M)
    (hess : ∀ (n : Nat) (f : (Fin n → A) → A), IsPolynomial M f →
      ∀ i j : Fin n, EssentialCoordinate f i → EssentialCoordinate f j → i = j) :
    HasPolynomialType1 M := by
  classical
  obtain ⟨hfin, hnt, hmin⟩ := hM
  let := hfin
  let := hnt
  let P (g : Equiv.Perm A) := IsPolynomial M (fun x : Fin 1 → A => g (x 0))
  have hone : P 1 := IsPolynomial.proj M 0
  have hmul {g h} (hg : P g) (hh : P h) : P (g * h) :=
    IsPolynomial.comp hg (fun _ => hh)
  have hpow {g} (hg : P g) (k : Nat) : P (g ^ k) := by
    induction k with
    | zero => simpa using hone
    | succ k ih => rw [pow_succ]; exact hmul ih hg
  let G : Subgroup (Equiv.Perm A) :=
    { carrier := {g | P g}
      one_mem' := hone
      mul_mem' := hmul
      inv_mem' := by
        intro g hg
        change P g⁻¹
        have hk : g ^ (orderOf g - 1) = g⁻¹ := by
          rw [← one_mul g⁻¹, eq_mul_inv_iff_mul_eq]
          rw [← pow_succ, Nat.sub_one_add_one_eq_of_pos (orderOf_pos g), pow_orderOf_eq_one]
        rw [← hk]
        exact hpow hg _ }
  refine (hasPolynomialType1_iff M).mpr ⟨hfin, hnt, G, ?_⟩
  let a : A := Classical.choice (inferInstance : Nonempty A)
  intro n f
  constructor
  · intro hf
    by_cases h : ∃ i, EssentialCoordinate f i
    · obtain ⟨i, hi⟩ := h
      let p (b : A) := f (fun _ => b)
      have he (x : Fin n → A) : f x = p (x i) :=
        eq_of_agree_on_essential x _ (fun j hj => by rw [hess n f hf j i hj hi])
      have hp : IsPolynomial M (fun x : Fin 1 → A => p (x 0)) :=
        hf.comp (fun _ => IsPolynomial.proj M 0)
      obtain ⟨z, b, c, hbc⟩ := hi
      have hne : p b ≠ p c := by simpa [he, update_self] using hbc
      let g := Equiv.ofBijective p (hmin p ((isPolynomial_unary_iff M p).mp hp) ⟨b, c, hne⟩)
      exact Or.inr ⟨i, g, hp, he⟩
    · exact Or.inl ⟨f (fun _ => a), fun x => eq_of_agree_on_essential x _
          (fun j hj => (h ⟨j, hj⟩).elim)⟩
  · rintro (⟨b, hb⟩ | ⟨i, g, hg, he⟩)
    · rw [funext hb]
      exact IsPolynomial.const M b
    · rw [funext he]
      exact IsPolynomial.comp (f := fun x : Fin 1 → A => g (x 0))
        (show P g from hg) (fun _ => IsPolynomial.proj M i)

section BoolClones

private abbrev BoolClone := (n : Nat) → ((Fin n → Bool) → Bool) → Prop

private def boolMeet (x : Fin 2 → Bool) : Bool := x 0 && x 1
private def boolJoin (x : Fin 2 → Bool) : Bool := x 0 || x 1
private def boolNeg (x : Fin 1 → Bool) : Bool := !(x 0)
private def boolXor (x : Fin 2 → Bool) : Bool := xor (x 0) (x 1)

private theorem unary_comp {X : Type u} {C : (n : Nat) → ((Fin n → X) → X) → Prop}
    (hC : IsCloneWithConstants C) {p : X → X} (hp : C 1 (fun x => p (x 0)))
    {n : Nat} {f : (Fin n → X) → X} (hf : C n f) : C n (fun x => p (f x)) :=
  hC.2.2 hp (fun _ => hf)

open private binary_comp_mem from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Tame.CloneSections

private theorem boolMeet_comp {C : BoolClone} (hC : IsCloneWithConstants C)
    (hm : C 2 boolMeet) {n : Nat} {f g : (Fin n → Bool) → Bool}
    (hf : C n f) (hg : C n g) : C n (fun x => f x && g x) :=
  binary_comp_mem hC hm hf hg

private theorem boolJoin_comp {C : BoolClone} (hC : IsCloneWithConstants C)
    (hj : C 2 boolJoin) {n : Nat} {f g : (Fin n → Bool) → Bool}
    (hf : C n f) (hg : C n g) : C n (fun x => f x || g x) :=
  binary_comp_mem hC hj hf hg

private theorem boolNeg_comp {C : BoolClone} (hC : IsCloneWithConstants C)
    (hn : C 1 boolNeg) {n : Nat} {f : (Fin n → Bool) → Bool}
    (hf : C n f) : C n (fun x => !(f x)) :=
  unary_comp hC hn hf

private abbrev prepend {n : Nat} (b : Bool) (x : Fin n → Bool) : Fin (n + 1) → Bool :=
  Fin.cons b x

private theorem clone_slice {C : BoolClone} (hC : IsCloneWithConstants C)
    {n : Nat} {f : (Fin (n + 1) → Bool) → Bool} (hf : C (n + 1) f) (b : Bool) :
    C n (fun x => f (Fin.cons b x)) := by
  let g (i : Fin (n + 1)) (x : Fin n → Bool) := (Fin.cons (α := fun _ => Bool) b x) i
  apply hC.2.2 (g := g) hf
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [g] using hC.2.1 n b
  · simpa [g] using hC.1 j

private theorem clone_tail {C : BoolClone} (hC : IsCloneWithConstants C)
    {n : Nat} {g : (Fin n → Bool) → Bool} (hg : C n g) :
    C (n + 1) (fun x => g (Fin.tail x)) :=
  hC.2.2 hg (fun i => hC.1 i.succ)

private theorem bool_tuple_binary (x : Fin 2 → Bool) : ![x 0, x 1] = x := by
  funext i
  fin_cases i <;> rfl

private def table (a b c d x y : Bool) : Bool :=
  if x then (if y then d else c) else (if y then b else a)

private theorem binary_eval (f : (Fin 2 → Bool) → Bool) (x y : Bool) :
    f ![x, y] = table (f ![false, false]) (f ![false, true])
      (f ![true, false]) (f ![true, true]) x y := by
  cases x <;> cases y <;> rfl

private theorem binary_eq {f g : (Fin 2 → Bool) → Bool}
    (h : ∀ x y, f ![x, y] = g ![x, y]) : f = g := by
  funext x
  rw [← bool_tuple_binary x]
  exact h _ _

private theorem not_essential_of_eq_at {X : Type u} {n : Nat}
    {f : (Fin n → X) → X} {i : Fin n}
    (h : ∀ x y, (∀ j, j ≠ i → x j = y j) → f x = f y) :
    ¬ EssentialCoordinate f i := by
  classical
  rintro ⟨a, c, d, hne⟩
  exact hne (h _ _ (fun j hj => by simp [update_of_ne hj]))

private theorem binary_not_essential_zero {f : (Fin 2 → Bool) → Bool}
    (h : ∀ y, f ![false, y] = f ![true, y]) : ¬ EssentialCoordinate f 0 := by
  apply not_essential_of_eq_at
  intro x y he
  have h1 := he 1 (by decide)
  rw [← bool_tuple_binary x, ← bool_tuple_binary y]
  change f ![x 0, x 1] = f ![y 0, y 1]
  rw [h1]
  cases h0 : x 0 <;> cases h0' : y 0
  · rfl
  · exact h _
  · exact (h _).symm
  · rfl

private theorem binary_not_essential_one {f : (Fin 2 → Bool) → Bool}
    (h : ∀ x, f ![x, false] = f ![x, true]) : ¬ EssentialCoordinate f 1 := by
  apply not_essential_of_eq_at
  intro x y he
  have h0 := he 0 (by decide)
  rw [← bool_tuple_binary x, ← bool_tuple_binary y]
  change f ![x 0, x 1] = f ![y 0, y 1]
  rw [h0]
  cases h1 : x 1 <;> cases h1' : y 1
  · rfl
  · exact h _
  · exact (h _).symm
  · rfl

private theorem polynomial_mem_of_operations {T : Signature.{t}} {X : Type v}
    {C : (n : Nat) → ((Fin n → X) → X) → Prop} (hC : IsCloneWithConstants C)
    (N : Algebra T X) (h : ∀ σ, C (T.arity σ) (N.op σ)) {n : Nat}
    {f : (Fin n → X) → X} (hf : IsPolynomial N f) : C n f := by
  obtain ⟨m, term, a, he⟩ := hf
  rw [funext he]
  clear f he
  induction term with
  | var i =>
    cases i with
    | inl j => exact hC.1 j
    | inr j => exact hC.2.1 n (a j)
  | app σ args ih => exact hC.2.2 (h σ) ih


/-- The four-entry truth table tests odd parity, and gives the input and
output complements that normalize an odd table to conjunction. -/
private theorem odd_table_normalizes (a b c d : Bool) :
    xor (xor a b) (xor c d) = true →
    ∃ p q r : Bool, ∀ x y, xor (table a b c d (xor x p) (xor y q)) r = (x && y) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem xor_const_mem {C : BoolClone} (hC : IsCloneWithConstants C) (hn : C 1 boolNeg)
    {n : Nat} {f : (Fin n → Bool) → Bool} (hf : C n f) (b : Bool) :
    C n (fun x => xor (f x) b) := by
  cases b
  · simpa using hf
  · simpa using boolNeg_comp hC hn hf

private theorem odd_binary_yields_meet {C : BoolClone} (hC : IsCloneWithConstants C)
    (hn : C 1 boolNeg) {f : (Fin 2 → Bool) → Bool} (hf : C 2 f)
    (hodd : xor (xor (f ![false, false]) (f ![false, true]))
      (xor (f ![true, false]) (f ![true, true])) = true) : C 2 boolMeet := by
  obtain ⟨p, q, r, he⟩ := odd_table_normalizes _ _ _ _ hodd
  have hmem := xor_const_mem hC hn
    (binary_comp_mem hC hf (xor_const_mem hC hn (hC.1 (0 : Fin 2)) p)
      (xor_const_mem hC hn (hC.1 (1 : Fin 2)) q)) r
  have heq : (fun x : Fin 2 → Bool => xor (f ![xor (x 0) p, xor (x 1) q]) r) = boolMeet := by
    apply binary_eq
    intro x y
    change xor (f ![xor x p, xor y q]) r = (x && y)
    rw [binary_eval f (xor x p) (xor y q)]
    exact he x y
  rwa [heq] at hmem

private theorem even_table_essential (a b c d : Bool) :
    xor (xor a b) (xor c d) = false →
    ((∀ y, table a b c d false y = table a b c d true y) ∨
      (∀ x, table a b c d x false = table a b c d x true) ∨
      (∀ x y, table a b c d x y = xor (xor x y) a)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem even_binary_yields_xor {C : BoolClone} (hC : IsCloneWithConstants C)
    (hn : C 1 boolNeg) {f : (Fin 2 → Bool) → Bool} (hf : C 2 f)
    (h0 : EssentialCoordinate f 0) (h1 : EssentialCoordinate f 1)
    (heven : xor (xor (f ![false, false]) (f ![false, true]))
      (xor (f ![true, false]) (f ![true, true])) = false) : C 2 boolXor := by
  rcases even_table_essential _ _ _ _ heven with hd | hd | hd
  · exact (binary_not_essential_zero (by simpa only [← binary_eval] using hd) h0).elim
  · exact (binary_not_essential_one (by simpa only [← binary_eval] using hd) h1).elim
  · have hmem := xor_const_mem hC hn hf (f ![false, false])
    have heq : (fun x => xor (f x) (f ![false, false])) = boolXor := by
      apply binary_eq
      intro x y
      change xor (f ![x, y]) (f ![false, false]) = xor x y
      rw [binary_eval f x y, hd]
      cases x <;> cases y <;> cases f ![false, false] <;> rfl
    rwa [heq] at hmem

private theorem boolJoin_of_meet_neg {C : BoolClone} (hC : IsCloneWithConstants C)
    (hm : C 2 boolMeet) (hn : C 1 boolNeg) : C 2 boolJoin := by
  have h := boolNeg_comp hC hn
    (boolMeet_comp hC hm (boolNeg_comp hC hn (hC.1 (0 : Fin 2))) (boolNeg_comp hC hn (hC.1 (1 : Fin 2))))
  convert h using 1
  funext x
  change (x 0 || x 1) = !(!(x 0) && !(x 1))
  cases x 0 <;> cases x 1 <;> rfl

/-- Shannon expansion with both complements, or with monotone sections. -/
private theorem mem_of_bool_operations {C : BoolClone} (hC : IsCloneWithConstants C)
    (hm : C 2 boolMeet) (hj : C 2 boolJoin) :
    ∀ {n : Nat} (f : (Fin n → Bool) → Bool), (C 1 boolNeg ∨ Monotone f) → C n f := by
  intro n
  induction n with
  | zero =>
    intro f _
    have he : f = fun _ => f Fin.elim0 := by
      funext x
      congr 1
      exact Subsingleton.elim _ _
    rw [he]
    exact hC.2.1 _ _
  | succ n ih =>
    intro f hf
    have hmono (b : Bool) (h : Monotone f) : Monotone (fun x => f (Fin.cons b x)) := by
      intro x y hxy
      apply h
      intro i
      exact Fin.cases (by simp) (fun j => by simpa using hxy j) i
    have hslice (b : Bool) := clone_tail hC
      (ih (fun x => f (Fin.cons b x)) (hf.imp id (hmono b)))
    rcases hf with hn | hf
    · have hp := boolJoin_comp hC hj
        (boolMeet_comp hC hm (boolNeg_comp hC hn (hC.1 0)) (hslice false))
        (boolMeet_comp hC hm (hC.1 0) (hslice true))
      convert hp using 1
      funext x
      nth_rw 1 [← Fin.cons_self_tail x]
      cases x 0 <;> simp
    · have hp := boolJoin_comp hC hj (hslice false)
        (boolMeet_comp hC hm (hC.1 0) (hslice true))
      convert hp using 1
      funext x
      have hle : f (Fin.cons false (Fin.tail x)) ≤ f (Fin.cons true (Fin.tail x)) := by
        apply hf
        intro i
        exact Fin.cases (by simp) (fun j => by simp) i
      nth_rw 1 [← Fin.cons_self_tail x]
      cases hx : x 0
      · simp
      · cases h : f (Fin.cons false (Fin.tail x)) <;>
          cases h' : f (Fin.cons true (Fin.tail x)) <;> simp_all
        exact (by decide : ¬ (true : Bool) ≤ false) hle

private theorem polynomial_bool_all {n : Nat} (f : (Fin n → Bool) → Bool) :
    IsPolynomial twoElementBooleanAlgebra f :=
  mem_of_bool_operations (IsPolynomial.isCloneWithConstants twoElementBooleanAlgebra)
    (IsPolynomial.op twoElementBooleanAlgebra .meet)
    (IsPolynomial.op twoElementBooleanAlgebra .join) f
    (Or.inl (IsPolynomial.op twoElementBooleanAlgebra .complement))

private theorem monotone_selector_mem {C : BoolClone} (hC : IsCloneWithConstants C)
    {n : Nat} {f : (Fin n → Bool) → Bool} (hf : C n f) {a b : Bool} (hab : a ≤ b) :
    C n (fun x => bif f x then b else a) := by
  cases a <;> cases b
  · simpa using hC.2.1 n false
  · simpa using hf
  · exact (by decide : ¬ true ≤ false) hab |>.elim
  · simpa using hC.2.1 n true

private theorem monotone_of_no_neg {C : BoolClone} (hC : IsCloneWithConstants C)
    (hn : ¬ C 1 boolNeg) {n : Nat} {f : (Fin n → Bool) → Bool} (hf : C n f) :
    Monotone f := by
  intro a b hab
  cases ha : f a <;> cases hb : f b <;> try decide
  exfalso
  apply hn
  have h := hC.2.2 hf (fun i => monotone_selector_mem hC (hC.1 (0 : Fin 1)) (hab i))
  convert h using 1
  funext x
  change (!(x 0)) = f (fun i => bif x 0 then b i else a i)
  cases h0 : x 0 <;> simp [ha, hb]

private theorem monotone_table_essential (a b c d : Bool) :
    a ≤ b → a ≤ c → b ≤ d → c ≤ d →
    ((∀ y, table a b c d false y = table a b c d true y) ∨
      (∀ x, table a b c d x false = table a b c d x true) ∨
      (∀ x y, table a b c d x y = (x && y)) ∨
      (∀ x y, table a b c d x y = (x || y))) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem monotone_binary_eq_meet_or_join {f : (Fin 2 → Bool) → Bool}
    (hf : Monotone f) (h0 : EssentialCoordinate f 0) (h1 : EssentialCoordinate f 1) :
    f = boolMeet ∨ f = boolJoin := by
  have hle {a b c d : Bool} (h₁ : a ≤ c) (h₂ : b ≤ d) :
      (![a, b] : Fin 2 → Bool) ≤ ![c, d] := by
    intro i
    fin_cases i
    · exact h₁
    · exact h₂
  rcases monotone_table_essential _ _ _ _
    (hf (hle (Bool.false_le false) (Bool.false_le true)))
    (hf (hle (Bool.false_le true) (Bool.false_le false)))
    (hf (hle (Bool.false_le true) (Bool.le_true true)))
    (hf (hle (Bool.le_true true) (Bool.false_le true))) with hd | hd | hd | hd
  · exact (binary_not_essential_zero (by simpa only [← binary_eval] using hd) h0).elim
  · exact (binary_not_essential_one (by simpa only [← binary_eval] using hd) h1).elim
  · refine Or.inl (binary_eq (fun x y => ?_))
    change f ![x, y] = (x && y)
    rw [binary_eval f x y]
    exact hd x y
  · refine Or.inr (binary_eq (fun x y => ?_))
    change f ![x, y] = (x || y)
    rw [binary_eval f x y]
    exact hd x y


private def PreservesMeet {n : Nat} (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ x y, f (fun i => x i && y i) = (f x && f y)

private theorem meet_preserving_of_no_join {C : BoolClone} (hC : IsCloneWithConstants C)
    (hj : ¬ C 2 boolJoin) {n : Nat} {f : (Fin n → Bool) → Bool} (hf : C n f)
    (hm : Monotone f) : PreservesMeet f := by
  intro x y
  let m : Fin n → Bool := fun i => x i && y i
  have hx : f m ≤ f x := hm (fun i => Bool.and_le_left (x i) (y i))
  have hy : f m ≤ f y := hm (fun i => Bool.and_le_right (x i) (y i))
  change f m = (f x && f y)
  by_contra hne
  have hbad : f m = false ∧ f x = true ∧ f y = true := by
    revert hx hy hne
    cases f m <;> cases f x <;> cases f y <;> decide
  have htop : f (fun i => x i || y i) = true := by
    have h := hm (b := fun i => x i || y i) (a := x)
      (fun i => Bool.left_le_or (x i) (y i))
    rw [hbad.2.1] at h
    cases hh : f (fun i => x i || y i)
    · rw [hh] at h
      exact ((by decide : ¬ (true : Bool) ≤ false) h).elim
    · rfl
  let g (i : Fin n) (z : Fin 2 → Bool) : Bool :=
    bif x i then (bif y i then true else z 0) else (bif y i then z 1 else false)
  have hg (i : Fin n) : C 2 (g i) := by
    cases hx : x i <;> cases hy : y i
    · simpa [g, hx, hy] using hC.2.1 2 false
    · simpa [g, hx, hy] using hC.1 (1 : Fin 2)
    · simpa [g, hx, hy] using hC.1 (0 : Fin 2)
    · simpa [g, hx, hy] using hC.2.1 2 true
  have h00 : (fun i => g i ![false, false]) = m := by
    funext i
    cases hx : x i <;> cases hy : y i <;> simp [g, m, hx, hy]
  have h10 : (fun i => g i ![true, false]) = x := by
    funext i
    cases hx : x i <;> cases hy : y i <;> simp [g, hx, hy]
  have h01 : (fun i => g i ![false, true]) = y := by
    funext i
    cases hx : x i <;> cases hy : y i <;> simp [g, hx, hy]
  have h11 : (fun i => g i ![true, true]) = (fun i => x i || y i) := by
    funext i
    cases hx : x i <;> cases hy : y i <;> simp [g, hx, hy]
  apply hj
  have h := hC.2.2 hf hg
  have he : (fun z => f (fun i => g i z)) = boolJoin := by
    apply binary_eq
    intro a b
    cases a <;> cases b
    · rw [h00]; exact hbad.1
    · rw [h01]; exact hbad.2.2
    · rw [h10]; exact hbad.2.1
    · rw [h11]; exact htop
  rwa [he] at h

/-- Meet-preserving Boolean functions are synthesized from meet and constants.
The first entry and the remaining entries are separated by taking their
pointwise meet with the appropriate all-true entries. -/
private theorem semilattice_polynomial_of_meet_preserving {n : Nat}
    (f : (Fin n → Bool) → Bool) (hf : PreservesMeet f) :
    IsPolynomial twoElementSemilattice f := by
  let C (k : Nat) (f : (Fin k → Bool) → Bool) := IsPolynomial twoElementSemilattice f
  have hC : IsCloneWithConstants C := IsPolynomial.isCloneWithConstants _
  have hm : C 2 boolMeet := IsPolynomial.op twoElementSemilattice ()
  induction n with
  | zero =>
    have he : f = fun _ => f Fin.elim0 := by
      funext x
      congr 1
      exact Subsingleton.elim _ _
    rw [he]
    exact hC.2.1 _ _
  | succ n ih =>
    let head (b : Bool) := f (prepend b (fun _ => true))
    let rest (x : Fin n → Bool) := f (prepend true x)
    have hhead : head false ≤ head true := by
      have he := hf (prepend false fun _ => true) (prepend true fun _ => true)
      have ht : (fun i => prepend false (fun _ => true) i &&
          prepend true (fun _ => true) i) = (prepend false (fun _ : Fin n => true)) := by
        funext i
        exact Fin.cases (by simp) (fun j => by simp) i
      rw [ht] at he
      change head false = (head false && head true) at he
      revert he
      cases head false <;> cases head true <;> decide
    have hp : C (n+1) (fun x => head (x 0)) := by
      have hs := monotone_selector_mem hC (hC.1 (0 : Fin (n+1))) hhead
      convert hs using 1
      funext x
      cases x 0 <;> rfl
    have hrest : PreservesMeet rest := by
      intro x y
      have he := hf (prepend true x) (prepend true y)
      have ht : (fun i => prepend true x i && prepend true y i) =
          prepend true (fun i => x i && y i) := by
        funext i
        exact Fin.cases (by simp) (fun j => by simp) i
      rwa [ht] at he
    have hcomb := boolMeet_comp hC hm hp (clone_tail hC (ih rest hrest))
    convert hcomb using 1
    funext x
    have ht : (fun i => prepend (x 0) (fun _ => true) i && prepend true (Fin.tail x) i)
        = x := by
      funext i
      exact Fin.cases (by simp) (fun j => by simp [Fin.tail]) i
    have he := hf (prepend (x 0) (fun _ => true)) (prepend true (Fin.tail x))
    rw [ht] at he
    exact he

private theorem boolean_clone_iff {C : BoolClone} (hC : IsCloneWithConstants C)
    (hn : C 1 boolNeg) (hm : C 2 boolMeet) (hj : C 2 boolJoin)
    (n : Nat) (f : (Fin n → Bool) → Bool) :
    C n f ↔ IsPolynomial twoElementBooleanAlgebra f :=
  ⟨fun _ => polynomial_bool_all f, fun _ => mem_of_bool_operations hC hm hj f (Or.inl hn)⟩

private theorem lattice_clone_iff {C : BoolClone} (hC : IsCloneWithConstants C)
    (hn : ¬ C 1 boolNeg) (hm : C 2 boolMeet) (hj : C 2 boolJoin)
    (n : Nat) (f : (Fin n → Bool) → Bool) :
    C n f ↔ IsPolynomial twoElementLattice f := by
  constructor
  · intro hf
    exact mem_of_bool_operations (IsPolynomial.isCloneWithConstants twoElementLattice)
      (IsPolynomial.op twoElementLattice .meet) (IsPolynomial.op twoElementLattice .join)
      f (Or.inr (monotone_of_no_neg hC hn hf))
  · apply polynomial_mem_of_operations hC
    intro σ
    cases σ
    · exact hm
    · exact hj

private theorem semilattice_clone_iff {C : BoolClone} (hC : IsCloneWithConstants C)
    (hn : ¬ C 1 boolNeg) (hm : C 2 boolMeet) (hj : ¬ C 2 boolJoin)
    (n : Nat) (f : (Fin n → Bool) → Bool) :
    C n f ↔ IsPolynomial twoElementSemilattice f := by
  constructor
  · intro hf
    exact semilattice_polynomial_of_meet_preserving f
      (meet_preserving_of_no_join hC hj hf (monotone_of_no_neg hC hn hf))
  · exact polynomial_mem_of_operations hC twoElementSemilattice (fun _ => hm)


end BoolClones

section Transport

variable {X : Type u} {Y : Type v} {Z : Type*}

private theorem transport_trans (e : X ≃ Y) (d : Y ≃ Z) {n : Nat} (f : (Fin n → X) → X) :
    transportOperation (e.trans d) f = transportOperation d (transportOperation e f) := rfl

private theorem transport_cancel (e : X ≃ Y) {n : Nat} (f : (Fin n → X) → X) :
    transportOperation e.symm (transportOperation e f) = f := by
  funext x
  simp [transportOperation, LocalPolynomialsSpec.transportOperationValue]

private theorem clone_transport {C : (n : Nat) → ((Fin n → X) → X) → Prop}
    (hC : IsCloneWithConstants C) (e : X ≃ Y) :
    IsCloneWithConstants (fun n f => C n (transportOperation e.symm f)) := by
  constructor
  · intro n i
    unfold transportOperation LocalPolynomialsSpec.transportOperationValue
    simpa only [Equiv.symm_symm, Equiv.symm_apply_apply] using hC.1 i
  · constructor
    · intro n a
      exact hC.2.1 n (e.symm a)
    · intro k n f g hf hg
      unfold transportOperation LocalPolynomialsSpec.transportOperationValue
      simpa [transportOperation, LocalPolynomialsSpec.transportOperationValue]
        using hC.2.2 hf hg

private theorem essential_transport (e : X ≃ Y) {n : Nat} {f : (Fin n → X) → X}
    {i : Fin n} (h : EssentialCoordinate f i) :
    EssentialCoordinate (transportOperation e f) i := by
  classical
  obtain ⟨a, b, c, hne⟩ := h
  refine ⟨fun j => e (a j), e b, e c, ?_⟩
  have hup (d : X) : (fun j => e.symm (update (fun j => e (a j)) i (e d) j)) =
      update a i d := by
    funext j
    by_cases hji : j = i
    · subst j
      simp
    · simp [update_of_ne hji]
  simpa [transportOperation, LocalPolynomialsSpec.transportOperationValue, hup] using hne

end Transport

section Affine

private def BinaryEven (f : (Fin 2 → Bool) → Bool) : Prop :=
  xor (xor (f ![false, false]) (f ![false, true])) (xor (f ![true, false]) (f ![true, true])) = false

private theorem binary_even_of_no_meet {C : BoolClone} (hC : IsCloneWithConstants C)
    (hn : C 1 boolNeg) (hm : ¬ C 2 boolMeet) {f : (Fin 2 → Bool) → Bool}
    (hf : C 2 f) : BinaryEven f := by
  unfold BinaryEven
  cases hp : xor (xor (f ![false, false]) (f ![false, true]))
      (xor (f ![true, false]) (f ![true, true]))
  · rfl
  · exact (hm (odd_binary_yields_meet hC hn hf hp)).elim

private theorem selector_mem {C : BoolClone} (hC : IsCloneWithConstants C) (hn : C 1 boolNeg)
    {n : Nat} {f : (Fin n → Bool) → Bool} (hf : C n f) (a b : Bool) :
    C n (fun x => bif f x then b else a) := by
  cases a <;> cases b
  · simpa using hC.2.1 n false
  · simpa using hf
  · simpa using boolNeg_comp hC hn hf
  · simpa using hC.2.1 n true

private theorem parity_square : ∀ a b c d : Bool,
    xor (xor a b) (xor c d) = false → xor a c = xor b d := by decide

/-- The change in output when the first entry is toggled is independent of
the other entries. A binary minor traverses any two choices of the tail. -/
private theorem head_difference_eq {C : BoolClone} (hC : IsCloneWithConstants C) (hn : C 1 boolNeg)
    (heven : ∀ f, C 2 f → BinaryEven f)
    {n : Nat} {f : (Fin (n + 1) → Bool) → Bool} (hf : C (n + 1) f)
    (x y : Fin n → Bool) :
    xor (f (Fin.cons false x)) (f (Fin.cons true x)) =
      xor (f (Fin.cons false y)) (f (Fin.cons true y)) := by
  let g : Fin (n + 1) → (Fin 2 → Bool) → Bool :=
    Fin.cons (fun z => z 0) (fun i z => bif z 1 then y i else x i)
  have hg (i : Fin (n + 1)) : C 2 (g i) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [g] using hC.1 (0 : Fin 2)
    · simpa [g] using selector_mem hC hn (hC.1 (1 : Fin 2)) (x j) (y j)
  have harg (a b : Bool) : (fun i => g i ![a, b]) =
      prepend a (fun j => bif b then y j else x j) := by
    funext i
    exact Fin.cases (by simp [g, prepend]) (fun j => by simp [g, prepend]) i
  have h := heven _ (hC.2.2 hf hg)
  simp only [BinaryEven, harg, Bool.cond_false, Bool.cond_true] at h
  exact parity_square _ _ _ _ h

private abbrev BinaryField := ULift.{u} (ZMod 2)

private theorem binaryField_zero_or_one (x : BinaryField.{u}) : x = 0 ∨ x = 1 := by
  have hv : x.down.val < 2 := ZMod.val_lt x.down
  have h : x.down.val = 0 ∨ x.down.val = 1 := by omega
  have he := ZMod.natCast_zmod_val x.down
  rcases h with h | h
  · left
    rw [h] at he
    exact (congrArg ULift.up he).symm
  · right
    rw [h] at he
    exact (congrArg ULift.up he).symm

private noncomputable def bitEquiv : Bool ≃ BinaryField.{u} :=
  Equiv.ofBijective (fun b => bif b then 1 else 0) (by
    constructor
    · intro a b hab
      cases a <;> cases b
      · rfl
      · exact (zero_ne_one hab).elim
      · exact (one_ne_zero hab).elim
      · rfl
    · intro x
      rcases binaryField_zero_or_one x with h | h
      · exact ⟨false, h.symm⟩
      · exact ⟨true, h.symm⟩)

private theorem bitEquiv_xor (a b : Bool) :
    bitEquiv.{u} (xor a b) = bitEquiv a + bitEquiv b := by
  cases a <;> cases b
  · exact (zero_add (0 : BinaryField)).symm
  · exact (zero_add (1 : BinaryField)).symm
  · exact (add_zero (1 : BinaryField)).symm
  · exact congrArg ULift.up (by decide : (0 : ZMod 2) = 1 + 1)

private theorem bitEquiv_and (a b : Bool) :
    bitEquiv.{u} (a && b) = bitEquiv b * bitEquiv a := by
  cases a <;> cases b
  · exact (zero_mul (0 : BinaryField)).symm
  · exact (mul_zero (1 : BinaryField)).symm
  · exact (zero_mul (1 : BinaryField)).symm
  · exact (one_mul (1 : BinaryField)).symm

private theorem affine_representation {C : BoolClone} (hC : IsCloneWithConstants C)
    (hn : C 1 boolNeg) (heven : ∀ f, C 2 f → BinaryEven f)
    {n : Nat} {f : (Fin n → Bool) → Bool} (hf : C n f) :
    ∃ (c : BinaryField.{u}) (a : Fin n → BinaryField.{u}),
      ∀ x, bitEquiv (f x) = c + ∑ i, a i * bitEquiv (x i) := by
  induction n with
  | zero =>
    refine ⟨bitEquiv (f Fin.elim0), Fin.elim0, fun x => ?_⟩
    rw [show x = Fin.elim0 from Subsingleton.elim _ _]
    simp
  | succ n ih =>
    obtain ⟨c, a, ha⟩ := ih (clone_slice hC hf false)
    let z : Fin n → Bool := fun _ => false
    let d := xor (f (Fin.cons false z)) (f (Fin.cons true z))
    refine ⟨c, Fin.cons (bitEquiv d) a, fun x => ?_⟩
    have hd := head_difference_eq hC hn heven hf (Fin.tail x) z
    change xor (f (Fin.cons false (Fin.tail x))) (f (Fin.cons true (Fin.tail x))) = d at hd
    have he : f x = xor (f (Fin.cons false (Fin.tail x))) (x 0 && d) := by
      nth_rw 1 [← Fin.cons_self_tail x]
      cases hx : x 0
      · simp
      · rw [Bool.true_and, ← hd, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
    rw [he, bitEquiv_xor, bitEquiv_and, ha, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail]
    ac_rfl

private theorem affine_clone_iff {C : BoolClone} (hC : IsCloneWithConstants C) (hn : C 1 boolNeg)
    (hx : C 2 boolXor) (heven : ∀ f, C 2 f → BinaryEven f)
    (n : Nat) (f : (Fin n → Bool) → Bool) :
    C n f ↔ IsPolynomial (vectorSpaceAlgebra BinaryField.{u} BinaryField.{u})
      (transportOperation bitEquiv f) := by
  constructor
  · intro hf
    obtain ⟨c, a, ha⟩ := affine_representation hC hn heven hf
    refine (vectorSpace_polynomial_iff _ _).mpr ⟨c, a, fun x => ?_⟩
    simpa [transportOperation, LocalPolynomialsSpec.transportOperationValue, smul_eq_mul]
      using ha (fun i => bitEquiv.symm (x i))
  · intro hf
    let e := bitEquiv.{u}
    have ht := clone_transport hC e
    have h := polynomial_mem_of_operations ht (vectorSpaceAlgebra BinaryField BinaryField) ?_ hf
    · change C n (transportOperation e.symm (transportOperation e f)) at h
      rwa [transport_cancel] at h
    · intro σ
      cases σ with
      | none =>
        change C 2 (transportOperation e.symm (fun x => x 0 + x 1))
        have he : transportOperation e.symm (fun x : Fin 2 → BinaryField => x 0 + x 1) =
            boolXor := by
          funext x
          apply e.injective
          simp [e, transportOperation, LocalPolynomialsSpec.transportOperationValue, boolXor,
            bitEquiv_xor]
        rwa [he]
      | some a =>
        change C 1 (transportOperation e.symm (fun x => a • x 0))
        rcases binaryField_zero_or_one a with rfl | rfl
        · unfold transportOperation LocalPolynomialsSpec.transportOperationValue
          simpa only [zero_smul] using hC.2.1 1 (e.symm 0)
        · unfold transportOperation LocalPolynomialsSpec.transportOperationValue
          simpa only [one_smul, Equiv.symm_symm, Equiv.symm_apply_apply]
            using hC.1 (0 : Fin 1)

end Affine


private def flipBool : Bool ≃ Bool where
  toFun := Bool.not
  invFun := Bool.not
  left_inv := Bool.not_not
  right_inv := Bool.not_not

private theorem transport_flip_neg : transportOperation flipBool.symm boolNeg = boolNeg := by
  funext x
  change (!(!(!(x 0)))) = (!(x 0))
  simp

private theorem transport_flip_meet : transportOperation flipBool.symm boolMeet = boolJoin := by
  funext x
  change (!(!(x 0) && !(x 1))) = (x 0 || x 1)
  exact (by decide : ∀ a b : Bool, (!(!a && !b)) = (a || b)) (x 0) (x 1)

private theorem transport_flip_join : transportOperation flipBool.symm boolJoin = boolMeet := by
  funext x
  change (!(!(x 0) || !(x 1))) = (x 0 && x 1)
  exact (by decide : ∀ a b : Bool, (!(!a || !b)) = (a && b)) (x 0) (x 1)

/-- A minimal algebra with two elements realizes one of the five polynomial types. -/
theorem classify_two_element_minimal_algebra {S : Signature.{s}} {A : Type u}
    (M : Algebra S A) (hM : IsMinimalPolynomialAlgebra M) (hcard : Nat.card A = 2) :
    HasPolynomialType1 M ∨ HasPolynomialType2 M ∨ HasPolynomialType3 M ∨
      HasPolynomialType4 M ∨ HasPolynomialType5 M := by
  classical
  by_cases hess : ∃ (n : Nat) (f : (Fin n → A) → A) (i j : Fin n),
      IsPolynomial M f ∧ i ≠ j ∧ EssentialCoordinate f i ∧ EssentialCoordinate f j
  · obtain ⟨n, f, i, j, hf, hij, hi, hj⟩ := hess
    let := hM.1
    let := Fintype.ofFinite A
    let e : A ≃ Bool := Fintype.equivOfCardEq (by
      rw [← Nat.card_eq_fintype_card, hcard, Fintype.card_bool])
    let C (n : Nat) (f : (Fin n → Bool) → Bool) := IsPolynomial M (transportOperation e.symm f)
    have hC : IsCloneWithConstants C := clone_transport (IsPolynomial.isCloneWithConstants M) e
    have hpol {k : Nat} (g : (Fin k → A) → A) :
        IsPolynomial M g ↔ C k (transportOperation e g) := by
      change IsPolynomial M g ↔ IsPolynomial M (transportOperation e.symm (transportOperation e g))
      rw [transport_cancel]
    have hbinary : ∃ g, C 2 g ∧ EssentialCoordinate g 0 ∧ EssentialCoordinate g 1 := by
      obtain ⟨slots, a, hg, h0, h1⟩ :=
        exists_essentially_binary_section (IsPolynomial.isCloneWithConstants M) hf ⟨i, j, hij, hi, hj⟩
      exact ⟨transportOperation e (constantSection f slots a), (hpol _).mp hg,
        essential_transport e h0, essential_transport e h1⟩
    have hequiv {T : Signature.{0}} (N : Algebra T Bool)
        (h : ∀ (k : Nat) (g : (Fin k → Bool) → Bool), C k g ↔ IsPolynomial N g) :
        PolynomiallyEquivalent M N e :=
      (polynomiallyEquivalent_iff_polynomial M N e).mpr (fun k g => (hpol g).trans (h k _))
    by_cases hn : C 1 boolNeg
    · by_cases hm : C 2 boolMeet
      · exact Or.inr (Or.inr (Or.inl ⟨e, hequiv twoElementBooleanAlgebra
          (boolean_clone_iff hC hn hm (boolJoin_of_meet_neg hC hm hn))⟩))
      · have heven : ∀ g, C 2 g → BinaryEven g := fun _ => binary_even_of_no_meet hC hn hm
        obtain ⟨g, hg, h0, h1⟩ := hbinary
        have hx := even_binary_yields_xor hC hn hg h0 h1 (heven g hg)
        refine Or.inr (Or.inl ⟨hM.1, hM.2.1, BinaryField.{u}, inferInstance,
          inferInstance, BinaryField.{u}, inferInstance, inferInstance, e.trans bitEquiv, ?_⟩)
        apply (polynomiallyEquivalent_iff_polynomial _ _ _).mpr
        intro k p
        rw [transport_trans]
        exact (hpol p).trans (affine_clone_iff hC hn hx heven k _)
    · have hmeet_or_join : C 2 boolMeet ∨ C 2 boolJoin := by
        obtain ⟨g, hg, h0, h1⟩ := hbinary
        rcases monotone_binary_eq_meet_or_join (monotone_of_no_neg hC hn hg) h0 h1 with hm | hj
        · exact Or.inl (hm ▸ hg)
        · exact Or.inr (hj ▸ hg)
      by_cases hm : C 2 boolMeet
      · by_cases hj : C 2 boolJoin
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e, hequiv twoElementLattice
            (lattice_clone_iff hC hn hm hj)⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨e, hequiv twoElementSemilattice
            (semilattice_clone_iff hC hn hm hj)⟩)))
      · have hj := hmeet_or_join.resolve_left hm
        let D (k : Nat) (g : (Fin k → Bool) → Bool) := C k (transportOperation flipBool.symm g)
        have hD : IsCloneWithConstants D := clone_transport hC flipBool
        have hdneg : ¬ D 1 boolNeg := by
          change ¬ C 1 (transportOperation flipBool.symm boolNeg)
          rwa [transport_flip_neg]
        have hdmeet : D 2 boolMeet := by
          change C 2 (transportOperation flipBool.symm boolMeet)
          rwa [transport_flip_meet]
        have hdjoin : ¬ D 2 boolJoin := by
          change ¬ C 2 (transportOperation flipBool.symm boolJoin)
          rwa [transport_flip_join]
        refine Or.inr (Or.inr (Or.inr (Or.inr ⟨e.trans flipBool, ?_⟩)))
        apply (polynomiallyEquivalent_iff_polynomial _ _ _).mpr
        intro k g
        have he : C k (transportOperation e g) ↔
            D k (transportOperation flipBool (transportOperation e g)) := by
          change _ ↔ C k (transportOperation flipBool.symm
            (transportOperation flipBool (transportOperation e g)))
          rw [transport_cancel]
        rw [transport_trans]
        exact (hpol g).trans (he.trans (semilattice_clone_iff hD hdneg hdmeet hdjoin k _))
  · apply Or.inl
    apply hasPolynomialType1_of_essentiallyUnary M hM
    intro n f hf i j hi hj
    by_contra hij
    exact hess ⟨n, f, i, j, hf, hij, hi, hj⟩

end TopicsUA.Tame
