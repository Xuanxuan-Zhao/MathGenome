import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Tame.MinimalAbelianGroup
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Tame.CloneSections
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Tame.PolynomialTypes
import Batteries.Tactic.OpenPrivate

/-! The polynomial abelian group in the at-least-three-element case of TC09. -/

universe s u

namespace TopicsUA.Tame

open Function UniversalAlgebra
open private binary_comp_mem from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Tame.CloneSections

variable {S : Signature.{s}} {A : Type u} {M : Algebra S A}

private theorem polynomial_comp_binary {f : A → A → A}
    (hf : IsPolynomial M (fun x : Fin 2 → A => f (x 0) (x 1)))
    {n : Nat} {g h : (Fin n → A) → A} (hg : IsPolynomial M g) (hh : IsPolynomial M h) :
    IsPolynomial M (fun x => f (g x) (h x)) :=
  binary_comp_mem (IsPolynomial.isCloneWithConstants M) hf hg hh

private theorem polynomial_comp_ternary {f : A → A → A → A}
    (hf : IsPolynomial M (fun x : Fin 3 → A => f (x 0) (x 1) (x 2)))
    {n : Nat} {g h k : (Fin n → A) → A}
    (hg : IsPolynomial M g) (hh : IsPolynomial M h) (hk : IsPolynomial M k) :
    IsPolynomial M (fun x => f (g x) (h x) (k x)) :=
  IsPolynomial.comp (g := ![g, h, k]) hf (by
    intro i
    fin_cases i
    · exact hg
    · exact hh
    · exact hk)

private theorem polynomial_iterate {p : A → A}
    (hp : IsPolynomial M (fun x : Fin 1 → A => p (x 0))) (m : Nat) :
    IsPolynomial M (fun x : Fin 1 → A => p^[m] (x 0)) := by
  induction m with
  | zero => exact IsPolynomial.proj M 0
  | succ m ih =>
    rw [show (fun x : Fin 1 → A => p^[m.succ] (x 0)) =
        (fun x : Fin 1 → A => p (p^[m] (x 0))) by
      funext x
      exact iterate_succ_apply' p m (x 0)]
    exact IsPolynomial.comp (g := fun _ x => p^[m] (x 0)) hp (fun _ => ih)

private theorem factorial_iterate_inverse [Finite A] {p : A → A} (hp : Bijective p) :
    LeftInverse (p^[(Nat.card A).factorial - 1]) p ∧
      RightInverse (p^[(Nat.card A).factorial - 1]) p := by
  let e : Equiv.Perm A := Equiv.ofBijective p hp
  have he : e ^ (Nat.card A).factorial = 1 := by
    rw [← Nat.card_perm]
    exact pow_card_eq_one'
  have hpow (x : A) : p^[(Nat.card A).factorial] x = x := by
    change (e : A → A)^[(Nat.card A).factorial] x = x
    rw [e.iterate_eq_pow, he]
    rfl
  have hs : ((Nat.card A).factorial - 1).succ = (Nat.card A).factorial :=
    Nat.succ_pred_eq_of_pos (Nat.factorial_pos _)
  constructor
  · intro x
    rw [← iterate_succ_apply, hs, hpow]
  · intro x
    rw [← iterate_succ_apply' p _ x, hs, hpow]

private theorem polynomial_update {n : Nat} {f : (Fin n → A) → A}
    (hf : IsPolynomial M f) (i : Fin n) (a : Fin n → A) :
    IsPolynomial M (fun x : Fin 1 → A => f (update a i (x 0))) := by
  apply IsPolynomial.comp (g := fun j x => update a i (x 0) j) hf
  intro j
  by_cases hji : j = i
  · subst j
    simpa only [update_self] using IsPolynomial.proj (n := 1) M 0
  · simpa only [update_of_ne hji] using IsPolynomial.const (n := 1) M (a j)

private theorem bijective_polynomial_section [Finite A] (hcard : 3 ≤ Nat.card A)
    (hunary : ∀ p : A → A, IsPolynomial M (fun x : Fin 1 → A => p (x 0)) →
      (∀ x y, p x = p y) ∨ Bijective p)
    {n : Nat} {f : (Fin n → A) → A} (hf : IsPolynomial M f)
    {i : Fin n} (hi : EssentialCoordinate f i) (a : Fin n → A) :
    Bijective (fun z => f (update a i z)) := by
  obtain ⟨b, c, d, hne⟩ := hi
  refine (hunary _ (polynomial_update hf i a)).resolve_left (fun hconst => hne ?_)
  exact (section_eq_iff (IsPolynomial.isCloneWithConstants M) hcard hunary hf i c d a b).mp
    (hconst c d)

private theorem update_pair_zero (a b z : A) :
    update ![a, b] (0 : Fin 2) z = ![z, b] := by
  funext i
  fin_cases i <;> simp

private theorem update_pair_one (a b z : A) :
    update ![a, b] (1 : Fin 2) z = ![a, z] := by
  funext i
  fin_cases i <;> simp [show (0 : Fin 2) ≠ 1 by decide]

/-- Normalize a binary polynomial at a common parameter to obtain a
multiplication with a two-sided identity and bijective translations. -/
private theorem exists_polynomial_loop [Finite A] (hcard : 3 ≤ Nat.card A)
    (hunary : ∀ p : A → A, IsPolynomial M (fun x : Fin 1 → A => p (x 0)) →
      (∀ x y, p x = p y) ∨ Bijective p)
    {F : (Fin 2 → A) → A} (hF : IsPolynomial M F)
    (hzero : EssentialCoordinate F 0) (hone : EssentialCoordinate F 1) (b : A) :
    ∃ mul : A → A → A,
      IsPolynomial M (fun t : Fin 2 → A => mul (t 0) (t 1)) ∧
        (∀ y, mul (F ![b, b]) y = y) ∧ (∀ x, mul x (F ![b, b]) = x) ∧
        (∀ y, Bijective (fun x => mul x y)) ∧ (∀ x, Bijective (fun y => mul x y)) := by
  let e := F ![b, b]
  let r (x : A) := F ![x, b]
  let l (y : A) := F ![b, y]
  let m := (Nat.card A).factorial - 1
  let rInv := r^[m]
  let lInv := l^[m]
  have hright (y : A) : Bijective (fun x => F ![x, y]) := by
    simpa only [update_pair_zero] using
      bijective_polynomial_section hcard hunary hF hzero ![b, y]
  have hleft (x : A) : Bijective (fun y => F ![x, y]) := by
    simpa only [update_pair_one] using
      bijective_polynomial_section hcard hunary hF hone ![x, b]
  obtain ⟨hrl, hrr⟩ := factorial_iterate_inverse (hright b)
  obtain ⟨hll, hlr⟩ := factorial_iterate_inverse (hleft b)
  have hrpoly : IsPolynomial M (fun t : Fin 1 → A => rInv (t 0)) :=
    polynomial_iterate (binary_comp_mem (IsPolynomial.isCloneWithConstants M) hF
      (IsPolynomial.proj M 0) (IsPolynomial.const M b)) m
  have hlpoly : IsPolynomial M (fun t : Fin 1 → A => lInv (t 0)) :=
    polynomial_iterate (binary_comp_mem (IsPolynomial.isCloneWithConstants M) hF
      (IsPolynomial.const M b) (IsPolynomial.proj M 0)) m
  let mul (x y : A) := F ![rInv x, lInv y]
  have hmul : IsPolynomial M (fun t : Fin 2 → A => mul (t 0) (t 1)) :=
    binary_comp_mem (IsPolynomial.isCloneWithConstants M) hF
      (IsPolynomial.comp (g := fun _ t => t 0) hrpoly (fun _ => IsPolynomial.proj M 0))
      (IsPolynomial.comp (g := fun _ t => t 1) hlpoly (fun _ => IsPolynomial.proj M 1))
  have hmul_left (y : A) : mul e y = y := by
    change F ![rInv (r b), lInv y] = y
    rw [show rInv (r b) = b from hrl b]
    exact hlr y
  have hmul_right (x : A) : mul x e = x := by
    change F ![rInv x, lInv (l b)] = x
    rw [show lInv (l b) = b from hll b]
    exact hrr x
  refine ⟨mul, hmul, hmul_left, hmul_right, fun y => ?_, fun x => ?_⟩
  · exact (hright (lInv y)).comp ⟨LeftInverse.injective hrr, RightInverse.surjective hrl⟩
  · exact (hleft (rInv x)).comp ⟨LeftInverse.injective hlr, RightInverse.surjective hll⟩

/-- Polynomial right division supplies a polynomial satisfying both
Mal'cev identities. -/
private theorem exists_polynomial_malcev [Finite A] {mul : A → A → A}
    (hmul : IsPolynomial M (fun t : Fin 2 → A => mul (t 0) (t 1))) (e : A)
    (hmul_left : ∀ y, mul e y = y) (htrans : ∀ y, Bijective (fun x => mul x y)) :
    ∃ d : A → A → A → A,
      IsPolynomial M (fun t : Fin 3 → A => d (t 0) (t 1) (t 2)) ∧
        (∀ x y, d x y y = x) ∧ (∀ y z, d y y z = z) := by
  let m := (Nat.card A).factorial - 1
  let divRight (x y : A) := (fun z => mul z y)^[m] x
  have hdiv : IsPolynomial M (fun t : Fin 2 → A => divRight (t 0) (t 1)) := by
    change IsPolynomial M (fun t : Fin 2 → A => (fun z => mul z (t 1))^[m] (t 0))
    induction m with
    | zero => exact IsPolynomial.proj M 0
    | succ m ih =>
      simpa only [iterate_succ_apply'] using
        polynomial_comp_binary hmul ih (IsPolynomial.proj M 1)
  have hsolve (x y : A) : mul (divRight x y) y = x :=
    (factorial_iterate_inverse (htrans y)).2 x
  have hdiag (y : A) : divRight y y = e :=
    (htrans y).1 ((hsolve y y).trans (hmul_left y).symm)
  refine ⟨fun x y z => mul (divRight x y) z, ?_, hsolve, fun y z => ?_⟩
  · refine polynomial_comp_binary hmul ?_ (IsPolynomial.proj M 2)
    exact polynomial_comp_binary hdiv (IsPolynomial.proj M 0) (IsPolynomial.proj M 1)
  · change mul (divRight y y) z = z
    rw [hdiag, hmul_left]

/-- The Mal'cev identities and independence of coordinate equalities give
the group laws for the operations derived from the Mal'cev polynomial. -/
private theorem exists_polynomial_group_of_malcev [Finite A] (hcard : 3 ≤ Nat.card A)
    (hunary : ∀ p : A → A, IsPolynomial M (fun x : Fin 1 → A => p (x 0)) →
      (∀ x y, p x = p y) ∨ Bijective p)
    {d : A → A → A → A} (hd : IsPolynomial M (fun t : Fin 3 → A => d (t 0) (t 1) (t 2)))
    (hxyy : ∀ x y, d x y y = x) (hyyz : ∀ y z, d y y z = z) (e : A) :
    ∃ G : AddCommGroup A, letI : AddCommGroup A := G
      IsPolynomial M (fun x : Fin 2 → A => x 0 + x 1) ∧
        IsPolynomial M (fun x : Fin 1 → A => -(x 0)) := by
  let add (x y : A) := d x e y
  let neg (x : A) := d e x e
  have hC := IsPolynomial.isCloneWithConstants M
  have hadd : IsPolynomial M (fun x : Fin 2 → A => add (x 0) (x 1)) :=
    polynomial_comp_ternary hd (IsPolynomial.proj M 0)
      (IsPolynomial.const M e) (IsPolynomial.proj M 1)
  have hneg : IsPolynomial M (fun x : Fin 1 → A => neg (x 0)) :=
    polynomial_comp_ternary hd (IsPolynomial.const M e)
      (IsPolynomial.proj M 0) (IsPolynomial.const M e)
  have hassoc (x y z : A) : add (add x y) z = add x (add y z) := by
    let P (t : Fin 3 → A) := add (add (t 0) (t 2)) (d y (t 2) (t 1))
    have hP : IsPolynomial M P :=
      polynomial_comp_binary hadd
        (polynomial_comp_binary hadd (IsPolynomial.proj M 0) (IsPolynomial.proj M 2))
        (polynomial_comp_ternary hd (IsPolynomial.const M y)
          (IsPolynomial.proj M 2) (IsPolynomial.proj M 1))
    have h := section_eq_iff hC hcard hunary hP 2 y e ![e, e, e] ![x, z, e]
    have hbase : P (update ![e, e, e] 2 y) = P (update ![e, e, e] 2 e) := by
      simp [P, add, hxyy, hyyz]
    simpa [P, add, hxyy, hyyz] using h.mp hbase
  have hright_inv (a : A) : add a (neg a) = e := by
    let Q (t : Fin 2 → A) := d (t 0) (t 1) (d (t 1) (t 0) e)
    have hQ : IsPolynomial M Q :=
      polynomial_comp_ternary hd (IsPolynomial.proj M 0) (IsPolynomial.proj M 1)
        (polynomial_comp_ternary hd (IsPolynomial.proj M 1)
          (IsPolynomial.proj M 0) (IsPolynomial.const M e))
    have h := section_eq_iff hC hcard hunary hQ 1 e a ![e, e] ![a, e]
    have hbase : Q (update ![e, e] 1 e) = Q (update ![e, e] 1 a) := by
      simp [Q, update_pair_one, hxyy]
    simpa [Q, add, neg, update_pair_one, hyyz] using h.mp hbase
  have hcomm (a b : A) : add a b = add b a := by
    let R (t : Fin 3 → A) := add (t 2) (d (t 0) (t 2) (t 1))
    have hR : IsPolynomial M R :=
      polynomial_comp_binary hadd (IsPolynomial.proj M 2)
        (polynomial_comp_ternary hd (IsPolynomial.proj M 0)
          (IsPolynomial.proj M 2) (IsPolynomial.proj M 1))
    have h := section_eq_iff hC hcard hunary hR 2 e b ![e, e, e] ![a, b, e]
    have hbase : R (update ![e, e, e] 2 e) = R (update ![e, e, e] 2 b) := by
      change add e (d e e e) = add b (d e b e)
      rw [hxyy e e]
      exact (hxyy e e : add e e = e).trans (hright_inv b).symm
    simpa [R, add, hxyy, hyyz] using h.mp hbase
  let _ : Zero A := ⟨e⟩
  let _ : Add A := ⟨add⟩
  let _ : Neg A := ⟨neg⟩
  let G : AddCommGroup A :=
    { add := add
      zero := e
      neg := neg
      add_assoc := hassoc
      zero_add := hyyz e
      add_zero := fun x => hxyy x e
      add_comm := hcomm
      neg_add_cancel := fun a => (hcomm (neg a) a).trans (hright_inv a)
      nsmul := nsmulRec
      zsmul := zsmulRec }
  exact ⟨G, hadd, hneg⟩

/-- The essentially multi-input branch of TC09 supplies an abelian group on
the original carrier, with polynomial addition and negation. -/
theorem exists_addCommGroup_polynomials (M : Algebra S A)
    (hmin : IsMinimalPolynomialAlgebra M) (hcard : 3 ≤ Nat.card A)
    (hess : ∃ (n : Nat) (f : (Fin n → A) → A), IsPolynomial M f ∧
      ∃ i j : Fin n, i ≠ j ∧ EssentialCoordinate f i ∧ EssentialCoordinate f j) :
    ∃ G : AddCommGroup A, letI : AddCommGroup A := G
      IsPolynomial M (fun x : Fin 2 → A => x 0 + x 1) ∧
        IsPolynomial M (fun x : Fin 1 → A => -(x 0)) := by
  classical
  obtain ⟨hfinite, hnontrivial, hperm⟩ := hmin
  let _ : Finite A := hfinite
  let _ : Nontrivial A := hnontrivial
  have hunary (p : A → A) (hp : IsPolynomial M (fun x : Fin 1 → A => p (x 0))) :
      (∀ x y, p x = p y) ∨ Bijective p := by
    by_cases hc : ∀ x y, p x = p y
    · exact Or.inl hc
    · push Not at hc
      exact Or.inr (hperm p ((isPolynomial_unary_iff M p).mp hp) hc)
  obtain ⟨n, f, hf, hess⟩ := hess
  obtain ⟨slots, a, hF, hzero, hone⟩ :=
    exists_essentially_binary_section (IsPolynomial.isCloneWithConstants M) hf hess
  let b : A := Classical.choice inferInstance
  let e := constantSection f slots a ![b, b]
  obtain ⟨mul, hmul, hleft, _, htrans, _⟩ :=
    exists_polynomial_loop hcard hunary hF hzero hone b
  obtain ⟨d, hd, hxyy, hyyz⟩ := exists_polynomial_malcev hmul e hleft htrans
  exact exists_polynomial_group_of_malcev hcard hunary hd hxyy hyyz e

end TopicsUA.Tame
