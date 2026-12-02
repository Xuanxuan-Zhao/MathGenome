import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Tame.MinimalAffineClone
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Tame.CloneSections
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Tame.FiniteDivisionRing
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Tame.PolynomialTypes
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Hom.End
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Tactic.Abel

/-! The affine classification of finite minimal algebras with a polynomial group structure. -/

universe s u

namespace TopicsUA.Tame

open UniversalAlgebra
open scoped BigOperators

variable {S : Signature.{s}} {A : Type u} {M : Algebra S A}

private theorem unary_superposition {n : Nat} {p : A → A} {g : (Fin n → A) → A}
    (hp : IsUnaryPolynomial M p) (hg : IsPolynomial M g) :
    IsPolynomial M (fun x => p (g x)) :=
  ((isPolynomial_unary_iff M p).mpr hp).comp (g := fun _ => g) (fun _ => hg)

private theorem binary_superposition {n : Nat} {f : (Fin 2 → A) → A}
    {p q : (Fin n → A) → A}
    (hf : IsPolynomial M f) (hp : IsPolynomial M p) (hq : IsPolynomial M q) :
    IsPolynomial M (fun x => f ![p x, q x]) := by
  convert hf.comp (g := ![p, q]) (fun i => by fin_cases i <;> assumption) using 1
  funext x
  congr 1
  funext i
  fin_cases i <;> rfl

variable [AddCommGroup A]

private theorem add_polynomial
    (hadd : IsPolynomial M (fun x : Fin 2 → A => x 0 + x 1))
    {n : Nat} {p q : (Fin n → A) → A} (hp : IsPolynomial M p) (hq : IsPolynomial M q) :
    IsPolynomial M (fun x => p x + q x) :=
  binary_superposition hadd hp hq

private theorem sub_polynomial
    (hadd : IsPolynomial M (fun x : Fin 2 → A => x 0 + x 1))
    (hneg : IsUnaryPolynomial M (fun x : A => -x))
    {n : Nat} {p q : (Fin n → A) → A} (hp : IsPolynomial M p) (hq : IsPolynomial M q) :
    IsPolynomial M (fun x => p x - q x) := by
  simpa only [sub_eq_add_neg] using add_polynomial hadd hp (unary_superposition hneg hq)

private theorem section_polynomial {n k : Nat} {g : (Fin n → A) → A}
    {p : (Fin k → A) → A} (hg : IsPolynomial M g) (hp : IsPolynomial M p) (i : Fin n) :
    IsPolynomial M (fun x => g (Function.update 0 i (p x))) := by
  refine hg.comp (g := fun j x => Function.update (0 : Fin n → A) i (p x) j) (fun j => ?_)
  by_cases h : j = i
  · subst j
    simpa using hp
  · simpa [Function.update_of_ne h] using IsPolynomial.const M (n := k) (0 : A)

omit [AddCommGroup A] in
private theorem cons_superposition {n k : Nat} {g : (Fin (n + 1) → A) → A}
    {p : (Fin k → A) → A} {q : (Fin k → A) → Fin n → A}
    (hg : IsPolynomial M g) (hp : IsPolynomial M p)
    (hq : ∀ i, IsPolynomial M (fun x => q x i)) :
    IsPolynomial M (fun x => g (Fin.cons (α := fun _ => A) (p x) (q x))) := by
  refine hg.comp (g := fun i x => Fin.cons (α := fun _ => A) (p x) (q x) i) (fun i => ?_)
  cases i using Fin.cases with
  | zero => simpa using hp
  | succ j => simpa using hq j

private theorem binary_polynomial_eq (hmin : IsMinimalPolynomialAlgebra M)
    (hcard : 3 ≤ Nat.card A)
    (hadd : IsPolynomial M (fun x : Fin 2 → A => x 0 + x 1))
    (hneg : IsUnaryPolynomial M (fun x : A => -x))
    {g : (Fin 2 → A) → A} (hg : IsPolynomial M g) (a b : A) :
    g ![a, b] = g ![a, 0] + g ![0, b] - g ![0, 0] := by
  let : Finite A := hmin.1
  have hunary (p : A → A) (hp : IsPolynomial M (fun x : Fin 1 → A => p (x 0))) :
      (∀ c d, p c = p d) ∨ Function.Bijective p := by
    by_cases h : ∃ c d, p c ≠ p d
    · exact Or.inr (hmin.2.2 p ((isPolynomial_unary_iff M p).mp hp) h)
    · exact Or.inl (fun c d => not_not.mp (fun hcd => h ⟨c, d, hcd⟩))
  -- The difference vanishes when its first two inputs agree.
  let d (x : Fin 3 → A) := g ![x 0, x 2] - g ![x 1, x 2]
  have hd : IsPolynomial M d :=
    sub_polynomial hadd hneg
      (binary_superposition hg (IsPolynomial.proj M 0) (IsPolynomial.proj M 2))
      (binary_superposition hg (IsPolynomial.proj M 1) (IsPolynomial.proj M 2))
  have heq := section_eq_iff (IsPolynomial.isCloneWithConstants M) hcard hunary hd
    2 b 0 ![0, 0, 0] ![a, 0, 0]
  have h : g ![a, b] - g ![0, b] = g ![a, 0] - g ![0, 0] := by
    have h0 : d (Function.update ![0, 0, 0] 2 b) =
        d (Function.update ![0, 0, 0] 2 0) := by simp [d]
    simpa [d] using heq.mp h0
  calc
    g ![a, b] = (g ![a, b] - g ![0, b]) + g ![0, b] := by abel
    _ = g ![a, 0] + g ![0, b] - g ![0, 0] := by rw [h]; abel

/-- Every polynomial splits into its value at zero and the sum of the corrected sections. -/
theorem polynomial_eq_coordinate_sum (M : Algebra S A) (hmin : IsMinimalPolynomialAlgebra M)
    (hcard : 3 ≤ Nat.card A)
    (hadd : IsPolynomial M (fun x : Fin 2 → A => x 0 + x 1))
    (hneg : IsUnaryPolynomial M (fun x : A => -x))
    {n : Nat} {g : (Fin n → A) → A} (hg : IsPolynomial M g) (x : Fin n → A) :
    g x = g 0 + ∑ i, (g (Function.update 0 i (x i)) - g 0) := by
  induction n with
  | zero =>
    rw [Subsingleton.elim x 0]
    simp
  | succ n ih =>
    let a := x 0
    have hzero : Fin.cons (α := fun _ => A) (0 : A) (0 : Fin n → A) = 0 := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    have hfix : IsPolynomial M (fun y : Fin n → A => g (Fin.cons (α := fun _ => A) a y)) :=
      cons_superposition hg (IsPolynomial.const M a) (IsPolynomial.proj M)
    -- The head input does not affect a corrected section in the tail.
    have hdiff (i : Fin n) :
        g (Fin.cons (α := fun _ => A) a (Function.update 0 i (x i.succ))) - g (Fin.cons (α := fun _ => A) a 0) =
          g (Function.update 0 i.succ (x i.succ)) - g 0 := by
      let p (z : Fin 2 → A) := g (Fin.cons (α := fun _ => A) (z 0) (Function.update 0 i (z 1)))
      have hp : IsPolynomial M p := by
        apply cons_superposition hg (IsPolynomial.proj M 0)
        intro j
        by_cases h : j = i
        · subst j
          simpa using IsPolynomial.proj M (1 : Fin 2)
        · simpa [Function.update_of_ne h] using IsPolynomial.const M (n := 2) (0 : A)
      have heq := binary_polynomial_eq hmin hcard hadd hneg hp a (x i.succ)
      change g (Fin.cons (α := fun _ => A) a (Function.update 0 i (x i.succ))) =
        g (Fin.cons (α := fun _ => A) a (Function.update 0 i 0)) +
          g (Fin.cons (α := fun _ => A) 0 (Function.update 0 i (x i.succ))) -
          g (Fin.cons (α := fun _ => A) 0 (Function.update 0 i 0)) at heq
      have hupdate : Function.update (0 : Fin n → A) i 0 = 0 := by simp
      rw [hupdate, hzero, Fin.cons_update (α := fun _ => A) 0, hzero] at heq
      rw [heq]
      abel
    calc
      g x = g (Fin.cons (α := fun _ => A) a (Fin.tail x)) := congrArg g (Fin.cons_self_tail x).symm
      _ = g (Fin.cons (α := fun _ => A) a 0) +
          ∑ i : Fin n, (g (Fin.cons (α := fun _ => A) a (Function.update 0 i (x i.succ))) -
            g (Fin.cons (α := fun _ => A) a 0)) := ih hfix (Fin.tail x)
      _ = g (Fin.cons (α := fun _ => A) a 0) +
          ∑ i : Fin n, (g (Function.update 0 i.succ (x i.succ)) - g 0) := by
        simp only [hdiff]
      _ = g 0 + ∑ i, (g (Function.update 0 i (x i)) - g 0) := by
        have hhead : Function.update (0 : Fin (n + 1) → A) 0 (x 0) =
            Fin.cons (α := fun _ => A) a 0 := by
          rw [← hzero, Fin.update_cons_zero]
        rw [Fin.sum_univ_succ, hhead]
        abel

/-- The zero-fixing unary polynomials preserve addition. -/
theorem zeroFixingPolynomial_additive (M : Algebra S A) (hmin : IsMinimalPolynomialAlgebra M)
    (hcard : 3 ≤ Nat.card A)
    (hadd : IsPolynomial M (fun x : Fin 2 → A => x 0 + x 1))
    (hneg : IsUnaryPolynomial M (fun x : A => -x))
    (p : A → A) (hp : IsUnaryPolynomial M p) (h0 : p 0 = 0) (x y : A) :
    p (x + y) = p x + p y := by
  simpa [h0] using binary_polynomial_eq hmin hcard hadd hneg (unary_superposition hp hadd) x y

open MinimalAffineCloneSpec (PolynomialEndomorphism)

private def polynomialEndomorphismSubring
    (hadd : IsPolynomial M (fun x : Fin 2 → A => x 0 + x 1))
    (hneg : IsUnaryPolynomial M (fun x : A => -x)) : Subring (AddMonoid.End A) where
  carrier := {p | IsUnaryPolynomial M (p : A → A)}
  zero_mem' := (isPolynomial_unary_iff M _).mp (IsPolynomial.const M 0)
  one_mem' := (isPolynomial_unary_iff M _).mp (IsPolynomial.proj M 0)
  add_mem' := by
    intro p q hp hq
    exact (isPolynomial_unary_iff M _).mp
      (add_polynomial hadd ((isPolynomial_unary_iff M _).mpr hp)
        ((isPolynomial_unary_iff M _).mpr hq))
  neg_mem' := by
    intro p hp
    apply (isPolynomial_unary_iff M _).mp
    change IsPolynomial M (fun x : Fin 1 → A => -p (x 0))
    exact unary_superposition hneg ((isPolynomial_unary_iff M _).mpr hp)
  mul_mem' := by
    intro p q hp hq
    apply (isPolynomial_unary_iff M _).mp
    change IsPolynomial M (fun x : Fin 1 → A => p (q (x 0)))
    exact unary_superposition hp ((isPolynomial_unary_iff M _).mpr hq)

private theorem subringEndomorphism_pow_apply (R : Subring (AddMonoid.End A))
    (r : R) (k : Nat) (x : A) : (r ^ k).1 x = (r.1 : A → A)^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Function.iterate_succ_apply']
    change r.1 ((r ^ k).1 x) = _
    rw [ih]

private theorem polynomial_affine_iff (M : Algebra S A)
    (hmin : IsMinimalPolynomialAlgebra M) (hcard : 3 ≤ Nat.card A)
    (hadd : IsPolynomial M (fun x : Fin 2 → A => x 0 + x 1))
    (hneg : IsUnaryPolynomial M (fun x : A => -x))
    [Field (PolynomialEndomorphism M)] [Module (PolynomialEndomorphism M) A]
    (heval : ∀ (r : PolynomialEndomorphism M) (x : A), r • x = r.1 x)
    {n : Nat} (g : (Fin n → A) → A) :
    IsPolynomial M g ↔ IsAffineOperation (PolynomialEndomorphism M) g := by
  constructor
  · intro hg
    let p (i : Fin n) (a : A) := g (Function.update 0 i a) - g 0
    have hp (i : Fin n) : IsUnaryPolynomial M (p i) :=
      (isPolynomial_unary_iff M _).mp (sub_polynomial hadd hneg
        (section_polynomial hg (IsPolynomial.proj M (0 : Fin 1)) i) (IsPolynomial.const M _))
    have h0 (i : Fin n) : p i 0 = 0 := by simp [p]
    let r (i : Fin n) : PolynomialEndomorphism M :=
      ⟨{ toFun := p i, map_zero' := h0 i,
         map_add' := zeroFixingPolynomial_additive M hmin hcard hadd hneg (p i) (hp i) (h0 i) },
        hp i⟩
    refine ⟨g 0, r, fun x => ?_⟩
    simp only [heval]
    exact polynomial_eq_coordinate_sum M hmin hcard hadd hneg hg x
  · rintro ⟨c, r, h⟩
    have hsum (I : Finset (Fin n)) : IsPolynomial M (fun x => ∑ i ∈ I, r i • x i) := by
      induction I using Finset.induction_on with
      | empty => simpa using IsPolynomial.const M (n := n) (0 : A)
      | insert i I hi ih =>
        simp only [Finset.sum_insert hi]
        exact add_polynomial hadd
          (by simpa only [heval] using unary_superposition (r i).2 (IsPolynomial.proj M i))
          ih
    rw [funext h]
    exact add_polynomial hadd (IsPolynomial.const M c) (hsum Finset.univ)

/-- The finite field of zero-fixing unary polynomials acts by evaluation, and its affine
combinations give the entire polynomial clone. -/
theorem exists_polynomialEndomorphism_field (M : Algebra S A)
    (hmin : IsMinimalPolynomialAlgebra M) (hcard : 3 ≤ Nat.card A)
    (hadd : IsPolynomial M (fun x : Fin 2 → A => x 0 + x 1))
    (hneg : IsUnaryPolynomial M (fun x : A => -x)) :
    let K := PolynomialEndomorphism M
    ∃ (field : Field K) (_ : Finite K),
      letI := field
      ∃ moduleStructure : Module K A,
        letI := moduleStructure
        (∀ x : A, (0 : K).1 x = 0) ∧
        (∀ x : A, (1 : K).1 x = x) ∧
        (∀ r t : K, ∀ x : A, (r + t).1 x = r.1 x + t.1 x) ∧
        (∀ r : K, ∀ x : A, (-r).1 x = -r.1 x) ∧
        (∀ r t : K, ∀ x : A, (r * t).1 x = r.1 (t.1 x)) ∧
        (∀ r : K, r ≠ 0 →
          ∃ k : Nat, ∀ x : A, (r⁻¹).1 x = (r.1 : A → A)^[k] x) ∧
        (∀ r : K, ∀ x : A, r • x = r.1 x) ∧
        ∀ (n : Nat) (g : (Fin n → A) → A),
          IsPolynomial M g ↔ IsAffineOperation K g := by
  let : Finite A := hmin.1
  let : Nontrivial A := hmin.2.1
  let R := polynomialEndomorphismSubring hadd hneg
  let : Finite R := Finite.of_injective (fun r : R => (r.1 : A → A))
    (fun r t h => Subtype.ext (AddMonoidHom.ext (congrFun h)))
  let : Nontrivial R := ⟨⟨1, 0, by
    intro h
    obtain ⟨a, ha⟩ := exists_ne (0 : A)
    exact ha (congrArg (fun r : R => r.1 a) h)⟩⟩
  -- A nonzero scalar is a permutation, so a positive power is the identity.
  have hpow (r : R) (hr : r ≠ 0) : ∃ k : Nat, r ^ (k + 1) = 1 := by
    have hne : ∃ x : A, r.1 x ≠ 0 := by
      by_contra! h
      exact hr (Subtype.ext (AddMonoidHom.ext h))
    obtain ⟨x, hx⟩ := hne
    let p : Equiv.Perm A := Equiv.ofBijective (r.1 : A → A)
      (hmin.2.2 _ r.2 ⟨x, 0, by simpa using hx⟩)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (orderOf_pos p).ne'
    have hp : p ^ (k + 1) = 1 := by
      simpa only [hk, Nat.succ_eq_add_one] using pow_orderOf_eq_one p
    refine ⟨k, Subtype.ext (AddMonoidHom.ext (fun a => ?_))⟩
    change (r ^ (k + 1)).1 a = a
    calc
      _ = (p : A → A)^[(k + 1)] a := subringEndomorphism_pow_apply R r (k + 1) a
      _ = a := by
        rw [p.iterate_eq_pow, hp]
        rfl
  let D : DivisionRing R := DivisionRing.ofIsUnitOrEqZero (fun r => by
    by_cases hr : r = 0
    · exact Or.inr hr
    · obtain ⟨k, hk⟩ := hpow r hr
      exact Or.inl ⟨⟨r, r ^ k, by rw [← pow_succ', hk], by rw [← pow_succ, hk]⟩, rfl⟩)
  let field : Field R :=
    { D with mul_comm := @finiteDivisionRingMulComm R D ‹Finite R› }
  let : Field R := field
  let moduleStructure : Module R A := {
    smul r a := r.1 a
    one_smul _ := rfl
    mul_smul _ _ _ := rfl
    smul_zero r := r.1.map_zero
    smul_add r := r.1.map_add
    add_smul _ _ _ := rfl
    zero_smul _ := rfl }
  refine ⟨field, ‹Finite R›, moduleStructure, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl,
    fun _ _ => rfl, fun _ _ _ => rfl, ?_, fun _ _ => rfl, ?_⟩
  · intro r hr
    change (R : Type u) at r
    obtain ⟨k, hk⟩ := hpow r hr
    have hmul : r * r ^ k = (1 : R) := (pow_succ' r k).symm.trans hk
    have hinv : r⁻¹ = r ^ k := (mul_eq_one_iff_inv_eq₀ hr).mp hmul
    refine ⟨k, fun x => ?_⟩
    exact (congrArg (fun t : R => t.1 x) hinv).trans (subringEndomorphism_pow_apply R r k x)
  · intro n g
    exact @polynomial_affine_iff S A _ M hmin hcard hadd hneg field moduleStructure
      (fun _ _ => rfl) n g

/-- A finite minimal algebra of size at least three with polynomial addition and negation
has polynomial type 2. -/
theorem hasPolynomialType2_of_polynomialGroup (M : Algebra S A)
    (hmin : IsMinimalPolynomialAlgebra M) (hcard : 3 ≤ Nat.card A)
    (hadd : IsPolynomial M (fun x : Fin 2 → A => x 0 + x 1))
    (hneg : IsUnaryPolynomial M (fun x : A => -x)) : HasPolynomialType2 M := by
  obtain ⟨field, hfinite, moduleStructure, _, _, _, _, _, _, _, hiff⟩ :=
    exists_polynomialEndomorphism_field M hmin hcard hadd hneg
  refine (hasPolynomialType2_iff M).mpr
    ⟨hmin.1, hmin.2.1, PolynomialEndomorphism M, field, hfinite, A, ‹AddCommGroup A›,
      moduleStructure, Equiv.refl A, ?_⟩
  intro n g
  exact hiff n g

end TopicsUA.Tame
