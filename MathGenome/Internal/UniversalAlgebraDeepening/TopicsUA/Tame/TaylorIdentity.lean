import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Identities.Renaming
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Varieties.IdentityModelOperators

/-! Taylor identities for operations, terms in an algebra, and terms in a class. -/

namespace TopicsUA.Tame

open UniversalAlgebra

universe s u w

variable {A : Type u} {S : Signature.{s}} {n : Nat}

/-- An idempotent operation of positive arity. -/
def IsIdempotentOperation (f : (Fin n → A) → A) : Prop :=
  0 < n ∧ ∀ a, f (fun _ => a) = a

/-- An idempotent operation with a two-variable identity changing each coordinate. -/
def IsTaylorOperation (f : (Fin n → A) → A) : Prop :=
  IsIdempotentOperation f ∧
    ∀ i : Fin n, ∃ left right : Fin n → Bool, left i ≠ right i ∧
      ∀ a : Bool → A, f (a ∘ left) = f (a ∘ right)

/-- The Taylor condition at the arities used in CS05. -/
def IsCSPTaylorOperation (f : (Fin n → A) → A) : Prop :=
  2 ≤ n ∧ IsTaylorOperation f

/-- Idempotence of a term, expressed by its diagonal identity in one variable. -/
def IsIdempotentTerm (M : Algebra S A) (t : Term S (Fin n)) : Prop :=
  0 < n ∧ M.SatisfiesIdentity (t.rename (fun _ => ())) (.var ())

/-- A Taylor term of an algebra. The words are renamings into a two-variable context. -/
def IsTaylorTerm (M : Algebra S A) (t : Term S (Fin n)) : Prop :=
  IsIdempotentTerm M t ∧
    ∀ i : Fin n, ∃ left right : Fin n → Bool, left i ≠ right i ∧
      M.SatisfiesIdentity (t.rename left) (t.rename right)

/-- Idempotence of a term throughout a class of algebras. -/
def IsIdempotentTermIn (K : SetAlgClass.{s, w} S) (t : Term S (Fin n)) : Prop :=
  0 < n ∧ K.SatisfiesIdentity (t.rename (fun _ => ())) (.var ())

/-- A Taylor term of a class, with the same identities valid throughout the class. -/
def IsTaylorTermIn (K : SetAlgClass.{s, w} S) (t : Term S (Fin n)) : Prop :=
  IsIdempotentTermIn K t ∧
    ∀ i : Fin n, ∃ left right : Fin n → Bool, left i ≠ right i ∧
      K.SatisfiesIdentity (t.rename left) (t.rename right)

theorem isIdempotentTerm_iff_eval (M : Algebra S A) (t : Term S (Fin n)) :
    IsIdempotentTerm M t ↔ IsIdempotentOperation (fun a => t.eval M a) := by
  simp only [IsIdempotentTerm, IsIdempotentOperation, Algebra.SatisfiesIdentity,
    Term.eval_rename, Term.eval_var, Function.comp_def]
  constructor
  · rintro ⟨hn, h⟩
    exact ⟨hn, fun a => h (fun _ => a)⟩
  · rintro ⟨hn, h⟩
    exact ⟨hn, fun v => h (v ())⟩

theorem isTaylorTerm_iff_eval (M : Algebra S A) (t : Term S (Fin n)) :
    IsTaylorTerm M t ↔ IsTaylorOperation (fun a => t.eval M a) := by
  simp only [IsTaylorTerm, IsTaylorOperation, isIdempotentTerm_iff_eval,
    Algebra.SatisfiesIdentity, Term.eval_rename]

theorem IsTaylorTermIn.isTaylorTerm {K : SetAlgClass.{s, w} S}
    {t : Term S (Fin n)} (ht : IsTaylorTermIn K t) {B : SetAlg.{s, w} S} (hB : K B) :
    IsTaylorTerm B.algebra t := by
  refine ⟨⟨ht.1.1, ht.1.2 B hB⟩, fun i => ?_⟩
  obtain ⟨left, right, hne, h⟩ := ht.2 i
  exact ⟨left, right, hne, h B hB⟩

theorem IsTaylorOperation.subsingleton {f : (Fin 1 → A) → A}
    (hf : IsTaylorOperation f) : Subsingleton A := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨left, right, hne, h⟩ := hf.2 0
  let a : Bool → A := fun b => if b = left 0 then x else y
  have hl : a ∘ left = fun _ => x := by
    funext i
    simp [Function.comp_apply, a, Fin.eq_zero i]
  have hr : a ∘ right = fun _ => y := by
    funext i
    simp [Function.comp_apply, a, Fin.eq_zero i, hne.symm]
  simpa only [hl, hr, hf.1.2] using h a

theorem isTaylorOperation_of_subsingleton [Subsingleton A]
    (f : (Fin n → A) → A) (hn : 0 < n) : IsTaylorOperation f := by
  refine ⟨⟨hn, fun _ => Subsingleton.elim _ _⟩, fun _ => ?_⟩
  exact ⟨fun _ => false, fun _ => true, Bool.false_ne_true, fun _ => Subsingleton.elim _ _⟩

theorem IsTaylorTerm.subsingleton {M : Algebra S A} {t : Term S (Fin 1)}
    (ht : IsTaylorTerm M t) : Subsingleton A :=
  ((isTaylorTerm_iff_eval M t).mp ht).subsingleton

/-- A unary Taylor term also gives the first binary projection as a Taylor term. -/
theorem IsTaylorTerm.binaryProjection {M : Algebra S A} {t : Term S (Fin 1)}
    (ht : IsTaylorTerm M t) : IsTaylorTerm M (.var (0 : Fin 2)) := by
  let := ht.subsingleton
  exact (isTaylorTerm_iff_eval M _).mpr (isTaylorOperation_of_subsingleton _ (by decide))

theorem IsTaylorTermIn.subsingleton {K : SetAlgClass.{s, w} S} {t : Term S (Fin 1)}
    (ht : IsTaylorTermIn K t) {B : SetAlg.{s, w} S} (hB : K B) : Subsingleton B.Carrier :=
  (ht.isTaylorTerm hB).subsingleton

/-- With a unary Taylor term, a binary projection already witnesses the class identities. -/
theorem IsTaylorTermIn.binaryProjection {K : SetAlgClass.{s, w} S}
    {t : Term S (Fin 1)} (ht : IsTaylorTermIn K t) :
    IsTaylorTermIn K (.var (0 : Fin 2)) := by
  refine ⟨⟨by decide, ?_⟩, fun _ => ?_⟩
  · intro B hB a
    exact (ht.subsingleton hB).elim _ _
  · refine ⟨fun _ => false, fun _ => true, Bool.false_ne_true, ?_⟩
    intro B hB a
    exact (ht.subsingleton hB).elim _ _

/-- Taylor term existence in an algebra uses the same arity convention as CS05. -/
theorem exists_cspTaylorTerm_iff (M : Algebra S A) :
    (∃ (n : Nat) (t : Term S (Fin n)), IsCSPTaylorOperation (fun a => t.eval M a)) ↔
      ∃ (n : Nat) (t : Term S (Fin n)), IsTaylorTerm M t := by
  constructor
  · rintro ⟨n, t, _, ht⟩
    exact ⟨n, t, (isTaylorTerm_iff_eval M t).mpr ht⟩
  · rintro ⟨n, t, ht⟩
    by_cases hn : 2 ≤ n
    · exact ⟨n, t, hn, (isTaylorTerm_iff_eval M t).mp ht⟩
    · have hpos := ht.1.1
      have heq : n = 1 := by omega
      subst n
      exact ⟨2, .var 0, by decide, (isTaylorTerm_iff_eval M _).mp ht.binaryProjection⟩

/-- A uniform Taylor term can always be chosen of arity at least two. -/
theorem exists_taylorTermIn_arity_ge_two_iff (K : SetAlgClass.{s, w} S) :
    (∃ (n : Nat) (t : Term S (Fin n)), 2 ≤ n ∧ IsTaylorTermIn K t) ↔
      ∃ (n : Nat) (t : Term S (Fin n)), IsTaylorTermIn K t := by
  constructor
  · rintro ⟨n, t, _, ht⟩
    exact ⟨n, t, ht⟩
  · rintro ⟨n, t, ht⟩
    by_cases hn : 2 ≤ n
    · exact ⟨n, t, hn, ht⟩
    · have hpos := ht.1.1
      have heq : n = 1 := by omega
      subst n
      exact ⟨2, .var 0, by decide, ht.binaryProjection⟩

end TopicsUA.Tame
