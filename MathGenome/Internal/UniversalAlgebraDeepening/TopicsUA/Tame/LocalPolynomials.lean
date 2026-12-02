import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Tame.LocalPolynomials
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Choose

/-! Local polynomial operations on subsets of finitary algebras. -/

universe s t u v

namespace TopicsUA.Tame

open UniversalAlgebra

variable {S : Signature.{s}} {T : Signature.{t}} {A : Type u} {B : Type v}

/-- A term operation with finitely many inputs fixed to parameters of the carrier. -/
def IsPolynomial (M : Algebra S A) {n : Nat} (f : (Fin n → A) → A) : Prop :=
  LocalPolynomialsSpec.isPolynomialValue M f

/-- A restriction of an ambient polynomial carrying tuples from `X` into `X`. -/
def IsLocalPolynomial (M : Algebra S A) (X : Set A) {n : Nat}
    (f : (Fin n → X) → X) : Prop :=
  LocalPolynomialsSpec.isLocalPolynomialValue M X f

/-- One symbol for each local polynomial operation of each finite arity. -/
def inducedSignature (M : Algebra S A) (X : Set A) : Signature.{u} :=
  LocalPolynomialsSpec.inducedSignatureValue M X

/-- The algebra whose basic operations are the local polynomial operations on `X`. -/
def inducedAlgebra (M : Algebra S A) (X : Set A) : Algebra (inducedSignature M X) X :=
  LocalPolynomialsSpec.inducedAlgebraValue M X

/-- Transport an operation by applying the inverse bijection on inputs and the bijection on output. -/
def transportOperation (e : A ≃ B) {n : Nat}
    (f : (Fin n → A) → A) : (Fin n → B) → B :=
  LocalPolynomialsSpec.transportOperationValue e f

/-- Equality of the polynomial operation sets after transport in every finite arity. -/
def PolynomiallyEquivalent (M : Algebra S A) (N : Algebra T B) (e : A ≃ B) : Prop :=
  LocalPolynomialsSpec.polynomiallyEquivalentValue M N e

theorem isPolynomial_unary_iff (M : Algebra S A) (p : A → A) :
    IsPolynomial M (fun x : Fin 1 → A => p (x 0)) ↔ IsUnaryPolynomial M p := by
  constructor
  · rintro ⟨m, term, params, heval⟩
    let rename : Fin 1 ⊕ Fin m → Term S (Option (Fin m)) :=
      Sum.elim (fun _ => .var none) (fun j => .var (some j))
    refine ⟨m, term.subst rename, params, fun w => ?_⟩
    have hw := heval (fun _ => w)
    change p w = _ at hw
    rw [hw, Term.eval_subst]
    apply congrArg (fun assignment => term.eval M assignment)
    funext z
    cases z <;> rfl
  · rintro ⟨m, term, params, heval⟩
    let rename (z : Option (Fin m)) : Term S (Fin 1 ⊕ Fin m) :=
      z.elim (.var (.inl 0)) (fun j => .var (.inr j))
    refine ⟨m, term.subst rename, params, fun x => ?_⟩
    change p (x 0) = _
    rw [heval (x 0), Term.eval_subst]
    apply congrArg (fun assignment => term.eval M assignment)
    funext z
    cases z <;> rfl

theorem IsPolynomial.proj (M : Algebra S A) {n : Nat} (i : Fin n) :
    IsPolynomial M (fun x : Fin n → A => x i) :=
  ⟨0, .var (.inl i), Fin.elim0, fun _ => rfl⟩

theorem IsPolynomial.const (M : Algebra S A) {n : Nat} (a : A) :
    IsPolynomial M (fun _ : Fin n → A => a) :=
  ⟨1, .var (.inr 0), fun _ => a, fun _ => rfl⟩

theorem IsPolynomial.op (M : Algebra S A) (σ : S.Symbol) :
    IsPolynomial M (M.op σ) :=
  ⟨0, .app σ (fun i => .var (.inl i)), Fin.elim0, fun _ => rfl⟩

/-- Terms with parameters indexed by a finite type can be enumerated by `Fin`. -/
private theorem isPolynomial_of_fintype_parameters
    (M : Algebra S A) {n : Nat} {P : Type} [Fintype P]
    (term : Term S (Fin n ⊕ P)) (params : P → A) :
    IsPolynomial M (fun x => term.eval M (Sum.elim x params)) := by
  let e := Fintype.equivFin P
  let rename : Fin n ⊕ P → Term S (Fin n ⊕ Fin (Fintype.card P)) :=
    Sum.elim (fun i => .var (.inl i)) (fun j => .var (.inr (e j)))
  refine ⟨Fintype.card P, term.subst rename, params ∘ e.symm, fun x => ?_⟩
  rw [Term.eval_subst]
  apply congrArg (fun assignment => term.eval M assignment)
  funext z
  cases z with
  | inl i => rfl
  | inr j => exact (congrArg params (e.symm_apply_apply j)).symm

theorem IsPolynomial.comp {M : Algebra S A} {k n : Nat}
    {f : (Fin k → A) → A} {g : Fin k → (Fin n → A) → A}
    (hf : IsPolynomial M f) (hg : ∀ i, IsPolynomial M (g i)) :
    IsPolynomial M (fun x => f (fun i => g i x)) := by
  rcases hf with ⟨m, term, params, heval⟩
  choose lengths terms parameters hterms using hg
  let P := Fin m ⊕ (Σ i : Fin k, Fin (lengths i))
  let values : P → A := Sum.elim params (fun p => parameters p.1 p.2)
  let rename (i : Fin k) : Fin n ⊕ Fin (lengths i) → Term S (Fin n ⊕ P) :=
    Sum.elim (fun j => .var (.inl j)) (fun j => .var (.inr (.inr ⟨i, j⟩)))
  let substitution : Fin k ⊕ Fin m → Term S (Fin n ⊕ P) :=
    Sum.elim (fun i => (terms i).subst (rename i)) (fun j => .var (.inr (.inl j)))
  have h (x : Fin n → A) :
      f (fun i => g i x) = (term.subst substitution).eval M (Sum.elim x values) := by
    rw [heval, Term.eval_subst]
    apply congrArg (fun assignment => term.eval M assignment)
    funext z
    cases z with
    | inl i =>
      change g i x = ((terms i).subst (rename i)).eval M (Sum.elim x values)
      rw [hterms, Term.eval_subst]
      apply congrArg (fun assignment => (terms i).eval M assignment)
      funext j
      cases j <;> rfl
    | inr j => rfl
  rw [funext h]
  exact isPolynomial_of_fintype_parameters M (term.subst substitution) values

theorem IsLocalPolynomial.proj (M : Algebra S A) (X : Set A) {n : Nat} (i : Fin n) :
    IsLocalPolynomial M X (fun x : Fin n → X => x i) :=
  ⟨_, IsPolynomial.proj M i, fun _ => rfl⟩

theorem IsLocalPolynomial.const (M : Algebra S A) (X : Set A) {n : Nat} (a : X) :
    IsLocalPolynomial M X (fun _ : Fin n → X => a) :=
  ⟨_, IsPolynomial.const M (a : A), fun _ => rfl⟩

theorem IsLocalPolynomial.comp {M : Algebra S A} {X : Set A} {k n : Nat}
    {f : (Fin k → X) → X} {g : Fin k → (Fin n → X) → X}
    (hf : IsLocalPolynomial M X f) (hg : ∀ i, IsLocalPolynomial M X (g i)) :
    IsLocalPolynomial M X (fun x => f (fun i => g i x)) := by
  obtain ⟨p, hp, hfp⟩ := hf
  choose q hq hgq using hg
  refine ⟨fun x => p (fun i => q i x), IsPolynomial.comp hp hq, fun x => ?_⟩
  rw [hfp]
  exact congrArg p (funext fun i => hgq i x)

private theorem isLocalPolynomial_eval (M : Algebra S A) (X : Set A)
    {V : Type v} {n : Nat} {f : V → (Fin n → X) → X}
    (hf : ∀ z, IsLocalPolynomial M X (f z)) (term : Term (inducedSignature M X) V) :
    IsLocalPolynomial M X (fun x => term.eval (inducedAlgebra M X) (fun z => f z x)) := by
  induction term with
  | var z => exact hf z
  | app σ terms ih =>
    exact IsLocalPolynomial.comp σ.2.property ih

/-- The induced algebra has precisely the restrictions of ambient polynomials as its polynomials. -/
theorem induced_polynomial_iff (M : Algebra S A) (X : Set A) {n : Nat}
    (f : (Fin n → X) → X) :
    IsPolynomial (inducedAlgebra M X) f ↔ IsLocalPolynomial M X f := by
  constructor
  · rintro ⟨m, term, params, heval⟩
    rw [funext heval]
    apply isLocalPolynomial_eval M X (f := fun z x => Sum.elim x params z) _ term
    intro z
    cases z with
    | inl i => exact IsLocalPolynomial.proj M X i
    | inr j => exact IsLocalPolynomial.const M X (params j)
  · intro hf
    exact IsPolynomial.op (inducedAlgebra M X) ⟨n, ⟨f, hf⟩⟩

theorem induced_polynomial_operations (M : Algebra S A) (X : Set A) (n : Nat) :
    {f : (Fin n → X) → X | IsPolynomial (inducedAlgebra M X) f} =
      {f : (Fin n → X) → X | IsLocalPolynomial M X f} :=
  Set.ext (induced_polynomial_iff M X)

end TopicsUA.Tame
