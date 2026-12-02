import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Centers

/-! Independent specification for DU01. -/

namespace TopicsUA.CSP.PolynomialObstructionSpec

universe u v

set_option linter.checkUnivs false in
def preservesRelationType :=
  ∀ {A : Type u} {ι : Type v} {k : Nat}, ((Fin k → A) → A) → Set (ι → A) → Prop

/-- An operation preserves a relation if its coordinatewise action is closed on it. -/
def preservesRelation {A : Type u} {ι : Type v} {k : Nat}
    (f : (Fin k → A) → A) (R : Set (ι → A)) : Prop :=
  ∀ rows : Fin k → ι → A, (∀ j, rows j ∈ R) →
    (fun i => f (fun j => rows j i)) ∈ R

set_option linter.checkUnivs false in
def coordinateProjectionType :=
  ∀ {A : Type u} {r n : Nat}, (Fin r ↪ Fin n) → Set (Fin n → A) → Set (Fin r → A)

/-- Projection along an embedding of a smaller list of coordinates. -/
def coordinateProjection {A : Type u} {r n : Nat}
    (e : Fin r ↪ Fin n) (R : Set (Fin n → A)) : Set (Fin r → A) :=
  (fun x => x ∘ e) '' R

set_option linter.checkUnivs false in
def existsPolynomialObstruction : Prop :=
  ∀ {A : Type u} [Finite A] {m : Nat} (w : (Fin m → A) → A),
    3 ≤ m → Tame.TaylorIdentitySpec.idempotentOperation w →
    ¬ CentersSpec.polynomiallyComplete (OperationIdentitiesSpec.algebra w) →
    ∃ (n : Nat) (R : Set (Fin n → A)),
      2 ≤ n ∧ R.Nonempty ∧ R ≠ Set.univ ∧ preservesRelation w R ∧
      (∀ (k : Nat), 0 < k → ∀ f : (Fin k → A) → A,
        Tame.LocalPolynomialsSpec.isPolynomialValue (OperationIdentitiesSpec.algebra w) f →
          preservesRelation f R) ∧
      (∀ a : A, (fun _ => a) ∈ R) ∧
      (∀ (r : Nat), r < n → ∀ e : Fin r ↪ Fin n, coordinateProjection e R = Set.univ) ∧
      (∃ (k : Nat) (f : (Fin k → A) → A), 0 < k ∧ ¬ preservesRelation f R)

end TopicsUA.CSP.PolynomialObstructionSpec
