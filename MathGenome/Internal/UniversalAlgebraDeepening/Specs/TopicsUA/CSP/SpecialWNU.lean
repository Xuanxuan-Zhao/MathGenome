import Mathlib.Algebra.Ring.Parity
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.OperationIdentities

/-! The special weak near-unanimity term lemma (CS16). -/

namespace TopicsUA.CSP.SpecialWNUSpec

open UniversalAlgebra OperationIdentitiesSpec

universe s u

/-- A WNU term in a finite idempotent algebra yields a special WNU term in
the same signature. The arity can be kept at least as large, and odd if the
original arity is odd. -/
def existsSpecialWNUTerm : Prop :=
  ∀ {A : Type u} [Finite A] [Nonempty A] {S : Signature.{s}} (M : Algebra S A)
    {n : Nat} (t : Term S (Fin n)),
    (∀ (σ : S.Symbol) (x : A), M.op σ (fun _ => x) = x) →
    wnu (fun a => t.eval M a) →
    ∃ (m : Nat) (w : Term S (Fin m)),
      n ≤ m ∧ (Odd n → Odd m) ∧ specialWNU (fun a => w.eval M a)

/-- The given operation generates the new term, as used for a WNU
polymorphism of a fixed template. -/
def existsSpecialWNUTermOneOperation : Prop :=
  ∀ {A : Type u} [Finite A] [Nonempty A] {n : Nat} (f : (Fin n → A) → A),
    wnu f →
    ∃ (m : Nat) (w : Term (signature n) (Fin m)),
      n ≤ m ∧ (Odd n → Odd m) ∧ specialWNU (fun a => w.eval (algebra f) a)

end TopicsUA.CSP.SpecialWNUSpec
