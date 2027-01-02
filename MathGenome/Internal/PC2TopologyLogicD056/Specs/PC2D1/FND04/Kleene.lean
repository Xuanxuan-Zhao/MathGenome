import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Pair
import Mathlib.Computability.PartrecCode

namespace PC2D1.FND04.Kleene
open Nat.Partrec (Code)
open PairData

def program (e : ℕ) : Code := (Encodable.decode e).getD Code.zero

def app (e a : ℕ) : Part ℕ := (program e).eval a

namespace Spec

def programType := ℕ → Code
def appType := ℕ → ℕ → Part ℕ

def decoding : Prop :=
  Primrec program ∧ (∀ e, Encodable.decode e = some (program e)) ∧
  ∀ c : Code, program (Encodable.encode c) = c

def universal : Prop := Partrec₂ app

def representation : Prop := ∀ f : ℕ → Part ℕ, Partrec f ↔ ∃ e, app e = f

def specialization : Prop := ∃ s : ℕ → ℕ → ℕ, Computable₂ s ∧
  ∀ e a b, app (s e a) b = app e (pairT a b) ∧
    ((app (s e a) b).Dom ↔ (app e (pairT a b)).Dom) ∧
    ∀ v, v ∈ app (s e a) b ↔ v ∈ app e (pairT a b)

def abstraction : Prop := ∀ (n : ℕ) (H : (Fin n → ℕ) → ℕ → Part ℕ), Partrec₂ H →
  ∃ index : ℕ → ℕ, Computable index ∧
    Computable (fun a : Fin n → ℕ => index (tupleT (List.ofFn a))) ∧
    ∀ a b, app (index (tupleT (List.ofFn a))) b = H a b

end Spec
end PC2D1.FND04.Kleene
