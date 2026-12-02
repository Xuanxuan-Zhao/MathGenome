import Mathlib.Data.Fintype.Sum
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Polymorphisms
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Tame.TaylorIdentity

namespace TopicsUA.CSP.Template

open TopicsUA.Tame (IsIdempotentOperation)

universe u v

variable {L : Signature.{u}} (C : Template.{u, v} L)

/-- The original symbols together with a fresh unary symbol for each carrier element. -/
def pinSignature : Signature.{max u v} where
  Symbol := L.Symbol ⊕ C.Carrier
  arity := Sum.elim L.arity (fun _ => 1)
  fintypeSymbol := inferInstance

/-- Adjoin all unary singleton relations to the template. -/
def pinExpansion : Template.{max u v, v} C.pinSignature where
  Carrier := C.Carrier
  Rel s :=
    match s with
    | .inl r => C.Rel r
    | .inr c => {fun _ : Fin 1 => c}
  fintypeCarrier := C.fintypeCarrier
  nonemptyCarrier := C.nonemptyCarrier

@[simp]
theorem pinExpansion_rel_inl (r : L.Symbol) :
    C.pinExpansion.Rel (.inl r) = C.Rel r :=
  rfl

@[simp]
theorem pinExpansion_rel_inr (c : C.Carrier) :
    C.pinExpansion.Rel (.inr c) = {fun _ : Fin 1 => c} :=
  rfl

/-- Preserving all singleton pins is exactly the diagonal identity. -/
theorem pinExpansion_isPolymorphism_iff {n : Nat} (f : (Fin n → C.Carrier) → C.Carrier) :
    C.pinExpansion.IsPolymorphism f ↔ C.IsPolymorphism f ∧ IsIdempotentOperation f := by
  constructor
  · rintro ⟨hn, hf⟩
    refine ⟨⟨hn, fun r => hf (.inl r)⟩, ⟨hn, fun c => ?_⟩⟩
    have h := hf (.inr c) (fun _ _ => c) (fun _ => rfl)
    change (fun _ : Fin 1 => f (fun _ => c)) = (fun _ => c) at h
    exact congrFun h 0
  · rintro ⟨⟨hn, hf⟩, hidem⟩
    refine ⟨hn, fun s => ?_⟩
    cases s with
    | inl r => exact hf r
    | inr c =>
        intro rows hrows
        change (fun j => f (fun i => rows i j)) = (fun _ => c)
        funext j
        have hcolumn : (fun i => rows i j) = (fun _ => c) := by
          funext i
          exact congrFun (show rows i = (fun _ => c) from hrows i) j
        rw [hcolumn, hidem.2 c]

/-- Every basic operation of the pinned polymorphism algebra has positive arity
and satisfies the diagonal identity. -/
theorem pinExpansion_basicOperation_idempotent (s : C.pinExpansion.polymorphismSignature.Symbol) :
    IsIdempotentOperation (C.pinExpansion.polymorphismAlgebra.op s) :=
  ((C.pinExpansion_isPolymorphism_iff _).mp s.2.property).2

end TopicsUA.CSP.Template
