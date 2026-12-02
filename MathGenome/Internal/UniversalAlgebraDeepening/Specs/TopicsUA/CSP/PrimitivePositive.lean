import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Instances
import Mathlib.Logic.Equiv.Fin.Basic

namespace TopicsUA.CSP

universe u v w x

/-- The atomic conjuncts of a primitive-positive formula. A relation scope is ordered and
may repeat variables. -/
inductive PPAtom (L : Signature.{u}) (n : Nat) where
  | relation (constraint : Constraint L n)
  | equal (left right : Fin n)

/-- The first `r` slots are the ordered free variables. The next `numExists` slots are
existentially quantified. The list can be empty, and any slot can be unused. -/
structure PPFormula (L : Signature.{u}) (r : Nat) where
  numExists : Nat
  atoms : List (PPAtom L (r + numExists))

/-- The representing domain and the map of a proposed interpretation. Its defining
properties are checked separately. -/
structure InterpretationData {L : Signature.{u}} {M : Signature.{v}}
    (D : Template.{u, w} L) (E : Template.{v, x} M) where
  dimension : Nat
  domain : Set (Fin dimension → D.Carrier)
  map : domain → E.Carrier

namespace Specs

set_option linter.checkUnivs false

def PPAtomHoldsType :=
  ∀ {L : Signature.{u}} {n : Nat}, PPAtom L n →
    (D : Template.{u, w} L) → (Fin n → D.Carrier) → Prop

def ppAtomHolds : PPAtomHoldsType.{u, w} :=
  fun atom D a =>
    match atom with
    | .relation c => (fun i => a (c.2 i)) ∈ D.Rel c.1
    | .equal i j => a i = a j

def PPFormulaSatisfiesType :=
  ∀ {L : Signature.{u}} {r : Nat}, PPFormula L r →
    (D : Template.{u, w} L) → (Fin r → D.Carrier) → Prop

def ppFormulaSatisfies : PPFormulaSatisfiesType.{u, w} :=
  fun {_L} {r} φ D t =>
    ∃ f : Fin (r + φ.numExists) → D.Carrier,
      (fun i => f (Fin.castAdd φ.numExists i)) = t ∧
      ∀ atom ∈ φ.atoms, ppAtomHolds atom D f

def PPDefinableType :=
  ∀ {L : Signature.{u}} (D : Template.{u, w} L) {r : Nat},
    Set (Fin r → D.Carrier) → Prop

def ppDefinable : PPDefinableType.{u, w} :=
  fun {L} D {r} R => ∃ φ : PPFormula L r, ∀ t, ppFormulaSatisfies φ D t ↔ t ∈ R

def InterpretationPullbackType :=
  ∀ {L : Signature.{u}} {M : Signature.{v}} {D : Template.{u, w} L} {E : Template.{v, x} M}
    (I : InterpretationData D E) {r : Nat},
    Set (Fin r → E.Carrier) → Set (Fin (r * I.dimension) → D.Carrier)

def interpretationPullback : InterpretationPullbackType.{u, v, w, x} :=
  fun {_L} {_M} {_D} {_E} I {r} R =>
    { t | ∃ h : ∀ i : Fin r, (fun j => t (finProdFinEquiv (i, j))) ∈ I.domain,
      (fun i => I.map ⟨fun j => t (finProdFinEquiv (i, j)), h i⟩) ∈ R }

def InterpretationKernelType :=
  ∀ {L : Signature.{u}} {M : Signature.{v}} {D : Template.{u, w} L} {E : Template.{v, x} M}
    (I : InterpretationData D E), Set (Fin (2 * I.dimension) → D.Carrier)

def interpretationKernel : InterpretationKernelType.{u, v, w, x} :=
  fun I =>
    { t | ∃ h : ∀ i : Fin 2, (fun j => t (finProdFinEquiv (i, j))) ∈ I.domain,
      I.map ⟨fun j => t (finProdFinEquiv (0, j)), h 0⟩ =
        I.map ⟨fun j => t (finProdFinEquiv (1, j)), h 1⟩ }

def PPInterpretationType :=
  ∀ {L : Signature.{u}} {M : Signature.{v}},
    Template.{u, w} L → Template.{v, x} M → Type (max w x)

def ppInterpretation : PPInterpretationType.{u, v, w, x} :=
  fun {_L} {M} D E => { I : InterpretationData D E //
    ppDefinable D I.domain ∧ Function.Surjective I.map ∧
    ppDefinable D (interpretationKernel I) ∧
    ∀ s : M.Symbol, ppDefinable D (interpretationPullback I (E.Rel s)) }

end Specs
end TopicsUA.CSP
