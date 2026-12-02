import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.PrimitivePositive

namespace TopicsUA.CSP

universe u v w x

/-- Relation atoms test the evaluated tuple in the template. Equality atoms compare the
values of the two slots. -/
def PPAtom.Holds {L : Signature.{u}} {n : Nat} (atom : PPAtom L n)
    (D : Template.{u, w} L) (a : Fin n → D.Carrier) : Prop :=
  match atom with
  | .relation c => a ∘ c.2 ∈ D.Rel c.1
  | .equal i j => a i = a j

/-- A free tuple satisfies the formula if it extends to an assignment satisfying every
conjunct. For an empty list there are no conjuncts to check. -/
def PPFormula.Satisfies {L : Signature.{u}} {r : Nat} (φ : PPFormula L r)
    (D : Template.{u, w} L) (t : Fin r → D.Carrier) : Prop :=
  ∃ a : Fin (r + φ.numExists) → D.Carrier,
    a ∘ Fin.castAdd φ.numExists = t ∧ ∀ atom ∈ φ.atoms, atom.Holds D a

/-- A formula defines a relation when its satisfying tuples are exactly the tuples in
that relation. -/
def PPDefinable {L : Signature.{u}} (D : Template.{u, w} L) {r : Nat}
    (R : Set (Fin r → D.Carrier)) : Prop :=
  ∃ φ : PPFormula L r, ∀ t, φ.Satisfies D t ↔ t ∈ R

namespace InterpretationData

variable {L : Signature.{u}} {M : Signature.{v}} {D : Template.{u, w} L}
  {E : Template.{v, x} M} (I : InterpretationData D E)

/-- Split a flat tuple into ordered blocks. Require each block to lie in the representing
domain, then test the tuple of images in `R`. -/
def pullback {r : Nat} (R : Set (Fin r → E.Carrier)) :
    Set (Fin (r * I.dimension) → D.Carrier) :=
  { t | ∃ h : ∀ i : Fin r, (fun j => t (finProdFinEquiv (i, j))) ∈ I.domain,
      (fun i => I.map ⟨fun j => t (finProdFinEquiv (i, j)), h i⟩) ∈ R }

/-- The flattened pairs of representatives with equal images. -/
def kernel : Set (Fin (2 * I.dimension) → D.Carrier) :=
  I.pullback { t : Fin 2 → E.Carrier | t 0 = t 1 }

end InterpretationData

/-- A primitive-positive interpretation of `E` in `D` consists of a representing domain
and a surjection onto `E`, with pp definitions for the domain, its kernel pair, and the
pullback of every basic relation of `E`. -/
abbrev PPInterpretation {L : Signature.{u}} {M : Signature.{v}}
    (D : Template.{u, w} L) (E : Template.{v, x} M) :=
  { I : InterpretationData D E //
    PPDefinable D I.domain ∧ Function.Surjective I.map ∧ PPDefinable D I.kernel ∧
    ∀ s : M.Symbol, PPDefinable D (I.pullback (E.Rel s)) }

end TopicsUA.CSP
