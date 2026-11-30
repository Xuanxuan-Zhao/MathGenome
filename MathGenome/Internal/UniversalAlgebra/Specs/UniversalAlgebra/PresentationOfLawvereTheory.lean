import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.PresentedLawvereTheory
import Mathlib.CategoryTheory.Iso

universe u

namespace UniversalAlgebra.PresentationOfLawvereTheorySpec

open CategoryTheory
open ContextualTermQuotientSpec (Equation congruenceValue)
open Specs.UniversalAlgebra.LawvereTheory (tupleEquiv category)

def SignatureType := LawvereTheory.{u} → Signature.{u}

def signatureValue : SignatureType.{u} :=
  fun L => ⟨Σ n : Nat, L.Hom n 1, Sigma.fst⟩

def NamedTermType :=
  ∀ (L : LawvereTheory.{u}) {n : Nat}, L.Hom n 1 → Term (signatureValue L) (Fin n)

def namedTermValue : NamedTermType.{u} :=
  fun _ {_} s => Term.app ⟨_, s⟩ Term.var

def ProjectionEquationType :=
  ∀ (L : LawvereTheory.{u}) {n : Nat}, Fin n → Equation (signatureValue L)

def projectionEquationValue : ProjectionEquationType.{u} :=
  fun L {n} i => ⟨n, namedTermValue L (L.π i), Term.var i⟩

def CompositionEquationType :=
  ∀ (L : LawvereTheory.{u}) {n m : Nat},
    L.Hom m 1 → (Fin m → L.Hom n 1) → Equation (signatureValue L)

noncomputable def compositionEquationValue : CompositionEquationType.{u} :=
  fun L {n m} s r =>
    ⟨n, Term.app ⟨m, s⟩ (fun i => namedTermValue L (r i)),
      namedTermValue L (L.comp ((tupleEquiv L n m).symm r) s)⟩

def EquationsType := ∀ L : LawvereTheory.{u}, Set (Equation (signatureValue L))

noncomputable def equationsValue : EquationsType.{u} :=
  fun L => {e |
    (∃ (n : Nat) (i : Fin n), e = projectionEquationValue L i) ∨
    (∃ (n m : Nat) (s : L.Hom m 1) (r : Fin m → L.Hom n 1),
      e = compositionEquationValue L s r)}

def EvalType :=
  ∀ (L : LawvereTheory.{u}) {n : Nat}, Term (signatureValue L) (Fin n) → L.Hom n 1

noncomputable def evalValue : EvalType.{u} :=
  fun L {n} t =>
    let M : Algebra (signatureValue L) (L.Hom n 1) :=
      ⟨fun ⟨m, s⟩ r => L.comp ((tupleEquiv L n m).symm r) s⟩
    TermSyntaxSpec.evalValue M L.π t

def NormalForm : Prop :=
  ∀ (L : LawvereTheory.{u}) (n : Nat) (t : Term (signatureValue L) (Fin n)),
    congruenceValue (signatureValue L) (equationsValue L) (Fin n)
      t (namedTermValue L (evalValue L t))

def EvalEqIff : Prop :=
  ∀ (L : LawvereTheory.{u}) (n : Nat) (p q : Term (signatureValue L) (Fin n)),
    evalValue L p = evalValue L q ↔
      congruenceValue (signatureValue L) (equationsValue L) (Fin n) p q

/-- The isomorphism of theories sends each tuple of terms to the tuple of evaluated operations. -/
def Presents : Prop :=
  letI : Category.{u} LawvereTheory.{u} := category
  ∀ L : LawvereTheory.{u},
    ∃ (P : LawvereTheory.{u})
      (h : PresentedLawvereTheorySpec.IsPresentation (signatureValue L) (equationsValue L) P)
      (e : P ≅ L),
      ∀ (n m : Nat) (p : Fin m → Term (signatureValue L) (Fin n)),
        e.hom.map (cast (congrFun (congrFun h.1 n) m).symm
          (PresentedLawvereTheorySpec.ofTerms (E := equationsValue L) p)) =
        (tupleEquiv L n m).symm (fun i => evalValue L (p i))

end UniversalAlgebra.PresentationOfLawvereTheorySpec
