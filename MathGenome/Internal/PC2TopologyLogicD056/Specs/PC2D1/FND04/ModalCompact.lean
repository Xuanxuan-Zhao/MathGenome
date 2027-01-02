import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.ModalFO
import Mathlib.ModelTheory.Satisfiability

namespace PC2D1.FND04.ModalCompact
open FirstOrder FirstOrder.Language ModalFO
universe u v w

def PointSat (L : Language.{u,v}) (Γ : Set (L.Formula Unit)) : Prop :=
  ∃ (X : Type w) (_ : Nonempty X) (_I : L.Structure X) (x : X),
    ∀ φ ∈ Γ, φ.Realize (fun _ => x)

def Entails (L : Language.{u,v}) (Γ : Set (L.Formula Unit)) (ψ : L.Formula Unit) : Prop :=
  ∀ (X : Type w) [Nonempty X] [_I : L.Structure X] (x : X),
    (∀ φ ∈ Γ, φ.Realize (fun _ => x)) → ψ.Realize (fun _ => x)

namespace Expected

def namedSat : Prop :=
  ∀ (L : Language.{u,v}) (Γ : Set (L.Formula Unit)),
    PointSat.{u,v,max u v w} L Γ ↔
      Theory.IsSatisfiable (Formula.equivSentence '' Γ)

def compact : Prop :=
  ∀ (L : Language.{u,v}) (Γ : Set (L.Formula Unit)),
    PointSat.{u,v,max u v w} L Γ ↔
      ∀ Δ : Finset (L.Formula Unit), ↑Δ ⊆ Γ → PointSat.{u,v,max u v w} L ↑Δ

def finiteConjunction : Prop :=
  ∀ (L : Language.{u,v}) (Γ : Set (L.Formula Unit)) (ψ : L.Formula Unit),
    Entails.{u,v,max u v w} L Γ ψ ↔
      ∃ Δ : Finset (L.Formula Unit), ↑Δ ⊆ Γ ∧
        Entails.{u,v,max u v w} L {Formula.iInf (fun φ : Δ => φ.val)} ψ

def reduct : Prop :=
  ∀ (S T : Set Modal.Atom) (h : S ⊆ T) (X : Type w) [_I : (lang T).Structure X]
    (x : X) (φ : (lang S).Formula Unit),
    letI := (inclusion h).reduct X
    (((inclusion h).onFormula φ).Realize (fun _ => x) ↔ φ.Realize (fun _ => x))

def changeLanguage : Prop :=
  ∀ (S T : Set Modal.Atom) (h : S ⊆ T) (Γ : Set ((lang S).Formula Unit)),
    PointSat.{0,0,w} (lang T) ((inclusion h).onFormula '' Γ) ↔
    PointSat.{0,0,w} (lang S) Γ

end Expected
end PC2D1.FND04.ModalCompact
