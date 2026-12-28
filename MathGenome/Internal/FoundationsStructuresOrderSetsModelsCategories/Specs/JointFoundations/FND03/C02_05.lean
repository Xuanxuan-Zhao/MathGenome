import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Craig
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Robinson

open FirstOrder FirstOrder.Language
universe u v w a b c d e f
namespace JointFoundations.FND03.Beth

/-- At arity n the right summand is a singleton, and at every other arity it is empty. -/
def extend (L : Language.{u,v}) (n : ℕ) : Language.{u,v} where
  Functions := L.Functions
  Relations k := L.Relations k ⊕ PLift (n = k)

def incl (L : Language.{u,v}) (n : ℕ) : L →ᴸ extend L n :=
  ⟨fun _ => id, fun _ => Sum.inl⟩

variable {L : Language.{u,v}} {n : ℕ}

@[instance_reducible] def base {M : Type w} (s : (extend L n).Structure M) : L.Structure M :=
  letI := s
  (incl L n).reduct M

def holds {M : Type w} (s : (extend L n).Structure M) (x : Fin n → M) : Prop :=
  s.RelMap (.inr ⟨rfl⟩) x

def models {M : Type w} (s : (extend L n).Structure M) (T : (extend L n).Theory) : Prop :=
  letI := s
  M ⊨ T

def UniqueExpansion (T : (extend L n).Theory) : Prop :=
  ∀ (M : Type w) [Nonempty M] (s t : (extend L n).Structure M),
    base s = base t → models s T → models t T → s = t

def DefinableBy (T : (extend L n).Theory) (φ : L.Formula (Fin n)) : Prop :=
  ∀ (M : Type w) [Nonempty M] (s : (extend L n).Structure M), models s T →
    ∀ x : Fin n → M, holds s x ↔ (letI := base s; φ.Realize x)

end JointFoundations.FND03.Beth
open JointFoundations.FND03.Beth
namespace Specs.JointFoundations.FND03

def jointConsistency_type : Prop := robinson_type.{u,v,a,b,c,d,e,f}
def interpolation_type : Prop := craig_type.{u,v}

def bethForward_type : Prop :=
  ∀ {L : Language.{u,v}} {n : ℕ} (T : (extend L n).Theory),
    UniqueExpansion.{u,v,max u v} T →
    ∃ φ : L.Formula (Fin n), DefinableBy.{u,v,w} T φ

def bethReverse_type : Prop :=
  ∀ {L : Language.{u,v}} {n : ℕ} (T : (extend L n).Theory),
    (∃ φ : L.Formula (Fin n), DefinableBy.{u,v,w} T φ) → UniqueExpansion.{u,v,w} T

end Specs.JointFoundations.FND03
