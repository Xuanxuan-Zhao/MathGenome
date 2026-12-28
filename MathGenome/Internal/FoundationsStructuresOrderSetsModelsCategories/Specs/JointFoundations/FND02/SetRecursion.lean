import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Omega

universe w
namespace JointFoundations.FND02.Core.Recursion
open Omega
variable {M : Type w} (E : M → M → Prop)

-- R is read on A × A, with the predecessor in the first coordinate.
def minimalProperty (A R : M) :=
  ∀ b, incl E b A → (∃ x, E x b) →
    ∃ x, E x b ∧ ∀ y, E y b → ¬ graphValue E R y x

def predecessors (A R x b : M) :=
  ∀ y, E y b ↔ E y A ∧ graphValue E R y x

def closedDomain (A R d : M) :=
  incl E d A ∧ ∀ x, E x d → ∀ y, E y A → graphValue E R y x → E y d

def cone (A R x d : M) :=
  closedDomain E A R d ∧ E x d ∧ ∀ b, closedDomain E A R b → E x b → incl E d b

abbrev Rule (k : ℕ) := Form (Option (Option (Option (Fin k))))
variable [Nonempty M] {k : ℕ} (p : Rule k) (v : Fin k → M)

def ruleValue (x g y : M) :=
  satisfies E p (fun i => i.elim y (fun j => j.elim g (fun l => l.elim x v)))

def totalRule (A R : M) :=
  ∀ x, E x A → ∀ b, predecessors E A R x b →
    ∀ g, graphOn E g b → ∃! y, ruleValue E p v x g y

def solution (A R d f : M) :=
  closedDomain E A R d ∧ graphOn E f d ∧
    ∀ x, E x d → ∃ b, predecessors E A R x b ∧ ∃ g, isRestriction E f b g ∧
      ∃ y, graphValue E f x y ∧ ruleValue E p v x g y

def coneSolution (A R x f : M) :=
  ∃ d, cone E A R x d ∧ solution E p v A R d f

end JointFoundations.FND02.Core.Recursion

open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Omega JointFoundations.FND02.Core.Recursion
namespace Specs.JointFoundations.FND02

def solutionAgreement_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  modelsZF E → ∀ {k} (p : Rule k) (v : Fin k → M) (A R : M),
  minimalProperty E A R → totalRule E p v A R →
  ∀ d f e g, solution E p v A R d f → solution E p v A R e g →
  ∀ x, E x d → E x e → ∀ y, graphValue E f x y → graphValue E g x y

-- A cycle's vertex set would be a nonempty subset with an incoming edge at every vertex.
def noCycles_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop) (A R : M),
  minimalProperty E A R → ∀ b, incl E b A → (∀ x, E x b → ∃ y, E y b ∧ graphValue E R y x) →
  voidSet E b

def glueCones_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  modelsZF E → ∀ {k} (p : Rule k) (v : Fin k → M) (A R : M),
  minimalProperty E A R → totalRule E p v A R →
  ∀ b, incl E b A → (∀ x, E x b → ∃ f, coneSolution E p v A R x f) →
  ∃ S F d, (∀ f, E f S ↔ ∃ x, E x b ∧ coneSolution E p v A R x f) ∧
    (∀ z, E z F ↔ ∃ f, E f S ∧ E z f) ∧ solution E p v A R d F

def setRecursion_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  modelsZF E → ∀ {k} (p : Rule k) (v : Fin k → M) (A R : M),
  minimalProperty E A R → totalRule E p v A R →
  (∀ x, E x A → ∃! f, coneSolution E p v A R x f) ∧
  ∃! F, solution E p v A R A F

end Specs.JointFoundations.FND02
