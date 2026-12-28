import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Posets
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.HLevel
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.SatisfactionFormula

universe w
namespace JointFoundations.FND02.Core.Forcing

/-- The program family with the uniform correctness property of internalCodes. -/
abbrev SyntaxPrograms :=
  { C : Truth.Programs // ∀ {A : Type w} [Nonempty A] (e : A → A → Prop),
    modelsZF e → ∀ o, Omega.leastInductive e o →
      ∃ D : Codes.Machine e o, D.Laws ∧ D.represents C ∧ D.codeSets }

variable {M : Type w} (E : M → M → Prop)

/-- The graph of membership restricted to the domain X. -/
def membershipGraph (X G : M) : Prop :=
  ∀ z, E z G ↔ ∃ x y, E x X ∧ E y X ∧ E x y ∧ kuratowski E x y z

/-- Mastery for a given N. The intersection is taken in the ground. -/
def master (P R N q : M) : Prop :=
  E q P ∧ ∀ D, E D N → dense E P R D → isOpen E P R D →
    ∃ I, (∀ x, E x I ↔ E x D ∧ E x N) ∧ predenseBelow E P R I q

variable [Nonempty M] (C : SyntaxPrograms.{w})

/-- A countable elementary submodel of the membership structure on Hθ.
The forcing is presented by its carrier P and order graph R. -/
def properModel (P R θ N : M) : Prop :=
  E P N ∧ E R N ∧ atMostCountable E N ∧
    ∃ H F G, satisfies E (hLevel (0 : Fin 2) 1) ![θ,H] ∧
      membershipGraph E N F ∧ membershipGraph E H G ∧
      satisfies E (Truth.elementary C.val (0 : Fin 4) 1 2 3) ![N,F,H,G]

/-- Properness as a property of a given forcing, with an ordinal threshold. -/
def proper (P R : M) : Prop :=
  ∃ bound, satisfies E (ordinal (0 : Fin 1)) ![bound] ∧
    ∀ θ, E bound θ → satisfies E (regularCardinal (0 : Fin 1)) ![θ] →
      ∀ N, properModel E C P R θ N →
        ∀ p, E p P → E p N → ∃ q, master E P R N q ∧ stronger E R q p

end JointFoundations.FND02.Core.Forcing

open JointFoundations.FND02.Core.Forcing
namespace Specs.JointFoundations.FND02.Forcing

def master_type := ∀ {M : Type w}, (M → M → Prop) → M → M → M → M → Prop
def master_value : master_type.{w} := @master

def properModel_type := ∀ {M : Type w}, (M → M → Prop) → [Nonempty M] →
  SyntaxPrograms.{w} → M → M → M → M → Prop
def properModel_value : properModel_type.{w} := @properModel

def proper_type := ∀ {M : Type w}, (M → M → Prop) → [Nonempty M] →
  SyntaxPrograms.{w} → M → M → Prop
def proper_value : proper_type.{w} := @proper

end Specs.JointFoundations.FND02.Forcing
