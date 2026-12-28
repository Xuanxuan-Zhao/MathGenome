import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Iterations
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.OrdinalDecisions
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C03_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.SuccessorCardinal

universe w
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Forcing JointFoundations.FND02.Core.Names
open JointFoundations.FND02.Core.Iterations

namespace JointFoundations.FND02.Core.MADensity
variable {A : Type w} [Nonempty A] (E : A → A → Prop)
  (N : Names.Codes) (C : Atomic.Codes)

def coded (F Q T l : A) :=
  ∀ i P R B q t o, stage E F i P R B → graphValue E Q i q → graphValue E T i t →
    isRestriction E T i o →
    (∃ z, Omega.voidSet E z ∧ check E N o z t) ∧
    (∀ y x, E y l → check E N o y x → E x B) ∧
    ∀ b, check E N o l b → ∀ x p, isName E P x → E p P →
      Atomic.test E C.member P R x q p → Atomic.test E C.member P R x b p

def literal (T l i x : A) :=
  ∃ o y, isRestriction E T i o ∧ E y l ∧ check E N o y x

def resolved (T l p : A) :=
  ∀ i x, graphValue E p i x → literal E N T l i x

def bad (T l p i : A) :=
  ∃ x, graphValue E p i x ∧ ¬ literal E N T l i x

/-- Every nonliteral condition has a greatest unresolved index and a refinement
fixing it, with the tail unchanged and all remaining problems strictly lower. -/
def step (T l P R p : A) :=
  ∃ i q, bad E N T l p i ∧ (∀ j, bad E N T l p j → E j i ∨ j = i) ∧
    E q P ∧ stronger E R q p ∧ (∀ j, E i j → ∀ x, graphValue E q j x ↔ graphValue E p j x) ∧
    ∀ j, bad E N T l q j → E j i
end JointFoundations.FND02.Core.MADensity

namespace Specs.JointFoundations.FND02.MADensity
open JointFoundations.FND02.Core.MADensity

/-- The bound is stated for every cardinal dominating both α and ω₁,
in particular their cardinal maximum. -/
def density_type : Prop :=
  ∀ {A : Type w} [Nonempty A] (E : A → A → Prop), modelsZF E → satisfies E choiceAx default →
    ∀ C, (∀ P R, isPreorder E P R → Core.Mixing.valid E C P R) →
    ∀ N, laws E N →
    ∀ a Q S T F w₀ l, isOrdSet E a → Core.Iterations.inputs E a Q S T →
    System E C false a Q S T F → factors E C F Q S T →
    Omega.leastInductive E w₀ → isSuccessorCardinal E w₀ l → coded E N C F Q T l →
    ∀ α P R B, stage E F α P R B →
    (∀ p, E p P → ¬ resolved E N T l p → step E N T l P R p) ∧
    ∃ D, (∀ p, E p D ↔ E p P ∧ resolved E N T l p) ∧ dense E P R D ∧
      ∀ k, isInitial E k → injectsInto E α k → injectsInto E l k → injectsInto E D k

def local_type := Reduction.local_type.{w}
end Specs.JointFoundations.FND02.MADensity
