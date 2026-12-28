import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C06_05
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C06_06
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.SmallGround

universe w
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Forcing JointFoundations.FND02.Core.Names

namespace Specs.JointFoundations.FND02.CHFragments

variable {A : Type w} (E : A → A → Prop)

/-- The positive sign uses the collapse, the negative sign adds ω₂ columns. -/
def forcingData (positive : Bool) (P R top : A) : Prop :=
  if positive then
    ∃ a b s l, Omega.leastInductive E a ∧ isSuccessorCardinal E a b ∧
      CollapseCH.construction E a b s l P R top
  else
    ∃ θ o b X B, Cohen.second E θ ∧ Core.Cohen.data E θ o top b X B P R

def groundFor (T : Finset L.Sentence) (U : A) : Prop :=
  ¬ Omega.voidSet E U ∧ Core.transSet E U ∧ atMostCountable E U ∧
    ∀ σ ∈ T, Core.inside E {x | E x U} σ default

def outcome [Nonempty A] (Φ : Finset L.Sentence) (positive : Bool) (U : A) : Prop :=
  ∃ (P R top : Elem E U) (G W : A) (N : Names.Codes),
    forcingData (inner E U) positive P R top ∧ isForcing E P.val R.val top.val ∧
    isGeneric E U P.val R.val G ∧ laws E N ∧
    (∀ y, E y W ↔ ∃ x, E x U ∧ name E N P.val x ∧ val E N G x y) ∧
    Core.transSet E W ∧ setIncl E U W ∧ E G W ∧
    (∀ σ ∈ Φ, Core.inside E {x | E x W} σ default) ∧
    Core.inside E {x | E x W} (if positive then CH else CH.not) default

/-- Both ground and generic are elements of the ambient copy. The standard
finite support is chosen before this copy, with no external well-foundedness. -/
def fragments_type : Prop :=
  ∀ Φ : Finset L.Sentence, (Φ : L.Theory) ⊆ ZFC → ∀ positive : Bool,
  ∃ T : Finset L.Sentence, (T : L.Theory) ⊆ ZFC ∧
    ∀ {A : Type w} [Nonempty A] (E : A → A → Prop),
      (∀ σ ∈ ZFC, satisfies E σ default) →
      (∃ U, groundFor E T U) ∧
      ∀ U, groundFor E T U → outcome E Φ positive U

end Specs.JointFoundations.FND02.CHFragments
