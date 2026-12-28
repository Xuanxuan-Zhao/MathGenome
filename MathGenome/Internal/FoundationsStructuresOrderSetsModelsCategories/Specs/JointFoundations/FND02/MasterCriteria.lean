import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Proper
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.PredenseCriterion

universe w u
namespace JointFoundations.FND02.Core.Forcing
variable {M : Type w} (E : M → M → Prop)

def openTest (P R D : M) := dense E P R D ∧ isOpen E P R D
def maximalTest (P R A : M) := antichain E P R A ∧ predense E P R A

def testsIn (N : M) (T : M → Prop) (B : M → Prop) :=
  ∀ D, E D N → T D → ∃ I, (∀ x, E x I ↔ E x D ∧ E x N) ∧ B I

variable [Nonempty M]
def forcedHit (C : Atomic.Codes) (L : Names.Codes) (P R o q I : M) :=
  ∃ d g, Names.check E L o I d ∧ Names.generic E L o P g ∧ meetForcing E C P R d g q

def conclusions (K : SyntaxPrograms.{w}) (P R o N q : M) :=
  (∀ A, E A N → atMostCountable E A → Omega.incl E A N) ∧
  (master E P R N q ↔ testsIn E N (maximalTest E P R) (fun I => predenseBelow E P R I q)) ∧
  (∀ C L, criterion E C L →
    ∀ T, T = openTest E P R ∨ T = maximalTest E P R →
      (master E P R N q ↔ testsIn E N T (forcedHit E C L P R o q))) ∧
  (ccc E P R → master E P R N q) ∧ (ccc E P R → proper E K P R)

end JointFoundations.FND02.Core.Forcing

open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Forcing JointFoundations.FND02.Core.Names
namespace Specs.JointFoundations.FND02

def masterCriteria_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
    satisfies E choiceAx default → ∀ (K : SyntaxPrograms.{w}) P R o, isForcing E P R o →
    (ccc E P R → proper E K P R) ∧
    ∀ ω θ N q, Omega.leastInductive E ω → E ω θ →
      satisfies E (regularCardinal (0 : Fin 1)) ![θ] →
      properModel E K P R θ N → E q P → conclusions E K P R o N q

local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
def genericMaster_type : Prop :=
  ∃ (C : Atomic.Codes) (L : Names.Codes), criterion (A := ZFSet.{u}) Vmem C L ∧
    ∀ (W : ZFSet.{u}) [Nonempty ↥W], transSet Vmem W →
      let E := inner Vmem W
      modelsZF E → satisfies E choiceAx default →
      criterion E C L ∧
      ∀ (K : SyntaxPrograms.{u+1}) P R o ω θ N q, isForcing E P R o →
        Omega.leastInductive E ω → E ω θ →
        satisfies E (regularCardinal (0 : Fin 1)) ![θ] →
        properModel E K P R θ N → master E P R N q →
        ∀ G, isGeneric Vmem W P.val R.val G → q.val ∈ G →
          ∀ D, E D N → openTest E P R D ∨ maximalTest E P R D →
            ∃ x ∈ G, x ∈ D.val ∧ x ∈ N.val
end Specs.JointFoundations.FND02

namespace JointFoundations.FND02.Core.Forcing
variable {M : Type w} (E : M → M → Prop) [Nonempty M]
def preorderConclusions (K : SyntaxPrograms.{w}) (P R o N q : M) :=
  (∀ A, E A N → atMostCountable E A → Omega.incl E A N) ∧
  (master E P R N q ↔ testsIn E N (maximalTest E P R) (fun I => predenseBelow E P R I q)) ∧
  (∀ C L, preorderCriterion E C L →
    ∀ T, T = openTest E P R ∨ T = maximalTest E P R →
      (master E P R N q ↔ testsIn E N T (forcedHit E C L P R o q))) ∧
  (ccc E P R → master E P R N q) ∧ (ccc E P R → proper E K P R)

end JointFoundations.FND02.Core.Forcing

open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Forcing JointFoundations.FND02.Core.Names
namespace Specs.JointFoundations.FND02

def masterPreorderCriteria_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
    satisfies E choiceAx default → ∀ (K : SyntaxPrograms.{w}) P R o, (isPreorder E P R ∧ greatest E P R o) →
    (ccc E P R → proper E K P R) ∧
    ∀ ω θ N q, Omega.leastInductive E ω → E ω θ →
      satisfies E (regularCardinal (0 : Fin 1)) ![θ] →
      properModel E K P R θ N → E q P → preorderConclusions E K P R o N q

local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
def genericMasterPreorder_type : Prop :=
  ∃ (C : Atomic.Codes) (L : Names.Codes), preorderCriterion (A := ZFSet.{u}) Vmem C L ∧
    ∀ (W : ZFSet.{u}) [Nonempty ↥W], transSet Vmem W →
      let E := inner Vmem W
      modelsZF E → satisfies E choiceAx default →
      preorderCriterion E C L ∧
      ∀ (K : SyntaxPrograms.{u+1}) P R o ω θ N q, (isPreorder E P R ∧ greatest E P R o) →
        Omega.leastInductive E ω → E ω θ →
        satisfies E (regularCardinal (0 : Fin 1)) ![θ] →
        properModel E K P R θ N → master E P R N q →
        ∀ G, isGeneric Vmem W P.val R.val G → q.val ∈ G →
          ∀ D, E D N → openTest E P R D ∨ maximalTest E P R D →
            ∃ x ∈ G, x ∈ D.val ∧ x ∈ N.val
end Specs.JointFoundations.FND02
