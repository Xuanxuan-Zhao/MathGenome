import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.LiftMaster

universe w
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Forcing JointFoundations.FND02.Core.Names
namespace Specs.JointFoundations.FND02.LabelledSliceName
open SmallNames

variable {A : Type w} (E : A → A → Prop)

def doubletonName (t a b d : A) : Prop :=
  ∀ z, E z d ↔ kuratowski E a t z ∨ kuratowski E b t z

def pairName (t a b d : A) : Prop :=
  ∃ s u, doubletonName E t a a s ∧ doubletonName E t a b u ∧ doubletonName E t s u d

variable [Nonempty A]

def labelledRelation (L : Names.Codes) (t i W d : A) : Prop :=
  ∀ z, E z d ↔ ∃ x w y c h, E x W ∧ isRestriction E x i w ∧ graphValue E x i y ∧
    check E L t x c ∧ pairName E t c y h ∧ kuratowski E h w z

/-- Only uniqueness at the selected coordinate is needed from functionality. -/
def labelledSliceName_type : Prop :=
  ∀ {B : Type w} [Nonempty B] (e : B → B → Prop) (C : Atomic.Codes) (L : Names.Codes)
    (K : SyntaxPrograms.{w}) (P R o k θ N i W : B),
    modelsZF e → satisfies e choiceAx default → WellFounded e → Decisions.result e C L →
    isPreorder e P R → greatest e P R o →
    satisfies e (regularUncountable 0) ![k] → satisfies e (regularUncountable 0) ![θ] →
    (∃ H, satisfies e (hLevel 0 1) ![k,H] ∧ satisfies e (memHLevel 0 1) ![H,θ]) →
    properModel e K P R θ N → satisfies e (memHLevel 0 1) ![P,k] →
    e i N → e W N → satisfies e (memHLevel 0 1) ![W,k] →
    (∀ x, e x W → ∃ w y, isRestriction e x i w ∧ e w P ∧ graphValue e x i y ∧
      (∀ y', graphValue e x i y' → y' = y) ∧ smallName e P k y) →
    ∃ t d, greatest e P R t ∧ e t N ∧ e d N ∧ smallName e P k d ∧ labelledRelation e L t i W d

end Specs.JointFoundations.FND02.LabelledSliceName
