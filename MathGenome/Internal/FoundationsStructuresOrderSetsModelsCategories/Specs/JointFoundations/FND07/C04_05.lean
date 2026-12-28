import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.C04_04
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.StoneRecovery

universe w
open JointFoundations.FND02.Core JointFoundations.FND02.Core.Omega
open JointFoundations.FND07.Core JointFoundations.FND07.Topology JointFoundations.FND07.Stone
namespace JointFoundations.Duality
variable {M : Type w} (E : M → M → Prop)

/-- The internal inverse image operation on a family D of subsets of the target. -/
def pull (X f D p : M) : Prop :=
  graphOn E p D ∧ ∀ V U, graphValue E p V U ↔ E V D ∧ preimage E X f V U

def specObj (B z o m S h D T : M) : Prop :=
  spectrum E B z o m S ∧ hats E B S h ∧ isRange E h D ∧ isBasis E S T D

def recovery : Prop :=
  ∀ X T, stoneSpace E X T →
  ∃ B z m j n S h D R e g, clopenAlgebra E X T B z m j n ∧
    specObj E B z X m S h D R ∧ evaluation E X B e ∧
    isContinuous E X T S R e ∧ isContinuous E S R X T g ∧
    ∀ F x, graphValue E g F x ↔ graphValue E e x F

/-- The last clause is the representation square on each element. -/
def spectrumAction : Prop :=
  ∀ B z o m j n C l t i s c f, isBooleanAlgebra E B z o m j n →
  isBooleanAlgebra E C l t i s c → booleanMap E B z o m j n C l t i s c f →
  ∀ S h D T P k A R, specObj E B z o m S h D T → specObj E C l t i P k A R →
  ∃ p, pull E B f P p ∧ isContinuous E P R S T p ∧
    ∀ a b U V, graphValue E f a b → graphValue E h a U → graphValue E k b V →
      preimage E P p U V

/-- The last clause computes the second pullback on all evaluation points. -/
def clopenAction : Prop :=
  ∀ X T Y R u, isContinuous E X T Y R u →
  ∀ B z m j n C l i s c, clopenAlgebra E X T B z m j n → clopenAlgebra E Y R C l i s c →
  ∃ p, pull E X u C p ∧ booleanMap E C l Y i s c B z X m j n p ∧
    ∀ e d S q, evaluation E X B e → evaluation E Y C d → spectrum E B z X m S →
    pull E C p S q → ∀ x y F G, graphValue E u x y → graphValue E e x F →
      graphValue E d y G → graphValue E q F G

/-- Identity and composition in both categories are tested on internal graphs.
The intermediate family A must contain the inverse images of members of D. -/
def laws : Prop :=
  (∀ X f D p q, pull E X f D p → pull E X f D q → p = q) ∧
  (∀ X f D p, familyOn E X D → (∀ x y, graphValue E f x y ↔ E x X ∧ x = y) →
    pull E X f D p → ∀ U V, graphValue E p U V ↔ E U D ∧ U = V) ∧
  (∀ X Y f g h A D p q r, (∀ x y, graphValue E f x y → E y Y) →
    isComposite E f g h → pull E X f A p → pull E Y g D q →
    (∀ V U, graphValue E q V U → E U A) → pull E X h D r → isComposite E q p r)

def representation : Prop :=
  ∀ B z o m j n, isBooleanAlgebra E B z o m j n →
  ∃ S h D T C e i s c, specObj E B z o m S h D T ∧ stoneSpace E S T ∧
    clopenAlgebra E S T C e i s c ∧ booleanMap E B z o m j n C e S i s c h ∧
    (∀ a b U, E a B → E b B → graphValue E h a U → graphValue E h b U → a = b) ∧
    (∀ U, E U C → ∃ a, E a B ∧ graphValue E h a U) ∧
    ∃ k, booleanMap E C e S i s c B z o m j n k ∧
      ∀ U a, graphValue E k U a ↔ graphValue E h a U

/-- Contravariant equivalence in components, with the two natural isomorphisms. -/
def duality : Prop :=
  representation E ∧ recovery E ∧ spectrumAction E ∧ clopenAction E ∧ laws E

end JointFoundations.Duality
open JointFoundations.Duality
namespace Specs.JointFoundations.FND07

def stoneDuality_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
    recovery E ∧ spectrumAction E ∧ clopenAction E ∧ laws E ∧
    (booleanPrimeIdealPrinciple E → duality E)

end Specs.JointFoundations.FND07
