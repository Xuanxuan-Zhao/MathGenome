import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.InternalPrime
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.SetTopology

universe w
open JointFoundations.FND02.Core JointFoundations.FND02.Core.Omega
open JointFoundations.FND07.Core JointFoundations.FND07.Topology
namespace JointFoundations.FND07.Points
variable {M : Type w} (E : M → M → Prop)

def ordered (X R : M) : Prop :=
  (∀ p, E p R → ∃ x, E x X ∧ ∃ y, E y X ∧ kuratowski E x y p) ∧
  (∀ x, E x X → graphValue E R x x) ∧
  (∀ x y, E x X → E y X → graphValue E R x y → graphValue E R y x → x = y) ∧
  ∀ x y z, E x X → E y X → E z X → graphValue E R x y → graphValue E R y z → graphValue E R x z

def cu (X T R U : M) : Prop :=
  isClopen E X T U ∧ ∀ x, E x U → ∀ y, E y X → graphValue E R x y → E y U

def separates (X T R : M) : Prop :=
  ∀ x, E x X → ∀ y, E y X → ¬ graphValue E R x y →
    ∃ U, cu E X T R U ∧ E x U ∧ ¬ E y U

def priestley (X T R : M) : Prop :=
  isCompact E X T ∧ ordered E X R ∧ separates E X T R

/-- Openness of the relative complement in the product by the rectangle basis test. -/
def closedOrder (X T R : M) : Prop :=
  ∀ x, E x X → ∀ y, E y X → ¬ graphValue E R x y →
    ∃ U, E U T ∧ E x U ∧ ∃ V, E V T ∧ E y V ∧
      ∀ u, E u U → ∀ v, E v V → ¬ graphValue E R u v

def pointSet (B b a m j X : M) : Prop :=
  ∀ F, E F X ↔ primeBoolFilter E B b a m j F

def hat (X x U : M) : Prop := ∀ F, E F U ↔ E F X ∧ E x F

def cylinders (B X S : M) : Prop :=
  ∀ U, E U S ↔ ∃ x, E x B ∧ (hat E X x U ∨ ∀ F, E F U ↔ E F X ∧ ¬ E x F)

/-- Generation by the universal property of the coarsest topology. -/
def leastTopology (X S T : M) : Prop :=
  isTopology E X T ∧ incl E S T ∧ ∀ W, isTopology E X W → incl E S W → incl E T W

def spectrum (B b a m j X R S T : M) : Prop :=
  pointSet E B b a m j X ∧ ordered E X R ∧
  (∀ F G, E F X → E G X → (graphValue E R F G ↔ incl E F G)) ∧
  cylinders E B X S ∧ leastTopology E X S T

def cup (U V W : M) : Prop := ∀ x, E x W ↔ E x U ∨ E x V

def upsetLattice (X T R A z i u : M) : Prop :=
  (∀ U, E U A ↔ cu E X T R U) ∧ voidSet E z ∧ boolDistribLattice E A z X i u ∧
  ∀ U V, E U A → E V A →
    (boolLE E i U V ↔ incl E U V) ∧
    (∀ W, boolBinaryValue E i U V W ↔ intersection E U V W) ∧
    (∀ W, boolBinaryValue E u U V W ↔ cup E U V W)

end JointFoundations.FND07.Points
open JointFoundations.FND07.Points
namespace Specs.JointFoundations.FND07.Points

def ordered_type := ∀ {M : Type w}, (M → M → Prop) → M → M → Prop
def ordered_value : ordered_type.{w} := @ordered
def cu_type := ∀ {M : Type w}, (M → M → Prop) → M → M → M → M → Prop
def cu_value : cu_type.{w} := @cu
def separates_type := ∀ {M : Type w}, (M → M → Prop) → M → M → M → Prop
def separates_value : separates_type.{w} := @separates
def priestley_type := ∀ {M : Type w}, (M → M → Prop) → M → M → M → Prop
def priestley_value : priestley_type.{w} := @priestley
def closedOrder_type := ∀ {M : Type w}, (M → M → Prop) → M → M → M → Prop
def closedOrder_value : closedOrder_type.{w} := @closedOrder
def pointSet_type := ∀ {M : Type w}, (M → M → Prop) → M → M → M → M → M → M → Prop
def pointSet_value : pointSet_type.{w} := @pointSet
def hat_type := ∀ {M : Type w}, (M → M → Prop) → M → M → M → Prop
def hat_value : hat_type.{w} := @hat
def cylinders_type := ∀ {M : Type w}, (M → M → Prop) → M → M → M → Prop
def cylinders_value : cylinders_type.{w} := @cylinders
def leastTopology_type := ∀ {M : Type w}, (M → M → Prop) → M → M → M → Prop
def leastTopology_value : leastTopology_type.{w} := @leastTopology
def spectrum_type := ∀ {M : Type w}, (M → M → Prop) → M → M → M → M → M → M → M → M → M → Prop
def spectrum_value : spectrum_type.{w} := @spectrum
def cup_type := ∀ {M : Type w}, (M → M → Prop) → M → M → M → Prop
def cup_value : cup_type.{w} := @cup
def upsetLattice_type := ∀ {M : Type w}, (M → M → Prop) → M → M → M → M → M → M → M → Prop
def upsetLattice_value : upsetLattice_type.{w} := @upsetLattice

def separation_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop) (X T R : M),
    isTopology E X T → ordered E X R → separates E X T R →
    isHausdorff E X T ∧ closedOrder E X T R

def formUpsets_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ X T R, isTopology E X T → ∃ A z i u, upsetLattice E X T R A z i u

def formSpectrum_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ B b a m j, boolDistribLattice E B b a m j → ∃ X R S T, spectrum E B b a m j X R S T

def characters_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ B b a m j, boolDistribLattice E B b a m j →
  ∀ X, pointSet E B b a m j X → ∀ D l h r s, twoChain E D l h r s →
  ∃ C g, (∀ f, E f C ↔ boundedLatticeMap E B b a m j D l h r s f) ∧ graphOn E g X ∧
    (∀ F f, graphValue E g F f ↔ E F X ∧ membershipTruthMap E B F l h f) ∧
    ∀ f, E f C ↔ ∃! F, graphValue E g F f

def hatMap_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ B b a m j, boolDistribLattice E B b a m j →
  ∀ X R S T, spectrum E B b a m j X R S T →
    separates E X T R ∧ ∀ A z i u, upsetLattice E X T R A z i u →
    ∃ f, boundedLatticeMap E B b a m j A z X i u f ∧
      ∀ x U, graphValue E f x U ↔ E x B ∧ hat E X x U

end Specs.JointFoundations.FND07.Points
