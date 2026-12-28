import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Filters

universe w
namespace JointFoundations.FND07.Core
open JointFoundations.FND02.Core
variable {M : Type w} (E : M → M → Prop)

/- Use boolDistribLattice for the lattice data (the bottom witnesses
nonemptiness), and isBooleanAlgebra when a complement graph is given.
As for boolIdeal and boolFilter, preservation predicates are relative
to the supplied structures. All functions are internal graphs. -/

def primeBoolFilter (B zero one meet join F : M) : Prop :=
  properBoolFilter E B zero one meet F ∧
  ∀ x y z, E x B → E y B → boolBinaryValue E join x y z → E z F → E x F ∨ E y F

def preservesBinary (B op op' f : M) : Prop :=
  ∀ x y z u v t, E x B → E y B → boolBinaryValue E op x y z →
    graphValue E f x u → graphValue E f y v → graphValue E f z t →
    boolBinaryValue E op' u v t

def boundedLatticeMap (B zero one meet join C zero' one' meet' join' f : M) : Prop :=
  graphOn E f B ∧ (∀ x u, E x B → graphValue E f x u → E u C) ∧
  graphValue E f zero zero' ∧ graphValue E f one one' ∧
  preservesBinary E B meet meet' f ∧ preservesBinary E B join join' f

def booleanMap (B zero one meet join neg C zero' one' meet' join' neg' f : M) : Prop :=
  boundedLatticeMap E B zero one meet join C zero' one' meet' join' f ∧
  ∀ x y u v, E x B → graphValue E neg x y →
    graphValue E f x u → graphValue E f y v → graphValue E neg' u v

/-- A labelled copy of {0,1}. The general lattice may have coincident bounds. -/
def binaryCarrier (T low high : M) : Prop :=
  low ≠ high ∧ twoSet E low high T

def twoChain (T low high meet join : M) : Prop :=
  binaryCarrier E T low high ∧ boolDistribLattice E T low high meet join

def twoBoolean (T low high meet join neg : M) : Prop :=
  binaryCarrier E T low high ∧ isBooleanAlgebra E T low high meet join neg

/-- The characteristic graph of a subset, with specified false and true values. -/
def membershipTruthMap (B F low high f : M) : Prop :=
  boolSubset E F B ∧ low ≠ high ∧ graphOn E f B ∧
  ∀ x, E x B → (E x F → graphValue E f x high) ∧ (¬ E x F → graphValue E f x low)

def symmetricDifference (meet join neg a b d : M) : Prop :=
  ∃ na nb u v, graphValue E neg a na ∧ graphValue E neg b nb ∧
    boolBinaryValue E meet a nb u ∧ boolBinaryValue E meet b na v ∧
    boolBinaryValue E join u v d

def idealEquiv (meet join neg I a b : M) : Prop :=
  ∃ d, symmetricDifference E meet join neg a b d ∧ E d I

end JointFoundations.FND07.Core

namespace Specs.JointFoundations.FND07

def predicate11_type := ∀ {M : Type w}, (M → M → Prop) →
  M → M → M → M → M → M → M → M → M → M → M → Prop

def predicate13_type := ∀ {M : Type w}, (M → M → Prop) →
  M → M → M → M → M → M → M → M → M → M → M → M → M → Prop

end Specs.JointFoundations.FND07
