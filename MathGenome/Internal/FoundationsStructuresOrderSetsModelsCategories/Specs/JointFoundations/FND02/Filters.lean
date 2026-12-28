import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Graphs

universe w
namespace JointFoundations.FND02.Core
variable {M : Type w} (E : M → M → Prop)

-- All set quantifiers range over the membership structure, including those
-- for operation graphs and for competing extensions in maximality.
def boolSubset (a b : M) : Prop := ∀ x, E x a → E x b

def boolBinaryValue (f x y z : M) : Prop :=
  ∃ p, kuratowski E x y p ∧ graphValue E f p z

def boolBinaryOp (B f : M) : Prop :=
  ∃ D, isProduct E B B D ∧ graphOn E f D ∧
    ∀ p z, E p D → graphValue E f p z → E z B

def boolLE (meet x y : M) : Prop := boolBinaryValue E meet x y x

/-- The order is read off the meet graph. -/
def boolBoundedLattice (B zero one meet join : M) : Prop :=
  E zero B ∧ E one B ∧ boolBinaryOp E B meet ∧ boolBinaryOp E B join ∧
  (∀ x, E x B → boolLE E meet x x ∧ boolLE E meet zero x ∧ boolLE E meet x one) ∧
  (∀ x y, E x B → E y B → boolLE E meet x y → boolLE E meet y x → x = y) ∧
  (∀ x y z, E x B → E y B → E z B →
    boolLE E meet x y → boolLE E meet y z → boolLE E meet x z) ∧
  (∀ x y m, E x B → E y B → boolBinaryValue E meet x y m →
    ∀ t, E t B → (boolLE E meet t m ↔ boolLE E meet t x ∧ boolLE E meet t y)) ∧
  (∀ x y j, E x B → E y B → boolBinaryValue E join x y j →
    ∀ t, E t B → (boolLE E meet j t ↔ boolLE E meet x t ∧ boolLE E meet y t))

/-- f(x,g(y,z)) = g(f(x,y),f(x,z)). -/
def boolDistributes (B f g : M) : Prop :=
  ∀ x y z, E x B → E y B → E z B →
    ∀ u v t r, boolBinaryValue E g y z u → boolBinaryValue E f x y v →
      boolBinaryValue E f x z t → boolBinaryValue E f x u r → boolBinaryValue E g v t r

def boolDistribLattice (B zero one meet join : M) : Prop :=
  boolBoundedLattice E B zero one meet join ∧
    boolDistributes E B meet join ∧ boolDistributes E B join meet

/-- The bounds may coincide. Complementation is a unary set function. -/
def isBooleanAlgebra (B zero one meet join neg : M) : Prop :=
  boolDistribLattice E B zero one meet join ∧ graphOn E neg B ∧
    ∀ x y, E x B → graphValue E neg x y →
      E y B ∧ boolBinaryValue E meet x y zero ∧ boolBinaryValue E join x y one

-- The following predicates are relative to the indicated lattice data.
def boolIdeal (B zero meet join I : M) : Prop :=
  boolSubset E I B ∧ E zero I ∧
  (∀ x y, E x B → E y I → boolLE E meet x y → E x I) ∧
  (∀ x y z, E x I → E y I → boolBinaryValue E join x y z → E z I)

def boolFilter (B one meet F : M) : Prop :=
  boolSubset E F B ∧ E one F ∧
  (∀ x y, E x F → E y B → boolLE E meet x y → E y F) ∧
  (∀ x y z, E x F → E y F → boolBinaryValue E meet x y z → E z F)

def properBoolIdeal (B zero one meet join I : M) : Prop :=
  boolIdeal E B zero meet join I ∧ ¬ E one I

def properBoolFilter (B zero one meet F : M) : Prop :=
  boolFilter E B one meet F ∧ ¬ E zero F

def primeBoolIdeal (B zero one meet join I : M) : Prop :=
  properBoolIdeal E B zero one meet join I ∧
  ∀ x y z, E x B → E y B → boolBinaryValue E meet x y z → E z I → E x I ∨ E y I

def boolUltrafilter (B zero one meet U : M) : Prop :=
  properBoolFilter E B zero one meet U ∧
  ∀ F, properBoolFilter E B zero one meet F → boolSubset E U F → F = U

/-- Direct specialization to inclusion and intersection on the subsets of X. -/
def powerFilter (X F : M) : Prop :=
  (∀ a, E a F → boolSubset E a X) ∧ E X F ∧
  (∀ a b, E a F → boolSubset E b X → boolSubset E a b → E b F) ∧
  (∀ a b, E a F → E b F → ∃ c, E c F ∧ ∀ t, E t c ↔ E t a ∧ E t b)

def properPowerFilter (X F : M) : Prop :=
  powerFilter E X F ∧ ∀ a, E a F → ∃ t, E t a

def powerUltrafilter (X U : M) : Prop :=
  properPowerFilter E X U ∧
  ∀ F, properPowerFilter E X F → boolSubset E U F → F = U

/-- For U a proper ultrafilter on X and a a subset of X. -/
def ultraPositive (U a : M) : Prop := E a U

def booleanPrimeIdealPrinciple : Prop :=
  ∀ B zero one meet join neg, isBooleanAlgebra E B zero one meet join neg →
    zero ≠ one → ∃ I, primeBoolIdeal E B zero one meet join I

def booleanFilterExtension : Prop :=
  ∀ B zero one meet join neg, isBooleanAlgebra E B zero one meet join neg →
    ∀ F, properBoolFilter E B zero one meet F →
      ∃ U, boolUltrafilter E B zero one meet U ∧ boolSubset E F U

def powerFilterExtension : Prop :=
  ∀ X F, properPowerFilter E X F → ∃ U, powerUltrafilter E X U ∧ boolSubset E F U

end JointFoundations.FND02.Core

namespace Specs.JointFoundations.FND02

def predicate0_type := ∀ {M : Type w}, (M → M → Prop) → Prop
def predicate2_type := ∀ {M : Type w}, (M → M → Prop) → M → M → Prop
def predicate3_type := ∀ {M : Type w}, (M → M → Prop) → M → M → M → Prop
def predicate4_type := ∀ {M : Type w}, (M → M → Prop) → M → M → M → M → Prop
def predicate5_type := ∀ {M : Type w}, (M → M → Prop) → M → M → M → M → M → Prop
def predicate6_type := ∀ {M : Type w}, (M → M → Prop) → M → M → M → M → M → M → Prop

end Specs.JointFoundations.FND02
