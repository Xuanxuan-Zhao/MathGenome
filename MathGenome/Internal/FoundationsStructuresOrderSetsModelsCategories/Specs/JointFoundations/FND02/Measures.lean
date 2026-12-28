import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Filters
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Sizes

universe w
namespace JointFoundations.FND02.Core
section
variable {M : Type w} (E : M → M → Prop)

/-- Closure for the subfamily A of F on X. The empty intersection is X. -/
def intersectionIn (X F A : M) : Prop :=
  ∃ b, E b F ∧ ∀ x, E x b ↔ E x X ∧ ∀ a, E a A → E x a

/-- No singleton belongs to the ultrafilter. -/
def nonprincipalUltrafilter (X U : M) : Prop :=
  powerUltrafilter E X U ∧
    ∀ x, E x X → ∀ a, (∀ y, E y a ↔ y = x) → ¬ E a U

/-- Both ordinal regression (on a domain omitting zero) and selection
from a small subset are expressed by f(x) ∈ x. -/
def normalOnPositiveSets (U : M) : Prop :=
  ∀ S, ultraPositive E U S → ∀ f, graphOn E f S →
    (∀ x y, E x S → graphValue E f x y → E y x) →
    ∃ c B, ultraPositive E U B ∧ ∀ x, E x B ↔ E x S ∧ graphValue E f x c

end

variable {M : Type w} [Nonempty M] (E : M → M → Prop)

/-- The two free variables denote the set and its cardinal, respectively. -/
def measureCardinality (a μ : M) : Prop :=
  satisfies E (cardinalOf false true) (fun b => if b then μ else a)

def sizeBelow (a κ : M) : Prop :=
  ∃ μ, E μ κ ∧ measureCardinality E a μ

def uncountableInitialOrdinal (κ : M) : Prop :=
  satisfies E (initialOrdinal ()) (fun _ => κ) ∧
    ∃ ω, satisfies E (omegaSet ()) (fun _ => ω) ∧ E ω κ

/-- Countable includes finite families. -/
def countablyComplete (X F : M) : Prop :=
  ∀ A, boolSubset E A F →
    (∃ ω, satisfies E (omegaSet ()) (fun _ => ω) ∧
      (sizeBelow E A ω ∨ measureCardinality E A ω)) → intersectionIn E X F A

/-- Closure property for a filter F on X, with κ a cardinal. -/
def kappaComplete (κ X F : M) : Prop :=
  ∀ A, boolSubset E A F → sizeBelow E A κ → intersectionIn E X F A

def measureOn (κ U : M) : Prop :=
  nonprincipalUltrafilter E κ U ∧ kappaComplete E κ κ U

def measurableCardinal (κ : M) : Prop :=
  uncountableInitialOrdinal E κ ∧ ∃ U, measureOn E κ U

def normalMeasure (κ U : M) : Prop :=
  uncountableInitialOrdinal E κ ∧ measureOn E κ U ∧ normalOnPositiveSets E U

/-- P is the set Pκ(λ) computed in the given universe. -/
def smallSubsetSpace (κ lam P : M) : Prop :=
  ∀ s, E s P ↔ boolSubset E s lam ∧ sizeBelow E s κ

/-- Fineness does not require normality or completeness. -/
def fineUltrafilter (κ lam P U : M) : Prop :=
  smallSubsetSpace E κ lam P ∧ powerUltrafilter E P U ∧
    ∀ α, E α lam → ∃ B, ultraPositive E U B ∧ ∀ s, E s B ↔ E s P ∧ E α s

def normalSmallSubsetUltrafilter (κ lam P U : M) : Prop :=
  smallSubsetSpace E κ lam P ∧ powerUltrafilter E P U ∧ normalOnPositiveSets E U

end JointFoundations.FND02.Core

namespace Specs.JointFoundations.FND02
def measurePredicate1_type := ∀ {M : Type w}, (M → M → Prop) → M → Prop
def measureInternal1_type := ∀ {M : Type w} [Nonempty M], (M → M → Prop) → M → Prop
def measureInternal2_type := ∀ {M : Type w} [Nonempty M], (M → M → Prop) → M → M → Prop
def measureInternal3_type := ∀ {M : Type w} [Nonempty M], (M → M → Prop) → M → M → M → Prop
def measureInternal4_type := ∀ {M : Type w} [Nonempty M], (M → M → Prop) → M → M → M → M → Prop
end Specs.JointFoundations.FND02
