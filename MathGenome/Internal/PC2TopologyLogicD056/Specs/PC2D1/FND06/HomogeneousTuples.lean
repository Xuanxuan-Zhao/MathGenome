import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Measure

open JointFoundations.FND02
universe u
namespace PC2D1.FND06.HomogeneousTuples
variable {V : Type u} (E : V → V → Prop)

/-- A decreasing tuple (legacy convention).
The length and the graph are both objects of the model. -/
def tuple (m B t : V) : Prop :=
  Core.graphOn E t m ∧
  (∀ i x, Core.graphValue E t i x → E x B) ∧
  ∀ i j x y, E i j → Core.graphValue E t i x → Core.graphValue E t j y → E y x

/-- Only the restriction to tuples matters. -/
def coloring (m k C f : V) : Prop :=
  ∀ t, tuple E m k t → ∃! c, E c C ∧ Core.graphValue E f t c

def constantOn (m B C f : V) : Prop :=
  ∀ t s c d, tuple E m B t → tuple E m B s →
    E c C → Core.graphValue E f t c → E d C → Core.graphValue E f s d → c = d

namespace Expected
variable [Nonempty V]

def single : Prop :=
  ∀ {V : Type u} [Nonempty V] (E : V → V → Prop), SetTheory.models E Core.ZFC →
  ∀ k U, Core.normalMeasure E k U → ∀ o, Core.Omega.leastInductive E o →
  ∀ m, E m o → ∀ C, Core.sizeBelow E C k → ∀ f, coloring E m k C f →
  ∃ B, E B U ∧ constantOn E m B C f

/-- Arity, palette and coloring may all vary with the test. -/
def simultaneous : Prop :=
  ∀ {V : Type u} [Nonempty V] (E : V → V → Prop), SetTheory.models E Core.ZFC →
  ∀ k U, Core.normalMeasure E k U → ∀ o, Core.Omega.leastInductive E o →
  ∀ I, Core.sizeBelow E I k → ∀ M D F, Core.graphOn E M I → Core.graphOn E D I →
  Core.graphOn E F I →
  (∀ i, E i I → ∀ m C f, Core.graphValue E M i m → Core.graphValue E D i C →
    Core.graphValue E F i f → E m o ∧ Core.sizeBelow E C k ∧ coloring E m k C f) →
  ∃ B, E B U ∧ ∀ i, E i I → ∀ m C f, Core.graphValue E M i m →
    Core.graphValue E D i C → Core.graphValue E F i f → constantOn E m B C f

def fullSize : Prop :=
  ∀ {V : Type u} [Nonempty V] (E : V → V → Prop), SetTheory.models E Core.ZFC →
  ∀ k U, Core.normalMeasure E k U → ∀ B, E B U → Core.measureCardinality E B k

def downward : Prop :=
  ∀ {V : Type u} [Nonempty V] (E : V → V → Prop) (k η X F : V),
    Core.boolSubset E η k → Core.kappaComplete E k X F → Core.kappaComplete E η X F

def obtainMeasure : Prop :=
  ∀ {V : Type u} [Nonempty V] (E : V → V → Prop), SetTheory.models E Core.ZFC →
  ∀ k, Core.measurableCardinal E k → ∃ U, Core.normalMeasure E k U
end Expected

namespace Increasing
/-- A strictly increasing tuple in the ordinary index order.
The length and the graph are both objects of the model. -/
def tuple (m B t : V) : Prop :=
  Core.graphOn E t m ∧
  (∀ i x, Core.graphValue E t i x → E x B) ∧
  ∀ i j x y, E i j → Core.graphValue E t i x → Core.graphValue E t j y → E x y

/-- Only the restriction to tuples matters. -/
def coloring (m k C f : V) : Prop :=
  ∀ t, tuple E m k t → ∃! c, E c C ∧ Core.graphValue E f t c

def constantOn (m B C f : V) : Prop :=
  ∀ t s c d, tuple E m B t → tuple E m B s →
    E c C → Core.graphValue E f t c → E d C → Core.graphValue E f s d → c = d

namespace Expected
variable [Nonempty V]

def single : Prop :=
  ∀ {V : Type u} [Nonempty V] (E : V → V → Prop), SetTheory.models E Core.ZFC →
  ∀ k U, Core.normalMeasure E k U → ∀ o, Core.Omega.leastInductive E o →
  ∀ m, E m o → ∀ C, Core.sizeBelow E C k → ∀ f, coloring E m k C f →
  ∃ B, E B U ∧ constantOn E m B C f

/-- Arity, palette and coloring may all vary with the test. -/
def simultaneous : Prop :=
  ∀ {V : Type u} [Nonempty V] (E : V → V → Prop), SetTheory.models E Core.ZFC →
  ∀ k U, Core.normalMeasure E k U → ∀ o, Core.Omega.leastInductive E o →
  ∀ I, Core.sizeBelow E I k → ∀ M D F, Core.graphOn E M I → Core.graphOn E D I →
  Core.graphOn E F I →
  (∀ i, E i I → ∀ m C f, Core.graphValue E M i m → Core.graphValue E D i C →
    Core.graphValue E F i f → E m o ∧ Core.sizeBelow E C k ∧ coloring E m k C f) →
  ∃ B, E B U ∧ ∀ i, E i I → ∀ m C f, Core.graphValue E M i m →
    Core.graphValue E D i C → Core.graphValue E F i f → constantOn E m B C f

end Expected
end Increasing
end PC2D1.FND06.HomogeneousTuples
