import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C01_02

namespace PC2D1.FND06.C04_01
open PC2D1.FND05.SequenceTrees
universe u v

section
variable {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]

def BorelHomomorphism (E : Setoid X) (F : Setoid Y) (f : X → Y) : Prop :=
  Measurable f ∧ ∀ x y, E.r x y → F.r (f x) (f y)

def BorelReduction (E : Setoid X) (F : Setoid Y) (f : X → Y) : Prop :=
  Measurable f ∧ ∀ x y, E.r x y ↔ F.r (f x) (f y)

def BorelReducible (E : Setoid X) (F : Setoid Y) : Prop :=
  ∃ f : X → Y, BorelReduction E F f

def BorelEmbedding (E : Setoid X) (F : Setoid Y) (f : X → Y) : Prop :=
  BorelReduction E F f ∧ Function.Injective f

def BorelIsomorphism (E : Setoid X) (F : Setoid Y) (f : X → Y) : Prop :=
  BorelReduction E F f ∧ Function.Bijective f

/-- A small target suffices by the Cantor embedding, see smooth_of_invariant. -/
def Smooth (E : Setoid X) : Prop :=
  ∃ (Z : Type) (_ : MeasurableSpace Z) (_ : StandardBorelSpace Z) (f : X → Z),
    Measurable f ∧ ∀ x y, E.r x y ↔ f x = f y

/-- Agreement of all tests characterizes equivalence. The forward implication
expresses invariance. Finite families can be padded with empty sets. -/
def HasSeparatingFamily (E : Setoid X) : Prop :=
  ∃ A : ℕ → Set X, (∀ n, MeasurableSet (A n)) ∧
    ∀ x y, E.r x y ↔ ∀ n, (x ∈ A n ↔ y ∈ A n)
end

namespace Expected

def MapPredicate := {X : Type u} → {Y : Type v} → [MeasurableSpace X] →
  [MeasurableSpace Y] → Setoid X → Setoid Y → (X → Y) → Prop
def ReducibleType := {X : Type u} → {Y : Type v} → [MeasurableSpace X] →
  [MeasurableSpace Y] → Setoid X → Setoid Y → Prop
def RelationPredicate := {X : Type u} → [MeasurableSpace X] → Setoid X → Prop

def smooth_of_invariant : Prop :=
  ∀ {X : Type u} {Y : Type v} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] (E : Setoid X) (f : X → Y),
    Measurable f → (∀ x y, E.r x y ↔ f x = f y) → Smooth E

def smooth_iff : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] (E : Setoid X),
    Smooth E ↔ HasSeparatingFamily E

def cantor_invariant : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] (E : Setoid X),
    HasSeparatingFamily E → ∃ f : X → Cantor, Measurable f ∧ ∀ x y, E.r x y ↔ f x = f y

end Expected
end PC2D1.FND06.C04_01
