import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Spaces
import Mathlib.NumberTheory.Real.Irrational

namespace PC2D1.FND06.C01_03.Expected
open FND05.SequenceTrees TopologicalSpace
universe u v

def refine_borel : Prop :=
  ∀ {X : Type u} [t : TopologicalSpace X] [PolishSpace X] (S : Set (Set X)),
    S.Countable → (∀ s ∈ S, @MeasurableSet X (borel X) s) →
    ∃ r : TopologicalSpace X, r ≤ t ∧ @PolishSpace X r ∧ @ZeroDimensionalSpace X r ∧
      @borel X r = @borel X t ∧ ∀ s ∈ S, @IsClopen X r s

def refine_map : Prop :=
  ∀ {X : Type u} {Y : Type v} [t : TopologicalSpace X] [PolishSpace X]
    [q : TopologicalSpace Y] [SecondCountableTopology Y] (f : X → Y),
    @Measurable X Y (borel X) (borel Y) f →
    ∃ r : TopologicalSpace X, r ≤ t ∧ @PolishSpace X r ∧ @ZeroDimensionalSpace X r ∧
      @borel X r = @borel X t ∧ @Continuous X Y r q f

def irrational_singleton : Prop :=
  ∀ x : ℝ, Irrational x → IsNowhereDense ({x} : Set ℝ) ∧
    let t : TopologicalSpace ℝ := inferInstance
    ∃ r : TopologicalSpace ℝ, r ≤ t ∧
      @PolishSpace ℝ r ∧ @ZeroDimensionalSpace ℝ r ∧ @borel ℝ r = @borel ℝ t ∧
      @IsClopen ℝ r {x}

def closed_baire_bijection : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [PolishSpace X],
    ∃ s : Set Baire, IsClosed s ∧ ∃ f : s → X, Continuous f ∧ Function.Bijective f

end PC2D1.FND06.C01_03.Expected
