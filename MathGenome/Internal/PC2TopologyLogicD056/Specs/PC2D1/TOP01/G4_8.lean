import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.Fortissimo
import Mathlib.Topology.Clopen

open Set
universe u
namespace PC2D1.TOP01.Expected

def compactRestrictionCounterexample : Prop :=
  ∀ (D : Type u) [Uncountable D],
  letI := D10Topology.Ch18.Fortissimo.topology D
  let F := {f : C(Option D, Bool) | f none = false}
  let g := (range (some : D → Option D)).boolIndicator
  let A := {f : Option D → Bool | ∃ S : Set D, S.Finite ∧ f = (some '' S).boolIndicator}
  @IsClosed _ (pointwiseTopology (Option D) Bool) F ∧
  (∀ x : Option D, ((fun f : C(Option D, Bool) => f x) '' F).Finite) ∧
  (∀ K : Set (Option D), IsCompact K → DiscreteTopology K ∧ ContinuousOn g K) ∧
  EqOnCompacts (J '' F) ∧
  A ⊆ J '' F ∧
  (∀ T : Set (Option D), T.Finite → ∃ f ∈ A, EqOn f g T) ∧
  g ∈ closure A ∧
  g ∈ productClosure F ∧
  ¬ ContinuousAt g none ∧
  ¬ IsClosed (J '' F) ∧
  ¬ ∃ H : Set C(Option D, Bool), F ⊆ H ∧ IsCompact H

end PC2D1.TOP01.Expected
