import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.HypClass

namespace PC2D1.FND05.C05_06.Expected
open Lightface SequenceTrees C05_05

def coanalytic : Prop := ∀ z : Base, Pi11 z (C05_02.reals (HYP z))

def kleeneTree : Prop := ∀ z : Base, ∃ T : SequenceTrees.Tree ℕ,
  RecursiveTree z T ∧ (body T).Nonempty ∧ ∀ x ∈ body T, x ∉ HYP z

end PC2D1.FND05.C05_06.Expected
