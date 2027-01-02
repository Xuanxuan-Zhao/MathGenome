import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RelativeEnumeration
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.DegreeOrder

namespace PC2D1.FND05.C03_02.Expected
open Oracle RelativeEnumeration

def uniformCompleteness : Prop :=
  ∃ f : ℕ → ℕ → ℕ, Computable₂ f ∧ ∀ i X A,
    enumerates i X A → Enumeration.OneOneMap (f i) A (jump X)

def uniformMonotonicity : Prop :=
  ∃ g : ℕ → ℕ → ℕ, Computable₂ g ∧ ∀ d A B,
    computes d B (characteristic A) → Enumeration.ManyOneMap (g d) (jump A) (jump B)

def jumpResults : Prop :=
  (∀ X, enumerable (jump X) X ∧
    (∀ A, enumerable A X → Enumeration.OneOne A (jump X)) ∧
    turingLE X (jump X) ∧ ¬ turingLE (jump X) X) ∧
  (∀ A B, turingLE A B → Enumeration.ManyOne (jump A) (jump B))

def relativeEnumerationDegreesJump : Prop :=
  RelativeEnumeration.Spec.conversions ∧ RelativeEnumeration.Spec.presentations ∧
  RelativeEnumeration.Spec.decisions ∧ RelativeEnumeration.Spec.diagonal ∧
  DegreeSpec.semilattice ∧ uniformCompleteness ∧ uniformMonotonicity ∧ jumpResults

end PC2D1.FND05.C03_02.Expected
