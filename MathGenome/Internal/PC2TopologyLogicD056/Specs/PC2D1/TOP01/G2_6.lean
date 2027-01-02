import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.BinaryMetric
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.G2_5

open Filter Topology

namespace PC2D1.TOP01.Binary.Expected
attribute [local instance] metric

def cantorMetric : Prop :=
  Specs.distance ∧ Specs.ultrametric ∧ Specs.clopen ∧ Specs.ball ∧ Specs.basis

def cantorCompact : Prop := CompactSpace X

def cantorSubsequence : Prop :=
  ∀ x : ℕ → X, ∃ a : X, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 a)

def cantorNonempty : Prop := Nonempty X

def cantorDimension : Prop := DimValue.Dim X = 0

end PC2D1.TOP01.Binary.Expected
