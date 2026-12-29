import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Grid
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Geometry.Dyadic

open MeasureTheory
namespace JointExpansions.AN13.Grid.Expected

def standardBox : Prop := ∀ {d : ℕ} (q : Cube d),
  box q = Specs.AN06.Geometry.dyadicBoxValue
    ((Specs.AN06.Geometry.standardDyadicGridValue d).cube
      (-(q.level : ℤ), fun i => ((q.index i).val : ℤ)))

def childrenPartition : Prop := ∀ {d : ℕ} (q : Cube d),
  (Fintype.card (Bits d) = 2 ^ d) ∧
  (∀ x, x ∈ box q ↔ ∃ b, x ∈ box (child q b)) ∧
  Pairwise (fun b c => Disjoint (box (child q b)) (box (child q c)))

def gridPartition : Prop := ∀ (d J : ℕ),
  (fullGrid d J).card = 2 ^ (J * d) ∧
  (∀ x, x ∈ omega d ↔ ∃ q ∈ fullGrid d J, x ∈ box q) ∧
  (fullGrid d J : Set (Cube d)).PairwiseDisjoint box

def boxGeometry : Prop := ∀ {d : ℕ} (q : Cube d),
  MeasurableSet (box q) ∧
  volume (box q) = ENNReal.ofReal (1 / (2 : ℝ) ^ (q.level * d)) ∧
  Metric.diam (box q) ≤ Real.sqrt d / (2 : ℝ) ^ q.level

def leafPartition : Prop := ∀ {d : ℕ} (t : Tree d),
  (∀ x, x ∈ omega d ↔ ∃ q ∈ leaves t, x ∈ box q) ∧
  (leaves t : Set (Cube d)).PairwiseDisjoint box ∧
  complexity t = 1 + (2 ^ d - 1) * (splits t).card

end JointExpansions.AN13.Grid.Expected
