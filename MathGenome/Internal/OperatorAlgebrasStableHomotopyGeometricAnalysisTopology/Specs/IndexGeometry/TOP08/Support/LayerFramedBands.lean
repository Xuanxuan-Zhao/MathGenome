import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.LayerLiftedRows
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.LayerPosition

noncomputable section
namespace IndexGeometry.TOP08.LayerFramedBands
open JointTopology SideMorse TestSphere LayerRows LayerPosition Set
open JointTopology.Surgery.SDeckAction.Spec

variable {d q r : ℕ} {R : Region.{0} d} {J : Height R}

/-- The whole framed footprint passes through the upper batch. The same
height retains its marked side, and thinning fixes each parametrized axis. -/
structure Spanning (W : Window J q (r+1)) (F : Sheet R (r+2) q) where
  U : Window J q (r+1)
  thin : Thinned W U
  lower : U.lower = W.lower
  early : Sheet R (q+1) (r+1)
  late : Sheet R (q+1) (r+1)
  marked : Marked J U.b early
  carried : Through U.upper early late
  framed : Marked J U.c late
  chosen : F ∈ U.faces
  trivial : Standard J U.c late
  apart : Disjoint (range (axis early)) (Axes W)

/-- Both classes are measured in the original pair, unchanged by thinning. -/
def spanType : Prop :=
  ∀ {d q r : ℕ} {R : Region.{0} d} {J : Height R} (W : Window J q (r+1)),
    6 ≤ d+1 → 2 ≤ q → q+4 ≤ d+1 → q+(r+2) = d+1 →
    ConnectedEnds R → IncomingIso R → ∀ F ∈ W.faces, Model J W.b →
    (∀ T ∈ W.nextFeet, ∀ G ∈ W.faces, Regular G T) →
    ∀ {E : Type} [TopologicalSpace E] [SimplyConnectedSpace E] (p : E → R.W.X),
      regularCover p → SimplyConnectedSpace (p ⁻¹' Cut W) →
      SimplyConnectedSpace (p ⁻¹' Outside W) →
      Row p W F → ∃ S : Spanning W F, ∃ x : Classes p W,
        AxisClass p W S.early x ∧ Meridian p W F x

end IndexGeometry.TOP08.LayerFramedBands
