import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleBlockGeometry

namespace IndexGeometry.TOP08.HandleBlockGeometry
open JointTopology HandleData Set Topology SmoothManifolds.CornerData
open scoped unitInterval
open Classical
variable {X : Type} [TopologicalSpace X] {d k q m : ℕ}
variable {A : Atlas X (d+1)} {L U S : Set X} {c : ℕ → ℕ}
open unitInterval

/-- Keep track of a whole prescribed collar, including the lines off the side. -/
structure Reversal (V : Set X) (T : Trace A S k q m) {k' q' m' : ℕ}
    (R : Trace A S k' q' m') : Prop where
  low : R.low = T.high
  high : R.high = T.low
  region : R.region = T.region
  rounded : Rounded R
  faces : ∃ B : Trace A S q k m, HEq R B ∧ FacesReversed T B
  lines : ∀ z, (∀ t, T.cyl (z,t) ∈ V) → ∃ w, ∀ t, R.cyl (w,t) = T.cyl (z,σ t)
  away : ∀ i, Disjoint V (range (R.disk i))

/-- The local construction need only fix the compact family of cylinder lines
specified by the side collar. -/
def Trace.Reflected (T : Trace A S k q m) : Prop :=
  ∀ V : Set X, IsCompact V → (∀ i, Disjoint V (range (T.disk i))) →
    (∀ z : T.N.X × I, T.cyl z ∈ V → ∀ t, T.cyl (z.1,t) ∈ V) →
    ∃ R : Trace A S q k m, Reversal V T R

def Sided.reflect_positiveSpec : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {d : ℕ} {L U S : Set X} {c : ℕ → ℕ}
    {W : CornerManifold (d+1) X} (p : Sided W L U S c), SmoothSided p →
    (∀ i : Fin (d+2), 0 < i.val → 0 < c i.val → (p.trace i).Reflected) →
    ∃ r : Sided W U L S (dual d c), SmoothSided r ∧ DualMarks p r ∧
      ∀ x, ∃ y, ∀ t, r.sideMap (y,t) = p.sideMap (x,unitInterval.symm t)

end IndexGeometry.TOP08.HandleBlockGeometry
