import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SideCancellation

namespace IndexGeometry.TOP08.SideMorse
open JointTopology HandleData MorseData Set
universe u

def cancelScalarType : Prop :=
  ∀ {d k q : ℕ} {C : Region.{u} d} {H : Height C} {a b c : ℝ}
    (P : Piece H a b k (q+1)) (Q : Piece H b c (k+1) q),
    Once P Q → ∃ (g : C.W.X → ℝ) (S : Set C.W.X),
      IsCompact S ∧ MapsTo H.h S (Ioo a c) ∧ MapsTo g S (Ioo a c) ∧
      EqOn g H.h Sᶜ ∧ IsSmoothReal C.W.smooth g ∧ regular C g a c

end IndexGeometry.TOP08.SideMorse
