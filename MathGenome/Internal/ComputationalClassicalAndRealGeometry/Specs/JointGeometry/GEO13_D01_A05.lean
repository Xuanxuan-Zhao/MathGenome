import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_BordismGroup
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_ChartSmooth
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_LabeledUnion

namespace JointGeometry.Bordism.Specs.Expected

open _root_.Specs.JointGeometry
open JointGeometry.Smooth (Manifold IsClosedManifold)
open JointGeometry.Nash (IsEmbeddedAnalyticManifoldOfDim)

/-- Each class has a compact affine real algebraic representative, smooth
of the prescribed dimension in the induced analytic graph charts. -/
def algebraicRepresentative : Prop :=
  ∀ (d : ℕ) (c : JointGeometry.Bordism.N d),
    ∃ (n : ℕ) (X : Set (RealAffine.Point n)),
      IsCompact X ∧ RealAffine.isAlgebraic X ∧ RealAffine.isNonsingular X ∧
      IsEmbeddedAnalyticManifoldOfDim (LabeledUnion.euclidean X) d ∧
      ∃ (S : Manifold d .euclidean (LabeledUnion.euclidean X))
        (hS : IsClosedManifold S),
        ChartSmooth.IsGraphSmooth S ∧ JointGeometry.Bordism.closedClass S hS = c

end JointGeometry.Bordism.Specs.Expected
