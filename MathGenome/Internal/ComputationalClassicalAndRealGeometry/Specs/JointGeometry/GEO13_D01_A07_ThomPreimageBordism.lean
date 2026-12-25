import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D01_A07_ThomCollarPreparation
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Bordism

namespace JointGeometry.ThomNullbordism.Specs

open JointGeometry.PTCollapse.Specs (Embedded)
open _root_.Specs.JointGeometry.GEO13_Bordism (HasBordism onePiece emptyValue)

/-- The prepared homotopy yields a compact bordism from the embedded
incoming manifold to the empty manifold. -/
def nullbordismOfPreparedNullbordismType : Prop :=
  ∀ {d n N : ℕ} {E : Embedded d n}, PreparedNullbordism E N →
    HasBordism d (onePiece E.manifold) (emptyValue d).manifold

end JointGeometry.ThomNullbordism.Specs
