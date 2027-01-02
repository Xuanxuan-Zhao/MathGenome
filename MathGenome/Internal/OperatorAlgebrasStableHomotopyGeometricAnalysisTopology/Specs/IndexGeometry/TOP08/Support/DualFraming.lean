import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result2_3

namespace IndexGeometry.TOP08.Surgery
open Geometry Set JointTopology.HandleData

def dualFramingType : Prop :=
  ∀ {M : Space} {p q : ℕ} {A : Datum M p q} {G : Germs A}
      (P : Presentation A G), ∃ B : Datum P.N q p, B.a = fun z => P.level (insertFace A z.swap)

end IndexGeometry.TOP08.Surgery
