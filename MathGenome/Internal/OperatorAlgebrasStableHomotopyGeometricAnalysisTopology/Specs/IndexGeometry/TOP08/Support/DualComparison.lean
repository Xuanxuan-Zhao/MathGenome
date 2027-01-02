import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result2_3

noncomputable section
namespace IndexGeometry.TOP08.Surgery
open Geometry Set JointTopology.HandleData

def dualComparisonType : Prop :=
  ∀ {M : Space} {p q : ℕ} {A : Datum M p q} {G : Germs A}
      (P : Presentation A G) (B : Datum P.N q p), B.a = (fun z => P.level (insertFace A z.swap)) →
        ∃ H : Germs B, Nonempty (Presentation B H) ∧
          ∃ t : Trace B ≃ₜ Trace A,
            (∀ z, matchesAt (tracePlots B H) (tracePlots A G) t z) ∧
            (∀ x, t (incoming B (P.level x)) = outgoingMap A x) ∧
            range (t ∘ outgoingMap B) = range (incoming A)

end IndexGeometry.TOP08.Surgery
