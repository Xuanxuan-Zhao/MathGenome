import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.RealPencil

namespace IndexGeometry.TOP05.RealGenerationSpec
open RealSpec RealGluingSpec RealPencilSpec
universe u

def generateType : Prop :=
  RealPencilSpec.companionType.{u} → ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X]
      (t : Action X), ∃ F : KR0 t × KR0 t →+ KR0 (prod t), Function.Surjective F ∧
      ∀ E : RealBundle t, (∃ D, Clutch (constLoop E) D) ∧ (∃ G, Clutch (zLoop E) G) ∧
        ∀ D G, Clutch (constLoop E) D → Clutch (zLoop E) G →
          F (ofBundle t E,0) = ofBundle _ D ∧
          F (0,ofBundle t E) = ofBundle _ G - ofBundle _ D

end IndexGeometry.TOP05.RealGenerationSpec
