import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.RealPencil
namespace IndexGeometry.TOP05.RealIndexSpec
open RealSpec RealGluingSpec RealPencilSpec
universe u
def degreesType : Prop := RealPencilSpec.degreesType.{u}
def coordinatesType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X]
      (t : Action X), ∃ R : KR0 (prod t) →+ KR0 t × KR0 t,
      (∀ (E : RealBundle t) D G, Clutch (constLoop E) D → Clutch (zLoop E) G →
        R (ofBundle _ D) = (ofBundle t E,0) ∧
        R (ofBundle _ G) = (ofBundle t E,ofBundle t E)) ∧
      ∀ (E : RealBundle t) (f : Maps E) D, Loop f → Clutch f D →
        ∀ m n (a : Coeff E n), PathOf f (laurent m a) false →
        ∀ P, Inner a P → R (ofBundle _ D) = (ofBundle t E,ofBundle t P - m • ofBundle t E)
end IndexGeometry.TOP05.RealIndexSpec
