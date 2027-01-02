import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D01.Basics
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

noncomputable section
namespace IndexGeometry.AN10.CircleGroups.Spec
open StableData.Spec Star.Spec StableOperations.Spec D01.Groups.Spec
set_option maxHeartbeats 1200000

abbrev B := C(Circle, ℂ)

def circleGroups : Prop :=
  ∃ (p : projectionMonoid.{0}) (r : scalarRank.{0}) (g : unitaryGroup.{0}),
  letI := vMonoidWith p (ForcedUnitization B)
  letI := k1GroupWith g B
  ∃ (e₀ : ℤ ≃+ K0With p r B) (e₁ : ℤ ≃+ K1 B),
    (∃ h : Projection (ForcedUnitization B) (amplify (inclusion B) (1 : Mat B 1)),
      (e₀ 1).val = D01.Basics.Spec.gen p h) ∧
    ∃ (y : AugMat B 1) (hy : RelativeUnitary B y),
      e₁ 1 = Quot.mk (StableUnitaryPath B) ⟨1,y,hy⟩ ∧
      ∀ w : Circle, (y 0 0).snd w + (y 0 0).fst = (w : ℂ)

end IndexGeometry.AN10.CircleGroups.Spec
