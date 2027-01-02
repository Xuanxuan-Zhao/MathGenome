import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.ScalarK
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Compacts

noncomputable section
namespace IndexGeometry.AN10.D01.Compacts.Spec
open StableData.Spec Star.Spec StableOperations.Spec Groups.Spec
open IndexGeometry.AN10.Compacts.Spec InnerProductSpace
set_option maxHeartbeats 1600000

/-- The class of a compact projection uses a one by one matrix in the
ideal summand of the forced unitization. -/
def represents (p : projectionMonoid.{0}) (r : scalarRank.{0})
    (z : K0With p r K) (T : Operator SequenceSpace) : Prop :=
  ∃ q : K, q.val = T ∧
    ∃ h : Projection (ForcedUnitization K)
      (CStarMatrix.ofMatrix (fun _ _ : Fin 1 => inclusion K q)),
      z.val = Basics.Spec.gen p h

def calculation : Prop :=
  ScalarK.Spec.rankIso ∧ Subsingleton (K1 ℂ) ∧ Subsingleton (K1 K) ∧
  ∃ (p : projectionMonoid.{0}) (r : scalarRank.{0}),
  letI := vMonoidWith p (ForcedUnitization K)
  ∃ e : K0With p r K ≃+ ℤ,
    represents p r (e.symm 1) e11 ∧
    ∀ x : SequenceSpace, ‖x‖ = 1 →
      represents p r (e.symm 1) (rankOne ℂ x x)

end IndexGeometry.AN10.D01.Compacts.Spec
