import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D04.Sign
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Fredholm
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D01.Basics
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

noncomputable section
open ExpandedFA.Unbounded ExpandedFA.SpectralMeasure FourVolumeAnalysis.AN09
open ExpandedFA.Fredholm
namespace IndexGeometry.AN10.OddPair.Spec
open StableData.Spec StableOperations.Spec D01.Groups.Spec InvertiblePicture.Spec
universe u v
set_option maxHeartbeats 1600000
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

abbrev fixed (P : H →L[ℂ] H) := (P - 1).ker

/-- Finite powers use the equivalent maximum norm. -/
def pairs (B : StarSubalgebra ℂ (H →L[ℂ] H)) [IsClosed (B : Set (H →L[ℂ] H))]
    (P : H →L[ℂ] H) : Prop :=
  ∀ L : UnitaryLaws B,
    letI := L.group
    ∃ (F : Picture B B L (fun x => x ∈ unitary _)) (φ : K1 B →+ ℤ),
      (∀ {n} {x : AugMat B n} (h : RelativeUnitary B x),
        let y := amplify (fun a : Star.Spec.ForcedUnitization B => a.snd + a.fst • (1 : B)) x
        ∃ b : y ∈ unitary _, F.cls y b = Quot.mk (StableUnitaryPath B) ⟨n,x,h⟩) ∧
      ∀ {n} (x : Mat B n) (h : x ∈ unitary _),
        ∃ (T : (Fin n → fixed P) →L[ℂ] (Fin n → fixed P)) (ht : IsFredholm T),
          (∀ ξ i, (T ξ i : H) = P (∑ j, (x i j).val (ξ j))) ∧
          φ (F.cls x h) = fredholmIndex T ht

def pairing : Prop :=
  ∀ {A : Type u} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (D : Operator ℂ H H),
    Triple.Spec.Odd π D →
    (∃ E : ProjectionValuedMeasure ℝ H, PVMSpec.pvmIntegralValue E Complex.ofReal = D) ∧
    ∀ E : ProjectionValuedMeasure ℝ H, PVMSpec.pvmIntegralValue E Complex.ofReal = D →
      letI : IsClosed (Triple.Spec.B π : Set (H →L[ℂ] H)) := isClosed_closure
      pairs (Triple.Spec.B π) (E (Set.Ici 0))
end IndexGeometry.AN10.OddPair.Spec
