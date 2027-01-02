import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.FlatDirac
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.LogIdeal

noncomputable section
open ExpandedFA.SpectralMeasure ExpandedFA.TraceIdeals.TraceClassDefinitions
open FourVolumeAnalysis.AN09
namespace IndexGeometry.AN10.DiracSummability
open FlatDirac

def power {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (E : ProjectionValuedMeasure ℝ V) (p : ℝ) :=
  E.spectralIntegral (fun t : ℝ => Complex.ofReal ((1 + t ^ 2 : ℝ) ^ (-p / 2)))

def Spec.summability : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] [Nontrivial S],
    letI : CompleteSpace S := FiniteDimensional.complete ℂ S
    ∀ (c : Fin d → S →L[ℂ] S), Clifford c →
    ∀ E : ProjectionValuedMeasure ℝ (H d S),
    Acts (PVMSpec.pvmIntegralValue E Complex.ofReal) (block c) →
    (∀ p : ℝ, d < p → IsTraceClass (power E p)) ∧
    LogIdeal.Spec.MemLogIdeal (power E d) ∧
    ∃ C : ℝ, ∀ n : ℕ, singularSeq (power E d) n ≤ C / (n + 1 : ℝ)

end IndexGeometry.AN10.DiracSummability
