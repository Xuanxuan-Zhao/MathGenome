import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.LogIdeal
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.TraceClass

noncomputable section
namespace IndexGeometry.AN10.KyFan.Spec
open LogIdeal.Spec ExpandedFA.TraceIdeals.TraceClassDefinitions
universe u

def tuples : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H), IsCompactOperator T → ∀ N : ℕ,
    IsGreatest {r : ℝ | ∃ k ≤ N, ∃ u v : Fin k → H, Orthonormal ℂ u ∧ Orthonormal ℂ v ∧
      ‖∑ j, inner ℂ (v j) (T (u j))‖ = r} (partialSum T N)

def projections : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H), IsCompactOperator T → T.IsPositive → ∀ N : ℕ,
    IsGreatest {r : ℝ | ∃ (E : Submodule ℂ H) (_ : FiniteDimensional ℂ E),
      Module.finrank ℂ E ≤ N ∧
      trace (E.starProjection * T * E.starProjection) = (r : ℂ)} (partialSum T N)

def triangle : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S T : H →L[ℂ] H), IsCompactOperator S → IsCompactOperator T → ∀ N : ℕ,
    partialSum (S + T) N ≤ partialSum S N + partialSum T N

def continuity : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S T : H →L[ℂ] H), IsCompactOperator S → IsCompactOperator T → ∀ N : ℕ,
    |partialSum S N - partialSum T N| ≤ N * ‖S - T‖

def ideal : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T A B : H →L[ℂ] H), IsCompactOperator T → ∀ N : ℕ,
    partialSum (A * T * B) N ≤ ‖A‖ * ‖B‖ * partialSum T N

def invariance : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H), IsCompactOperator T → ∀ N : ℕ,
    partialSum (ContinuousLinearMap.adjoint T) N = partialSum T N ∧
    ∀ U V : unitary (H →L[ℂ] H), partialSum (U.val * T * V.val) N = partialSum T N

end IndexGeometry.AN10.KyFan.Spec
