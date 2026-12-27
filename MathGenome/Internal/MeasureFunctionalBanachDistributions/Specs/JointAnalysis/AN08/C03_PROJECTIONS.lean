import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C03_BASIS

/-! AN08-C03-PROJECTIONS. RawBounds includes agreement, composition, bounded
operator norms, and the coordinate estimate with twice their supremum.
RawNativeBasis realizes the very same coordinates by continuous linear maps. -/
open ExpandedFA.P1 EquivalentBases.Spec
namespace JointAnalysis.AN08.Bases.Spec

universe u v
def projectionBoundsType : Prop := C15PartialSums.Spec.RawBounds.{u,v}

def continuousBasisType : Prop := C15CoordinateContinuity.Spec.RawNativeBasis.{u,v}

/-- Only entries in range N are used. The same K bounds the projections
on the closed span with its inherited norm. -/
def basicOfPrefixBoundType : Prop :=
  ∀ {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] (e : ℕ → E), (∀ i, e i ≠ 0) → ∀ K : ℝ,
    (∀ (a : ℕ → 𝕜) (m N : ℕ), m ≤ N →
      ‖C15Basis.orderedPartialSum e a m‖ ≤ K * ‖C15Basis.orderedPartialSum e a N‖) →
    ∃ h : IsBasicSequence (𝕜 := 𝕜) e, ∀ m x, ‖initialSumValue h m x‖ ≤ K * ‖x‖

end JointAnalysis.AN08.Bases.Spec
