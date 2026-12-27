import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.C15Basis
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.C15Unconditional
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.P1.EquivalentBases

/-! AN08-C03-BASIS. Index i denotes term i+1. The first N terms use range N.
These predicates also make sense before completion. No continuity of the
coordinate functionals is assumed. -/
noncomputable section
open ExpandedFA.P1
namespace JointAnalysis.AN08.Bases.Spec

def IsSchauderBasisType :=
  ∀ {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E], (ℕ → E) → Prop

def IsSchauderBasisValue : IsSchauderBasisType :=
  fun {𝕜 _} _ _ _ e => C15Basis.IsRawSchauderBasis (𝕜 := 𝕜) e

def IsBasicSequenceValue : IsSchauderBasisType :=
  fun {𝕜 _} _ _ _ e => EquivalentBases.Spec.IsBasicSequence (𝕜 := 𝕜) e

def coordinatesType :=
  ∀ {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {e : ℕ → E}, C15Basis.IsRawSchauderBasis (𝕜 := 𝕜) e → E → ℕ → 𝕜

def coordinatesValue : coordinatesType :=
  fun {_ _} _ _ _ {_} h x => C15Basis.rawCoordinates h x

def initialSumType :=
  ∀ {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {e : ℕ → E}, C15Basis.IsRawSchauderBasis (𝕜 := 𝕜) e → ℕ → E → E

def initialSumValue : initialSumType :=
  fun {_ _} _ _ _ {_} h N x => C15Basis.rawPartialSum h N x

def initialSum_zeroType : Prop :=
  ∀ {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {e : ℕ → E} (h : C15Basis.IsRawSchauderBasis (𝕜 := 𝕜) e) (x : E),
    initialSumValue h 0 x = 0

def HasUnconditionalExpansionType :=
  ∀ {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E],
    (ℕ → E) → (ℕ → 𝕜) → E → Prop

def HasUnconditionalExpansionValue : HasUnconditionalExpansionType :=
  fun {_ _} _ _ _ e a x => C15Unconditional.HasUnconditionalSum (fun i => a i • e i) x

def IsUnconditionalBasisValue : IsSchauderBasisType :=
  fun {𝕜 _} _ _ _ e =>
    ∃ h : C15Basis.IsRawSchauderBasis (𝕜 := 𝕜) e,
      ∀ x, HasUnconditionalExpansionValue e (C15Basis.rawCoordinates h x) x

end JointAnalysis.AN08.Bases.Spec
