import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C03_BASIS

/-! AN08-C03-BASIS, paper.tex 7449–7459. The predicates specialize to both
real and complex Banach spaces. Index zero is the first basis vector. -/
noncomputable section
open ExpandedFA.P1
namespace JointAnalysis.AN08.Bases

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

abbrev IsSchauderBasis (e : ℕ → E) : Prop :=
  C15Basis.IsRawSchauderBasis (𝕜 := 𝕜) e

abbrev IsBasicSequence (e : ℕ → E) : Prop :=
  EquivalentBases.Spec.IsBasicSequence (𝕜 := 𝕜) e

variable {e : ℕ → E}

abbrev coordinates (h : IsSchauderBasis (𝕜 := 𝕜) e) (x : E) : ℕ → 𝕜 :=
  C15Basis.rawCoordinates h x

abbrev initialSum (h : IsSchauderBasis (𝕜 := 𝕜) e) (N : ℕ) (x : E) : E :=
  C15Basis.rawPartialSum h N x

@[simp] theorem initialSum_zero (h : IsSchauderBasis (𝕜 := 𝕜) e) (x : E) :
    initialSum h 0 x = 0 := by
  change (∑ i ∈ Finset.range 0, coordinates h x i • e i) = 0
  simp

def HasUnconditionalExpansion (e : ℕ → E) (a : ℕ → 𝕜) (x : E) : Prop :=
  C15Unconditional.HasUnconditionalSum (fun i => a i • e i) x

def IsUnconditionalBasis (e : ℕ → E) : Prop :=
  ∃ h : IsSchauderBasis (𝕜 := 𝕜) e, ∀ x, HasUnconditionalExpansion e (coordinates h x) x

end JointAnalysis.AN08.Bases
