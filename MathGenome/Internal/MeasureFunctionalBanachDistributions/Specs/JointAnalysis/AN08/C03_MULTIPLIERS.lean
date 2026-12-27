import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C03_PROJECTIONS

open ExpandedFA.P1 C15Basis
namespace JointAnalysis.AN08.Bases.Spec

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {e : ℕ → E} (h : IsRawSchauderBasis (𝕜 := 𝕜) e)

def UniformProjections : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ s : Finset ℕ, ∃ P : E →L[𝕜] E,
    ‖P‖ ≤ B ∧ ∀ x, P x = ∑ i ∈ s, rawCoordinates h x i • e i

def UniformMultipliers : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : Finset ℕ) (a : ℕ → 𝕜), (∀ i ∈ s, ‖a i‖ ≤ 1) →
    ∃ T : E →L[𝕜] E, ‖T‖ ≤ C ∧
      ∀ x, T x = ∑ i ∈ s, a i • rawCoordinates h x i • e i

/-- R can be any upper bound, in particular the supremum of the moduli. -/
def BoundedMultipliers : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    (∀ (a : ℕ → 𝕜) (R : ℝ), (∀ i, ‖a i‖ ≤ R) →
      ∃ T : E →L[𝕜] E, ‖T‖ ≤ C * R ∧
        ∀ x, HasSum (fun i => a i • rawCoordinates h x i • e i) (T x)) ∧
    (∀ A : Set ℕ, ∃ P : E →L[𝕜] E, ‖P‖ ≤ C ∧
      (∀ x, HasSum (A.indicator (fun i => rawCoordinates h x i • e i)) (P x)) ∧
      (∀ x, P (P x) = P x) ∧
      P.range = (Submodule.span 𝕜 (e '' A)).topologicalClosure)

def multipliersType : Prop :=
  ∀ {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] {e : ℕ → E} (h : IsRawSchauderBasis (𝕜 := 𝕜) e),
    (IsUnconditionalBasisValue (𝕜 := 𝕜) e ↔ UniformProjections h) ∧
    (UniformProjections h ↔ UniformMultipliers h) ∧
    (IsUnconditionalBasisValue (𝕜 := 𝕜) e → BoundedMultipliers h)

end JointAnalysis.AN08.Bases.Spec
