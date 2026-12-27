import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C03_BASIS
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.P1.C15Canonical
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.FunctionSpaces.SequenceDuals

/-! AN08-C04-CANONICAL. Index zero denotes the first coordinate.
The duality predicates include absolute convergence, bilinear evaluation,
and the inverse formula by evaluation on unit vectors. -/
open scoped ENNReal
open ExpandedFA.P1 ExpandedFA.P1.C01SequenceSpaces ExpandedFA.FunctionSpaces
universe u
namespace JointAnalysis.AN08.Canonical.Spec

def lpBasis : Prop :=
  ∀ (𝕜 : Type u) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ →
    Bases.Spec.IsUnconditionalBasisValue (𝕜 := 𝕜)
      (fun n => lp.single (E := fun _ : ℕ => 𝕜) p n 1) ∧
    (∀ n : ℕ, ‖lp.single (E := fun _ : ℕ => 𝕜) p n 1‖ = 1) ∧
    ∀ A : Set ℕ, ∃ P : SequenceLp 𝕜 p →L[𝕜] SequenceLp 𝕜 p,
      ‖P‖ ≤ 1 ∧ ∀ x n, P x n = A.indicator (fun i => x i) n

def c0Basis : Prop :=
  ∀ (𝕜 : Type u) [RCLike 𝕜],
    Bases.Spec.IsUnconditionalBasisValue (𝕜 := 𝕜) (C15Canonical.Spec.c0Unit 𝕜) ∧
    (∀ n, ‖C15Canonical.Spec.c0Unit 𝕜 n‖ = 1) ∧
    ∀ A : Set ℕ, ∃ P : SequenceC0 𝕜 →L[𝕜] SequenceC0 𝕜,
      ‖P‖ ≤ 1 ∧ ∀ x n, (P x).val n = A.indicator (fun i => x.val i) n

def duality : Prop :=
  SequenceDuals.Spec.C0Duality.{u} ∧ SequenceDuals.Spec.LpDuality.{u} ∧
    SequenceDuals.Spec.L1Duality.{u}

def noBasis : Prop := C15Canonical.Spec.LInfinityNoBasis.{u}

end JointAnalysis.AN08.Canonical.Spec
