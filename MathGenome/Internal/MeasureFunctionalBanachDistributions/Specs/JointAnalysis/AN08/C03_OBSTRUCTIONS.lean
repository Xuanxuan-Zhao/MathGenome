import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C03_BASIS
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.P1.UnconditionalReflexivity

open ExpandedFA.P1 EquivalentBases.Spec DualBasisBasicity.Spec
open UnconditionalL1Obstruction.Spec (ContainsClosedL1)
open UnconditionalC0Obstruction.Spec (ContainsC0)

namespace JointAnalysis.AN08.Obstructions.Spec
universe u v

/-- AN08-C03-OBSTRUCTIONS in the space of the basis. The continuous
coordinates belong to the given sequence by uniqueness of expansions. -/
def basis : Prop :=
  ∀ {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E] {e : ℕ → E},
    Bases.Spec.IsUnconditionalBasisValue (𝕜 := 𝕜) e →
    ∃ b : SchauderBasis 𝕜 E, b.basis = e ∧
      (IsShrinking b ↔ ¬ ContainsClosedL1 𝕜 E) ∧
      (dualSpan b = ⊤ ↔ ¬ ContainsClosedL1 𝕜 E) ∧
      (IsBoundedlyComplete (𝕜 := 𝕜) e ↔ ¬ ContainsC0 𝕜 E) ∧
      (C04CanonicalMap.Spec.IsReflexiveValue 𝕜 E ↔
        ¬ ContainsC0 𝕜 E ∧ ¬ ContainsClosedL1 𝕜 E)

/-- The same criteria on the actual closed span, even for a proper subspace. -/
def onClosedSpan : Prop :=
  ∀ {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E] (e : ℕ → E),
    let X := closedSpan (𝕜 := 𝕜) e
    let x := spanVector (𝕜 := 𝕜) e
    Bases.Spec.IsUnconditionalBasisValue (𝕜 := 𝕜) x →
    ∃ b : SchauderBasis 𝕜 X, b.basis = x ∧
      (IsShrinking b ↔ ¬ ContainsClosedL1 𝕜 X) ∧
      (dualSpan b = ⊤ ↔ ¬ ContainsClosedL1 𝕜 X) ∧
      (IsBoundedlyComplete (𝕜 := 𝕜) x ↔ ¬ ContainsC0 𝕜 X) ∧
      (C04CanonicalMap.Spec.IsReflexiveValue 𝕜 X ↔
        ¬ ContainsC0 𝕜 X ∧ ¬ ContainsClosedL1 𝕜 X)

end JointAnalysis.AN08.Obstructions.Spec
