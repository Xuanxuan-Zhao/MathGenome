import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Stability

open Set FourVolumes.EQ02
namespace Specs.FourVolumes.EQ02
universe u

def changeClockType : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} {f : ℝ → E → E} {ref : ℝ → E},
    StabilityReference U f ref → LocalStateLipschitzOnTime (Ici 0) U f →
    ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
    let V := ErrorDomain U ref
    let g := ErrorField f ref
    (StableAt V g s → StableAt V g t) ∧
    (LocallyAttractiveAt V g s → LocallyAttractiveAt V g t) ∧
    (LocallyExponentiallyStableAt V g s → LocallyExponentiallyStableAt V g t) ∧
    ∃ K : ℝ, 0 < K ∧
      (∃ d : ℝ, 0 < d ∧ ∀ I z, MaximalClassicalSolution V g I z →
        t ∈ I → ‖z t‖ < d → uIcc s t ⊆ I ∧ ∀ v ∈ uIcc s t, ‖z v‖ ≤ K * ‖z t‖) ∧
      ∀ r C α : ℝ, 0 < r → 0 < C → 0 < α → ExponentialEstimateAt V g s r C α →
        ∃ d : ℝ, 0 < d ∧ ExponentialEstimateAt V g t d
          (K * max 1 C * Real.exp (α * |t - s|)) α

end Specs.FourVolumes.EQ02
