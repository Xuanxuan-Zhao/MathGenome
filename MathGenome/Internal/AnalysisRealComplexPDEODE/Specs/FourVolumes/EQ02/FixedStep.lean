import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Stability
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C04_02

open Set D13Unified FourVolumes.EQ02
open scoped Matrix.Norms.Operator
noncomputable section
namespace Specs.FourVolumes.EQ02.FixedStep

abbrev future : TimeInterval := ⟨Ici 0, nonempty_Ici, ordConnected_Ici⟩

def bounds : Prop :=
  ∀ {𝕂 : Type} [RCLike 𝕂] {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) 𝕂),
    ContinuousOn A (Ici 0) →
    UniformlyAsymptoticallyStable (Ici 0 ×ˢ univ)
      (fun t x => Matrix.toEuclideanLin (A t) x) →
    ∃ B T : ℝ, 1 ≤ B ∧ 0 < T ∧ ∀ s ≥ 0,
      euclideanOperatorNorm (evolution future A (s + T) s) ≤ 1 / 2 ∧
      ∀ t ≥ s, euclideanOperatorNorm (evolution future A t s) ≤ B ∧
        euclideanOperatorNorm (evolution future A t s) ≤
          2 * B * Real.exp (-(Real.log 2 / T) * (t - s))

def stability_iff : Prop :=
  ∀ {𝕂 : Type} [RCLike 𝕂] {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) 𝕂),
    ContinuousOn A (Ici 0) →
    (UniformlyAsymptoticallyStable (Ici 0 ×ˢ univ)
      (fun t x => Matrix.toEuclideanLin (A t) x) ↔
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ s ≥ 0, ∀ t ≥ s,
      euclideanOperatorNorm (evolution future A t s) ≤ C * Real.exp (-α * (t - s)))

end Specs.FourVolumes.EQ02.FixedStep
