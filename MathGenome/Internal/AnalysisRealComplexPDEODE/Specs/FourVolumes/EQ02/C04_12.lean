import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.PeriodicFrame
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C04_04

open FourVolumes.EQ02 D13Unified.Ch08.Monodromy
open scoped Matrix Matrix.Norms.Operator
namespace Specs.FourVolumes.EQ02.C04_12

def forcing : Prop :=
  ∀ {𝕂 : Type} [RCLike 𝕂] {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) 𝕂)
    (b : ℝ → Fin n → 𝕂) (T s : ℝ), Continuous A → Continuous b → 0 < T →
    Function.Periodic A T → Function.Periodic b T →
    let M := evolution wholeTime A (s + T) s
    let d := ∫ r in s..s+T, evolution wholeTime A (s + T) r *ᵥ b r
    let L := Matrix.toLin' (1 - M)
    let admissible := fun ξ => ∃ x, LinearIVP wholeTime A b x s ξ ∧ Function.Periodic x T
    (∀ x ξ, LinearIVP wholeTime A b x s ξ →
      (Function.Periodic x T ↔ (1 - M) *ᵥ ξ = d)) ∧
    (¬ Module.End.HasEigenvalue (Matrix.toLin' M) 1 →
      ∃! x, LinearSolution wholeTime A b x ∧ Function.Periodic x T) ∧
    ((∃ x, LinearSolution wholeTime A b x ∧ Function.Periodic x T) ↔
      d ∈ LinearMap.range L) ∧
    ∀ ξ, admissible ξ → ∀ η, admissible η ↔ η - ξ ∈ LinearMap.ker L

def frames : Prop :=
  PeriodicFrame.transport ∧ PeriodicFrame.complexFrame ∧ PeriodicFrame.realFrame

end Specs.FourVolumes.EQ02.C04_12
