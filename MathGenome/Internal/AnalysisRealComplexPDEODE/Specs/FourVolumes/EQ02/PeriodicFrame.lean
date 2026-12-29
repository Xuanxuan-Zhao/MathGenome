import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Linear
import MathGenome.Internal.ODEDynamics.Specs.D13Unified.Ch08.Monodromy
import MathGenome.Internal.ODEDynamics.Specs.D13Unified.Ch08.RealFloquetCounterexample

open FourVolumes.EQ02 D13Unified.Ch08.Monodromy
open scoped Matrix.Norms.Operator
namespace Specs.FourVolumes.EQ02.PeriodicFrame

def transport : Prop :=
  ∀ {𝕂 : Type} [RCLike 𝕂] {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) 𝕂)
    (T : ℝ), Continuous A → 0 < T → Function.Periodic A T →
    (∀ t s, evolution wholeTime A (t + T) (s + T) = evolution wholeTime A t s) ∧
    ∀ s, IsUnit (evolution wholeTime A s 0) ∧
      evolution wholeTime A (s + T) s =
        evolution wholeTime A s 0 * evolution wholeTime A T 0 * (evolution wholeTime A s 0)⁻¹

def complexFrame : Prop :=
  ∀ {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℂ) (T : ℝ),
    Continuous A → 0 < T → Function.Periodic A T →
    ∃ (B : Matrix (Fin n) (Fin n) ℂ) (P : ℝ → Matrix (Fin n) (Fin n) ℂ),
      ContDiff ℝ 1 P ∧ (∀ t, IsUnit (P t)) ∧ Function.Periodic P T ∧
      ∀ t, evolution wholeTime A t 0 = P t * linearExponential B t

def realFrame : Prop :=
  ∀ {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ),
    Continuous A → 0 < T → Function.Periodic A T →
    ∃ (B : Matrix (Fin n) (Fin n) ℝ) (P : ℝ → Matrix (Fin n) (Fin n) ℝ),
      ContDiff ℝ 1 P ∧ (∀ t, IsUnit (P t)) ∧ Function.Periodic P (2 * T) ∧
      ∀ t, evolution wholeTime A t 0 = P t * linearExponential B t

open _root_.D13Unified.Ch08.RealFloquetCounterexample in
def obstruction : Prop :=
  Specs.D13Unified.Ch08.RealFloquetCounterexample.Counterexample ∧
  (∀ t, X t = evolution wholeTime A t 0) ∧
  (∀ t, X (t + 1) = X t * M) ∧
  ∀ t, deriv X t * (X t)⁻¹ = A t

end Specs.FourVolumes.EQ02.PeriodicFrame
