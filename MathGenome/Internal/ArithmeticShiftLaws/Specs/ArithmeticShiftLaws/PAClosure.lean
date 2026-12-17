import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PhaseClass
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.ContinuousMap.CompactlySupported

open Filter
open scoped BigOperators ComplexConjugate

namespace ArithmeticShiftLaws.PAClosureSpec

open CoreSpec PhaseClassSpec

def phaseApproximable_addStatement : Prop :=
  ∀ (N : ℕ → ℕ) (_ : IsCutoffSequence N) (S T : ℕ → ℕ → ℂ),
    IsPhaseApproximable N S → IsPhaseApproximable N T →
    IsPhaseApproximable N (fun j n => S j n + T j n)

def phaseApproximable_smulStatement : Prop :=
  ∀ (N : ℕ → ℕ) (_ : IsCutoffSequence N) (a : ℂ) (T : ℕ → ℕ → ℂ),
    IsPhaseApproximable N T → IsPhaseApproximable N (fun j n => a * T j n)

def phaseApproximable_linearCombinationStatement : Prop :=
  ∀ (N : ℕ → ℕ) (_ : IsCutoffSequence N) (k : ℕ)
    (a : Fin k → ℂ) (T : Fin k → ℕ → ℕ → ℂ),
    (∀ i, IsPhaseApproximable N (T i)) →
    IsPhaseApproximable N (fun j n => ∑ i, a i * T i j n)

def phaseApproximable_conjStatement : Prop :=
  ∀ (N : ℕ → ℕ) (_ : IsCutoffSequence N) (T : ℕ → ℕ → ℂ),
    IsPhaseApproximable N T → IsPhaseApproximable N (fun j n => conj (T j n))

def phaseApproximable_mulStatement : Prop :=
  ∀ (N : ℕ → ℕ) (_ : IsCutoffSequence N) (S T : ℕ → ℕ → ℂ),
    IsPhaseApproximable N S → IsPhaseApproximable N T →
    IsPhaseApproximable N (fun j n => S j n * T j n)

def phaseApproximable_of_meanApproxStatement : Prop :=
  ∀ (N : ℕ → ℕ) (_ : IsCutoffSequence N) (T : ℕ → ℕ → ℂ),
    IsUniformlyBounded T →
    (∀ ε : ℝ, 0 < ε → ∃ S : ℕ → ℕ → ℂ, IsPhaseApproximable N S ∧
      limsup (fun j => prefixAverage (N j) (fun n => ‖T j n - S j n‖)) atTop < ε) →
    IsPhaseApproximable N T

def phaseApproximationTests_piStatement : Prop :=
  ∀ (N : ℕ → ℕ) (hN : IsCutoffSequence N) (k : ℕ) (X : Fin k → ℕ → ℕ → ℂ),
    (∀ i, InPhaseApproximationClass N hN (X i)) →
    PhaseApproximationTests N (fun j n i => X i j n)

def phaseApproximationTests_of_compactSupportStatement : Prop :=
  ∀ (N : ℕ → ℕ) (hN : IsCutoffSequence N) (X : ℕ → ℕ → ℂ),
    IsTight N hN X →
    (∀ ψ : C(ℂ, ℂ), HasCompactSupport ψ →
      IsPhaseApproximable N (fun j n => ψ (X j n))) →
    PhaseApproximationTests N X

def phaseApproximationTests_of_onePointStatement : Prop :=
  ∀ (N : ℕ → ℕ) (hN : IsCutoffSequence N) (X : ℕ → ℕ → ℂ),
    IsTight N hN X →
    (∀ ψ : C(OnePoint ℂ, ℂ),
      IsPhaseApproximable N (fun j n => ψ (X j n : OnePoint ℂ))) →
    PhaseApproximationTests N X

end ArithmeticShiftLaws.PAClosureSpec
