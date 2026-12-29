import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Normed.Group.AddCircle

noncomputable section
open Real
namespace JointExpansions.AN13

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- The set U of maximum-error points. -/
def activeSet (e : C(K, ℝ)) : Set K := {x | |e x| = ‖e‖}

/-- The normalized error, used on U for positive uniform error. -/
def activeSign (e : C(K, ℝ)) (x : K) : ℝ := e x / ‖e‖

/-- Condition (3) of C01-ACTIVE, with dimension computed from V. -/
def HasCertificate (V : Submodule ℝ C(K, ℝ)) [FiniteDimensional ℝ V]
    (e : C(K, ℝ)) : Prop :=
  0 < ‖e‖ ∧ ∃ (s : ℕ) (x : Fin s → K) (w : Fin s → ℝ),
    s ≤ Module.finrank ℝ V + 1 ∧ Function.Injective x ∧
    (∀ j, x j ∈ activeSet e) ∧ (∀ j, 0 < w j) ∧ (∑ j, w j) = 1 ∧
    ∀ h ∈ V, (∑ j, w j * activeSign e (x j) * h (x j)) = 0

/-- Increasing nodes in the closed interval, indexed starting at zero. -/
def HasIntervalAlternant {a b : ℝ} (e : C(Set.Icc a b, ℝ)) (m : ℕ) : Prop :=
  0 < ‖e‖ ∧ 0 < m ∧ ∃ (x : Fin m → Set.Icc a b) (ε : ℝ),
    StrictMono x ∧ (ε = 1 ∨ ε = -1) ∧
    ∀ j, e (x j) = ε * (-1) ^ j.val * ‖e‖

local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

/-- Increasing lifts in one half-open turn give distinct cyclically ordered
nodes. Even length enforces the sign change back to the first node. -/
def HasCircleAlternant (e : C(AddCircle (2 * π), ℝ)) (m : ℕ) : Prop :=
  0 < ‖e‖ ∧ 0 < m ∧ Even m ∧ ∃ (a : ℝ) (t : Fin m → ℝ) (ε : ℝ),
    StrictMono t ∧ (∀ j, t j ∈ Set.Ico a (a + 2 * π)) ∧
    (ε = 1 ∨ ε = -1) ∧
    ∀ j, e (t j : AddCircle (2 * π)) = ε * (-1) ^ j.val * ‖e‖

namespace Expected

def activeSetType := ∀ {X : Type*} [TopologicalSpace X] [CompactSpace X], C(X, ℝ) → Set X
def activeSignType := ∀ {X : Type*} [TopologicalSpace X] [CompactSpace X], C(X, ℝ) → X → ℝ
def HasCertificateType := ∀ {X : Type*} [TopologicalSpace X] [CompactSpace X]
  (V : Submodule ℝ C(X, ℝ)) [FiniteDimensional ℝ V], C(X, ℝ) → Prop
def HasIntervalAlternantType := ∀ {a b : ℝ}, C(Set.Icc a b, ℝ) → ℕ → Prop
def HasCircleAlternantType := C(AddCircle (2 * π), ℝ) → ℕ → Prop

end Expected
end JointExpansions.AN13
