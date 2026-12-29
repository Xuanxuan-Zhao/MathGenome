import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Topology.UnitInterval

open Set Metric Filter Topology
namespace JointExpansions.AN14.Linear

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Matrix action represented as a continuous linear endomorphism. -/
def Solves (A : P × ℂ → E →L[ℂ] E) (V : Set P) (U : Set ℂ) (Y : P × ℂ → E) : Prop :=
  DifferentiableOn ℂ Y (V ×ˢ U) ∧
  ∀ p ∈ V, ∀ z ∈ U, HasDerivAt (fun w => Y (p,w)) (A (p,z) (Y (p,z))) z

def Along (A : P × ℂ → E →L[ℂ] E) (V : Set P) (U : Set ℂ)
    (γ : unitInterval → ℂ) (Y : unitInterval → P × ℂ → E) : Prop :=
  ∀ t, (∃ r : ℝ, 0 < r ∧ ball (γ t) r ⊆ U ∧ Solves A V (ball (γ t) r) (Y t)) ∧
    ∀ᶠ s in 𝓝 t, ∀ p ∈ V, (fun z => Y s (p,z)) =ᶠ[𝓝 (γ s)] (fun z => Y t (p,z))

def uniqueType : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {U : Set ℂ} {A : ℂ → E →L[ℂ] E} {Y Z : ℂ → E} {a : ℂ},
    IsOpen U → IsPreconnected U → ContinuousOn A U → a ∈ U →
    (∀ z ∈ U, HasDerivAt Y (A z (Y z)) z) →
    (∀ z ∈ U, HasDerivAt Z (A z (Z z)) z) → Y a = Z a → EqOn Y Z U

def diskType : Prop :=
  ∀ {P E : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {V : Set P} {c a : ℂ} {r : ℝ} {A : P × ℂ → E →L[ℂ] E} {b : P → E},
    IsOpen V → a ∈ ball c r → DifferentiableOn ℂ A (V ×ˢ ball c r) →
    DifferentiableOn ℂ b V →
    ∃ Y, Solves A V (ball c r) Y ∧ ∀ p ∈ V, Y (p,a) = b p

def pathType : Prop :=
  ∀ {P E : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {V : Set P} {U : Set ℂ} {A : P × ℂ → E →L[ℂ] E} {b : P → E}
    {γ : unitInterval → ℂ}, IsOpen V → IsOpen U → DifferentiableOn ℂ A (V ×ˢ U) →
    DifferentiableOn ℂ b V → Continuous γ → (∀ t, γ t ∈ U) →
    ∃ Y, Along A V U γ Y ∧ (∀ p ∈ V, Y 0 (p,γ 0) = b p) ∧
      ∀ Z, Along A V U γ Z → ∀ p ∈ V, Z 0 (p,γ 0) = b p →
        ∀ t, (fun z => Y t (p,z)) =ᶠ[𝓝 (γ t)] (fun z => Z t (p,z))

end JointExpansions.AN14.Linear
