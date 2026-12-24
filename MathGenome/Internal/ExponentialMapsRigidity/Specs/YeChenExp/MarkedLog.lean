import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Base
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Exp
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Planar

open Set Function
open scoped unitInterval

namespace Specs.YeChenExp.MarkedLog

abbrev IsMarkedInverseBranch_type := ℂ → Set ℂ → ℕ → ℂ → ℂ → (ℂ → ℂ) → Prop

/-- An inverse branch of the indicated iterate on the domain, with its chosen value
at the base point. The representative is total and uniqueness is on the domain. -/
def IsMarkedInverseBranch : IsMarkedInverseBranch_type :=
  fun c U k w x g =>
    w ∈ U ∧ g w = x ∧ Base.UnivalentOn U g ∧
      EqOn ((Exp.f c)^[k] ∘ g) id U

def exists_markedInverseBranch_type : Prop :=
  ∀ {c : ℂ}, c ≠ 0 → ∀ {U : Set ℂ}, D12Complex.IsDomain U → SimplyConnectedSpace U →
    ∀ {k : ℕ}, (∀ j < k, Exp.a c j ∉ U) →
      ∀ {w x : ℂ}, w ∈ U → (Exp.f c)^[k] x = w →
        ∃ g : ℂ → ℂ, IsMarkedInverseBranch c U k w x g ∧
          (Exp.a c k ∉ U → ∀ z ∈ U, g z ≠ 0) ∧
          ∀ h : ℂ → ℂ, IsMarkedInverseBranch c U k w x h → EqOn h g U

/-- A prescribed history extends at every lag, using one logarithm per step.
Avoiding the orbit point at a lag forces the lift at that lag to omit zero. -/
def exists_markedInverseHistory_type : Prop :=
  ∀ {c : ℂ}, c ≠ 0 → ∀ {U : Set ℂ}, D12Complex.IsDomain U → SimplyConnectedSpace U →
    ∀ {k : ℕ}, (∀ j < k, Exp.a c j ∉ U) →
      ∀ x : ℕ → ℂ, x 0 ∈ U → (∀ j < k, Exp.f c (x (j + 1)) = x j) →
        ∃ g : ℕ → ℂ → ℂ,
          (∀ j ≤ k, IsMarkedInverseBranch c U j (x 0) (x j) (g j) ∧
            (Exp.a c j ∉ U → ∀ z ∈ U, g j z ≠ 0) ∧
            ∀ h : ℂ → ℂ, IsMarkedInverseBranch c U j (x 0) (x j) h → EqOn h (g j) U) ∧
          (∀ j < k, EqOn (Exp.f c ∘ g (j + 1)) (g j) U)

/-- Agreement on a connected portion of overlap from a single common value. -/
def iterate_lifts_eqOn_type : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {c : ℂ}, c ≠ 0 → ∀ k : ℕ,
    ∀ {U : Set X} {w : X} {g h : X → ℂ}, IsPreconnected U → w ∈ U →
      ContinuousOn g U → ContinuousOn h U →
      EqOn ((Exp.f c)^[k] ∘ g) ((Exp.f c)^[k] ∘ h) U →
      g w = h w → EqOn g h U

/-- Continuations along a common path with the same initial inverse value agree
at every time, even when given by different local branches along the path. -/
def inverseContinuation_unique_type : Prop :=
  ∀ {c : ℂ}, c ≠ 0 → ∀ k : ℕ, ∀ {w z : ℂ} (γ : Path w z)
    {g h : I → ℂ}, Continuous g → Continuous h →
    (∀ t, (Exp.f c)^[k] (g t) = γ t) →
    (∀ t, (Exp.f c)^[k] (h t) = γ t) →
    g 0 = h 0 → g = h

end Specs.YeChenExp.MarkedLog
