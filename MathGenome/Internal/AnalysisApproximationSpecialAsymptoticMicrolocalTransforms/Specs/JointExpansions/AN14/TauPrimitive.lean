import Mathlib.Analysis.Complex.HasPrimitives

open Filter Topology

namespace JointExpansions.AN14

/-- Regularity of the meromorphic germ, ignoring the assigned value at the center. -/
def RegularGerm (H : ℂ → ℂ) (a : ℂ) : Prop :=
  ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧ H =ᶠ[𝓝[≠] a] g

/-- Local Laurent description on the whole plane. Every nonregular germ
has principal part exactly 1/(z-a). -/
def UnitResiduePoles (H : ℂ → ℂ) : Prop :=
  ∀ a, ¬ RegularGerm H a → ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧
    H =ᶠ[𝓝[≠] a] fun z => (z - a)⁻¹ + g z

def EntireTau (H f : ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧ (∃ z, f z ≠ 0) ∧
    ∀ a, (fun z => deriv f z / f z) =ᶠ[𝓝[≠] a] H

def tauPrimitiveStatement : Prop :=
  ∀ H : ℂ → ℂ, UnitResiduePoles H →
    ∃ f, EntireTau H f ∧
      (∀ a, f a = 0 ↔ ¬ RegularGerm H a) ∧
      (∀ a, f a = 0 → deriv f a ≠ 0) ∧
      ∀ g, EntireTau H g → ∃ c : ℂ, c ≠ 0 ∧ ∀ z, g z = c * f z

end JointExpansions.AN14
