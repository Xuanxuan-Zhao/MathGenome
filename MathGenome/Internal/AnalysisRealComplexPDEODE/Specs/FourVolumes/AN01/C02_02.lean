import Mathlib.Analysis.Complex.Basic

open Filter Topology

namespace Specs.FourVolumes.AN01.C02_02

def monotoneLimit : Prop :=
  ∀ a : ℕ → ℝ, Monotone a → BddAbove (Set.range a) →
    Tendsto a atTop (𝓝 (sSup (Set.range a)))

def antitoneLimit : Prop :=
  ∀ a : ℕ → ℝ, Antitone a → BddBelow (Set.range a) →
    Tendsto a atTop (𝓝 (sInf (Set.range a)))

def realSubsequence : Prop :=
  ∀ a : ℕ → ℝ, (∃ M : ℝ, ∀ n, |a n| ≤ M) →
    ∃ (L : ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (a ∘ φ) atTop (𝓝 L)

def complexSubsequence : Prop :=
  ∀ a : ℕ → ℂ, (∃ M : ℝ, ∀ n, ‖a n‖ ≤ M) →
    ∃ (L : ℂ) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (a ∘ φ) atTop (𝓝 L)

end Specs.FourVolumes.AN01.C02_02
