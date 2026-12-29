import Mathlib.Analysis.Complex.Basic

namespace Specs.FourVolumes.AN01.C03_03

universe u

def compactBounded : Prop :=
  ∀ {X : Type u} [MetricSpace X] {K : Set X}, IsCompact K → K.Nonempty →
    (∀ f : K → ℝ, Continuous f → ∃ M : ℝ, ∀ x, ‖f x‖ ≤ M) ∧
    (∀ f : K → ℂ, Continuous f → ∃ M : ℝ, ∀ x, ‖f x‖ ≤ M)

def compactExtrema : Prop :=
  ∀ {X : Type u} [MetricSpace X] {K : Set X}, IsCompact K → K.Nonempty →
    ∀ f : K → ℝ, Continuous f → ∃ p q : K, ∀ x, f p ≤ f x ∧ f x ≤ f q

def intervalValues : Prop :=
  ∀ {a b : ℝ} (hab : a ≤ b) (f : Set.Icc a b → ℝ), Continuous f →
    ∀ y : ℝ, y ∈ Set.uIcc (f ⟨a, le_rfl, hab⟩) (f ⟨b, hab, le_rfl⟩) →
      ∃ x, f x = y

end Specs.FourVolumes.AN01.C03_03
