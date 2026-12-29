import Mathlib.Analysis.Complex.Basic

namespace JointExpansions.AN13

/-- Ordinary uniform interval modulus, used for nonnegative radii. -/
noncomputable def intervalModulus {E : Type} [NormedAddCommGroup E]
    (a b : ℝ) (f : ℝ → E) (t : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x ∈ Set.Icc a b, ∃ y ∈ Set.Icc a b,
    |x - y| ≤ t ∧ r = ‖f x - f y‖}

namespace Expected

def modulusType := ∀ {E : Type} [NormedAddCommGroup E], ℝ → ℝ → (ℝ → E) → ℝ → ℝ

def subdivision : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] {a b : ℝ}, a < b →
    ∀ (f : ℝ → E), ContinuousOn f (Set.Icc a b) →
    ∀ {δ : ℝ}, 0 < δ → ∀ {x y : ℝ}, x ∈ Set.Icc a b → y ∈ Set.Icc a b →
      ‖f x - f y‖ ≤ (1 + |x - y| / δ) * intervalModulus a b f δ

end Expected
end JointExpansions.AN13
