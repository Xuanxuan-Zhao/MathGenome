import Mathlib.Analysis.Complex.Norm

namespace LocalUniformity.WidthSpec

abbrev deltaType := ℝ

abbrev rho0Type := ℝ → ℝ

/-- The fixed width Δ in Result Z. -/
noncomputable def delta : deltaType := 1 / 48

/-- The parameter ρ₀ as a function of the strip width. -/
noncomputable def rho0 : rho0Type := fun Δ => min (Δ / 2) (1 / 16)

def rho0PositiveStatement : Prop :=
  ∀ Δ : ℝ, 0 < Δ → 0 < rho0 Δ

def rho0AtDeltaStatement : Prop :=
  rho0 delta = 1 / 96

/-- Even the boundary of the disk in the prime kernel argument is in the open half-plane. -/
def diskSubsetStatement : Prop :=
  ∀ t : ℝ,
    Metric.closedBall ((2 : ℂ) + (t : ℂ) * Complex.I) (1 + 3 * rho0 delta / 2) ⊆
      {s : ℂ | 1 - delta < s.re}

end LocalUniformity.WidthSpec
