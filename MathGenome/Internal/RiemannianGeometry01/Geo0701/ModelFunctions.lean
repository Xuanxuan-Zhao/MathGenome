import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ModelFunctions

set_option autoImplicit false

noncomputable section

open scoped ENNReal

namespace Geo0701.ModelFunctions

/-- The constant-curvature radial sine from the polar metric. -/
abbrev s : ℝ → ℝ → ℝ := P202.ConstantCurvaturePolarData.s

/-- The companion function, equal to the radial derivative of `s`. -/
abbrev companion : ℝ → ℝ → ℝ := P202.ConstantCurvaturePolarData.c

/-- The radius `bₖ`, finite in positive curvature and infinite otherwise. -/
abbrev b : ℝ → ℝ≥0∞ := P202.PolarIntegrationData.rho

/-- The open interval of positive radii below `bₖ`. -/
abbrev comparisonInterval : ℝ → Set ℝ := P202.PolarComparisonData.comparisonInterval

/-- The comparison cotangent on `comparisonInterval k`, represented by
the real quotient on the ambient line. -/
def comparisonCotangent (k t : ℝ) : ℝ := companion k t / s k t

/-- The modified distance function on the real line, with oriented integration. -/
def m (k t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, s k u

theorem mem_comparisonInterval (k t : ℝ) :
    t ∈ comparisonInterval k ↔ 0 < t ∧ ENNReal.ofReal t < b k := by
  change (0 < t ∧ (0 < k → t < Real.pi / Real.sqrt k)) ↔
    0 < t ∧ ENNReal.ofReal t < P202.PolarIntegrationData.rho k
  by_cases hk : 0 < k
  · have hb : 0 < Real.pi / Real.sqrt k :=
      div_pos Real.pi_pos (Real.sqrt_pos.2 hk)
    simp [P202.PolarIntegrationData.rho, hk, ENNReal.ofReal_lt_ofReal_iff hb]
  · simp [P202.PolarIntegrationData.rho, hk]

end Geo0701.ModelFunctions
