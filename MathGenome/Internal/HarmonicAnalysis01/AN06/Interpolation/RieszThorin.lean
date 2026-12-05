import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Interpolation.RieszThorin
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Interpolation.RieszThorin

open scoped ENNReal

universe u v

namespace AN06.Interpolation

open ExpandedFA.Interpolation.RieszThorinSpec (Interpolates)

private theorem one_le_of_interpolates {r₀ r₁ r : ℝ≥0∞} {θ : ℝ}
    (h₀ : 1 ≤ r₀) (h₁ : 1 ≤ r₁) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hr : Interpolates r₀ r₁ r θ) : 1 ≤ r := by
  apply ENNReal.inv_le_one.mp
  rw [hr]
  calc
    _ ≤ ENNReal.ofReal (1 - θ) * 1 + ENNReal.ofReal θ * 1 :=
      add_le_add (mul_le_mul_right (ENNReal.inv_le_one.mpr h₀) _)
        (mul_le_mul_right (ENNReal.inv_le_one.mpr h₁) _)
    _ = 1 := by
      rw [mul_one, mul_one, ← ENNReal.ofReal_add (sub_nonneg.mpr hθ₁) hθ₀,
        sub_add_cancel, ENNReal.ofReal_one]

/-- The sharp norm estimate for the restriction of the common-domain operator. -/
theorem riesz_thorin : Specs.AN06.Interpolation.RieszThorin.Statement.{u,v} := by
  intro X Y _ _ μ ν _ _ p₀ p₁ q₀ q₁ p q _ _ _ _ θ M₀ M₁
    hθ₀ hθ₁ hM₀ hM₁ hp hq T hT₀ hT₁ f
  have : Fact (1 ≤ p) :=
    ⟨one_le_of_interpolates Fact.out Fact.out hθ₀.le hθ₁.le hp⟩
  have : Fact (1 ≤ q) :=
    ⟨one_le_of_interpolates Fact.out Fact.out hθ₀.le hθ₁.le hq⟩
  exact ExpandedFA.Interpolation.riesz_thorin μ ν p₀ p₁ q₀ q₁ p q θ M₀ M₁
    hθ₀ hθ₁ hM₀ hM₁ hp hq T hT₀ hT₁ f

end AN06.Interpolation
