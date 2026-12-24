import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Base

namespace Specs.YeChenExp.LBandMargin

open Set

/-- The uniform modulus deficit on the closed band and the neighborhood on its
inner side. The image condition on the closure expresses compact containment
and the inverse-coordinate inequality, using injectivity of the half-plane map. -/
def band_margin_type : Prop :=
  ∀ (P : ℂ → ℂ), Base.UnivalentOn {Z : ℂ | 0 < Z.re} P →
    (∀ Z : ℂ, 0 < Z.re → P Z ≠ 0) →
    ∀ (Z₀ : ℂ) (Xminus X Xplus : ℝ), 0 < Xminus → Xminus < X → X < Xplus →
      Xplus < Z₀.re → X < Xplus - X →
      ∃ (η : ℝ) (U : Set ℂ),
        0 < η ∧ η < ‖P Z₀‖ ∧
        (∀ u ∈ Icc Xminus Xplus,
          sInf (range fun Y : ℝ => ‖P ((u : ℂ) + (Y : ℂ) * Complex.I)‖)
            < ‖P Z₀‖ - 2 * η) ∧
        IsOpen U ∧ P Z₀ ∈ U ∧ IsCompact (closure U) ∧
        closure U ⊆ P '' {Z : ℂ | Xplus < Z.re}

end Specs.YeChenExp.LBandMargin
