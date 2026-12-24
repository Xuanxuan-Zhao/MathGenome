import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CEnergyDef

namespace Specs.YeChenExp.CCommonCount

open Set
open scoped ENNReal

/-- The balls about active marks at a set of lags in one short interval have
logarithmically bounded multiplicity in any common domain with the stated radius bounds. -/
def commonDomain_multiplicity_type : Prop := by
  classical
  exact ∀ (a : ℝ), 0 < a →
    ∃ κ₀ : ℝ, 0 < κ₀ ∧
      ∀ M : ℝ, 1 ≤ M →
        ∃ C : ℝ, 0 < C ∧
          ∀ (c : ℂ) (Γ : Set ℂ) (x : ℂ) (q m lo hi lo' hi' : ℕ)
            (η θ κ C₀ : ℝ) (V : Set ℂ) (S : Finset ℕ),
            0 < η → CEnergyDef.ShortIntervalMultiplicityBound c Γ x q m lo hi η M →
            lo ≤ lo' → lo' ≤ hi' → hi' ≤ hi →
            (hi' : ℝ) ≤ (1 + η) * (lo' : ℝ) →
            S ⊆ Finset.Icc lo' hi' →
            IsOpen V → IsSimplyConnected V → V ≠ univ →
            0 < θ → θ ≤ 1 → 0 < κ → κ ≤ κ₀ → Real.exp 1 ≤ C₀ →
            (∀ t ∈ S,
              0 ∈ CPuzzleDef.lagPiece c Γ x q m t ∧
              CPuzzleDef.lagPoint c x q t ∈ V ∧
              a * θ * Geometry.conformalRadius V (CPuzzleDef.lagPoint c x q t) ≤
                CHeightDef.lagRadius c Γ x q m t ∧
              CHeightDef.lagRadius c Γ x q m t ≤
                Geometry.conformalRadius V (CPuzzleDef.lagPoint c x q t)) →
            ∀ w : ℂ,
              (↑(S.filter (fun t => w ∈ Geometry.hyperbolicBall V
                (CPuzzleDef.lagPoint c x q t) (ENNReal.ofReal (κ * θ)))).card : ℝ) ≤
                C * Real.log (C₀ / θ)

end Specs.YeChenExp.CCommonCount
