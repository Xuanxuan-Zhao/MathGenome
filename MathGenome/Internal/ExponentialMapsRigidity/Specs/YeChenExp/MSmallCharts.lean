import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MVanishingData
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CInverse

noncomputable section

open Filter Function
open scoped ENNReal Topology

namespace Specs.YeChenExp.MSmallCharts

open Base CPuzzleDef CHeightDef CWidthDef CInverse

/-- The eventual estimates with prescribed comparison constants and disk radii. -/
def SmallRelativeChartEstimates (c : ℂ) (Γ : Set ℂ) (U : Limits.FreeUltrafilter)
    (m : ℕ) (x : ℕ → ℂ) (q : ℕ → ℕ) (a b M R S d : ℝ) : Prop :=
  let y := fun n => lagPoint c (x n) (q n)
  let W := fun n => relativeWidth c Γ (x n) (q n) m
  let u := fun n => lagHeight c Γ (x n) (q n) m
  (∀ᶠ n in Limits.freeFilter U,
    y n 0 ∈ centralPiece c Γ m ∧ PuzzleAdmissible c Γ (x n) (q n) m ∧
    (∀ i : ℕ, 1 ≤ i → i < q n →
      a * (Exp.b c i).toReal ≤ ‖y n i‖ ∧
      b * centralRadius c Γ (m + i) ≤ (Exp.b c i).toReal ∧
      u n i ≤ ENNReal.ofReal M) ∧
    ∀ i : ℕ, 1 ≤ i → i ≤ q n →
      (∃ h, IsLagInverse c (lagPiece c Γ (x n) (q n) m i) i (y n i)
        (logarithmicTerminal (y n 0)) (d * W n i) h) ∧
      ∀ χ ψ, IsLagRiemannPair c Γ (x n) (q n) m i χ ψ →
        let L := relativeLagMap c (x n) (q n) i χ
        lagRadius c Γ (x n) (q n) m i * ‖deriv ((Exp.f c)^[i]) (y n i)‖ /
            (2 * ‖y n 0‖) = ‖deriv L 0‖ / 2 ∧
        UnivalentOn (disk 0 R) L ∧
        (W n i ≤ 1 → UnivalentOn (disk 0 S) ((Exp.f c)^[i] ∘ χ))) ∧
  (∀ ε : ℝ, 0 < ε → ∀ᶠ n in Limits.freeFilter U,
    ∀ i : ℕ, 1 ≤ i → i ≤ q n →
    ∀ χ ψ, IsLagRiemannPair c Γ (x n) (q n) m i χ ψ →
      |‖deriv (relativeLagMap c (x n) (q n) i χ) 0‖ / 2 - W n i| ≤ ε * W n i)

/-- Uniform small charts at positive lags in §15.1, including the source lag.
Only lags strictly between the terminal and source marks need the height bound. -/
def small_relative_charts_type : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ) (U : Limits.FreeUltrafilter)
    (r : ℕ → ℝ) (m : ℕ) (x : ℕ → ℂ) (q : ℕ → ℕ) (ζ : ℂ),
    MVanishingData.RelativeOrbitHistory c μ Γ U r x q ζ →
    Tendsto (fun n => (lagHeight c Γ (x n) (q n) m 0).toReal) (Limits.freeFilter U) atTop ∧
    ∃ a b M R S d : ℝ,
      0 < a ∧ 0 < b ∧ 0 < M ∧ 0 < R ∧ 0 < S ∧ S ≤ R ∧ 0 < d ∧
      SmallRelativeChartEstimates c Γ U m x q a b M R S d

/-- At fixed map, boundary, depth, lower bounds, and an upper bound for
the limiting terminal modulus, the estimates use common constants.
The eventual index sets may depend on the history. -/
def small_relative_charts_uniform_type : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ) (m : ℕ) (c₁ c₂ Z : ℝ),
    MRegime.MRegime c μ → PuzzleBoundary c Γ → 0 < c₁ → 0 < c₂ →
    ∃ a b M R S d : ℝ,
      0 < a ∧ 0 < b ∧ 0 < M ∧ 0 < R ∧ 0 < S ∧ S ≤ R ∧ 0 < d ∧
      ∀ (U : Limits.FreeUltrafilter) (r : ℕ → ℝ) (x : ℕ → ℂ) (q : ℕ → ℕ) (ζ : ℂ),
        Scales.IsScale U r → ζ ≠ 0 → ‖ζ‖ ≤ Z →
        (∀ᶠ n in Limits.freeFilter U, 1 ≤ q n) →
        Tendsto (fun n => lagPoint c (x n) (q n) 0 / (r n : ℂ)) (Limits.freeFilter U) (𝓝 ζ) →
        (∀ᶠ n in Limits.freeFilter U, ∀ i : ℕ, 1 ≤ i → i < q n →
          c₁ * r n ≤ ‖lagPoint c (x n) (q n) i‖) →
        (∀ᶠ n in Limits.freeFilter U, ENNReal.ofReal (c₂ * r n) ≤ Exp.b c (q n)) →
        Tendsto (fun n => (lagHeight c Γ (x n) (q n) m 0).toReal) (Limits.freeFilter U) atTop ∧
        SmallRelativeChartEstimates c Γ U m x q a b M R S d

end Specs.YeChenExp.MSmallCharts
