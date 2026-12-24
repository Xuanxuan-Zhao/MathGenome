import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MShiftProximity
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MShiftRadii

noncomputable section

open Filter
open scoped Topology ENNReal BigOperators

namespace Specs.YeChenExp.MShiftPair

open CPuzzleDef CHeightDef CEnergyDef MShiftProximity

/-- The middle-third energy quotient and the selected active lags of §15.3. -/
def vanishing_width_shift_pair_type : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ) (U : Limits.FreeUltrafilter)
    (r : ℕ → ℝ) (m : ℕ) (x : ℕ → ℂ) (q : ℕ → ℕ) (ζ : ℂ),
    MVanishingData.VanishingWidthHistory c μ Γ U r m x q ζ →
    ∃ ε w C : ℝ, 0 < ε ∧ 0 < w ∧ 0 < C ∧
      ∃ a b T l h s : ℕ → ℕ, ∃ η : ℕ → ℝ,
        ThirdsSelection c Γ U m x q ε w C a b T l h ∧
        let F := Limits.freeFilter U
        let y := fun n => lagPoint c (x n) (q n)
        let P := fun n => lagPiece c Γ (x n) (q n) m
        let u := fun n j => (lagHeight c Γ (x n) (q n) m j).toReal
        let t := fun n => s n - T n
        Tendsto (fun n => (∑ j ∈ Finset.Icc (l n + T n) (h n), u n (j - T n) ^ 2) /
          intervalEnergy c Γ (x n) (q n) m (l n + T n) (h n)) F (𝓝 1) ∧
        Tendsto η F (𝓝 0) ∧
        (∀ᶠ n in F,
          l n + T n ≤ s n ∧ s n ≤ h n ∧
          PuzzleActive c Γ (x n) (q n) m (s n) ∧
          PuzzleActive c Γ (x n) (q n) m (t n) ∧
          0 < u n (s n) ∧ 0 ≤ η n ∧
          u n (t n) ≤ (1 + η n) * u n (s n) ∧
          puzzlePiece c Γ (m + t n) (y n (s n)) = P n (t n)) ∧
        Tendsto (fun n => Geometry.hyperbolicDistance (P n (t n)) (y n (t n)) (y n (s n)))
          F (𝓝 0) ∧
        Tendsto (fun n => lagRadius c Γ (x n) (q n) m (s n) /
          Geometry.conformalRadius (P n (t n)) (y n (s n))) F (𝓝 1)

end Specs.YeChenExp.MShiftPair
