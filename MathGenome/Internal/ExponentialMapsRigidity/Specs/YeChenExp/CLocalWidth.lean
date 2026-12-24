import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CWidthDef

noncomputable section

open Function Set D12Complex

namespace Specs.YeChenExp.CLocalWidth

open Base CPuzzleDef CHeightDef CWidthDef

/-- The logarithmic displacement ends one step before the terminal mark. -/
def relativeLagMap_exp_type : Prop :=
  ∀ {c x : ℂ} {Γ : Set ℂ} {q m i : ℕ} {χ ψ : ℂ → ℂ},
    1 ≤ i → i ≤ q → IsLagRiemannPair c Γ x q m i χ ψ →
    ∀ z, (Exp.f c)^[i] (χ z) =
      logarithmicTerminal (lagPoint c x q 0) (relativeLagMap c x q i χ z)

/-- The zero derivative in the additive chart, including lag zero. -/
def additiveLagMap_deriv_zero_type : Prop :=
  ∀ {c x : ℂ} {Γ : Set ℂ} {q m i : ℕ} {χ ψ : ℂ → ℂ},
    PuzzleBoundary c Γ → PuzzleAdmissible c Γ x q m → i ≤ q →
    IsLagRiemannPair c Γ x q m i χ ψ →
    ‖deriv (additiveLagMap c x q i χ) 0‖ = additiveWidth c Γ x q m i

/-- The exact derivative in the logarithmic coordinate for every active terminal lag. -/
def relativeLagMap_deriv_zero_type : Prop :=
  ∀ {c x : ℂ} {Γ : Set ℂ} {q m i : ℕ} {χ ψ φ η : ℂ → ℂ},
    PuzzleBoundary c Γ → PuzzleAdmissible c Γ x q m → 1 ≤ i → i ≤ q →
    IsLagRiemannPair c Γ x q m i χ ψ →
    lagPiece c Γ x q m 0 = centralPiece c Γ m →
    BiholomorphicPair unitDisk (centralPiece c Γ m) φ η → φ 0 = 0 →
    let p := η (lagPoint c x q 0)
    ‖p‖ = Real.exp (-(lagHeight c Γ x q m 0).toReal) ∧
    ‖deriv (relativeLagMap c x q i χ) 0‖ =
      2 * ‖p * deriv φ p / φ p‖ * relativeWidth c Γ x q m i

/-- The error in the relative derivative formula is uniform over the marked pieces. -/
def relativeLagMap_deriv_error_type : Prop :=
  ∃ C : ℝ, 0 < C ∧
  ∀ {c x : ℂ} {Γ : Set ℂ} {q m i : ℕ} {χ ψ : ℂ → ℂ},
    PuzzleBoundary c Γ → PuzzleAdmissible c Γ x q m → 1 ≤ i → i ≤ q →
    IsLagRiemannPair c Γ x q m i χ ψ →
    lagPiece c Γ x q m 0 = centralPiece c Γ m →
    1 ≤ (lagHeight c Γ x q m 0).toReal →
    |‖deriv (relativeLagMap c x q i χ) 0‖ - 2 * relativeWidth c Γ x q m i| ≤
      C * Real.exp (-(lagHeight c Γ x q m 0).toReal) * relativeWidth c Γ x q m i

/-- On each compact subset the disk radii and the width comparison constants
are uniform over all admissible segments. -/
def lagMap_local_bounds_type : Prop :=
  ∀ (K : Set ℂ), IsCompact K → K ⊆ unitDisk → ∀ M : ℝ, 0 ≤ M →
  ∃ r a b : ℝ, 0 < r ∧ 0 < a ∧ 0 < b ∧
    (∀ z ∈ K, disk z r ⊆ unitDisk) ∧
    ∀ {c x : ℂ} {Γ : Set ℂ} {q m i : ℕ} {χ ψ : ℂ → ℂ},
      PuzzleBoundary c Γ → PuzzleAdmissible c Γ x q m → i ≤ q →
      IsLagRiemannPair c Γ x q m i χ ψ →
      (∀ j ∈ Finset.Ico 1 i, lagHeight c Γ x q m j ≤ ENNReal.ofReal M) →
      (lagHeight c Γ x q m 0 ≤ ENNReal.ofReal M →
        ∀ z ∈ K, UnivalentOn (disk z r) (additiveLagMap c x q i χ) ∧
          a * additiveWidth c Γ x q m i ≤ ‖deriv (additiveLagMap c x q i χ) z‖ ∧
          ‖deriv (additiveLagMap c x q i χ) z‖ ≤ b * additiveWidth c Γ x q m i ∧
          ‖additiveLagMap c x q i χ z‖ ≤ b * additiveWidth c Γ x q m i) ∧
      (1 ≤ i → lagPiece c Γ x q m 0 = centralPiece c Γ m →
        1 ≤ (lagHeight c Γ x q m 0).toReal →
        ∀ z ∈ K, UnivalentOn (disk z r) (relativeLagMap c x q i χ) ∧
          a * relativeWidth c Γ x q m i ≤ ‖deriv (relativeLagMap c x q i χ) z‖ ∧
          ‖deriv (relativeLagMap c x q i χ) z‖ ≤ b * relativeWidth c Γ x q m i ∧
          ‖relativeLagMap c x q i χ z‖ ≤ b * relativeWidth c Γ x q m i)

end Specs.YeChenExp.CLocalWidth
