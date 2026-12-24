import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CWidthDef

open Function Set

namespace Specs.YeChenExp.M134

open Base CPuzzleDef CWidthDef

/-- A relative inverse branch belongs to its marked piece exactly when its
terminal disk belongs to the terminal piece. -/
def relativeBranch_mapsTo_lagPiece_iff_type : Prop :=
  ∀ {c x : ℂ} {Γ : Set ℂ} {q m i : ℕ} {δ : ℝ} {h : ℂ → ℂ},
    PuzzleAdmissible c Γ x q m → 1 ≤ i → i ≤ q → 0 < δ →
    h 0 = lagPoint c x q i → UnivalentOn (disk 0 δ) h →
    EqOn ((Exp.f c)^[i] ∘ h) (relativeTerminal (lagPoint c x q 0)) (disk 0 δ) →
    (MapsTo h (disk 0 δ) (lagPiece c Γ x q m i) ↔
      MapsTo (relativeTerminal (lagPoint c x q 0)) (disk 0 δ) (lagPiece c Γ x q m 0))

/-- Fixed decrease in modulus gives uniformly sized, disjoint inverse branches.
For a fixed cut and depth the same branches lie in the puzzle pieces and have
uniformly positive relative widths once the terminal modulus is small enough. -/
def disjoint_relative_inverse_branches_type : Prop :=
  ∀ b : ℝ, 0 < b →
    ∃ δ a ε : ℝ, 0 < δ ∧ 0 < a ∧ 0 < ε ∧
      ∀ (c : Exp.Parameter), ¬ Exp.Hyperbolic c →
      ∃ εp : Set ℂ → ℕ → ℝ,
        (∀ Γ m, 0 < εp Γ m) ∧
        ∀ (x : ℂ) (q : ℕ),
          let y := lagPoint c x q
          let r := ‖y 0‖
          0 < r → r < ε →
          (∀ i, 1 ≤ i → i ≤ q → Real.exp b * r ≤ ‖y i‖) →
          ∃ h : ℕ → ℂ → ℂ,
            (∀ i, 1 ≤ i → i ≤ q →
              h i 0 = y i ∧ UnivalentOn (disk 0 δ) (h i) ∧
              EqOn ((Exp.f c)^[i] ∘ h i) (relativeTerminal (y 0)) (disk 0 δ)) ∧
            (∀ i, 1 ≤ i → i ≤ q → ∀ j, 1 ≤ j → j ≤ q → i ≠ j →
              Disjoint (h i '' disk 0 δ) (h j '' disk 0 δ)) ∧
            ∀ Γ m, PuzzleBoundary c Γ → 0 ∉ puzzleBoundaryAt c Γ m →
              PuzzleAdmissible c Γ x q m → r < εp Γ m →
              ∀ i, 1 ≤ i → i ≤ q →
                MapsTo (h i) (disk 0 δ) (lagPiece c Γ x q m i) ∧
                a ≤ relativeWidth c Γ x q m i

end Specs.YeChenExp.M134
