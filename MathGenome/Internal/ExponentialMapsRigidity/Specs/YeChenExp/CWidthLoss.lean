import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CWidthDef

noncomputable section

open Filter
open scoped BigOperators Topology

namespace Specs.YeChenExp.CWidthLoss

open CPuzzleDef CHeightDef CWidthDef CLossDef

/-- In relative coordinates the width starts at lag one and the terminal mark
lies in the central piece away from the pole. In additive coordinates the
width starts at lag zero. -/
def width_steps_type : Prop :=
  ∀ (relative : Bool) (c : ℂ) (Γ : Set ℂ) (x : ℂ) (q m : ℕ),
    PuzzleBoundary c Γ → PuzzleAdmissible c Γ x q m →
    (relative = true → 0 ∈ lagPiece c Γ x q m 0 ∧ lagPoint c x q 0 ≠ 0) →
    let first : ℕ := if relative then 1 else 0
    let W := if relative then relativeWidth c Γ x q m else additiveWidth c Γ x q m
    (∀ i, first ≤ i → i ≤ q → 0 < W i) ∧
    (∀ i j, first ≤ i → i ≤ j → j ≤ q → W j ≤ W i) ∧
    (∀ i, first ≤ i → i < q → W (i + 1) / W i = B (lagHeight c Γ x q m i).toReal)

def width_log_ratio_type : Prop :=
  ∀ (relative : Bool) (c : ℂ) (Γ : Set ℂ) (x : ℂ) (q m a l : ℕ),
    PuzzleBoundary c Γ → PuzzleAdmissible c Γ x q m →
    (relative = true → 0 ∈ lagPiece c Γ x q m 0 ∧ lagPoint c x q 0 ≠ 0) →
    1 ≤ a → a ≤ l → l < q →
    let W := if relative then relativeWidth c Γ x q m else additiveWidth c Γ x q m
    Real.log (W a / W (l + 1)) = ∑ i ∈ Finset.Icc a l, H (lagHeight c Γ x q m i).toReal

/-- The constants are uniform over both coordinates and all admissible intervals. -/
def width_log_ratio_quadratic_type : Prop :=
  ∀ M : ℝ, 0 ≤ M → ∃ k K : ℝ, 0 < k ∧ 0 < K ∧
    ∀ (relative : Bool) (c : ℂ) (Γ : Set ℂ) (x : ℂ) (q m a l : ℕ),
      PuzzleBoundary c Γ → PuzzleAdmissible c Γ x q m →
      (relative = true → 0 ∈ lagPiece c Γ x q m 0 ∧ lagPoint c x q 0 ≠ 0) →
      1 ≤ a → a ≤ l → l < q →
      (∀ i ∈ Finset.Icc a l, (lagHeight c Γ x q m i).toReal ≤ M) →
      let W := if relative then relativeWidth c Γ x q m else additiveWidth c Γ x q m
      let E := ∑ i ∈ Finset.Icc a l, (lagHeight c Γ x q m i).toReal ^ 2
      k * E ≤ Real.log (W a / W (l + 1)) ∧ Real.log (W a / W (l + 1)) ≤ K * E

/-- Uniform smallness on the finite positive-lag interval expresses convergence
of its maximum height to zero. -/
def width_halving_energy_type : Prop :=
  ∀ (F : Filter ℕ) (relative : Bool) (c : ℕ → ℂ) (Γ : ℕ → Set ℂ) (x : ℕ → ℂ)
    (q m a l : ℕ → ℕ),
    (∀ᶠ n in F, PuzzleBoundary (c n) (Γ n) ∧ PuzzleAdmissible (c n) (Γ n) (x n) (q n) (m n) ∧
      (relative = true → 0 ∈ lagPiece (c n) (Γ n) (x n) (q n) (m n) 0 ∧
        lagPoint (c n) (x n) (q n) 0 ≠ 0) ∧ 1 ≤ a n ∧ a n ≤ l n ∧ l n < q n) →
    let u := fun n i => (lagHeight (c n) (Γ n) (x n) (q n) (m n) i).toReal
    let W := fun n => if relative then relativeWidth (c n) (Γ n) (x n) (q n) (m n)
      else additiveWidth (c n) (Γ n) (x n) (q n) (m n)
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in F, ∀ i ∈ Finset.Icc (a n) (l n), u n i ≤ ε) →
    Tendsto (fun n => W n (a n) / W n (l n + 1)) F (𝓝 2) →
    Tendsto (fun n => ∑ i ∈ Finset.Icc (a n) (l n), u n i ^ 2) F (𝓝 (6 * Real.log 2))

end Specs.YeChenExp.CWidthLoss
