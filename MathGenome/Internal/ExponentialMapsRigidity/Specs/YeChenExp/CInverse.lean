import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CLocalWidth

noncomputable section

open Function Set
open scoped ENNReal

namespace Specs.YeChenExp.CInverse

open Base CPuzzleDef CHeightDef CWidthDef CLocalWidth

/-- The measured displacement maps in the two terminal coordinates. -/
def inverseLagMap_bounds_type : Prop :=
  relativeLagMap_exp_type ∧ additiveLagMap_deriv_zero_type ∧
    relativeLagMap_deriv_zero_type ∧ relativeLagMap_deriv_error_type ∧
    lagMap_local_bounds_type

/-- A branch at a prescribed mark, on the open disk of the given radius. -/
def IsLagInverse (c : ℂ) (U : Set ℂ) (i : ℕ) (y : ℂ) (τ : ℂ → ℂ)
    (r : ℝ) (h : ℂ → ℂ) : Prop :=
  0 < r ∧ h 0 = y ∧ UnivalentOn (disk 0 r) h ∧
    MapsTo h (disk 0 r) U ∧ EqOn ((Exp.f c)^[i] ∘ h) τ (disk 0 r)

/-- Compatibility of the positive-lag branches on intersections of their disks.
The lag-zero map is the terminal projection and is defined everywhere. -/
def LagInverseCoherent (c : ℂ) (q : ℕ) (τ : ℂ → ℂ)
    (r : ℕ → ℝ) (h : ℕ → ℂ → ℂ) : Prop :=
  h 0 = τ ∧
    ∀ i ≤ q, ∀ j ≤ i, 0 < j →
      EqOn ((Exp.f c)^[i - j] ∘ h i) (h j) (disk 0 (r i) ∩ disk 0 (r j))

/-- The normalized coordinate identities on each branch's disk. -/
def AffineLagInverseLaws (c : ℂ) (q : ℕ) (τ τinv : ℂ → ℂ)
    (r : ℕ → ℝ) (h : ℕ → ℂ → ℂ) : Prop :=
  affineInverseBranch τinv (h 0) = id ∧
    ∀ i ≤ q, EqOn (affineForwardIterate c i τ τinv ∘ affineInverseBranch τinv (h i))
      id (disk 0 (r i))

/-- In the bounded-height coordinate, the inverse radius uses the full width,
including at lag zero. -/
def additiveInverseDisks_type : Prop :=
  ∀ M : ℝ, 0 ≤ M → ∃ δ a b : ℝ, 0 < δ ∧ 0 < a ∧ 0 < b ∧
    ∀ {c x : ℂ} {Γ : Set ℂ} {q m : ℕ},
      PuzzleBoundary c Γ → PuzzleAdmissible c Γ x q m →
      ∀ l ≤ q,
      lagHeight c Γ x q m 0 ≤ ENNReal.ofReal M →
      (∀ j ∈ Finset.Ico 1 l, lagHeight c Γ x q m j ≤ ENNReal.ofReal M) →
      let y := lagPoint c x q
      let W := additiveWidth c Γ x q m
      let r := fun i => δ * W i
      let τ := additiveTerminal (y 0)
      ∃ h : ℕ → ℂ → ℂ,
        LagInverseCoherent c l τ r h ∧
        AffineLagInverseLaws c l τ (additiveTerminalInv (y 0)) r h ∧
        ∀ i ≤ l,
          IsLagInverse c (lagPiece c Γ x q m i) i (y i) τ (r i) (h i) ∧
          a * (lagRadius c Γ x q m i / W i) ≤ ‖deriv (h i) 0‖ ∧
          ‖deriv (h i) 0‖ ≤ b * (lagRadius c Γ x q m i / W i)

/-- At a large terminal height, the affine branch has the capped radius and
the logarithmic lift has the full radius at every positive lag. -/
def relativeInverseDisks_type : Prop :=
  ∀ M : ℝ, 0 ≤ M → ∃ δ a b : ℝ, 0 < δ ∧ 0 < a ∧ 0 < b ∧
    ∀ {c x : ℂ} {Γ : Set ℂ} {q m : ℕ},
      PuzzleBoundary c Γ → PuzzleAdmissible c Γ x q m →
      ∀ l ≤ q, 1 ≤ l →
      lagPiece c Γ x q m 0 = centralPiece c Γ m →
      1 ≤ (lagHeight c Γ x q m 0).toReal →
      (∀ j ∈ Finset.Ico 1 l, lagHeight c Γ x q m j ≤ ENNReal.ofReal M) →
      let y := lagPoint c x q
      let W := relativeWidth c Γ x q m
      let r := fun i => if i = 0 then δ else δ * relativeInverseWidth (W i)
      let s := fun i => δ * W i
      let τ := relativeTerminal (y 0)
      let σ := logarithmicTerminal (y 0)
      ∃ h g : ℕ → ℂ → ℂ,
        LagInverseCoherent c l τ r h ∧
        LagInverseCoherent c l σ s g ∧
        AffineLagInverseLaws c l τ (relativeTerminalInv (y 0)) r h ∧
        (∀ i, 1 ≤ i → i ≤ l →
          IsLagInverse c (lagPiece c Γ x q m i) i (y i) τ (r i) (h i) ∧
          IsLagInverse c (lagPiece c Γ x q m i) i (y i) σ (s i) (g i) ∧
          a * (lagRadius c Γ x q m i / W i) ≤ ‖deriv (h i) 0‖ ∧
          ‖deriv (h i) 0‖ ≤ b * (lagRadius c Γ x q m i / W i) ∧
          a * (lagRadius c Γ x q m i / W i) ≤ ‖deriv (g i) 0‖ ∧
          ‖deriv (g i) 0‖ ≤ b * (lagRadius c Γ x q m i / W i))

/-- Every affine relative inverse disk at positive lag has radius at most one,
since its terminal value at minus one would be zero. -/
def relativeInverse_radius_le_one_type : Prop :=
  ∀ {c y₀ : ℂ} {i : ℕ} {r : ℝ} {h : ℂ → ℂ},
    c ≠ 0 → 1 ≤ i →
    EqOn ((Exp.f c)^[i] ∘ h) (relativeTerminal y₀) (disk 0 r) → r ≤ 1

end Specs.YeChenExp.CInverse
