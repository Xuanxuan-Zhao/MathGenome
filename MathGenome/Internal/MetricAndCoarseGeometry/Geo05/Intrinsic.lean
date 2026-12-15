import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Curves

/-! Intrinsic distance on metric spaces and the midpoint predicates. -/

open scoped ENNReal

namespace Geo05

universe u

variable {X : Type u} [MetricSpace X]

/-- The infimum of the lengths of continuous curves from `x` to `y` on
nonempty compact real intervals. The infimum of an empty set of lengths is `⊤`. -/
noncomputable def intrinsicDist (x y : X) : ℝ≥0∞ :=
  sInf {l | ∃ (a b : ℝ) (γ : ℝ → X),
    IsCurve γ a b ∧ γ a = x ∧ γ b = y ∧ curveLength γ a b = l}

/-- A length space is a metric space whose metric equals its intrinsic distance. -/
def LengthSpace (X : Type u) [MetricSpace X] : Prop :=
  ∀ x y : X, intrinsicDist x y = edist x y

/-- The points at finite intrinsic distance from `o`. -/
def finiteDistanceComponent (o : X) : Set X :=
  {x | intrinsicDist o x < ⊤}

/-- The point `m` is a midpoint of `x` and `y` up to the nonnegative error `ε`. -/
def IsMidpoint (x y m : X) (ε : ℝ) : Prop :=
  0 ≤ ε ∧ dist x m ≤ dist x y / 2 + ε ∧ dist m y ≤ dist x y / 2 + ε

/-- Every pair has a midpoint of every positive error. -/
def HasApproximateMidpoints (X : Type u) [MetricSpace X] : Prop :=
  ∀ (x y : X) (ε : ℝ), 0 < ε → ∃ m : X, IsMidpoint x y m ε

/-- Every pair has a midpoint of error zero. -/
def HasExactMidpoints (X : Type u) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ m : X, IsMidpoint x y m 0

theorem intrinsicDist_le_curveLength {γ : ℝ → X} {a b : ℝ} (hγ : IsCurve γ a b) :
    intrinsicDist (γ a) (γ b) ≤ curveLength γ a b :=
  sInf_le ⟨a, b, γ, hγ, rfl, rfl, rfl⟩

theorem exists_curveLength_lt_of_intrinsicDist_lt {x y : X} {r : ℝ≥0∞}
    (h : intrinsicDist x y < r) :
    ∃ (a b : ℝ) (γ : ℝ → X), IsCurve γ a b ∧ γ a = x ∧ γ b = y ∧
      curveLength γ a b < r := by
  obtain ⟨l, ⟨a, b, γ, hγ, hx, hy, rfl⟩, hl⟩ := sInf_lt_iff.mp h
  exact ⟨a, b, γ, hγ, hx, hy, hl⟩

end Geo05
