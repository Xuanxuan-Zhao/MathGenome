import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CRestrict
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CStep
import Mathlib.Algebra.BigOperators.Intervals

open Set Filter
open scoped BigOperators

namespace Specs.YeChenExp.CGain

open Geometry Green CLossDef CPuzzleDef CHeightDef

/-- The inclusion comparison at a nonzero mark in the inner domain. -/
def height_restriction_type : Prop :=
  ∀ {V U : Set ℂ} {z : ℂ},
    IsOpen V → IsSimplyConnected V → V ≠ univ →
    IsOpen U → IsSimplyConnected U → U ≠ univ →
    V ⊆ U → z ∈ V → z ≠ 0 →
    X (planeGreen V 0 z) ≤ conformalRadius V z / conformalRadius U z *
      X (planeGreen U 0 z)

/-- The step is conformal onto the target if it omits zero, and covers the
punctured target if it contains zero. The source is assumed simply connected. -/
abbrev IsStep (W V : Set ℂ) (F : ℂ → ℂ) : Prop :=
  (0 ∉ V → ∃ g, D12Complex.BiholomorphicPair W V F g) ∧
  (0 ∈ V → PlaneHolomorphicCover W (V \ {0}) F)

/-- The two steps use the same covering map and the same marked lift w,
so the forward derivative at w cancels from the ratio. -/
def radius_gain_step_type : Prop :=
  ∀ M : ℝ, ∃ k > 0,
    ∀ {W W' V U : Set ℂ} {F : ℂ → ℂ} {w : ℂ},
      IsOpen W → IsSimplyConnected W → W ≠ univ →
      IsOpen W' → IsSimplyConnected W' → W' ≠ univ →
      IsOpen V → IsSimplyConnected V → V ≠ univ →
      IsOpen U → IsSimplyConnected U → U ≠ univ →
      W ⊆ W' → V ⊆ U → w ∈ W → F w ∈ V →
      IsStep W V F → IsStep W' U F →
      let u := planeGreen V 0 (F w)
      let v := planeGreen U 0 (F w)
      let s := conformalRadius V (F w) / conformalRadius U (F w)
      let s' := conformalRadius W w / conformalRadius W' w
      Real.log (s' / s) = H v - H u ∧
        (v ≤ M → s' - s ≥ k * (1 - s) * u ^ 2)

/-- One step of Lemma 7.2 for nested depths along the same orbit. -/
def puzzle_radius_gain_step_type : Prop :=
  ∀ M : ℝ, ∃ k > 0,
    ∀ {c : ℂ} {Γ : Set ℂ} {x : ℂ} {q m n i : ℕ},
      PuzzleBoundary c Γ → PuzzleAdmissible c Γ x q m →
      PuzzleAdmissible c Γ x q n → m ≤ n → i < q →
      let u := (lagHeight c Γ x q n i).toReal
      let v := (lagHeight c Γ x q m i).toReal
      let s := fun j => lagRadius c Γ x q n j / lagRadius c Γ x q m j
      Exp.f c (lagPoint c x q (i + 1)) = lagPoint c x q i ∧
      Real.log (s (i + 1) / s i) = H v - H u ∧
        (v ≤ M → s (i + 1) - s i ≥ k * (1 - s i) * u ^ 2)

/-- The deficit bound and the lower bound for positive energy on an interval. -/
def radius_gain_accumulate_type : Prop :=
  ∀ {s u : ℕ → ℝ} {a b : ℕ} {k : ℝ},
    a ≤ b → 0 < k → 0 ≤ s a →
    (∀ j ∈ Finset.Icc a b, s j ≤ 1) →
    (∀ j ∈ Finset.Ico a b, s (j + 1) - s j ≥ k * (1 - s j) * u j ^ 2) →
    let energy := ∑ j ∈ Finset.Ico a b, u j ^ 2
    1 - s b ≤ (1 - s a) * Real.exp (-k * energy) ∧
      ∀ E : ℝ, 0 < E → E ≤ energy →
        0 < 1 - Real.exp (-k * E) ∧ 1 - Real.exp (-k * E) ≤ s b

/-- The deficit comparison on a bounded-height interval of two puzzle systems. -/
def puzzle_radius_gain_accumulate_type : Prop :=
  ∀ M : ℝ, ∃ k > 0,
    ∀ {c : ℂ} {Γ : Set ℂ} {x : ℂ} {q m n a b : ℕ},
      PuzzleBoundary c Γ → PuzzleAdmissible c Γ x q m →
      PuzzleAdmissible c Γ x q n → m ≤ n → a ≤ b → b ≤ q →
      (∀ j ∈ Finset.Ico a b, (lagHeight c Γ x q m j).toReal ≤ M) →
      let s := fun j => lagRadius c Γ x q n j / lagRadius c Γ x q m j
      let energy := ∑ j ∈ Finset.Ico a b, (lagHeight c Γ x q n j).toReal ^ 2
      1 - s b ≤ (1 - s a) * Real.exp (-k * energy) ∧
        ∀ E : ℝ, 0 < E → E ≤ energy →
          0 < 1 - Real.exp (-k * E) ∧ 1 - Real.exp (-k * E) ≤ s b

/-- For a family of accumulated estimates with a fixed positive constant,
divergent energy forces the terminal ratios to converge to one. -/
def radius_gain_tendsto_one_type : Prop :=
  ∀ {ι : Type} {l : Filter ι} {initial terminal energy : ι → ℝ} {k : ℝ},
    0 < k → Tendsto energy l atTop →
    (∀ᶠ i in l, 0 ≤ initial i ∧ terminal i ≤ 1 ∧
      1 - terminal i ≤ (1 - initial i) * Real.exp (-k * energy i)) →
    Tendsto terminal l (nhds 1)

end Specs.YeChenExp.CGain
