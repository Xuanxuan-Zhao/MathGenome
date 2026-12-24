import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M133
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MHorizontalLift
import Mathlib.MeasureTheory.Function.Floor

noncomputable section

open Function MeasureTheory Set
open scoped ENNReal

namespace Specs.YeChenExp.MGrid

open Base (planeArea)
open MGaps (orbitLogModulus priorLogMax recordGap)
open MHorizontal (HorizontalChart)

abbrev GridSize := {M : ℕ // 3 ≤ M}

/-- First positive time at which the orbit's record gap exceeds (q). -/
def firstGapTime (c : Exp.Parameter) (q : ℝ) (x : ℂ) : ℕ :=
  sInf {n : ℕ | 0 < n ∧ q < recordGap c n x}

def gridIndex (c : Exp.Parameter) (M : GridSize) (x : ℂ) : ℕ :=
  let m : ℝ := M.val
  let n := firstGapTime c (m ^ 2) x
  ⌈(priorLogMax c n x + m) / m⌉₊

def gridLevel (c : Exp.Parameter) (M : GridSize) (x : ℂ) : ℝ :=
  (M.val : ℝ) * gridIndex c M x

/-- The whole grid interval of possible levels from the endpoint and a bound on
the change in the previous logarithmic maximum. -/
def candidateLevels (c : Exp.Parameter) (M : GridSize) (C : ℝ) (y : ℂ) : Set ℕ :=
  let m : ℝ := M.val
  let n := firstGapTime c (2 * m ^ 2) y
  let a := priorLogMax c n y
  {i : ℕ | a + m - C ≤ m * i ∧ m * i < a + 2 * m + C}

/-- First-entry grid charts on the set of unbounded record gaps. A single
choice of charts works for all fixed stretch factors, once the grid is large. -/
def grid_stretch_type : Prop :=
  ∀ (c : Exp.Parameter) (E : Set ℂ), ¬ Exp.Hyperbolic c →
    NullMeasurableSet E planeArea →
    (∀ x ∈ E, x ≠ 0 ∧ ∀ q : ℝ, ∃ n : ℕ, 0 < n ∧ q < recordGap c n x) →
    ∃ A : ∀ (M : GridSize) (x : E), HorizontalChart c x,
      (∀ (M : GridSize) (x : E),
        let m : ℝ := M.val
        let n := firstGapTime c (m ^ 2) x
        let κ := gridLevel c M x
        let a := priorLogMax c n x
        0 < n ∧ m ^ 2 < recordGap c n x ∧
        (∀ j, 0 < j → j < n → recordGap c j x ≤ m ^ 2) ∧
        m ≤ κ - a ∧ κ - a < 2 * m ∧
        (A M x).k = n - 1 ∧ (A M x).h = -κ - Real.log ‖(c : ℂ)‖ ∧
        (A M x).B = orbitLogModulus c n x - κ ∧
        m ^ 2 - 2 * m < (A M x).B ∧
        (A M x).h ≤ -m - Real.log ‖(c : ℂ)‖) ∧
      (∀ R : ℝ, ∃ M₀ : ℕ, ∀ M : GridSize, M₀ ≤ M.val →
        ∀ x : E, ENNReal.ofReal R < (A M x).S) ∧
      (∀ N : ℝ, 2 < N → ∃ C : ℝ, 0 ≤ C ∧ ∃ M₀ : ℕ,
        ∀ M : GridSize, M₀ ≤ M.val →
        ∃ D : MHorizontalLift.StretchData c N, ∃ hD : D.A = E,
          (∀ x : D.A, D.chart x = A M ⟨x, hD ▸ x.property⟩) ∧
          (∀ x : D.A,
            let m : ℝ := M.val
            let n := firstGapTime c (m ^ 2) x
            let y := MHorizontalLift.endpoint D x
            (∀ j < n, |orbitLogModulus c j y - orbitLogModulus c j x| ≤ C) ∧
            |priorLogMax c n y - priorLogMax c n x| ≤ C ∧
            orbitLogModulus c n y = gridLevel c M x + N * (D.chart x).B ∧
            n = firstGapTime c (2 * m ^ 2) y ∧
            gridIndex c M x ∈ candidateLevels c M C y) ∧
          (∀ y : ℂ, (candidateLevels c M C y).encard ≤ 2 ∧
            ({x ∈ D.A | MHorizontalLift.endpoint D x = y} : Set ℂ).encard ≤ 2))

end Specs.YeChenExp.MGrid
