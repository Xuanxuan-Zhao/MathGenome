import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CubesDefs

open Filter
open scoped Topology

namespace OrdinaryV89.DyadicWindowsSpec

/-- The dyadic estimate at every positive integer exponent. -/
def dyadicWindowBoundStatement : Prop :=
  ∀ (b : ArithmeticSequence), OneBounded b →
    ∀ (s m J : ℕ), 2 ≤ s → 1 ≤ J →
      Q s m b ((2 : ℝ) ^ J) ≤ limsup (dyadicCubeAverage s m b) atTop / log 2

/-- The bound persists under the lower limit over real window scales. -/
def windowLiminfBoundStatement : Prop :=
  ∀ (b : ArithmeticSequence), OneBounded b →
    ∀ (s m : ℕ), 2 ≤ s →
      u s m b ≤ limsup (dyadicCubeAverage s m b) atTop / log 2

def dyadicLimsupTendstoStatement : Prop :=
  ∀ (b : ArithmeticSequence), OneBounded b → U b →
    ∀ (s : ℕ), 2 ≤ s →
      Tendsto (fun m : ℕ => limsup (dyadicCubeAverage s m b) atTop) atTop (𝓝 0)

def ordinaryImpliesLogarithmicStatement : Prop :=
  ∀ (b : ArithmeticSequence), OneBounded b → U b → C b

/-- A failed test at a fixed order supplies dyadic deviations for every sufficiently
large length and arbitrarily large real cutoffs, including cutoffs above `exp m`. -/
def dyadicDeviationsOfNotCStatement : Prop :=
  ∀ (b : ArithmeticSequence), OneBounded b →
    ∀ (s : ℕ), 2 ≤ s → ¬ C_s s b →
      ∃ η : ℝ, 0 < η ∧ ∀ᶠ m : ℕ in atTop,
        ∀ Y : ℝ, ∃ X : ℝ, Y ≤ X ∧ Real.exp (m : ℝ) ≤ X ∧
          η < dyadicCubeAverage s m b X

end OrdinaryV89.DyadicWindowsSpec
