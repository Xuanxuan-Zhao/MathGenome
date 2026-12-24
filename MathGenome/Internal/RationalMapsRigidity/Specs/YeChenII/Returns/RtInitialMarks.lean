import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtOppData

open Filter Set
open scoped Topology

noncomputable section

namespace YeChenII.RtInitialMarksSpec

open DiskSpec (S UnitPhase UnivalentOn)
open RatdefsSpec (Rat)
open CoefficientSpec (SphereCoefficient)
open RtOppDataSpec
open RtRectangleDefSpec (trimmedRectangle)
open LimitSpec (chartInverse)

/-- The normalization and marked initial charts in §11.3 of the adopted source. -/
def initialMarks_type : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) (f : Rat d) (μ : SphereCoefficient univ)
    (l : Filter ℕ) (D : Set ℂ) (P : ℕ → ℂ → S)
    (ν : UnitPhase) (jMinus jPlus : ℕ → ℕ) (a b : ℕ → ℝ),
    OppositePair hd f μ l D P ν jMinus jPlus a b →
    ∃ (c : ℂ) (s : ℝ) (U : ℕ → Set ℂ) (Ψ : ℕ → ℂ → ℂ)
      (I : ℕ → OppositeInitialData),
      0 < s ∧
      MapsTo (fun z : ℂ => c + (s : ℂ) * z) (closedCoordinateSquare 8) D ∧
      OppositeInitialSequence hd f μ l ν I ∧
      (∀ᶠ n in l,
        MapsTo (fun z : ℂ => c + (s : ℂ) * z) (U n) D ∧
        UnivalentOn (U n) (Ψ n) ∧
        (I n).domain = Ψ n '' U n ∧
        EqOn (I n).chart
          (fun z => P n (c + (s : ℂ) * chartInverse (U n) (Ψ n) z)) (I n).domain ∧
        (I n).a₀ = min (a n) (b n) / s ∧ (I n).b₀ = 8 * max (a n) (b n) / s ∧
        (if a n ≤ b n then
          (I n).sign = -1 ∧ (I n).exactTime = jMinus n ∧ (I n).oppositeTime = 8 * jPlus n
        else
          (I n).sign = 1 ∧ (I n).exactTime = jPlus n ∧ (I n).oppositeTime = 8 * jMinus n)) ∧
      ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n in l,
          ChartPowerNearTranslation f (I n).oppositeTime (I n).domain (I n).chart
            (trimmedRectangle 6 6 0) (-( (I n).sign * (I n).b₀ : ℝ) : ℂ) (ε * (I n).b₀)

end YeChenII.RtInitialMarksSpec
