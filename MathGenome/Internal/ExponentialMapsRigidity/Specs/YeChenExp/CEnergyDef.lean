import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CHeightDef
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Interval.Finset.Nat

noncomputable section

namespace Specs.YeChenExp.CEnergyDef

open CPuzzleDef CHeightDef

abbrev EnergyInterval_type := ℂ → Set ℂ → ℂ → ℕ → ℕ → ℕ → ℕ → ℝ → Prop

/-- The admissible positive-lag interval with marks outside the disk of radius `rStar`. -/
def EnergyInterval : EnergyInterval_type := fun c Γ x q m lo hi rStar =>
  PuzzleBoundary c Γ ∧ PuzzleAdmissible c Γ x q m ∧
    1 ≤ lo ∧ lo ≤ hi ∧ hi ≤ q ∧ 0 < rStar ∧
    ∀ t ∈ Finset.Icc lo hi, rStar ≤ ‖lagPoint c x q t‖

abbrev intervalEnergy_type := ℂ → Set ℂ → ℂ → ℕ → ℕ → ℕ → ℕ → ℝ

/-- The sum of the squares of the real Green heights over the closed lag interval. -/
def intervalEnergy : intervalEnergy_type := fun c Γ x q m lo hi =>
  ∑ t ∈ Finset.Icc lo hi, (lagHeight c Γ x q m t).toReal ^ 2

abbrev intervalMaxHeight_type := intervalEnergy_type

/-- The maximum real height, with zero as the value on an empty interval. -/
def intervalMaxHeight : intervalMaxHeight_type := fun c Γ x q m lo hi =>
  if h : (Finset.Icc lo hi).Nonempty then
    (Finset.Icc lo hi).sup' h (fun t => (lagHeight c Γ x q m t).toReal)
  else 0

abbrev intervalLagCount_type := ℂ → Set ℂ → ℂ → ℕ → ℕ → ℕ → ℕ → ℂ → ℝ → ℕ

/-- Count active lags in the stated disk and radius range, with one entry per lag. -/
def intervalLagCount : intervalLagCount_type := fun c Γ x q m lo hi z ρ => by
  classical
  exact ((Finset.Icc lo hi).filter fun t =>
    0 ∈ lagPiece c Γ x q m t ∧ ‖lagPoint c x q t - z‖ ≤ 10 * ρ ∧
      ρ ≤ lagRadius c Γ x q m t ∧ lagRadius c Γ x q m t ≤ 2 * ρ).card

abbrev ShortIntervalMultiplicityBound_type :=
  ℂ → Set ℂ → ℂ → ℕ → ℕ → ℕ → ℕ → ℝ → ℝ → Prop

/-- Definition 9.1, used for positive `η` and a bound `M ≥ 1`. -/
def ShortIntervalMultiplicityBound : ShortIntervalMultiplicityBound_type :=
  fun c Γ x q m lo hi η M =>
    ∀ lo' hi' : ℕ, lo ≤ lo' → lo' ≤ hi' → hi' ≤ hi →
      (hi' : ℝ) ≤ (1 + η) * (lo' : ℝ) →
      ∀ (z : ℂ) (ρ : ℝ), 0 < ρ → (intervalLagCount c Γ x q m lo' hi' z ρ : ℝ) ≤ M

abbrev centralLogRadiusDrop_type := ℂ → Set ℂ → ℕ → ℕ → ℕ → ℝ

/-- The logarithmic radius drop J, used with `CentralPrefix c Γ (m + hi)`. -/
def centralLogRadiusDrop : centralLogRadiusDrop_type := fun c Γ m lo hi =>
  Real.log (centralRadius c Γ (m + lo) / centralRadius c Γ (m + hi))

abbrev intervalSigma_type := ℂ → Set ℂ → ℂ → ℕ → ℕ → ℕ → ℕ → ℝ → ℝ

/-- The error parameter σ, used with the same central prefix as J. -/
def intervalSigma : intervalSigma_type := fun c Γ x q m lo hi rStar =>
  intervalMaxHeight c Γ x q m lo hi +
    min (centralLogRadiusDrop c Γ m lo hi) (centralRadius c Γ (m + lo) / rStar)

open scoped ENNReal

/-- The positive modulus bound excludes poles even at the final lag `q`. -/
def energyInterval_height_lt_top_type : Prop :=
  ∀ (c : ℂ) (Γ : Set ℂ) (x : ℂ) (q m lo hi : ℕ) (rStar : ℝ),
    EnergyInterval c Γ x q m lo hi rStar →
    ∀ t ∈ Finset.Icc lo hi, lagHeight c Γ x q m t < ⊤

/-- On every nonempty interval the stated maximum is attained and bounds all heights. -/
def intervalMaxHeight_spec_type : Prop :=
  ∀ (c : ℂ) (Γ : Set ℂ) (x : ℂ) (q m lo hi : ℕ), lo ≤ hi →
    (∃ t ∈ Finset.Icc lo hi, intervalMaxHeight c Γ x q m lo hi =
      (lagHeight c Γ x q m t).toReal) ∧
    ∀ t ∈ Finset.Icc lo hi, (lagHeight c Γ x q m t).toReal ≤
      intervalMaxHeight c Γ x q m lo hi

end Specs.YeChenExp.CEnergyDef
