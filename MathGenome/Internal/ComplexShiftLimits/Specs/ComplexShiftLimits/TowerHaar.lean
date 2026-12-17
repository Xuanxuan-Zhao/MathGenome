import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.TowerFamily
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.WindowIndependence
import Mathlib.Dynamics.Ergodic.Ergodic

open Filter MeasureTheory
open scoped Topology

namespace ComplexShiftLimits.TowerHaarSpec

open ShiftSpec ApproximationSpec DecisionDataSpec NoiseSpec NoiseDataSpec
open PolynomialSpec PhaseModelSpec ReadPhaseSpec PowerCutsSpec ZoomSpec TowerFamilySpec
open WindowIndependenceSpec
open ShiftLimits.ProcessSpec (circleHaar)

/-- One choice of reset data supplies all sufficiently large polynomial parameters,
and the same noise at each scale serves both the prescribed sign and zero. -/
def HasMovingTower (g : Phase) : Prop :=
  ∃ (R : ℕ → Positive) (b : Positive) (ξ : ℝ)
    (χ : ResidueSpec.ModelCharacter) (t : ℕ → ℝ) (w : Phase) (centre : Circle)
    (m : ResidualMarkData) (J : ProbabilityMeasure Circle)
    (ρ : PartSize → ProbabilityMeasure Circle),
    (ξ = -1 ∨ ξ = 1) ∧ IsSimultaneousPowerDecision g R ∧
    signedDecidedPowers g R = (AddSubgroup.zmultiples ((b : ℕ) : ℤ) : Set ℤ) ∧
    (∃ r : Positive, (b : ℕ) ∣ (r : ℕ) ∧
      Tendsto (fun j => t j / ((R j : ℕ) : ℝ)) atTop (𝓝 (ξ * (b : ℕ) / (r : ℕ))) ∧
      IsPoweredDecisionData (g ^ (b : ℕ)) R
        (.moving χ t w 1 (ξ * (b : ℕ) / (r : ℕ)) centre m)) ∧
    IsJumpLaw m.jump J ∧ (∀ a, IsZoomNoise m.intensity a J (ρ a)) ∧
    (∀ᶠ l : Positive in atTop, ∀ v : ℝ, ξ * v > 0 ∨ v = 0 →
      let a := PhaseModelData.moving b χ w l v (ρ (towerScale l))
      IsAdmissiblePhaseModel a ∧
      ¬ Ergodic (shift : Path Circle → Path Circle) (phaseModelLaw a : Measure (Path Circle)) ∧
      (∀ H : Finset ℤ, H.card ≤ (l : ℕ) →
        (phaseModelMarkedLaw a : Measure MarkedPhaseSample).map
          (fun x => (x.1, x.2.1, H.restrict x.2.2)) = markedHaarWindow H) ∧
      ∃ M : ℕ → Positive,
        (∀ᶠ j in atTop, (M j : ℕ) = ⌊towerCutoffReal l v (R j) (t j)⌋₊) ∧
        IsPowerCut R M (towerScale l) ∧ HasPolynomialScale l v M t ∧
        Tendsto (fun j => (M j : ℕ)) atTop atTop ∧
        Tendsto (fun j => residuePhaseEmpirical g (M j)) atTop
          (𝓝 (residuePhaseMarginal (phaseModelMarkedLaw a)))) ∧
    ∀ u : ℤ, ∀ᶠ l : Positive in atTop, fourierMoment (ρ (towerScale l)) u ≠ 0

/-- Theorem H, with the actual residue and position retained in the iid Haar limit. -/
def towerHaarStatement : Prop :=
  ∀ g : Phase,
    let haar := phaseModelLaw .haar
    (exactPowers g = {0} ↔
      ∃ X ∈ shiftLimitSet g.circleExtend, X.map (fun x => x (0 : ℤ)) = circleHaar) ∧
    ((∃ X ∈ shiftLimitSet g.circleExtend, X.map (fun x => x (0 : ℤ)) = circleHaar) ↔
      haar ∈ shiftLimitSet g.circleExtend) ∧
    (exactPowers g = {0} →
      (∃ N : ℕ → Positive,
        IsMarkedShiftLimitAlong (fun _ => g.circleExtend) N (phaseModelMarkedLaw .haar)) ∧
      (IsFullShiftLimit g.circleExtend haar ∨ HasMovingTower g))

end ComplexShiftLimits.TowerHaarSpec
