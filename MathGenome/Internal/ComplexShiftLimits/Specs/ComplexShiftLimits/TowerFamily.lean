import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PowerCuts

open Filter MeasureTheory
open scoped Topology

namespace ComplexShiftLimits.TowerFamilySpec

open ShiftSpec DecisionDataSpec ApproximationSpec NoiseSpec NoiseDataSpec
open PowerCutsSpec ZoomSpec PolynomialSpec ReadPhaseSpec PhaseModelSpec

noncomputable section

/-- The logarithmic scale for degree l. -/
def towerScale (l : Positive) : PartSize :=
  ⟨1 / ((l : ℕ) : ℝ), by positivity,
    (div_le_one (by positivity)).2 (by exact_mod_cast l.property)⟩

/-- The real cutoff before rounding, including the logarithmic enlargement
used to attain the zero leading parameter. -/
def towerCutoffReal (l : Positive) (v : ℝ) (R : Positive) (t : ℝ) : ℝ :=
  if v = 0 then |t| ^ (towerScale l : ℝ) * Real.log (R : ℕ)
  else (|t| / |v|) ^ (towerScale l : ℝ)

/-- With the reset data fixed, every sufficiently large degree has the stated
joint phase and residue limit at all parameters of the prescribed sign and at
zero. The noise at a given degree is common to all these parameters. -/
def towerFamilyStatement : Prop :=
  ∀ (g : Phase) (R : ℕ → Positive) (b r : Positive) (ξ : ℝ)
    (χ : ResidueSpec.ModelCharacter) (t : ℕ → ℝ) (w : Phase) (centre : Circle)
    (m : ResidualMarkData),
    exactPowers g = {0} →
    (ξ = -1 ∨ ξ = 1) →
    IsSimultaneousPowerDecision g R →
    signedDecidedPowers g R = (AddSubgroup.zmultiples ((b : ℕ) : ℤ) : Set ℤ) →
    (b : ℕ) ∣ (r : ℕ) →
    Tendsto (fun j => t j / ((R j : ℕ) : ℝ)) atTop (𝓝 (ξ * (b : ℕ) / (r : ℕ))) →
    IsPoweredDecisionData (g ^ (b : ℕ)) R
      (.moving χ t w 1 (ξ * (b : ℕ) / (r : ℕ)) centre m) →
    ∃ (J : ProbabilityMeasure Circle) (ρ : PartSize → ProbabilityMeasure Circle),
      IsJumpLaw m.jump J ∧ (∀ a, IsZoomNoise m.intensity a J (ρ a)) ∧
      (∀ᶠ l : Positive in atTop, stabilizer (ρ (towerScale l)) = {1} ∧
        ∀ v : ℝ, ξ * v > 0 ∨ v = 0 →
          ∃ M : ℕ → Positive,
            (∀ᶠ j in atTop, (M j : ℕ) = ⌊towerCutoffReal l v (R j) (t j)⌋₊) ∧
            IsPowerCut R M (towerScale l) ∧ HasPolynomialScale l v M t ∧
            Tendsto (fun j => residuePhaseEmpirical g (M j)) atTop
              (𝓝 (residuePhaseMarginal
                (liftMarkedPhase b
                  (poweredPhaseMarkedLaw χ w (polynomialPhasePositionLaw l v) (ρ (towerScale l))))))) ∧
      ∀ u : ℤ, ∀ᶠ l : Positive in atTop, fourierMoment (ρ (towerScale l)) u ≠ 0

end
end ComplexShiftLimits.TowerFamilySpec
