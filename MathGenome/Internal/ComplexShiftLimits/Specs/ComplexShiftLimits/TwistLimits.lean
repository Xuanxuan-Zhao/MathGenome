import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Polynomial
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.CentredLocal

open Filter MeasureTheory
open scoped Topology

namespace ComplexShiftLimits.TwistLimitsSpec

open ShiftSpec PolynomialSpec ResidueSpec CentredLocalSpec

noncomputable section

abbrev Observation := (ℝ × Path Circle) × ProfiniteInt

/-- The position, signed twist word, and residue are sampled at one integer. -/
def observation (N : Positive) (t : ℝ) (n : ℕ) : Observation :=
  (((n : ℝ) / (N : ℕ), fun h => extend (fun m => twist t (m : ℕ)) ((n : ℤ) + h)),
    (n : ProfiniteInt))

def sampleLaw (N : Positive) (t : ℝ) : ProbabilityMeasure Observation :=
  (uniformPrefix N).map (observation N t)

/-- In both branches Haar residues are independent of the position and twist word. -/
def withResidues (μ : ProbabilityMeasure (ℝ × Path Circle)) : ProbabilityMeasure Observation :=
  ⟨(μ : Measure _).prod residueHaar, inferInstance⟩

def localSampleLaw (N : Positive) (t : ℝ) (χ : ModelCharacter) (w : Phase) :
    ProbabilityMeasure (Observation × Path Circle) :=
  (uniformPrefix N).map fun n : ℕ =>
    (observation N t n, fun h => integerLocalFactor χ w (N : ℕ) ((n : ℤ) + h))

def withLocalFactor (μ : ProbabilityMeasure Observation) (χ : ModelCharacter) (w : Phase) :
    ProbabilityMeasure (Observation × Path Circle) :=
  μ.map fun y => (y, localFactorPath χ w y.2)

def CutoffsDiverge (N : ℕ → Positive) : Prop :=
  Tendsto (fun j => (N j : ℕ)) atTop atTop

def HasPolynomialHeight (N : ℕ → Positive) (t : ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ j, |t j| ≤ ((N j : ℕ) : ℝ) ^ C

def HasFixedScale (N : ℕ → Positive) (t : ℕ → ℝ) (s : ℝ) (γ : Circle) : Prop :=
  Tendsto t atTop (𝓝 s) ∧ Tendsto (fun j => twist (t j) (N j : ℕ)) atTop (𝓝 γ)

def fixedStatement : Prop :=
  ∀ (N : ℕ → Positive) (t : ℕ → ℝ) (C s : ℝ) (γ : Circle),
    CutoffsDiverge N → HasPolynomialHeight N t C → HasFixedScale N t s γ →
    Tendsto (fun j => sampleLaw (N j) (t j)) atTop
      (𝓝 (withResidues (fixedPhasePositionLaw s γ)))

def polynomialStatement : Prop :=
  ∀ (N : ℕ → Positive) (t : ℕ → ℝ) (C : ℝ) (d : Positive) (β : ℝ),
    CutoffsDiverge N → HasPolynomialHeight N t C → HasPolynomialScale d β N t →
    Tendsto (fun j => sampleLaw (N j) (t j)) atTop
      (𝓝 (withResidues (polynomialPhasePositionLaw d β)))

def fixedLocalStatement : Prop :=
  ∀ (N : ℕ → Positive) (t : ℕ → ℝ) (C s : ℝ) (γ : Circle) (χ : ModelCharacter) (w : Phase),
    CutoffsDiverge N → HasPolynomialHeight N t C → HasFixedScale N t s γ →
    AdmissiblePhase w →
    Tendsto (fun j => localSampleLaw (N j) (t j) χ w) atTop
      (𝓝 (withLocalFactor (withResidues (fixedPhasePositionLaw s γ)) χ w))

def polynomialLocalStatement : Prop :=
  ∀ (N : ℕ → Positive) (t : ℕ → ℝ) (C : ℝ) (d : Positive) (β : ℝ)
    (χ : ModelCharacter) (w : Phase),
    CutoffsDiverge N → HasPolynomialHeight N t C → HasPolynomialScale d β N t →
    AdmissiblePhase w →
    Tendsto (fun j => localSampleLaw (N j) (t j) χ w) atTop
      (𝓝 (withLocalFactor (withResidues (polynomialPhasePositionLaw d β)) χ w))

/-- Every sequence satisfying the height bound admits a subsequence in one of the two regimes. -/
def extractionStatement : Prop :=
  ∀ (N : ℕ → Positive) (t : ℕ → ℝ) (C : ℝ),
    CutoffsDiverge N → HasPolynomialHeight N t C →
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ((∃ s γ, HasFixedScale (N ∘ σ) (t ∘ σ) s γ) ∨
       (∃ d β, HasPolynomialScale d β (N ∘ σ) (t ∘ σ)))

end
end ComplexShiftLimits.TwistLimitsSpec
