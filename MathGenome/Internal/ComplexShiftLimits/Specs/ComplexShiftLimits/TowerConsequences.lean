import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.TowerHaar
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.RadialLimit
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ComplexNecessity

open Filter MeasureTheory
open scoped Topology

namespace ComplexShiftLimits.TowerConsequencesSpec

open ShiftSpec ApproximationSpec ResidueSpec RadialSpec RadialLimitSpec
open PhaseModelSpec ComplexModelSpec ComplexNecessitySpec
open ReadPhaseSpec PowerCutsSpec TowerFamilySpec WindowIndependenceSpec
open DecisionDataSpec NoiseDataSpec NoiseSpec ZoomSpec

noncomputable section

/-- Multiply a fixed phase by a prescribed modulus on positive arguments. -/
def withRadius (f : Positive → ℝ) (g : Phase) (n : Positive) : ℂ :=
  (f n : ℂ) * (g (n : ℕ) : ℂ)

/-- Retain the original phase and the radial observation from the same residue. -/
def pairedRadialLaw (B : Set Nat.Primes) (a : RadialLogWeights B) (ℓ : ℝ)
    (μ : MarkedLaw Circle) : MarkedLaw (Circle × ℂ) :=
  μ.map (fun x => (x.1, x.2.1, fun h => (x.2.2 h, complexWord B a ℓ x.1 x.2.2 h)))

def residueWord {E : Type*} (x : ProfiniteInt × ℝ × Path E) : ProfiniteInt × Path E :=
  (x.1, x.2.2)

/-- Transfer on the original cutoffs, with their joint finite radial drift.
The phase and modulus are sampled at the same integers. -/
def adjoinPrescribedRadiiStatement : Prop :=
  ∀ (f : Positive → ℝ) (g : Phase) (B : Set Nat.Primes) (a : RadialLogWeights B)
    (ℓ : ℝ) (N : ℕ → Positive) (μ : MarkedLaw Circle),
    IsCompletelyMultiplicative f → HasRadialData f B a → AdmissibleRadial B a →
    Tendsto (fun j => radialCentre B a (N j)) atTop (𝓝 ℓ) →
    IsMarkedShiftLimitAlong (fun _ => g.circleExtend) N μ →
    IsMarkedShiftLimitAlong
      (fun _ => extend (fun n : Positive => (g (n : ℕ), withRadius f g n))) N
      (pairedRadialLaw B a ℓ μ)

def ergodicPhaseSubsequenceStatement : Prop :=
  ∀ g : Phase,
    (∃ X ∈ shiftLimitSet g.circleExtend,
      Ergodic (shift : Path Circle → Path Circle) (X : Measure (Path Circle))) ↔
    exactPowers g = {0} ∨
      ∃ (e : Positive) (χ : ModelCharacter) (w : Phase),
        exactPowers g = (AddSubgroup.zmultiples ((e : ℕ) : ℤ) : Set ℤ) ∧
        IsExactPretence (g ^ (e : ℕ)) χ w 0

/-- The radial iid-phase limit and, whenever the phase has a moving tower,
the entire same-scale family of radial limits. The window assertion belongs
to the underlying phase paired with the shared residue and position. -/
def radialTowerStatement : Prop :=
  ∀ (f : Positive → ℝ) (g : Phase) (B : Set Nat.Primes) (a : RadialLogWeights B) (ℓ : ℝ),
    IsCompletelyMultiplicative f → HasRadialData f B a → AdmissibleRadial B a →
    Tendsto (radialCentre B a) atTop (𝓝 ℓ) → exactPowers g = {0} →
    let pair := extend (fun n : Positive => (g (n : ℕ), withRadius f g n))
    let haar := phaseModelMarkedLaw .haar
    let haarComplex := complexModelLaw (.nonzero B a ℓ .haar)
    (∃ N : ℕ → Positive, IsMarkedShiftLimitAlong (fun _ => pair) N
      (pairedRadialLaw B a ℓ haar) ∧ IsOrdinaryShiftLimitAlong (withRadius f g) N haarComplex) ∧
    Ergodic (shift : Path ℂ → Path ℂ) (haarComplex : Measure (Path ℂ)) ∧
    (IsFullShiftLimit g.circleExtend (phaseModelLaw .haar) →
      Tendsto (fun N => markedEmpiricalLaw pair N) atTop (𝓝 (pairedRadialLaw B a ℓ haar)) ∧
      IsFullShiftLimit (extend (withRadius f g)) haarComplex) ∧
    (IsFullShiftLimit g.circleExtend (phaseModelLaw .haar) ∨
      ∃ (R : ℕ → Positive) (b : Positive) (ξ : ℝ) (χ : ModelCharacter) (w : Phase)
        (t : ℕ → ℝ) (centre : Circle) (m : ResidualMarkData) (J : ProbabilityMeasure Circle)
        (ρ : PartSize → ProbabilityMeasure Circle),
        (ξ = -1 ∨ ξ = 1) ∧ IsSimultaneousPowerDecision g R ∧
        signedDecidedPowers g R = (AddSubgroup.zmultiples ((b : ℕ) : ℤ) : Set ℤ) ∧
        (∃ r : Positive, (b : ℕ) ∣ (r : ℕ) ∧
          Tendsto (fun j => t j / ((R j : ℕ) : ℝ)) atTop (𝓝 (ξ * (b : ℕ) / (r : ℕ))) ∧
          IsPoweredDecisionData (g ^ (b : ℕ)) R
            (.moving χ t w 1 (ξ * (b : ℕ) / (r : ℕ)) centre m)) ∧
        IsJumpLaw m.jump J ∧ (∀ c, IsZoomNoise m.intensity c J (ρ c)) ∧
        ∀ᶠ l : Positive in atTop, ∀ v : ℝ, ξ * v > 0 ∨ v = 0 →
          let model := PhaseModelData.moving b χ w l v (ρ (towerScale l))
          let normalized := ComplexModelData.nonzero B a ℓ
            (.moving b χ (eraseBadPhase B w) l v (ρ (towerScale l)))
          IsAdmissiblePhaseModel model ∧ IsAdmissibleComplexModel normalized ∧
          ¬ Ergodic (shift : Path ℂ → Path ℂ) (complexModelLaw normalized : Measure (Path ℂ)) ∧
          (∀ H : Finset ℤ, H.card ≤ (l : ℕ) →
            (phaseModelMarkedLaw model : Measure MarkedPhaseSample).map
              (fun x => (x.1, x.2.1, H.restrict x.2.2)) = markedHaarWindow H) ∧
          ∃ M : ℕ → Positive,
            (∀ᶠ j in atTop, (M j : ℕ) = ⌊towerCutoffReal l v (R j) (t j)⌋₊) ∧
            IsPowerCut R M (towerScale l) ∧ PolynomialSpec.HasPolynomialScale l v M t ∧
            Tendsto (fun j => (M j : ℕ)) atTop atTop ∧
            Tendsto (fun j => (markedEmpiricalLaw pair (M j)).map residueWord) atTop
              (𝓝 ((pairedRadialLaw B a ℓ (phaseModelMarkedLaw model)).map residueWord)) ∧
            IsOrdinaryShiftLimitAlong (withRadius f g) M (complexModelLaw normalized))

end
end ComplexShiftLimits.TowerConsequencesSpec
