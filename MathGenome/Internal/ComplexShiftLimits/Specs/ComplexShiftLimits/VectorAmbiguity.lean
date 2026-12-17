import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.JointMasked
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ApproximateSelector
import Mathlib.Data.Int.Interval

open MeasureTheory
open scoped BigOperators

namespace ComplexShiftLimits.VectorAmbiguitySpec

noncomputable section

open ResidueSpec (ProfiniteInt residueHaar translate)
open JointMaskedSpec (JointMaskedModelData jointMaskedRadius jointMaskedPhase)
open NoiseSpec (Torus torusCharacter torusFourierMoment)
open LatticeSpec (ExponentVector latticeRowMap)
open ApproximateSelectorSpec (LowerCoefficients fixedTopPaths minimumCost)
open TopCoordinatesSpec (phasePolynomialFiber)

variable {s b l : ℕ}

/-- Fixed rows have degree zero. In a moving row, the top term at the
prescribed order vanishes when the Taylor parameter is zero. -/
def degrees (d : JointMaskedModelData s b l) : Fin (b + l) → ℕ :=
  Fin.append (fun _ : Fin b => 0) (fun i : Fin l =>
    if d.phase.β i = 0 then (d.phase.degree i : ℕ) - 1 else (d.phase.degree i : ℕ))

def localFactors (d : JointMaskedModelData s b l) (z : ProfiniteInt) : Torus (b + l) :=
  fun i => ResidueSpec.localFactor (d.phase.χ i) (d.phase.w i) z

/-- The observation tests at an untranslated residue. -/
def active (d : JointMaskedModelData s b l) (z : ProfiniteInt)
    (u : ExponentVector (b + l)) : Prop :=
  torusFourierMoment (JointModelSpec.jointNoiseLaw d.phase) u ≠ 0 ∧
    ∀ j, latticeRowMap d.phase.basis u j ≠ 0 → 0 < jointMaskedRadius d z j

def signal (d : JointMaskedModelData s b l) (u : ExponentVector (b + l))
    (z : ProfiniteInt) : Circle :=
  torusCharacter (latticeRowMap d.phase.basis u) (jointMaskedPhase d z) *
    torusCharacter u (localFactors d z)

/-- The product topology and group use the usual additive residue coordinate. -/
abbrev Pair (m : ℕ) := Multiplicative ProfiniteInt × Torus m

def radiusAgreement (d : JointMaskedModelData s b l) (a : ProfiniteInt) : Prop :=
  ∀ᵐ z ∂residueHaar, ∀ j, jointMaskedRadius d z j = jointMaskedRadius d (z + a) j

def admissible (d : JointMaskedModelData s b l) (p : Pair (b + l)) : Prop :=
  radiusAgreement d p.1.toAdd ∧
    ∀ᵐ z ∂residueHaar, ∃ Q : Fin (b + l) → ShiftSpec.Path Circle,
      (∀ i, Q i ∈ phasePolynomialFiber (degrees d i) (p.2 i)) ∧
      ∀ h u, active d (translate h z) u →
        signal d u (translate h z) =
          signal d u (translate h (z + p.1.toAdd)) * torusCharacter u (fun i => Q i h)

def ambiguity (d : JointMaskedModelData s b l) : Set (Torus (b + l)) :=
  Prod.snd '' {p : Pair (b + l) | admissible d p}

def window (m n : ℕ) : Finset (ℤ × ExponentVector m) :=
  (Finset.Icc (-(n : ℤ)) (n : ℤ)).product
    (Fintype.piFinset (fun _ : Fin m => Finset.Icc (-(n : ℤ)) (n : ℤ)))

open Classical in
def discrepancy (d : JointMaskedModelData s b l) (a : ProfiniteInt)
    (j : ℤ × ExponentVector (b + l)) (z : ProfiniteInt)
    (Q : Fin (b + l) → ShiftSpec.Path Circle) : ℝ :=
  if active d (translate j.1 z) j.2 then
    ‖(signal d j.2 (translate j.1 z) : ℂ) -
      ((signal d j.2 (translate j.1 (z + a)) *
        torusCharacter j.2 (fun i => Q i j.1) : Circle) : ℂ)‖
  else 0

def cost (d : JointMaskedModelData s b l) (p : Pair (b + l)) (n : ℕ)
    (z : ProfiniteInt) (q : LowerCoefficients (degrees d)) : ℝ :=
  ∑ j ∈ window (b + l) n, discrepancy d p.1.toAdd j z (fixedTopPaths p.2 q)

def integratedCost (d : JointMaskedModelData s b l) (p : Pair (b + l)) (n : ℕ) : ℝ :=
  ∫ z, minimumCost (cost d p n) z ∂residueHaar

/-- The bounded injective transform used to compare potentially unbounded radii. -/
def boundedRadius (x : ℝ) : ℝ := x / (1 + x)

def radiusCost (d : JointMaskedModelData s b l) (a : ProfiniteInt) (j : Fin s) : ℝ :=
  ∫ z, |boundedRadius (jointMaskedRadius d z j) -
    boundedRadius (jointMaskedRadius d (z + a) j)| ∂residueHaar

def radiusTestStatement : Prop :=
  ∀ {s b l} (d : JointMaskedModelData s b l) a,
    radiusAgreement d a ↔ ∀ j, radiusCost d a j = 0

def finiteCostTestStatement : Prop :=
  ∀ {s b l} (d : JointMaskedModelData s b l) p,
    admissible d p ↔ radiusAgreement d p.1.toAdd ∧ ∀ n, integratedCost d p n = 0

def approximateChoicesStatement : Prop :=
  ∀ {s b l} (d : JointMaskedModelData s b l) p, admissible d p →
    ∀ n (ε : ℝ), 0 < ε →
      ∃ Q : ProfiniteInt → Fin (b + l) → ShiftSpec.Path Circle,
        Measurable Q ∧
        (∀ z i, Q z i ∈ phasePolynomialFiber (degrees d i) (p.2 i)) ∧
        ∀ᵐ z ∂residueHaar,
          ∑ j ∈ window (b + l) n, discrepancy d p.1.toAdd j z (Q z) < ε

def admissibleSubgroupStatement : Prop :=
  ∀ {s b l} (d : JointMaskedModelData s b l),
    ∃ H : Subgroup (Pair (b + l)), (H : Set (Pair (b + l))) = {p | admissible d p}

def admissibleClosedStatement : Prop :=
  ∀ {s b l} (d : JointMaskedModelData s b l),
    IsClosed {p : Pair (b + l) | admissible d p}

def ambiguityZeroStatement : Prop :=
  ∀ {s} (d : JointMaskedModelData s 0 0), ambiguity d = {1}

end
end ComplexShiftLimits.VectorAmbiguitySpec

namespace ComplexShiftLimits.VectorAmbiguitySpec

abbrev degreesType := type_of% @degrees
abbrev localFactorsType := type_of% @localFactors
abbrev activeType := type_of% @active
abbrev signalType := type_of% @signal
abbrev admissibleType := type_of% @admissible
abbrev radiusAgreementType := type_of% @radiusAgreement
abbrev ambiguityType := type_of% @ambiguity
abbrev windowType := type_of% @window
abbrev discrepancyType := type_of% @discrepancy
abbrev costType := type_of% @cost
abbrev integratedCostType := type_of% @integratedCost
abbrev boundedRadiusType := type_of% @boundedRadius
abbrev radiusCostType := type_of% @radiusCost

end ComplexShiftLimits.VectorAmbiguitySpec
