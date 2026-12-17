import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.OrbitCoordinates
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.UnitCocycle
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open MeasureTheory
open scoped BigOperators ENNReal

namespace ArithmeticShiftLaws.PrimeIncrementsSpec

open OrbitCoordinatesSpec UnitCocycleSpec

noncomputable section

/-- The unit parts in the local factorization of the profinite integer.
At a zero local coordinate use the unit one. -/
def unitPart (z : ResidueSpecs.profiniteIntValue) : ResidueSpecs.profiniteIntValueˣ := by
  classical
  exact MulEquiv.piUnits.symm fun p =>
    if h : z p = 0 then 1 else PadicInt.unitCoeff h

/-- The unit parts of a prime embedded diagonally in the profinite integers. -/
def primeUnitPart (p : Nat.Primes) : ResidueSpecs.profiniteIntValueˣ :=
  unitPart (ResidueSpecs.diagonalValue (p.val : ℤ))

/-- Transfer the original labels to the acting algebra using the image map. -/
def mapLabels {B D : Type*} [CommRing B] [CommRing D]
    (f : B →+* D) (A : PrimePowerLabels B) : PrimePowerLabels D :=
  ⟨fun p k => Units.map f.toMonoidHom (A.val p k), fun p => by simp only [A.property p, map_one]⟩

variable {D : Type*} [CommRing D] [TopologicalSpace D] {K : Subgroup Dˣ} {a b : ℕ}

variable (e : Dˣ ⧸ K ≃ₜ* Multiplicative (GStar a b)) (A : PrimePowerLabels D)

/-- The additive increment obtained from the finitely many prime factors of the dilation. -/
def additiveIncrement (c d : ℕ) [NeZero d] (z : ResidueSpecs.profiniteIntValue) : GStar a b :=
  let z' := (PartialDilationsSpec.dilation c d (z, 0)).1
  ∑ p ∈ ((c * d).primeFactors.subtype Nat.Prime),
    (unitClass e (A.val p (ResidueSpecs.valuationValue p z')) -
      unitClass e (A.val p (ResidueSpecs.valuationValue p z)))

/-- The additive dilation equation, on the domain of each reduced positive rational.
The upper position bound defaults to one. -/
def SatisfiesAdditiveRescaling (translate : PartialDilationsSpec.Space → GStar a b)
    (C : ℝ := 1) : Prop :=
  ∀ (c d : ℕ) [NeZero c] [NeZero d], c.Coprime d →
    ∀ᵐ x ∂(PartialDilationsSpec.ambientMeasure.restrict (PartialDilationsSpec.domain c d C)),
      translate (PartialDilationsSpec.dilation c d x) - translate x =
        additiveIncrement e A c d x.1

/-- A unit homomorphism factors through some positive finite residue modulus. -/
def FactorsThroughResidue (ψ : ResidueSpecs.profiniteIntValueˣ →* Multiplicative (GStar a b)) :
    Prop :=
  ∃ (m : ℕ) (hm : NeZero m),
    letI := hm
    ∃ ψm : (ZMod m)ˣ →* Multiplicative (GStar a b),
      ψ = ψm.comp (Units.map (ResidueSpecs.residueValue m).toMonoidHom)

variable (γ : ℝ →+ GStar a b)
  (ψ : ResidueSpecs.profiniteIntValueˣ →* Multiplicative (GStar a b))

/-- The increment after removing the real and unit homomorphisms. -/
def primeIncrement (p : Nat.Primes) (k : ℕ) : GStar a b :=
  unitClass e (A.val p k) - γ ((k : ℝ) * Real.log (p.val : ℝ)) -
    k • (ψ (primeUnitPart p)).toAdd

/-- The summand of the square-energy condition. -/
def energyTerm (p : Nat.Primes) : ℝ :=
  min 1 (size (primeIncrement e A γ ψ p 1) ^ 2) / (p.val : ℝ)

/-- The extended sum of the nonnegative prime energies. -/
def energy : ℝ≥0∞ :=
  ∑' p : Nat.Primes, ENNReal.ofReal (energyTerm e A γ ψ p)

/-- The deterministic compensator from the truncated principal lift. -/
def compensator (p : Nat.Primes) : GStar a b :=
  let x := primeIncrement e A γ ψ p 1
  reduce ((if size x ≤ 1 then (1 / (p.val : ℝ)) else 0) • principalLift x)

/-- The partial sum through the prime cutoff, inclusive. -/
def compensatedSum (y : ℕ) (z : ResidueSpecs.profiniteIntValue) : GStar a b :=
  ∑ p ∈ (Finset.range (y + 1)).subtype Nat.Prime,
    (primeIncrement e A γ ψ p (ResidueSpecs.valuationValue p z) - compensator e A γ ψ p)

def unitPartCoordinateStatement : Prop :=
  ∀ (z : ResidueSpecs.profiniteIntValue) (p : Nat.Primes) (h : z p ≠ 0),
    MulEquiv.piUnits (unitPart z) p = PadicInt.unitCoeff h

def primeUnitPartCoordinateStatement : Prop :=
  ∀ p : Nat.Primes, MulEquiv.piUnits (primeUnitPart p) p = 1

def additiveIncrement_eq_unitClassStatement : Prop :=
  ∀ {B D : Type*} [CommRing B] [CommRing D] [TopologicalSpace D]
    {K : Subgroup Dˣ} {a b : ℕ} (e : Dˣ ⧸ K ≃ₜ* Multiplicative (GStar a b))
    (f : B →+* D) (L : PrimePowerLabels B)
    (c d : ℕ) [NeZero d] (z : ResidueSpecs.profiniteIntValue),
    additiveIncrement e (mapLabels f L) c d z =
      unitClass e (Units.map f.toMonoidHom (rescalingMultiplier L c d z))

def primeIncrement_zeroStatement : Prop :=
  ∀ {D : Type*} [CommRing D] [TopologicalSpace D]
    {K : Subgroup Dˣ} {a b : ℕ} (e : Dˣ ⧸ K ≃ₜ* Multiplicative (GStar a b))
    (A : PrimePowerLabels D) (γ : ℝ →+ GStar a b)
    (ψ : ResidueSpecs.profiniteIntValueˣ →* Multiplicative (GStar a b)) (p : Nat.Primes),
    primeIncrement e A γ ψ p 0 = 0

def energy_lt_top_iffStatement : Prop :=
  ∀ {D : Type*} [CommRing D] [TopologicalSpace D]
    {K : Subgroup Dˣ} {a b : ℕ} (e : Dˣ ⧸ K ≃ₜ* Multiplicative (GStar a b))
    (A : PrimePowerLabels D) (γ : ℝ →+ GStar a b)
    (ψ : ResidueSpecs.profiniteIntValueˣ →* Multiplicative (GStar a b)),
    energy e A γ ψ < ⊤ ↔ Summable (energyTerm e A γ ψ)

abbrev unitPartType := type_of% unitPart
abbrev primeUnitPartType := type_of% primeUnitPart
abbrev mapLabelsType := type_of% @mapLabels
abbrev additiveIncrementType := type_of% @additiveIncrement
abbrev satisfiesAdditiveRescalingType := type_of% @SatisfiesAdditiveRescaling
abbrev factorsThroughResidueType := type_of% @FactorsThroughResidue
abbrev primeIncrementType := type_of% @primeIncrement
abbrev energyTermType := type_of% @energyTerm
abbrev energyType := type_of% @energy
abbrev compensatorType := type_of% @compensator
abbrev compensatedSumType := type_of% @compensatedSum

end

end ArithmeticShiftLaws.PrimeIncrementsSpec
