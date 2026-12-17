import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ComplexModel
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.CosetTest
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Topology.Instances.ZMod

open scoped BigOperators Function

namespace ComplexShiftLimits.RawCoordinatesSpec

noncomputable section

open PhaseModelSpec (PhaseModelData)
open RadialSpec (RadialLogWeights)
open ResidueSpec (ModelCharacter ProfiniteInt)
open ShiftSpec (Path Phase)

/-- The conductor of the phase background, with conductor one in the Haar branch. -/
def coordinateConductor : PhaseModelData → ℕ+
  | .haar => 1
  | .fixed _ χ .. | .moving _ χ .. => χ.level

/-- The binomial degree bound. In the Haar branch there is no polynomial. -/
def coordinateDegree : PhaseModelData → ℕ
  | .haar | .fixed .. => 0
  | .moving _ _ _ d β _ => if β = 0 then (d : ℕ) - 1 else d

/-- An active good prime has a radial weight or a nontrivial local phase pair. -/
def ActiveGoodPrime {B : Set Nat.Primes} (a : RadialLogWeights B)
    (phase : PhaseModelData) (p : {p : Nat.Primes // p ∉ B}) : Prop :=
  a p ≠ 0 ∨ match phase with
  | .haar => False
  | .fixed _ χ w .. | .moving _ χ w .. => LocalPairsSpec.localPhasePair χ w p.val ≠ (1, 1)

def badPrimeExponent (q : ℕ+) (p : Nat.Primes) : ℕ :=
  max 1 ((q : ℕ).factorization p.val)

/-- The bad coordinates include all bad primes, even those outside the test modulus. -/
abbrev BadResidueCoordinates (B : Set Nat.Primes) (q : ℕ+) :=
  (p : B) → ZMod (p.val.val ^ badPrimeExponent q p.val)

/-- The compact residue group of the nonzero model. -/
abbrev RawResidueCoordinates {B : Set Nat.Primes} (a : RadialLogWeights B)
    (phase : PhaseModelData) :=
  ((p : {p : {p : Nat.Primes // p ∉ B} // ActiveGoodPrime a phase p}) →
    OrdinaryV89.PrimeIntegers p.val.val) × BadResidueCoordinates B (coordinateConductor phase)

/-- Project the profinite sample to the active good and finite bad coordinates. -/
def rawResidueProjection {B : Set Nat.Primes} (a : RadialLogWeights B)
    (phase : PhaseModelData) (z : ProfiniteInt) : RawResidueCoordinates a phase :=
  (fun p => z p.val.val, fun p =>
    LocalUniformity.Compatible.residue p.val.val
      (badPrimeExponent (coordinateConductor phase) p.val) (z p.val))

/-- Retain the coefficients including the leading coefficient when there is a phase background. -/
abbrev RawPhaseCoordinates (phase : PhaseModelData) : Type :=
  match phase with
  | .haar => Unit
  | .fixed .. | .moving .. => Fin (coordinateDegree phase + 1) → Circle

/-- Raw coordinates of a nonzero model with parameters given by its radial and phase branches. -/
abbrev RawCoordinates {B : Set Nat.Primes} (a : RadialLogWeights B) (phase : PhaseModelData) :=
  RawResidueCoordinates a phase × RawPhaseCoordinates phase

def rawCoordinates {B : Set Nat.Primes} (a : RadialLogWeights B) (phase : PhaseModelData)
    (z : ProfiniteInt) (A : RawPhaseCoordinates phase) : RawCoordinates a phase :=
  (rawResidueProjection a phase z, A)

/-- Read the retained coefficients from the phase path by differences at zero. -/
def rawPhaseProjection : (phase : PhaseModelData) → Path Circle → RawPhaseCoordinates phase
  | .haar, _ => ()
  | .fixed .., P | .moving .., P => fun j => TopCoordinatesSpec.leadingDifference j.val P

/-- View the bad coordinates in the finite congruence test via CRT. -/
def liveCoordinateCRT (B : Set Nat.Primes) (k : ℕ) (q : ℕ+) :
    ZMod (LiveModulusSpec.liveModulus B k q : ℕ) ≃+*
      ((p : LiveModulusSpec.liveModulusPrimes B k q) → ZMod (p.val.val ^ badPrimeExponent q p.val)) := by
  let S := LiveModulusSpec.liveModulusPrimes B k q
  let m (p : S) := p.val.val ^ badPrimeExponent q p.val
  have hprod : (LiveModulusSpec.liveModulus B k q : ℕ) = ∏ p : S, m p := by
    exact (Finset.prod_coe_sort S (fun p => p.val ^ badPrimeExponent q p)).symm
  have hcop : Pairwise (Nat.Coprime on m) := by
    intro p r h
    exact Nat.coprime_pow_primes _ _ p.val.prop r.val.prop
      (fun he => h (Subtype.ext (Subtype.ext he)))
  exact (ZMod.ringEquivCongr hprod).trans (ZMod.prodEquivPi m hcop)

open Classical in
def liveCoordinateResidue {B : Set Nat.Primes} (k : ℕ) {q : ℕ+}
    (z : BadResidueCoordinates B q) : ZMod (LiveModulusSpec.liveModulus B k q : ℕ) :=
  (liveCoordinateCRT B k q).symm
    (fun p => z ⟨p.val, (Finset.mem_filter.mp p.prop).2⟩)

private theorem selfModulusEq (B : Set Nat.Primes) (k : ℕ) (χ : ModelCharacter) :
    (LiveModulusSpec.liveModulus B k χ.level : ℕ) =
      (CosetTestSpec.comparisonModulus B k χ χ : ℕ) := by
  have h : χ.level.lcm χ.level = χ.level := Subtype.ext (Nat.lcm_self _)
  simp [CosetTestSpec.comparisonModulus, h]

def selfComparisonResidue {B : Set Nat.Primes} (k : ℕ) (χ : ModelCharacter)
    (z : BadResidueCoordinates B χ.level) :
    ZMod (CosetTestSpec.comparisonModulus B k χ χ : ℕ) :=
  ZMod.ringEquivCongr (selfModulusEq B k χ) (liveCoordinateResidue k z)

/-- At every bad prime compare the images in the residue field. -/
def SameBadPrimeResidues {B : Set Nat.Primes} {q : ℕ+}
    (z z' : BadResidueCoordinates B q) : Prop :=
  ∀ p : B, (ZMod.cast (z p) : ZMod p.val.val) = ZMod.cast (z' p)

/-- The unit tests in the observable quotient. Addition of the integer site takes place
in the common residue ring, so any integer lift gives the same test. -/
def phaseCoordinatesRelated {B : Set Nat.Primes} (k : ℕ) (χ : ModelCharacter) (w : Phase)
    (z z' : BadResidueCoordinates B χ.level) (P P' : Path Circle) : Prop :=
  SameBadPrimeResidues z z' ∧
    let x := selfComparisonResidue k χ z
    let a := selfComparisonResidue k χ z' - x
    ∀ h : ℤ, IsUnit (x + (h : ZMod (CosetTestSpec.comparisonModulus B k χ χ : ℕ))) →
      P' h / P h = CosetTestSpec.comparisonRatio B k χ χ w w a (x + h)

/-- The observable relation on raw coordinates, before forming equivalence classes. -/
def rawCoordinateRelation {B : Set Nat.Primes} (a : RadialLogWeights B) :
    (phase : PhaseModelData) → RawCoordinates a phase → RawCoordinates a phase → Prop
  | .haar, C, C' => C = C'
  | .fixed _ χ w _ _, C, C' =>
    C.1.1 = C'.1.1 ∧
      phaseCoordinatesRelated 0 χ w C.1.2 C'.1.2
        (TopCoordinatesSpec.binomialPhase C.2) (TopCoordinatesSpec.binomialPhase C'.2)
  | .moving r χ w d β ρ, C, C' =>
    C.1.1 = C'.1.1 ∧
      phaseCoordinatesRelated (coordinateDegree (.moving r χ w d β ρ)) χ w C.1.2 C'.1.2
        (TopCoordinatesSpec.binomialPhase C.2) (TopCoordinatesSpec.binomialPhase C'.2)

def liveCoordinateResidueProjectionStatement : Prop :=
  ∀ (B : Set Nat.Primes) (a : RadialLogWeights B) (phase : PhaseModelData) (k : ℕ)
    (z : ProfiniteInt),
    let q := coordinateConductor phase
    letI : NeZero (LiveModulusSpec.liveModulus B k q : ℕ) :=
      ⟨(LiveModulusSpec.liveModulus B k q).ne_zero⟩
    liveCoordinateResidue k (rawResidueProjection a phase z).2 =
      ResidueSpec.residue (LiveModulusSpec.liveModulus B k q : ℕ) z

abbrev coordinateConductorType := type_of% @coordinateConductor
abbrev coordinateDegreeType := type_of% @coordinateDegree
abbrev ActiveGoodPrimeType := type_of% @ActiveGoodPrime
abbrev badPrimeExponentType := type_of% @badPrimeExponent
abbrev BadResidueCoordinatesType := type_of% @BadResidueCoordinates
abbrev RawResidueCoordinatesType := type_of% @RawResidueCoordinates
abbrev rawResidueProjectionType := type_of% @rawResidueProjection
abbrev RawPhaseCoordinatesType := type_of% @RawPhaseCoordinates
abbrev RawCoordinatesType := type_of% @RawCoordinates
abbrev rawCoordinatesType := type_of% @rawCoordinates
abbrev rawPhaseProjectionType := type_of% @rawPhaseProjection
abbrev liveCoordinateCRTType := type_of% @liveCoordinateCRT
abbrev liveCoordinateResidueType := type_of% @liveCoordinateResidue
abbrev selfComparisonResidueType := type_of% @selfComparisonResidue
abbrev SameBadPrimeResiduesType := type_of% @SameBadPrimeResidues
abbrev phaseCoordinatesRelatedType := type_of% @phaseCoordinatesRelated
abbrev rawCoordinateRelationType := type_of% @rawCoordinateRelation

end
end ComplexShiftLimits.RawCoordinatesSpec
