import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Residues
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApConductor

open scoped BigOperators
open OrdinaryV89 (PrimeIntegers)

namespace ComplexShiftLimits.LocalPairsSpec

noncomputable section

open ResidueSpec (ModelCharacter)

private theorem conductorFactorsExist (χ : ModelCharacter) :
    ∃ ψ : (r : (χ.level : ℕ).primeFactors) →
        DirichletCharacter ℂ (r.val ^ (χ.level : ℕ).factorization r.val),
      ∀ u : (ZMod (χ.level : ℕ))ˣ, χ.character (u : ZMod (χ.level : ℕ)) =
        ∏ r : (χ.level : ℕ).primeFactors, ψ r (ZMod.unitsMap (Nat.ordProj_dvd _ r) u) := by
  let : NeZero (χ.level : ℕ) := ⟨χ.level.ne_zero⟩
  exact (OrdinaryV89.ApConductor.primePowerFactors (χ.level : ℕ) χ.character).exists

/-- The CRT factors on the prime-power divisors of the conductor. -/
def conductorPrimeCharacter (χ : ModelCharacter) :
    (r : (χ.level : ℕ).primeFactors) →
      DirichletCharacter ℂ (r.val ^ (χ.level : ℕ).factorization r.val) :=
  (conductorFactorsExist χ).choose

def conductorPrimeCharacterProductStatement : Prop :=
  ∀ (χ : ModelCharacter) (u : (ZMod (χ.level : ℕ))ˣ),
    χ.character (u : ZMod (χ.level : ℕ)) =
      ∏ r : (χ.level : ℕ).primeFactors,
        conductorPrimeCharacter χ r (ZMod.unitsMap (Nat.ordProj_dvd _ r) u)

private def circleUnitValue {m : ℕ} (ψ : DirichletCharacter ℂ m) :
    (ZMod m)ˣ →* Circle where
  toFun u := ⟨ψ (u : ZMod m), (mem_sphere_zero_iff_norm).2 (ψ.unit_norm_eq_one u)⟩
  map_one' := Subtype.ext (show ψ 1 = 1 from map_one ψ)
  map_mul' u v := Subtype.ext (show ψ ((u : ZMod m) * v) = ψ (u : ZMod m) * ψ v from
    map_mul ψ (u : ZMod m) v)

/-- The local character on (p)-adic units, trivial away from the conductor. -/
def localUnitCharacter (χ : ModelCharacter) (p : Nat.Primes) : (PrimeIntegers p)ˣ →* Circle :=
  if hp : p.val ∈ (χ.level : ℕ).primeFactors then
    (circleUnitValue (conductorPrimeCharacter χ ⟨p.val, hp⟩)).comp
      (Units.map (LocalUniformity.Compatible.residue p.val
        ((χ.level : ℕ).factorization p.val)).toMonoidHom)
  else 1

private theorem isUnit_primeCast (χ : ModelCharacter) (p : Nat.Primes)
    (r : (χ.level : ℕ).primeFactors) (h : r.val ≠ p.val) :
    IsUnit (p.val : ZMod (r.val ^ (χ.level : ℕ).factorization r.val)) := by
  let : NeZero (r.val ^ (χ.level : ℕ).factorization r.val) :=
    ⟨OrdinaryV89.ProfiniteInt.primePower_ne_zero _ r⟩
  rw [ZMod.isUnit_iff_coprime]
  exact ((Nat.coprime_primes p.property (Nat.prime_of_mem_primeFactors r.property)).2
    h.symm).pow_right _

/-- The valuation multiplier `λₚ` in the local phase factor. -/
def localPhaseMultiplier (χ : ModelCharacter) (w : ShiftSpec.Phase) (p : Nat.Primes) :
    Circle :=
  if p.val ∈ (χ.level : ℕ).primeFactors then
    w p.val * ∏ r : (χ.level : ℕ).primeFactors, if h : r.val ≠ p.val then
      (circleUnitValue (conductorPrimeCharacter χ r) (isUnit_primeCast χ p r h).unit)⁻¹
    else 1
  else w p.val

/-- Local phase data, in a common type for comparing different conductors. -/
def localPhasePair (χ : ModelCharacter) (w : ShiftSpec.Phase) (p : Nat.Primes) :
    ((PrimeIntegers p)ˣ →* Circle) × Circle :=
  (localUnitCharacter χ p, localPhaseMultiplier χ w p)

open Classical in
/-- The factor `Lₚ(y)` of the phase in a single local coordinate.
The value at the exceptional point zero is set to one. -/
def localPhasePiece (χ : ModelCharacter) (w : ShiftSpec.Phase) (p : Nat.Primes)
    (y : PrimeIntegers p) : Circle :=
  if hy : y ≠ 0 then
    localPhaseMultiplier χ w p ^ y.valuation * localUnitCharacter χ p (PadicInt.unitCoeff hy)
  else 1

/-- A good prime whose local phase pair is nontrivial. -/
def PhaseActive (B : Set Nat.Primes) (χ : ModelCharacter) (w : ShiftSpec.Phase)
    (p : Nat.Primes) : Prop :=
  p ∉ B ∧ localPhasePair χ w p ≠ (1, 1)

abbrev conductorPrimeCharacterType := type_of% @conductorPrimeCharacter
abbrev localUnitCharacterType := type_of% @localUnitCharacter
abbrev localPhaseMultiplierType := type_of% @localPhaseMultiplier
abbrev localPhasePairType := type_of% @localPhasePair
abbrev localPhasePieceType := type_of% @localPhasePiece
abbrev PhaseActiveType := type_of% @PhaseActive

end
end ComplexShiftLimits.LocalPairsSpec
