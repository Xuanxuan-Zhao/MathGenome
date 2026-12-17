import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.RawCoordinates
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CosetTest
import Mathlib.NumberTheory.Padics.ProperSpace

open scoped BigOperators

namespace ComplexShiftLimits

noncomputable section

abbrev coordinateConductor := @RawCoordinatesSpec.coordinateConductor
abbrev coordinateDegree := @RawCoordinatesSpec.coordinateDegree
abbrev ActiveGoodPrime := @RawCoordinatesSpec.ActiveGoodPrime
abbrev badPrimeExponent := @RawCoordinatesSpec.badPrimeExponent
abbrev BadResidueCoordinates := @RawCoordinatesSpec.BadResidueCoordinates
abbrev RawResidueCoordinates := @RawCoordinatesSpec.RawResidueCoordinates
abbrev rawResidueProjection := @RawCoordinatesSpec.rawResidueProjection
abbrev RawPhaseCoordinates := @RawCoordinatesSpec.RawPhaseCoordinates
abbrev RawCoordinates := @RawCoordinatesSpec.RawCoordinates
abbrev rawCoordinates := @RawCoordinatesSpec.rawCoordinates
abbrev rawPhaseProjection := @RawCoordinatesSpec.rawPhaseProjection
abbrev liveCoordinateCRT := @RawCoordinatesSpec.liveCoordinateCRT
abbrev liveCoordinateResidue := @RawCoordinatesSpec.liveCoordinateResidue
abbrev selfComparisonResidue := @RawCoordinatesSpec.selfComparisonResidue
abbrev SameBadPrimeResidues := @RawCoordinatesSpec.SameBadPrimeResidues
abbrev phaseCoordinatesRelated := @RawCoordinatesSpec.phaseCoordinatesRelated
abbrev rawCoordinateRelation := @RawCoordinatesSpec.rawCoordinateRelation

instance rawResidueCoordinatesCompact {B : Set Nat.Primes}
    (a : RadialSpec.RadialLogWeights B) (phase : PhaseModelSpec.PhaseModelData) :
    CompactSpace (RawResidueCoordinates a phase) := by
  let _ (p : B) : NeZero (p.val.val ^ badPrimeExponent (coordinateConductor phase) p.val) :=
    ⟨pow_ne_zero _ p.val.prop.ne_zero⟩
  unfold RawResidueCoordinates RawCoordinatesSpec.RawResidueCoordinates
    RawCoordinatesSpec.BadResidueCoordinates
  infer_instance

theorem liveCoordinateResidueProjection :
    RawCoordinatesSpec.liveCoordinateResidueProjectionStatement := by
  intro B a phase k z
  let q := coordinateConductor phase
  let L := liveModulus B k q
  let _ : NeZero (L : ℕ) := ⟨L.ne_zero⟩
  change liveCoordinateResidue k (rawResidueProjection a phase z).2 =
    ResidueSpec.residue (L : ℕ) z
  apply (liveCoordinateCRT B k q).injective
  change (liveCoordinateCRT B k q) ((liveCoordinateCRT B k q).symm _) = _
  rw [RingEquiv.apply_symm_apply]
  funext p
  let m (r : Nat.Primes) := r.val ^ badPrimeExponent q r
  have hd : m p.val ∣ (L : ℕ) := Finset.dvd_prod_of_mem m p.prop
  let eval := Pi.evalRingHom (fun r : liveModulusPrimes B k q => ZMod (m r.val)) p
  have he :
      eval.comp (liveCoordinateCRT B k q).toRingHom = ZMod.castHom hd (ZMod (m p.val)) :=
    RingHom.ext_zmod _ _
  change _ = (eval.comp (liveCoordinateCRT B k q).toRingHom) (ResidueSpec.residue (L : ℕ) z)
  rw [he, OrdinaryV89.ProfiniteInt.residue_compatible (m p.val) (L : ℕ) hd]
  exact (OrdinaryV89.ProfiniteInt.residue_at_prime_power p.val (badPrimeExponent q p.val) z).symm

end
end ComplexShiftLimits
