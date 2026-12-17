import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ResidueCRT
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Residues
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApDivision
import Batteries.Tactic.OpenPrivate

open Filter Set
open scoped Topology BigOperators

namespace ComplexShiftLimits.ResidueCRT

open OrdinaryV89 (PrimeIntegers)
open OrdinaryV89.ApResidueLawsSpec (Modulus)

open private fiber_subset_of_mem_nhds from
  MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApResidueLaws

theorem compatibleRing : ResidueCRTSpec.compatibleRingStatement :=
  OrdinaryV89.ApResidueLaws.compatibleRing

theorem localResidueSystem : ResidueCRTSpec.localResidueSystemStatement := by
  intro p r hr
  exact LocalUniformity.Compatible.Results.residueExistsUnique p.val r
    (fun m n h => hr m n h)

theorem residueAtPrimePower : ResidueCRTSpec.residueAtPrimePowerStatement :=
  OrdinaryV89.ProfiniteInt.residue_at_prime_power

theorem coprimeCRT : ResidueCRTSpec.coprimeCRTStatement := by
  intro ι _ m hm hcop
  let M := ∏ i, m i
  let : NeZero M := ⟨Finset.prod_ne_zero_iff.mpr fun i _ => NeZero.ne (m i)⟩
  obtain ⟨e, he, _⟩ :=
    OrdinaryV89.ApCrt.coprimeCoordinates m (fun i => Nat.pos_of_ne_zero (NeZero.ne (m i))) hcop
  refine ⟨e, fun r i => ?_⟩
  let k : ℤ := r.val
  have hk : (k : ZMod M) = r :=
    (Int.cast_natCast r.val).trans (ZMod.natCast_zmod_val r)
  rw [← hk, he, map_intCast]

theorem residueKernel : ResidueCRTSpec.residueKernelStatement := by
  intro q hq
  exact (OrdinaryV89.ApDivision.image q).2.2.1.symm

theorem residueKernelBasis : ResidueCRTSpec.residueKernelBasisStatement := by
  apply Filter.hasBasis_iff.mpr
  intro U
  constructor
  · intro hU
    obtain ⟨q, hq⟩ := fiber_subset_of_mem_nhds hU
    rw [map_zero] at hq
    exact ⟨q, trivial, hq⟩
  · rintro ⟨q, -, hq⟩
    have ho : IsOpen (RingHom.ker (residue q.val) : Set ProfiniteInt) :=
      (OrdinaryV89.ProfiniteInt.isClopen_residue_fiber q.val 0).2
    exact mem_of_superset (ho.mem_nhds (map_zero (residue q.val))) hq

theorem dividePrimeDigit : ResidueCRTSpec.dividePrimeDigitStatement := by
  intro p z hz
  let y : ProfiniteInt := fun r => divideLocal r p.val (z r)
  change (p.val : ProfiniteInt) * y = z ∧
    digit p 0 z = 0 ∧ ∀ k : ℕ, digit p k y = digit p (k + 1) z
  have hmem : z ∈ Set.range (fun t : ProfiniteInt => (p.val : ProfiniteInt) * t) := by
    rw [← residueKernel p.val]
    exact hz
  obtain ⟨t, ht⟩ := hmem
  have hy : y = t := by
    funext r
    change divideLocal r p.val (z r) = t r
    rw [← ht]
    change divideLocal r p.val ((p.val : PrimeIntegers r) * t r) = t r
    rw [mul_comm]
    exact divideLocalOfMul r p.property.ne_zero (t r)
  have hmul : (p.val : ProfiniteInt) * y = z := hy ▸ ht
  have hzero : LocalUniformity.Compatible.residue p.val 1 (z p) = 0 := by
    have h (n : ℕ) [NeZero n] (hn : n = p.val) : residue n z = 0 := by
      subst n
      exact hz
    exact (residueAtPrimePower p 1 z).symm.trans (h _ (pow_one _))
  refine ⟨hmul, ?_, fun k => ?_⟩
  · simp [ResidueSpec.digit, hzero]
  · let Rp := LocalUniformity.Compatible.residue p.val (k + 1)
    let Rpp := LocalUniformity.Compatible.residue p.val (k + 1 + 1)
    have hval : (Rpp (z p)).val = p.val * (Rp (y p)).val := by
      have hread (N : ℕ) [NeZero N] (hN : N = p.val * p.val ^ (k + 1)) :
          residue N z = ((p.val * (residue (p.val ^ (k + 1)) y).val : ℕ) : ZMod N) := by
        subst N
        rw [← hmul]
        exact (OrdinaryV89.ApDivision.residue_multiply_eq_iff p.val (p.val ^ (k + 1))
          y (residue (p.val ^ (k + 1)) y)).mpr rfl
      have hcast :
          Rpp (z p) = ((p.val * (Rp (y p)).val : ℕ) : ZMod (p.val ^ (k + 1 + 1))) := by
        dsimp only [Rp, Rpp]
        rw [← residueAtPrimePower p (k + 1 + 1), ← residueAtPrimePower p (k + 1)]
        exact hread _ (pow_succ' _ _)
      rw [hcast, ZMod.val_natCast_of_lt]
      calc
        _ < p.val * p.val ^ (k + 1) :=
          Nat.mul_lt_mul_of_pos_left (ZMod.val_lt (Rp (y p))) p.property.pos
        _ = p.val ^ (k + 1 + 1) := (pow_succ' _ _).symm
    change ((Rp (y p)).val / p.val ^ k : ℕ) = (↑((Rpp (z p)).val / p.val ^ (k + 1)) : ZMod p.val)
    rw [hval]
    congr 1
    let a := (Rp (y p)).val
    change a / p.val ^ k = p.val * a / p.val ^ (k + 1)
    rw [pow_succ', Nat.mul_div_mul_left _ _ p.property.pos]

theorem divideLocalDigit : ResidueCRTSpec.divideLocalDigitStatement := by
  classical
  intro p x hx
  let z : ProfiniteInt := Function.update (0 : ProfiniteInt) p x
  have hzcoord : z p = x := Function.update_self p x _
  have hz : residue p.val z = 0 := by
    have h (n : ℕ) [NeZero n] (hn : n = p.val) :
        residue n z = 0 ↔ residue p.val z = 0 := by
      subst n
      rfl
    apply (h _ (pow_one _)).mp
    rw [residueAtPrimePower p 1, hzcoord, hx]
  obtain ⟨hmul, _, hdigit⟩ := dividePrimeDigit p z hz
  constructor
  · have h := congrFun hmul p
    change (p.val : PrimeIntegers p) * divideLocal p p.val (z p) = z p at h
    simpa only [hzcoord] using h
  · intro k
    simpa only [ResidueSpec.digit, hzcoord] using hdigit k

theorem localUnitInverse : ResidueCRTSpec.localUnitInverseStatement := by
  intro p x hx
  have hxunit : IsUnit x := by
    by_contra h
    have hd : (p.val : PrimeIntegers p) ∣ x :=
      (PadicInt.norm_lt_one_iff_dvd x).mp (PadicInt.not_isUnit_iff.mp h)
    apply hx
    change PadicInt.toZModPow 1 x = 0
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, pow_one, Ideal.mem_span_singleton]
    exact hd
  obtain ⟨u, hu⟩ := hxunit
  refine ⟨u, hu, fun a => ?_, fun a b h => ?_⟩
  · rw [← hu, ← map_mul, Units.mul_inv, map_one]
  · exact PadicInt.cast_toZModPow a b h (↑u⁻¹ : PrimeIntegers p)

theorem divideAtOtherPrime : ResidueCRTSpec.divideAtOtherPrimeStatement := by
  intro p r h
  have hcop := (Nat.coprime_primes r.property p.property).mpr
    (fun e => h (Subtype.ext e))
  have hunit : IsUnit (p.val : PrimeIntegers r) :=
    PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr hcop)
  obtain ⟨u, hu⟩ := hunit
  refine ⟨u, hu, fun x => ?_⟩
  have hx : ((↑u⁻¹ : PrimeIntegers r) * x) * (p.val : PrimeIntegers r) = x := by
    rw [← hu, mul_right_comm, Units.inv_mul, one_mul]
  nth_rw 1 [← hx]
  exact divideLocalOfMul r p.property.ne_zero _
end ComplexShiftLimits.ResidueCRT
