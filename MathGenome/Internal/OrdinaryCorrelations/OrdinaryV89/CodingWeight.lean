import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingWeight
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApResidues
import Mathlib.MeasureTheory.Group.Arithmetic

open MeasureTheory

namespace OrdinaryV89.CodingWeight

noncomputable section

abbrev DivisorLaw := CodingWeightSpec.DivisorLaw
abbrev valuation := CodingWeightSpec.valuation
abbrev Cutoff := CodingWeightSpec.Cutoff
abbrev DivisorLaw.usesPrimes := CodingWeightSpec.DivisorLaw.usesPrimes
abbrev primesAbove := CodingWeightSpec.primesAbove
abbrev quotient := CodingWeightSpec.quotient
abbrev weight {primes : Finset Nat.Primes} := @CodingWeightSpec.weight primes

private theorem natMul_injective (a : ℕ+) :
    Function.Injective (fun x : ProfiniteInt => ((a : ℕ) : ProfiniteInt) * x) := by
  intro x y h
  funext p
  have hp : ((a : ℕ) : PrimeIntegers p) ≠ 0 := Nat.cast_ne_zero.mpr a.ne_zero
  exact mul_left_cancel₀ hp (congrFun h p)

theorem divides_iff (a : ℕ+) (z : ProfiniteInt) :
    ProfiniteInt.Divides (a : ℕ) z ↔ ∃ x : ProfiniteInt, ((a : ℕ) : ProfiniteInt) * x = z := by
  constructor
  · intro hz
    have localDvd (p : Nat.Primes) : ((a : ℕ) : PrimeIntegers p) ∣ z p := by
      have hred := ProfiniteInt.residue_compatible _ _ (Nat.ordProj_dvd (a : ℕ) p.val) z
      change ProfiniteInt.residue (a : ℕ) z = 0 at hz
      rw [hz, map_zero, ProfiniteInt.residue_at_prime_power] at hred
      have hker : z p ∈ RingHom.ker (PadicInt.toZModPow ((a : ℕ).factorization p.val)) :=
        hred.symm
      rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hker
      have hu : IsUnit ((ordCompl[p.val] (a : ℕ) : ℕ) : PrimeIntegers p) :=
        PadicInt.isUnit_iff.mpr
          (PadicInt.norm_natCast_eq_one_iff.mpr (Nat.coprime_ordCompl p.property a.ne_zero))
      rw [← Nat.ordProj_mul_ordCompl_eq_self (a : ℕ) p.val, Nat.cast_mul, Nat.cast_pow]
      exact (IsUnit.mul_right_dvd hu).mpr hker
    choose x hx using localDvd
    exact ⟨x, funext fun p => (hx p).symm⟩
  · rintro ⟨x, rfl⟩
    unfold ProfiniteInt.Divides
    rw [map_mul, map_natCast, ZMod.natCast_self, zero_mul]

@[simp] theorem quotient_mul (a : ℕ+) (z : ProfiniteInt) :
    quotient a (((a : ℕ) : ProfiniteInt) * z) = z :=
  Function.leftInverse_invFun (natMul_injective a) z

theorem mul_quotient (a : ℕ+) (z : ProfiniteInt) (hz : ProfiniteInt.Divides (a : ℕ) z) :
    ((a : ℕ) : ProfiniteInt) * quotient a z = z :=
  Function.invFun_eq ((divides_iff a z).mp hz)

theorem measurable_quotient (a : ℕ+) : Measurable (quotient a) := by
  classical
  let f (z : ProfiniteInt) : ProfiniteInt := ((a : ℕ) : ProfiniteInt) * z
  have hf : MeasurableEmbedding f :=
    ((continuous_const.mul continuous_id).isClosedEmbedding (natMul_injective a)).measurableEmbedding
  convert hf.measurable_invFun using 1
  funext z
  by_cases hz : z ∈ Set.range f
  · obtain ⟨x, rfl⟩ := hz
    exact (quotient_mul a x).trans (hf.leftInverse_invFun x).symm
  · rw [show quotient a z = Classical.arbitrary ProfiniteInt from Function.invFun_neg hz]
    simp [MeasurableEmbedding.invFun, hz, Classical.arbitrary]

theorem measurable_weight {primes : Finset Nat.Primes} (π : DivisorLaw) (w : Cutoff primes) :
    Measurable (weight π w) := by
  classical
  unfold weight CodingWeightSpec.weight
  refine Finset.measurable_sum π.mass.support (fun a _ => ?_)
  exact Measurable.ite (ProfiniteInt.isClopen_residue_fiber (a : ℕ) 0).1.measurableSet
    (measurable_const.mul (w.measurable.comp (measurable_quotient a))) measurable_const

theorem empty_primes : CodingWeightSpec.emptyPrimesStatement := by
  classical
  let π : DivisorLaw :=
    ⟨Finsupp.single 1 1, fun a => by by_cases h : a = 1 <;> simp [h], by simp⟩
  let w : Cutoff ∅ := ⟨fun _ => 1, measurable_const, fun _ => by simp, fun _ _ _ => rfl⟩
  refine ⟨fun bound p hp => (Finset.notMem_empty p hp).elim, π, w, rfl, ?_, fun _ => rfl, ?_⟩
  · intro a ha p hd
    have ha' : a = 1 := by simpa [π] using ha
    subst a
    exact (p.property.not_dvd_one hd).elim
  · intro z
    simp [CodingWeightSpec.weight, π, w]

end

end OrdinaryV89.CodingWeight
