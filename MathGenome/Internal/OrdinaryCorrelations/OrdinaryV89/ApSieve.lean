import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApSieve
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ArithDefs
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApCrt
import Mathlib.Data.Nat.Factorization.Root
import Mathlib.Algebra.Group.Pi.Units

open scoped BigOperators

namespace OrdinaryV89.ApSieve

open ApSieveSpec

abbrev omega := ApSieveSpec.omega
abbrev bigOmega := ApSieveSpec.bigOmega
noncomputable abbrev vonMangoldt := ApSieveSpec.vonMangoldt
abbrev totient := ApSieveSpec.totient

theorem moebiusConvolutionInverse : moebiusConvolutionInverseStatement :=
  ⟨ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.coe_zeta_mul_moebius⟩

private theorem sum_moebius_cast {R : Type*} [Ring R] (n : ℕ) :
    (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : R)) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n) moebiusConvolutionInverse.1
  change ((ArithmeticFunction.moebius * ArithmeticFunction.zeta : ArithmeticFunction ℤ) n) =
    (1 : ArithmeticFunction ℤ) n at h
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  rw [← Int.cast_sum, h]
  split <;> simp

theorem moebiusDivisorSum : moebiusDivisorSumStatement := by
  intro n _
  exact sum_moebius_cast n

theorem moebiusPrimeProduct : moebiusPrimeProductStatement := by
  intro n hn
  rw [moebiusDivisorSum n hn]
  by_cases h : n = 1
  · simp [h]
  · obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.mpr
      (lt_of_le_of_ne hn (Ne.symm h))
    rw [ite_eq_right h]
    exact (Finset.prod_eq_zero hp (sub_self (1 : ℂ))).symm

theorem moebiusSquareDivisorSum : moebiusSquareDivisorSumStatement := by
  intro n hn
  have hroot : Nat.floorRoot 2 n ≠ 0 := by
    exact Nat.floorRoot_ne_zero.mpr ⟨by decide, hn.ne'⟩
  have heq : squareDivisors n = (Nat.floorRoot 2 n).divisors := by
    ext d
    simp only [squareDivisors, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · exact fun h => ⟨Nat.pow_dvd_iff_dvd_floorRoot.mp h.2, hroot⟩
    · intro h
      have hs : d ^ 2 ∣ n := Nat.pow_dvd_iff_dvd_floorRoot.mpr h.1
      exact ⟨⟨(dvd_pow_self d (by decide : 2 ≠ 0)).trans hs, hn.ne'⟩, hs⟩
  have hone : Nat.floorRoot 2 n = 1 ↔ Squarefree n := by
    constructor
    · intro h d hd
      have : d ∣ Nat.floorRoot 2 n := Nat.pow_dvd_iff_dvd_floorRoot.mp (by simpa [pow_two] using hd)
      exact Nat.isUnit_iff.mpr (Nat.dvd_one.mp (h ▸ this))
    · intro h
      have hr := Nat.floorRoot_pow_dvd (n := 2) (a := n)
      exact Nat.isUnit_iff.mp (h _ (by simpa [pow_two] using hr))
  rw [heq, moebiusDivisorSum _ (Nat.pos_of_ne_zero hroot), if_congr hone rfl rfl]

theorem moebiusLiouville : moebiusLiouvilleStatement := by
  intro n hn
  rw [moebiusSquareDivisorSum n hn, ← LocalUniformity.Arith.moebius_sq n hn, mul_comm]
  exact LocalUniformity.Arith.moebius_eq_sq_mul_liouville n hn

theorem downwardInversion : downwardInversionStatement := by
  intro R _ a A h n hn
  have hinv := ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp (fun k hk => (h k hk).symm) n hn
  rw [Nat.sum_divisorsAntidiagonal (fun x y => (ArithmeticFunction.moebius x : R) * A y)] at hinv
  exact hinv.symm

private theorem sum_moebius_between_multiples {R : Type*} [Ring R] {N d c : ℕ}
    (hd : 0 < d) (hc : c ∈ Finset.Icc 1 N) :
    (∑ b ∈ (multiplesUpTo N d).filter (fun b => b ∣ c),
      (ArithmeticFunction.moebius (b / d) : R)) = if c = d then 1 else 0 := by
  have hcpos : 0 < c := (Finset.mem_Icc.mp hc).1
  by_cases hdc : d ∣ c
  · have hquot : d * (c / d) = c := Nat.mul_div_cancel' hdc
    have hqpos : 0 < c / d := Nat.div_pos (Nat.le_of_dvd hcpos hdc) hd
    have hc_eq : c / d = 1 ↔ c = d := by
      constructor
      · intro h
        simpa [h] using hquot.symm
      · rintro rfl
        exact Nat.div_self hd
    rw [← if_congr hc_eq rfl rfl, ← sum_moebius_cast (R := R)]
    symm
    refine Finset.sum_bij (fun k _ => d * k) ?_ ?_ ?_ ?_
    · intro k hk
      have hkc := (Nat.mem_divisors.mp hk).1
      have hmul : d * k ∣ c := hquot ▸ Nat.mul_dvd_mul_left d hkc
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd (Nat.pos_of_mem_divisors hk),
          (Nat.le_of_dvd hcpos hmul).trans (Finset.mem_Icc.mp hc).2⟩, dvd_mul_right _ _⟩, hmul⟩
    · intro i _ j _ hij
      exact Nat.eq_of_mul_eq_mul_left hd hij
    · intro b hb
      obtain ⟨hb', hbc⟩ := Finset.mem_filter.mp hb
      have hdb := (Finset.mem_filter.mp hb').2
      have hbq := Nat.mul_div_cancel' hdb
      refine ⟨b / d, Nat.mem_divisors.mpr ⟨?_, hqpos.ne'⟩, hbq⟩
      exact Nat.dvd_of_mul_dvd_mul_left hd (by rwa [hbq, hquot])
    · intro k _
      rw [Nat.mul_div_cancel_left k hd]
  · have hne : c ≠ d := fun h => hdc (h ▸ dvd_rfl)
    rw [ite_eq_right hne]
    apply Finset.sum_eq_zero
    intro b hb
    obtain ⟨hb', hbc⟩ := Finset.mem_filter.mp hb
    exact (hdc ((Finset.mem_filter.mp hb').2.trans hbc)).elim

theorem upwardInversion : upwardInversionStatement := by
  intro R _ N a A ha hA d hd
  let t := Finset.Icc 1 N
  let s := multiplesUpTo N d
  let w (b : ℕ) := (ArithmeticFunction.moebius (b / d) : R)
  change a d = ∑ b ∈ s, w b * A b
  symm
  calc
    _ = ∑ b ∈ s, ∑ c ∈ t, if b ∣ c then w b * a c else 0 := by
      refine Finset.sum_congr rfl fun b hb => ?_
      have hbpos : 0 < b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
      rw [hA b hbpos, multiplesUpTo, Finset.sum_filter, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by split <;> simp_all
    _ = ∑ c ∈ t, ∑ b ∈ s, if b ∣ c then w b * a c else 0 := Finset.sum_comm
    _ = ∑ c ∈ t, (if c = d then (1 : R) else 0) * a c := by
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [← Finset.sum_filter, ← Finset.sum_mul, sum_moebius_between_multiples hd hc]
    _ = a d := by
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq']
      split
      · rfl
      · rename_i hdt
        apply (ha d ?_).symm
        exact Nat.lt_of_not_ge fun hle => hdt (Finset.mem_Icc.mpr ⟨hd, hle⟩)

theorem vonMangoldtValues : vonMangoldtValuesStatement := by
  constructor
  · intro p k hp hk
    exact (ArithmeticFunction.vonMangoldt_apply_pow hk.ne').trans
      (ArithmeticFunction.vonMangoldt_apply_prime hp)
  · intro n _ hn
    exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hn

theorem logDivisorSum : logDivisorSumStatement := by
  intro n _
  exact ArithmeticFunction.vonMangoldt_sum.symm

theorem totientProduct : totientProductStatement := by
  intro q _
  simpa only [ApSieveSpec.totient, one_div] using Nat.totient_eq_mul_prod_factors q

theorem totientDivisorSum : totientDivisorSumStatement := fun q _ => Nat.sum_totient q

theorem totientCardUnits : totientCardUnitsStatement := by
  intro q hq
  let : NeZero q := ⟨hq.ne'⟩
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  rfl

theorem totientPrimePowerCoordinates : totientPrimePowerCoordinatesStatement := by
  intro q hq
  let : NeZero q := ⟨hq.ne'⟩
  let m := ApCrtSpec.primePowerModulus q
  have hm (p : q.primeFactors) : 0 < m p :=
    pow_pos (Nat.pos_of_mem_primeFactors p.property) _
  let (p : q.primeFactors) : NeZero (m p) := ⟨(hm p).ne'⟩
  obtain ⟨e, he, -⟩ := ApCrt.primePowerUniform q
  let eU : (ZMod q)ˣ ≃* (∀ p : q.primeFactors, (ZMod (m p))ˣ) :=
    (Units.mapEquiv e.toMulEquiv).trans MulEquiv.piUnits
  refine ⟨⟨eU, ?_⟩, ?_⟩
  · intro u p
    change e (u : ZMod q) p = _
    simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using he ((u : ZMod q).val : ℤ) p
  · change Nat.totient q = ∏ p : q.primeFactors, Nat.totient (m p)
    rw [← ZMod.card_units_eq_totient]
    calc
      Fintype.card (ZMod q)ˣ = Fintype.card (∀ p : q.primeFactors, (ZMod (m p))ˣ) :=
        Fintype.card_congr eU.toEquiv
      _ = _ := by simp only [Fintype.card_pi, ZMod.card_units_eq_totient]

end OrdinaryV89.ApSieve
