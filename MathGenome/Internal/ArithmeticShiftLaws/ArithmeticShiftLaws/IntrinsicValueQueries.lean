import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Germs
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RankBound
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RepresentationClosure
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.IntrinsicValueQueries
import Mathlib.Data.Nat.Prime.Infinite

namespace ArithmeticShiftLaws

noncomputable section

private theorem coprimeRank_lt_top_of_scalarClass {F : ℕ → ℂ}
    (hF : InScalarClass F) : coprimeRank F < ⊤ := by
  obtain ⟨_, A, _, _, _, _, V, L, h⟩ := hF
  exact (coprimeRank_le_of_representation h).trans_lt (ENat.natCast_lt_top _)

private theorem constantOne_two_regular : IsRegularPrime (constantOne (R := ℂ)) 2 := by
  let i : PrimeAvoidingIndex 2 := ⟨1, Nat.prime_two.not_dvd_one⟩
  refine (isRegularPrime_iff _ _ Nat.prime_two).mpr ⟨?_, ?_⟩
  · have hrange : Set.range (fun j : PrimeAvoidingIndex 2 =>
        germRow (constantOne (R := ℂ)) j.1) =
        Set.range (germRow (constantOne (R := ℂ))) := by
      ext g
      constructor
      · rintro ⟨j, rfl⟩
        exact ⟨j.1, rfl⟩
      · rintro ⟨n, rfl⟩
        exact ⟨i, rfl⟩
    apply (Submodule.span_range_subtype_eq_top_iff
      (rowSpace (constantOne (R := ℂ)))
      (s := fun j : PrimeAvoidingIndex 2 => germRow (constantOne (R := ℂ)) j.1)
      (fun j => (row (constantOne (R := ℂ)) j.1).property)).mpr
    rw [hrange]
    rfl
  · intro ν hν
    exact ⟨LinearMap.id, fun _ => rfl⟩

private theorem supportedOnPrimes_mul_iff (Q : Finset ℕ) (m n : ℕ) :
    SupportedOnPrimes (m * n) Q ↔ SupportedOnPrimes m Q ∧ SupportedOnPrimes n Q := by
  constructor
  · intro h
    exact ⟨fun p hp hd => h p hp (dvd_mul_of_dvd_left hd _),
      fun p hp hd => h p hp (dvd_mul_of_dvd_right hd _)⟩
  · rintro ⟨hm, hn⟩ p hp hd
    rcases hp.dvd_mul.mp hd with hd | hd
    · exact hm p hp hd
    · exact hn p hp hd

theorem finite_prefix_cannot_determine_germ_or_regularity :
    IntrinsicValueQueriesSpec.finite_prefix_cannot_determine_germ_or_regularityStatement := by
  classical
  refine ⟨⟨1, Nat.one_pos, one_ne_zero⟩, ?_, ?_, ?_⟩
  · exact coprimeRank_lt_top_of_scalarClass (scalarClass_multiplicative
      (show IsMultiplicative (constantOne (R := ℂ)) from ⟨rfl, by simp [constantOne, CoreSpec.constantOne]⟩))
  · exact fun h => h.2 constantOne_two_regular
  intro H
  let M := max H 3
  let Q := (Finset.range (M + 1)).filter Nat.Prime
  have mem_Q (p : ℕ) : p ∈ Q ↔ p ≤ M ∧ p.Prime := by
    simp [Q]
  have Q_prime : IsPrimeSet Q := fun p hp => ((mem_Q p).mp hp).2
  have small_supported (n : ℕ) (hn : 0 < n) (hnM : n ≤ M) : SupportedOnPrimes n Q :=
    fun p hp hd => (mem_Q p).mpr ⟨(Nat.le_of_dvd hn hd).trans hnM, hp⟩
  let a := H + 1
  have a_pos : 0 < a := Nat.succ_pos H
  have H_lt_pow : H < 2 ^ a := (Nat.lt_succ_self H).trans a.lt_two_pow_self
  have two_mem : 2 ∈ Q := (mem_Q 2).mpr
    ⟨(by decide : 2 ≤ 3).trans (le_max_right H 3), Nat.prime_two⟩
  have two_dvd_pow : 2 ∣ 2 ^ a := dvd_pow_self 2 a_pos.ne'
  have pow_supported : SupportedOnPrimes (2 ^ a) Q := by
    intro p hp hd
    have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd)
    simpa [he] using two_mem
  let s (n : ℕ) : ℂ := if SupportedOnPrimes n Q then 1 else 0
  let F (n : ℕ) : ℂ := s n + pointMass (2 ^ a) n
  have s_mul (m n : ℕ) : s (m * n) = s m * s n := by
    by_cases hm : SupportedOnPrimes m Q <;> by_cases hn : SupportedOnPrimes n Q <;>
      simp [s, supportedOnPrimes_mul_iff, hm, hn]
  have small_value (n : ℕ) (hn : 0 < n) (hnM : n ≤ M) (hne : n ≠ 2 ^ a) :
      F n = 1 := by
    simp [F, s, small_supported n hn hnM, pointMass, CoreSpec.pointMass, hne]
  have F_one : F 1 = 1 := small_value 1 Nat.one_pos
    ((by decide : 1 ≤ 3).trans (le_max_right H 3))
    (fun h => Nat.prime_two.not_dvd_one (h ▸ two_dvd_pow))
  refine ⟨F, ⟨1, Nat.one_pos, F_one.trans_ne one_ne_zero⟩, ?_, ?_, ?_, ?_⟩
  · have hs : InScalarClass s := scalarClass_multiplicative
      ⟨by simp [s, small_supported 1 Nat.one_pos
          ((by decide : 1 ≤ 3).trans (le_max_right H 3))], fun m n _ _ _ => s_mul m n⟩
    have hb : InScalarClass (pointMass (2 ^ a)) := by
      apply scalarClass_primePowerSupported
      intro n _ hn
      have hne : n ≠ 2 ^ a := fun h =>
        hn (h ▸ (isPrimePow_pow_iff a_pos.ne').mpr Nat.prime_two.isPrimePow)
      simp [pointMass, CoreSpec.pointMass, hne]
    apply coprimeRank_lt_top_of_scalarClass
    simpa only [one_mul] using scalarClass_linearCombination 1 1 hs hb
  · intro n hn hnH
    exact small_value n hn (hnH.trans (le_max_left H 3)) (hnH.trans_lt H_lt_pow).ne
  · intro he
    change germOf (fun v : ℕ+ => F (1 * (v : ℕ))) = germOf (fun _ => (1 : ℂ)) at he
    obtain ⟨S, hS, he⟩ := (germOf_eq_iff _ _).mp he
    obtain ⟨q, hq, hq_prime⟩ := Nat.exists_infinite_primes (max M (S.sup id) + 1)
    have hq_not_mem : q ∉ S := fun hmem =>
      (not_le_of_gt (Nat.lt_of_succ_le hq))
        ((Finset.le_sup (f := id) hmem).trans (le_max_right M (S.sup id)))
    have hq_avoids : Avoids q S := by
      intro p hp hd
      have hpq := (Nat.prime_dvd_prime_iff_eq (hS p hp) hq_prime).mp hd
      exact hq_not_mem (hpq ▸ hp)
    have hq_unsupported : ¬ SupportedOnPrimes q Q := fun h =>
      (not_le_of_gt (Nat.lt_of_succ_le hq))
        (((mem_Q q).mp (h q hq_prime (dvd_refl q))).1.trans (le_max_left M (S.sup id)))
    have hq_ne_pow : q ≠ 2 ^ a := fun h => hq_unsupported (h.symm ▸ pow_supported)
    have hFq := he ⟨q, hq_prime.pos⟩ hq_avoids
    change F (1 * q) = 1 at hFq
    rw [one_mul] at hFq
    simp [F, s, hq_unsupported, pointMass, CoreSpec.pointMass, hq_ne_pow] at hFq
  · refine ⟨Nat.prime_two, ?_⟩
    intro hreg
    let i : PrimeAvoidingIndex 2 := ⟨1, Nat.prime_two.not_dvd_one⟩
    have three_odd : ¬ (2 : ℕ) ∣ 3 := by decide
    let j : PrimeAvoidingIndex 2 := ⟨⟨3, by decide⟩, three_odd⟩
    have odd_value (n : ℕ) (hn : ¬ 2 ∣ n) : F n = s n := by
      have hne : n ≠ 2 ^ a := fun h => hn (h ▸ two_dvd_pow)
      simp [F, pointMass, CoreSpec.pointMass, hne]
    have three_supported : SupportedOnPrimes 3 Q :=
      small_supported 3 (by decide) (le_max_right H 3)
    have hij : primeAvoidingRow F 2 i = primeAvoidingRow F 2 j := by
      apply Subtype.ext
      change germOf (fun v : ℕ+ => F (1 * (v : ℕ))) =
        germOf (fun v : ℕ+ => F (3 * (v : ℕ)))
      apply (germOf_eq_iff _ _).mpr
      refine ⟨Q, Q_prime, fun v hv => ?_⟩
      have hv₂ := hv 2 two_mem
      have h₃v : ¬ (2 : ℕ) ∣ 3 * (v : ℕ) := fun h =>
        (Nat.prime_two.dvd_mul.mp h).elim three_odd hv₂
      rw [one_mul, odd_value _ hv₂, odd_value _ h₃v, s_mul]
      simp [s, three_supported]
    obtain ⟨D, hD⟩ := ((isRegularPrime_iff F 2 Nat.prime_two).mp hreg).2 a a_pos
    have he := congrArg (fun x => rowEvalOne F (D x)) hij
    change rowEvalOne F (D (primeAvoidingRow F 2 i)) =
      rowEvalOne F (D (primeAvoidingRow F 2 j)) at he
    rw [hD, hD] at he
    have eval_shift (k : PrimeAvoidingIndex 2) :
        rowEvalOne F (shiftedRow F 2 Nat.prime_two a k) = F ((k.1 : ℕ) * 2 ^ a) :=
      rowEvalOne_row F ⟨(k.1 : ℕ) * 2 ^ a, Nat.mul_pos k.1.pos (pow_pos Nat.prime_two.pos _)⟩
    rw [eval_shift, eval_shift] at he
    change F (1 * 2 ^ a) = F (3 * 2 ^ a) at he
    have hne : 3 * 2 ^ a ≠ 2 ^ a := by
      have hpos : 0 < (2 : ℕ) ^ a := pow_pos (by decide) _
      omega
    have hl : F (2 ^ a) = 1 + 1 := by
      simp [F, s, pow_supported, pointMass, CoreSpec.pointMass]
    have hr : F (3 * 2 ^ a) = 1 := by
      simp [F, s, supportedOnPrimes_mul_iff, three_supported, pow_supported,
        pointMass, CoreSpec.pointMass, hne]
    rw [one_mul, hl, hr] at he
    exact one_ne_zero (add_left_cancel (he.trans (add_zero (1 : ℂ)).symm))

theorem finite_values_cannot_determine_germ_or_regularity :
    IntrinsicValueQueriesSpec.finite_values_cannot_determine_germ_or_regularityStatement := by
  intro S
  obtain ⟨F, hnonzero, hrank, hvalues, hgerm, hexceptional⟩ :=
    finite_prefix_cannot_determine_germ_or_regularity.2.2.2 (S.sup fun n => (n : ℕ))
  exact ⟨F, hnonzero, hrank,
    fun n hn => hvalues n n.pos (Finset.le_sup hn), hgerm, hexceptional⟩

end
end ArithmeticShiftLaws
