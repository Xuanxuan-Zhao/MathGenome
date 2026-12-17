import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Core
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PrimeParts

open scoped BigOperators

namespace ArithmeticShiftLaws

abbrev primeFreePart := @PrimePartsSpec.primeFreePart
abbrev primePowerProduct := @PrimePartsSpec.primePowerProduct
abbrev primePowerSum := @PrimePartsSpec.primePowerSum

private theorem primePart_pos (Q : Finset ℕ) (hQ : IsPrimeSet Q) (n : ℕ) :
    0 < primePart Q n :=
  Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hQ p hp).ne_zero)

private theorem factorization_primePart (Q : Finset ℕ) (hQ : IsPrimeSet Q) (n p : ℕ) :
    (primePart Q n).factorization p = if p ∈ Q then n.factorization p else 0 := by
  unfold primePart CoreSpec.primePart CoreSpec.primeExponent
  rw [Nat.factorization_prod_apply (fun q hq => pow_ne_zero _ (hQ q hq).ne_zero)]
  calc
    _ = ∑ q ∈ Q, if q = p then n.factorization q else 0 := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [(hQ q hq).factorization_pow, Finsupp.single_apply]
    _ = _ := Finset.sum_ite_eq' _ _ _

theorem primeParts_spec (Q : Finset ℕ) (n : ℕ) (hQ : IsPrimeSet Q) (hn : 0 < n) :
    0 < primePart Q n ∧ 0 < primeFreePart Q n ∧
    SupportedOnPrimes (primePart Q n) Q ∧ Avoids (primeFreePart Q n) Q ∧
    (primePart Q n).Coprime (primeFreePart Q n) ∧
    primePart Q n * primeFreePart Q n = n := by
  have hs := primePart_pos Q hQ n
  have hfiltered : (∏ p ∈ n.primeFactors.filter (· ∈ Q), p ^ n.factorization p) =
      primePart Q n := by
    unfold primePart CoreSpec.primePart CoreSpec.primeExponent
    apply Finset.prod_subset
    · intro p hp
      exact (Finset.mem_filter.mp hp).2
    · intro p hp hp'
      have hx : p ∉ n.factorization.support :=
        fun h => hp' (Finset.mem_filter.mpr ⟨h, hp⟩)
      rw [Finsupp.notMem_support_iff.mp hx, pow_zero]
  have hprod : primePart Q n * (∏ p ∈ n.primeFactors.filter (· ∉ Q), p ^ n.factorization p) = n := by
    rw [← hfiltered, Finset.prod_filter_mul_prod_filter_not,
      ← Nat.prod_primeFactors_pow_factorization hn.ne']
  have hsplit : primePart Q n * primeFreePart Q n = n :=
    Nat.mul_div_cancel' (Dvd.intro _ hprod)
  have hv : 0 < primeFreePart Q n :=
    Nat.pos_of_ne_zero (fun h => hn.ne' (by simpa [h] using hsplit.symm))
  have hsupport : SupportedOnPrimes (primePart Q n) Q := by
    intro p hp hd
    have hpos := hp.factorization_pos_of_dvd hs.ne' hd
    by_contra h
    simp [factorization_primePart Q hQ n p, h] at hpos
  have havoid : Avoids (primeFreePart Q n) Q := by
    intro p hp hd
    have hpos := (hQ p hp).factorization_pos_of_dvd hv.ne' hd
    have he := congrArg (fun x : ℕ => x.factorization p) hsplit
    rw [Nat.factorization_mul hs.ne' hv.ne', Finsupp.add_apply,
      factorization_primePart Q hQ n p, ite_eq_left hp] at he
    omega
  refine ⟨hs, hv, hsupport, havoid, ?_, hsplit⟩
  by_contra hc
  obtain ⟨p, hp, hd, hd'⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  exact havoid p (hsupport p hp hd) hd'

theorem primeParts_unique (Q : Finset ℕ) (n s v : ℕ) (hQ : IsPrimeSet Q) (hn : 0 < n)
    (he : s * v = n) (hs : SupportedOnPrimes s Q) (hv : Avoids v Q) :
    s = primePart Q n ∧ v = primeFreePart Q n := by
  have hsv : s * v ≠ 0 := he.symm ▸ hn.ne'
  have hs0 := left_ne_zero_of_mul hsv
  have hv0 := right_ne_zero_of_mul hsv
  have hs' : s = primePart Q n := by
    apply Nat.eq_of_factorization_eq hs0 (primePart_pos Q hQ n).ne'
    intro p
    rw [factorization_primePart Q hQ n p]
    by_cases hp : p ∈ Q
    · rw [ite_eq_left hp, ← he, Nat.factorization_mul hs0 hv0, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (hv p hp), add_zero]
    · rw [ite_eq_right hp]
      by_contra h
      exact hp (hs p (Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr h))
        (Nat.dvd_of_factorization_pos h))
  refine ⟨hs', ?_⟩
  change v = n / primePart Q n
  rw [← hs', ← he, Nat.mul_div_cancel_left v (Nat.pos_of_ne_zero hs0)]

theorem primeParts_empty (n : ℕ) : primePart ∅ n = 1 ∧ primeFreePart ∅ n = n := by
  simp [PrimePartsSpec.primeFreePart, CoreSpec.primePart]

/-- The split respects arbitrary positive products, hence also coprime products. -/
theorem primeParts_mul (Q : Finset ℕ) (m n : ℕ) (hQ : IsPrimeSet Q)
    (hm : 0 < m) (hn : 0 < n) :
    primePart Q (m * n) = primePart Q m * primePart Q n ∧
    primeFreePart Q (m * n) = primeFreePart Q m * primeFreePart Q n := by
  obtain ⟨_, _, hsm, hvm, _, hm'⟩ := primeParts_spec Q m hQ hm
  obtain ⟨_, _, hsn, hvn, _, hn'⟩ := primeParts_spec Q n hQ hn
  have hprod : (primePart Q m * primePart Q n) * (primeFreePart Q m * primeFreePart Q n)
      = m * n := by
    rw [mul_mul_mul_comm, hm', hn']
  obtain ⟨hs, hv⟩ := primeParts_unique Q (m * n) _ _ hQ (Nat.mul_pos hm hn) hprod
    (fun p hp hd => ((hp.dvd_mul.mp hd).elim (hsm p hp) (hsn p hp)))
    (fun p hp hd => (((hQ p hp).dvd_mul.mp hd).elim (hvm p hp) (hvn p hp)))
  exact ⟨hs.symm, hv.symm⟩

theorem primePowerProduct_spec {M : Type*} [CommMonoid M] (Q : Finset ℕ)
    (label : ℕ → ℕ → M) :
    IsMultiplicative (primePowerProduct Q label) ∧
      ∀ p k : ℕ, p.Prime → p ∉ Q → 0 < k → primePowerProduct Q label (p ^ k) = label p k := by
  refine ⟨⟨by simp [PrimePartsSpec.primePowerProduct], ?_⟩, ?_⟩
  · intro m n hm hn hc
    unfold primePowerProduct PrimePartsSpec.primePowerProduct CoreSpec.primeExponent
    rw [Nat.primeFactors_mul hm.ne' hn.ne', Finset.filter_union,
      Finset.prod_union (Finset.disjoint_filter_filter hc.disjoint_primeFactors)]
    congr 1
    · apply Finset.prod_congr rfl
      intro p hp
      rw [Nat.factorization_eq_of_coprime_left hc
        (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp (Finset.mem_filter.mp hp).1)]
    · apply Finset.prod_congr rfl
      intro p hp
      rw [Nat.factorization_eq_of_coprime_right hc
        (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp (Finset.mem_filter.mp hp).1)]
  · intro p k hp hQ hk
    simp only [primePowerProduct, PrimePartsSpec.primePowerProduct, CoreSpec.primeExponent,
      Nat.primeFactors_prime_pow hk.ne' hp, Finset.filter_singleton, ite_eq_left hQ,
      Finset.prod_singleton, Nat.factorization_pow_self hp]

theorem primePowerProduct_unique {M : Type*} [CommMonoid M] (Q : Finset ℕ)
    (label : ℕ → ℕ → M) (f : ℕ → M) (hone : f 1 = 1)
    (hmul : ∀ m n : ℕ, 0 < m → 0 < n → Avoids m Q → Avoids n Q →
      m.Coprime n → f (m * n) = f m * f n)
    (hlabel : ∀ p k : ℕ, p.Prime → p ∉ Q → 0 < k → f (p ^ k) = label p k) :
    ∀ n : ℕ, 0 < n → Avoids n Q → f n = primePowerProduct Q label n := by
  obtain ⟨⟨hg1, hgmul⟩, hglabel⟩ := primePowerProduct_spec Q label
  refine Nat.recOnPosPrimePosCoprime ?_ (by simp) (fun _ _ => hone.trans hg1.symm) ?_
  · intro p k hp hk _ ha
    have hd : p ∉ Q := fun h => ha p h (dvd_pow_self _ hk.ne')
    exact (hlabel p k hp hd hk).trans (hglabel p k hp hd hk).symm
  · intro a b ha hb hc iha ihb _ hab
    have ha' := Nat.zero_lt_one.trans ha
    have hb' := Nat.zero_lt_one.trans hb
    have hqa : Avoids a Q := fun p hp hd => hab p hp (dvd_mul_of_dvd_left hd b)
    have hqb : Avoids b Q := fun p hp hd => hab p hp (dvd_mul_of_dvd_right hd a)
    rw [hmul a b ha' hb' hqa hqb hc, iha ha' hqa, ihb hb' hqb, hgmul a b ha' hb' hc]

private theorem ofAdd_primePowerSum {A : Type*} [AddCommMonoid A] (Q : Finset ℕ)
    (label : ℕ → ℕ → A) (n : ℕ) :
    Multiplicative.ofAdd (primePowerSum Q label n) =
      primePowerProduct Q (fun p k => Multiplicative.ofAdd (label p k)) n :=
  rfl

theorem primePowerSum_spec {A : Type*} [AddCommMonoid A] (Q : Finset ℕ)
    (label : ℕ → ℕ → A) :
    primePowerSum Q label 1 = 0 ∧ IsAdditive (primePowerSum Q label) ∧
      ∀ p k : ℕ, p.Prime → p ∉ Q → 0 < k → primePowerSum Q label (p ^ k) = label p k := by
  obtain ⟨⟨hone, hmul⟩, hlabel⟩ := primePowerProduct_spec Q
    (fun p k => Multiplicative.ofAdd (label p k))
  simp only [← ofAdd_primePowerSum] at hone hmul hlabel
  exact ⟨congrArg Multiplicative.toAdd hone,
    fun m n hm hn hc => congrArg Multiplicative.toAdd (hmul m n hm hn hc),
    fun p k hp hQ hk => congrArg Multiplicative.toAdd (hlabel p k hp hQ hk)⟩

theorem primePowerSum_unique {A : Type*} [AddCommMonoid A] (Q : Finset ℕ)
    (label : ℕ → ℕ → A) (f : ℕ → A) (hone : f 1 = 0)
    (hadd : ∀ m n : ℕ, 0 < m → 0 < n → Avoids m Q → Avoids n Q →
      m.Coprime n → f (m * n) = f m + f n)
    (hlabel : ∀ p k : ℕ, p.Prime → p ∉ Q → 0 < k → f (p ^ k) = label p k)
    (n : ℕ) (hn : 0 < n) (hQ : Avoids n Q) : f n = primePowerSum Q label n := by
  have he := primePowerProduct_unique Q (fun p k => Multiplicative.ofAdd (label p k))
    (fun n => Multiplicative.ofAdd (f n)) (congrArg Multiplicative.ofAdd hone)
    (fun m n hm hn hqm hqn hc => congrArg Multiplicative.ofAdd (hadd m n hm hn hqm hqn hc))
    (fun p k hp hQ hk => congrArg Multiplicative.ofAdd (hlabel p k hp hQ hk)) n hn hQ
  rw [← ofAdd_primePowerSum] at he
  exact congrArg Multiplicative.toAdd he

end ArithmeticShiftLaws
