import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineCentre
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingWeight
import Mathlib.Algebra.BigOperators.Associated

namespace OrdinaryV89.AffineCentre

noncomputable section

abbrev windowExponent := AffineCentreSpec.windowExponent
abbrev cutoffCount := AffineCentreSpec.cutoffCount
abbrev extraCount := AffineCentreSpec.extraCount
abbrev primeWindow := AffineCentreSpec.primeWindow
abbrev reciprocalSum := AffineCentreSpec.reciprocalSum
abbrev productLength := AffineCentreSpec.productLength
abbrev dividingPrimes := AffineCentreSpec.dividingPrimes
abbrev divisibilityCount := AffineCentreSpec.divisibilityCount
abbrev primeProduct := AffineCentreSpec.primeProduct
abbrev divisorSet := AffineCentreSpec.divisorSet
abbrev reciprocalMass := AffineCentreSpec.reciprocalMass
abbrev divisorLaw := AffineCentreSpec.divisorLaw
abbrev cutoff := AffineCentreSpec.cutoff
abbrev eligibleDivisors := AffineCentreSpec.eligibleDivisors
abbrev eligibleCount := AffineCentreSpec.eligibleCount
abbrev centreWeight := AffineCentreSpec.centreWeight
abbrev weightCap := AffineCentreSpec.weightCap

theorem mem_primeWindow (lambda₀ Y : ℝ) (p : Nat.Primes) :
    p ∈ primeWindow lambda₀ Y ↔ Y < (p.val : ℝ) ∧ (p.val : ℝ) ≤ Y ^ windowExponent lambda₀ := by
  classical
  revert p
  change ∀ p : {n : ℕ // n.Prime}, _
  intro p
  let S := Nat.primesLE ⌊Y ^ windowExponent lambda₀⌋₊
  change (p : {n : ℕ // n.Prime}) ∈ (S.attach.image
    (fun q => (⟨q.val, Nat.prime_of_mem_primesLE q.property⟩ : {n : ℕ // n.Prime}))).filter
    (fun q => Y < (q.val : ℝ)) ↔ _
  rw [Finset.mem_filter, Finset.mem_image]
  simp only [Finset.mem_attach, true_and]
  constructor
  · rintro ⟨⟨q, hq⟩, hy⟩
    have hmem : p.val ∈ Nat.primesLE ⌊Y ^ windowExponent lambda₀⌋₊ := by
      rw [← congrArg Subtype.val hq]
      exact q.property
    exact ⟨hy, (Nat.le_floor_iff' p.property.ne_zero).mp (Nat.le_of_mem_primesLE hmem)⟩
  · rintro ⟨hy, hp⟩
    have hmem : p.val ∈ Nat.primesLE ⌊Y ^ windowExponent lambda₀⌋₊ :=
      Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff' p.property.ne_zero).mpr hp, p.property⟩
    exact ⟨⟨⟨p.val, hmem⟩, Subtype.ext rfl⟩, hy⟩

theorem mem_dividingPrimes (P : Finset Nat.Primes) (z : ProfiniteInt) (p : Nat.Primes) :
    letI : NeZero p.val := ⟨p.property.ne_zero⟩
    p ∈ dividingPrimes P z ↔ p ∈ P ∧ ProfiniteInt.Divides p.val z := by
  classical
  let : NeZero p.val := ⟨p.property.ne_zero⟩
  simp only [dividingPrimes, AffineCentreSpec.dividingPrimes, Finset.mem_filter,
    AffineCentreSpec.valuation_ge_one_iff_local]
  have heq := congrArg (fun r => r = 0) (ProfiniteInt.residue_at_prime_power p 1 z)
  change ProfiniteInt.Divides (p.val ^ 1) z = _ at heq
  have hdiv (q : ℕ) (h : q = p.val) [NeZero q] :
      ProfiniteInt.Divides q z ↔ ProfiniteInt.Divides p.val z := by
    subst q
    rfl
  exact and_congr_right fun _ => (iff_of_eq heq).symm.trans (hdiv _ (pow_one p.val))

theorem mem_divisorSet (P : Finset Nat.Primes) (K : ℕ) (T₀ : ℝ) (e : ℕ+) :
    e ∈ divisorSet P K T₀ ↔
      (↑(e : ℕ) : ℝ) ∈ Set.Icc T₀ (5 * T₀ / 4) ∧
        ∃ S : Finset Nat.Primes, S ⊆ P ∧ S.card = K ∧ primeProduct S = e := by
  classical
  simp only [divisorSet, AffineCentreSpec.divisorSet, Finset.mem_filter, Finset.mem_image,
    Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨S, ⟨hS, hK⟩, rfl⟩, hT⟩
    exact ⟨hT, S, hS, hK, rfl⟩
  · rintro ⟨hT, S, hS, hK, rfl⟩
    exact ⟨⟨S, ⟨hS, hK⟩, rfl⟩, hT⟩

theorem divisorLaw_mass (E : Finset ℕ+) (hm : 0 < reciprocalMass E) (e : ℕ+) :
    (divisorLaw E hm).mass e =
      if e ∈ E then 1 / (((e : ℕ) : ℝ) * reciprocalMass E) else 0 := by
  classical
  rfl

theorem divisorLaw_support (E : Finset ℕ+) (hm : 0 < reciprocalMass E) :
    (divisorLaw E hm).mass.support = E := by
  classical
  ext e
  rw [Finsupp.mem_support_iff, divisorLaw_mass]
  by_cases he : e ∈ E
  · simp [he, hm.ne']
  · simp [he]

theorem prime_dvd_primeProduct (p : Nat.Primes) (S : Finset Nat.Primes) :
    p.val ∣ (primeProduct S : ℕ) ↔ p ∈ S := by
  change p.val ∣ ∏ q ∈ S, q.val ↔ p ∈ S
  rw [Prime.dvd_finsetProd_iff (Nat.prime_iff.mp p.property)]
  constructor
  · rintro ⟨q, hq, hd⟩
    have hpq := (Nat.prime_dvd_prime_iff_eq p.property q.property).mp hd
    rwa [show p = q from Subtype.ext hpq]
  · intro hp
    exact ⟨p, hp, dvd_refl _⟩

theorem divisorLaw_usesPrimes (P : Finset Nat.Primes) (K : ℕ) (T₀ : ℝ)
    (hm : 0 < reciprocalMass (divisorSet P K T₀)) :
    (divisorLaw (divisorSet P K T₀) hm).usesPrimes P := by
  intro e he p hd
  rw [divisorLaw_support] at he
  obtain ⟨_, S, hS, _, rfl⟩ := (mem_divisorSet P K T₀ e).mp he
  exact hS ((prime_dvd_primeProduct p S).mp hd)

theorem centreWeight_eq_weight (E : Finset ℕ+) (hm : 0 < reciprocalMass E)
    (P : Finset Nat.Primes) (b : ℕ) (z : ProfiniteInt) :
    centreWeight E P b z = CodingWeightSpec.weight (divisorLaw E hm) (cutoff P b) z := by
  classical
  unfold centreWeight AffineCentreSpec.centreWeight AffineCentreSpec.eligibleCount
    CodingWeightSpec.weight
  rw [divisorLaw_support]
  have hsum : ((eligibleDivisors E P b z).card : ℝ) =
      ∑ e ∈ E, if (letI : NeZero (e : ℕ) := ⟨e.ne_zero⟩
        ProfiniteInt.Divides (e : ℕ) z ∧ (cutoff P b).toFun (CodingWeight.quotient e z) = 1)
      then 1 else 0 := by
    simp [AffineCentreSpec.eligibleDivisors]
  rw [hsum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro e he
  let : NeZero (e : ℕ) := ⟨e.ne_zero⟩
  have hcast : ((e : ℕ) : ℝ) ≠ 0 := by exact_mod_cast e.ne_zero
  rw [divisorLaw_mass, ite_eq_left he]
  by_cases hd : ProfiniteInt.Divides (e : ℕ) z
  · simp only [hd, true_and, ite_true]
    have hcancel : ((e : ℕ) : ℝ) * (1 / (((e : ℕ) : ℝ) * reciprocalMass E)) =
        1 / reciprocalMass E := by field_simp
    rw [hcancel]
    by_cases hc : divisibilityCount P (CodingWeight.quotient e z) ≤ b
    · simp [AffineCentreSpec.cutoff, hc]
    · simp [AffineCentreSpec.cutoff, hc]
  · simp [hd]

end

end OrdinaryV89.AffineCentre
