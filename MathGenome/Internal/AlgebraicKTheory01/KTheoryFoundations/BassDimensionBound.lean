import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.BassStableRange
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.FiniteMinimalPrimes
import Mathlib.RingTheory.KrullDimension.Basic

namespace KTheoryFoundations

open Order

variable {R : Type*} [CommRing R] [IsNoetherianRing R]

/-- Adjusting `a` by a multiple of `c` avoids the minimal primes over `I`
that omit `c`. -/
private theorem exists_add_mul_avoiding_minimalPrimes (I : Ideal R) (a c : R) :
    ∃ t : R, ∀ P ∈ I.minimalPrimes, c ∉ P → a + c * t ∉ P := by
  classical
  let good := (finiteMinimalPrimes R I).toFinset.filter (fun Q => a ∉ Q)
  let bad : Set (Ideal R) := {P ∈ I.minimalPrimes | c ∉ P ∧ a ∈ P}
  let J : Ideal R := good.inf id
  have hbad : bad.Finite :=
    (finiteMinimalPrimes R I).subset fun _ h => h.1
  -- Choose a coefficient in every good prime and no bad prime.
  have havoid : ¬ (J : Set R) ⊆ ⋃ P ∈ bad, (P : Set R) := by
    intro hsub
    obtain ⟨P, hP, hJP⟩ :=
      (Ideal.subset_union_prime_finite hbad (⊤ : Ideal R) ⊤
        (fun P hP _ _ => (show I.IsMinimalPrime P from hP.1).isPrime)).mp hsub
    have hpmin : I.IsMinimalPrime P := hP.1
    obtain ⟨Q, hQ, hQP⟩ := hpmin.isPrime.inf_le'.mp hJP
    have hQ' : Q ∈ I.minimalPrimes ∧ a ∉ Q := by simpa [good] using hQ
    obtain rfl := hpmin.eq_of_ge (show I.IsMinimalPrime Q from hQ'.1).1 hQP
    exact hQ'.2 hP.2.2
  obtain ⟨t, htJ, htbad⟩ := Set.not_subset.mp havoid
  refine ⟨t, fun P hP hc => ?_⟩
  by_cases ha : a ∈ P
  · have htP : t ∉ P := fun ht => htbad (Set.mem_biUnion ⟨hP, hc, ha⟩ ht)
    have hct : c * t ∉ P := (show I.IsMinimalPrime P from hP).isPrime.mul_notMem hc htP
    intro h
    exact hct (by simpa using P.sub_mem h ha)
  · have hPgood : P ∈ good := by simp [good, hP, ha]
    have htP : t ∈ P := (show J ≤ P from Finset.inf_le hPgood) htJ
    intro h
    exact ha (by simpa using P.sub_mem h (P.mul_mem_left c htP))

/-- After adjusting `n` entries, any prime containing the adjusted entries
and omitting `c` is the end of a chain of length `n`. -/
private theorem exists_adjustment_with_prime_chain (c : R) {n : ℕ} (a : Fin n → R) :
    ∃ t : Fin n → R, ∀ p : PrimeSpectrum R, c ∉ p.asIdeal →
      (∀ i, a i + c * t i ∈ p.asIdeal) →
        ∃ l : LTSeries (PrimeSpectrum R), l.length = n ∧ l.last = p := by
  induction n with
  | zero =>
    exact ⟨fun _ => 0, fun p _ _ => ⟨RelSeries.singleton _ p, rfl, by simp⟩⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih (Fin.init a)
    let adjusted : Fin n → R := fun i => a i.castSucc + c * t i
    let I : Ideal R := Ideal.span (Set.range adjusted)
    obtain ⟨u, hu⟩ := exists_add_mul_avoiding_minimalPrimes I (a (Fin.last n)) c
    refine ⟨Fin.snoc t u, fun p hcp hp => ?_⟩
    have hIp : I ≤ p.asIdeal := Ideal.span_le.mpr <| by
      rintro _ ⟨i, rfl⟩
      simpa [adjusted] using hp i.castSucc
    obtain ⟨Q, hQ, hQp⟩ := Ideal.exists_minimalPrimes_le hIp
    let q : PrimeSpectrum R := ⟨Q, (show I.IsMinimalPrime Q from hQ).isPrime⟩
    have hcq : c ∉ q.asIdeal := fun h => hcp (hQp h)
    have hqp : q < p := lt_of_le_not_ge hQp (fun hle =>
      hu Q hQ hcq (hle (by simpa using hp (Fin.last n))))
    obtain ⟨l, hlen, hlast⟩ := ht q hcq fun i =>
      (show I.IsMinimalPrime Q from hQ).le (Ideal.subset_span (Set.mem_range_self i))
    have hlt : l.last < p := hlast.symm ▸ hqp
    exact ⟨l.snoc p hlt, by simp [hlen], by simp⟩

/-- Bass's right stable range bound for commutative Noetherian rings. -/
theorem bassStableRange_of_ringKrullDim_le (R : Type*) [CommRing R] [IsNoetherianRing R]
    (d : ℕ) (hd : ringKrullDim R ≤ (d : WithBot ℕ∞)) : BassStableRange R (d + 1) := by
  intro a c hrow
  obtain ⟨b, e, he⟩ := rightUnimodular_snoc_iff.mp hrow
  obtain ⟨t, ht⟩ := exists_adjustment_with_prime_chain c a
  let adjusted : Fin (d + 1) → R := fun i => a i + c * t i
  let I : Ideal R := Ideal.span (Set.range adjusted)
  have htop : I = ⊤ := by
    by_contra h
    obtain ⟨P, hP, hIP⟩ := Ideal.exists_le_maximal I h
    have hrowP (i : Fin (d + 1)) : adjusted i ∈ P :=
      hIP (Ideal.subset_span (Set.mem_range_self i))
    have hcP : c ∉ P := by
      intro hc
      have haP (i : Fin (d + 1)) : a i ∈ P := by
        simpa [adjusted] using P.sub_mem (hrowP i) (P.mul_mem_right (t i) hc)
      have hOne : (1 : R) ∈ P := he ▸
        P.add_mem (P.sum_mem fun i _ => P.mul_mem_right (b i) (haP i))
          (P.mul_mem_right e hc)
      exact hP.ne_top ((Ideal.eq_top_iff_one P).mpr hOne)
    obtain ⟨l, hlen, _⟩ := ht ⟨P, hP.isPrime⟩ hcP hrowP
    have hle := l.length_le_krullDim.trans hd
    rw [hlen] at hle
    exact (Nat.not_succ_le_self d) (by exact_mod_cast hle)
  have hOne : (1 : R) ∈ I := (Ideal.eq_top_iff_one I).mp htop
  obtain ⟨b', hb'⟩ := Ideal.mem_span_range_iff_exists_fun.mp hOne
  refine ⟨t, b', ?_⟩
  simpa only [adjusted, mul_comm] using hb'

end KTheoryFoundations
