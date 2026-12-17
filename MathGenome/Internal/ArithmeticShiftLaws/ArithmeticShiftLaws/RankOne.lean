import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ForcedCost
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PrimeSpaces
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.RankOne
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

open scoped BigOperators

namespace ArithmeticShiftLaws

private theorem slice_multipliers {F : ℕ → ℂ} {p e : ℕ}
    (hp : p.Prime) (hr : coprimeRank F = 1) (he : primeSlice F p e ≠ 0) :
    ∃ a : ℕ → ℂ, a e = 1 ∧ ∀ ν, primeSlice F p ν = a ν • primeSlice F p e := by
  have hrank := primeSliceSpan_rank_le F p 1 hp (by simpa using hr.le)
  obtain ⟨u, _, hu⟩ := rank_submodule_le_one_iff (primeSliceSpan F p) |>.mp
    (by simpa using hrank)
  have hspan (ν : ℕ) : primeSlice F p ν ∈ primeSliceSpan F p :=
    Submodule.subset_span (Set.mem_range_self ν)
  obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.mp (hu (hspan e))
  have hz0 : z ≠ 0 := by
    intro h
    exact he (by simpa [h] using hz.symm)
  have hmul (ν : ℕ) : ∃ a : ℂ, primeSlice F p ν = a • primeSlice F p e := by
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp (hu (hspan ν))
    use b * z⁻¹
    rw [← hz, smul_smul, mul_assoc, inv_mul_cancel₀ hz0, mul_one, hb]
  choose a ha using hmul
  refine ⟨a, smul_left_injective ℂ he ?_, ha⟩
  change a e • primeSlice F p e = (1 : ℂ) • primeSlice F p e
  rw [← ha, one_smul]

private theorem exists_nonzero_primeSlice {F : ℕ → ℂ}
    (hF : ∃ n : ℕ, 0 < n ∧ F n ≠ 0) {p : ℕ} (hp : p.Prime) :
    ∃ e, primeSlice F p e ≠ 0 := by
  obtain ⟨n, hn, hFn⟩ := hF
  have hpSet : IsPrimeSet {p} := fun q hq => (Finset.mem_singleton.mp hq).symm ▸ hp
  obtain ⟨_, hv, _, ha, _, hsplit⟩ := primeParts_spec {p} n hpSet hn
  let v : PrimeSliceIndex p := ⟨⟨primeFreePart {p} n, hv⟩, ha p (by simp)⟩
  refine ⟨primeExponent p n, fun hz => hFn ?_⟩
  have h : p ^ primeExponent p n * primeFreePart {p} n = n := by
    simpa [primePart, CoreSpec.primePart] using hsplit
  have hvz := congrFun hz v
  change F (p ^ primeExponent p n * primeFreePart {p} n) = 0 at hvz
  simpa only [h] using hvz

private theorem prime_not_dvd_prod_powers {p : ℕ} (hp : p.Prime)
    {Q : Finset ℕ} (hQ : IsPrimeSet Q) (hpQ : p ∉ Q) (e : ℕ → ℕ) :
    ¬ p ∣ ∏ q ∈ Q, q ^ e q := by
  intro h
  obtain ⟨q, hq, hd⟩ := (hp.prime.dvd_finsetProd_iff (fun q => q ^ e q)).mp h
  have heq := (Nat.prime_dvd_prime_iff_eq hp (hQ q hq)).mp (hp.dvd_of_dvd_pow hd)
  exact hpQ (heq ▸ hq)

-- Replace the exponents on a finite set of primes while keeping the complementary part.
private theorem replace_prime_exponents (F : ℕ → ℂ) (Q : Finset ℕ)
    (e k : ℕ → ℕ) (a : ℕ → ℂ) (hQ : IsPrimeSet Q)
    (hslice : ∀ p ∈ Q, primeSlice F p (k p) = a p • primeSlice F p (e p))
    (n : ℕ) (hn : 0 < n) (havoid : Avoids n Q) :
    F ((∏ p ∈ Q, p ^ k p) * n) = F ((∏ p ∈ Q, p ^ e p) * n) * ∏ p ∈ Q, a p := by
  classical
  induction Q using Finset.induction_on generalizing n with
  | empty => simp
  | @insert p Q hpQ ih =>
    have hp := hQ p (Finset.mem_insert_self p Q)
    have hQ' : IsPrimeSet Q := fun q hq => hQ q (Finset.mem_insert_of_mem hq)
    let m := (∏ q ∈ Q, q ^ k q) * n
    have hm : 0 < m := Nat.mul_pos
      (Finset.prod_pos fun q hq => pow_pos (hQ' q hq).pos _) hn
    have hpm : ¬ p ∣ m := fun hd => (hp.dvd_mul.mp hd).elim
      (prime_not_dvd_prod_powers hp hQ' hpQ k) (havoid p (Finset.mem_insert_self p Q))
    let idx : PrimeSliceIndex p := ⟨⟨m, hm⟩, hpm⟩
    have hrow := congrFun (hslice p (Finset.mem_insert_self p Q)) idx
    change F (p ^ k p * m) = a p * F (p ^ e p * m) at hrow
    have hrest : Avoids (p ^ e p * n) Q := by
      intro q hq hd
      rcases (hQ' q hq).dvd_mul.mp hd with h | h
      · have heq := (Nat.prime_dvd_prime_iff_eq (hQ' q hq) hp).mp
          ((hQ' q hq).dvd_of_dvd_pow h)
        exact hpQ (heq ▸ hq)
      · exact havoid q (Finset.mem_insert_of_mem hq) h
    have hreplace := ih hQ' (fun q hq => hslice q (Finset.mem_insert_of_mem hq))
      (p ^ e p * n) (Nat.mul_pos (pow_pos hp.pos _) hn) hrest
    simp only [Finset.prod_insert hpQ]
    calc
      F ((p ^ k p * _) * n) = a p * F (p ^ e p * m) := by
        rw [mul_assoc]
        exact hrow
      _ = a p * (F ((p ^ e p * ∏ q ∈ Q, q ^ e q) * n) * ∏ q ∈ Q, a q) := by
        congr 1
        simpa only [m, mul_assoc, mul_left_comm, mul_comm] using hreplace
      _ = _ := by ac_rfl

theorem rankOneFactorization : RankOneSpec.rankOneFactorizationStatement := by
  classical
  intro F S hF hr hS
  have hprime : IsPrimeSet S := fun p hp => ((hS p).mp hp).1
  have hc p : ∃ c : ℕ → ℂ, p.Prime → p ∉ S →
      c 0 = 1 ∧ ∀ ν, primeSlice F p ν = c ν • primeSlice F p 0 := by
    by_cases hp : p.Prime ∧ p ∉ S
    · obtain ⟨c, hc⟩ := slice_multipliers hp.1 hr (fun hz => hp.2 ((hS p).mpr ⟨hp.1, hz⟩))
      exact ⟨c, fun _ _ => hc⟩
    · exact ⟨0, fun h₁ h₂ => (hp ⟨h₁, h₂⟩).elim⟩
  have hw p : ∃ (e : ℕ) (w : ℕ → ℂ), p ∈ S →
      0 < e ∧ primeSlice F p e ≠ 0 ∧ w 0 = 0 ∧ w e = 1 ∧
      ∀ ν, primeSlice F p ν = w ν • primeSlice F p e := by
    by_cases hp : p ∈ S
    · obtain ⟨e, he⟩ := exists_nonzero_primeSlice hF (hprime p hp)
      obtain ⟨w, hwe, hw⟩ := slice_multipliers (hprime p hp) hr he
      have hz := ((hS p).mp hp).2
      change primeSlice F p 0 = 0 at hz
      have hepos : 0 < e := Nat.pos_of_ne_zero fun h => he (h ▸ hz)
      have hw0 : w 0 = 0 := by
        apply smul_left_injective ℂ he
        change w 0 • primeSlice F p e = (0 : ℂ) • primeSlice F p e
        rw [← hw, hz, zero_smul]
      exact ⟨e, w, fun _ => ⟨hepos, he, hw0, hwe, hw⟩⟩
    · exact ⟨0, 0, fun h => (hp h).elim⟩
  choose c hc using hc
  choose e w hw using hw
  refine ⟨e, c, w, hc, hw, ?_⟩
  let E := ∏ p ∈ S, p ^ e p
  let V := primePowerProduct ∅ c
  let g := fun v => F E * V v
  have hE : 0 < E := Finset.prod_pos fun p hp => pow_pos (hprime p hp).pos _
  have hfactor (s v : ℕ) (hs : 0 < s) (hv : 0 < v) (hss : SupportedOnPrimes s S)
      (hvs : Avoids v S) : F (s * v) = g v * ∏ p ∈ S, w p (primeExponent p s) := by
    have hsprod : s = ∏ p ∈ S, p ^ primeExponent p s :=
      (primeParts_unique S s s 1 hprime hs (mul_one s) hss
        (fun p hp => (hprime p hp).not_dvd_one)).1
    have hforce := replace_prime_exponents F S e (fun p => primeExponent p s)
      (fun p => w p (primeExponent p s)) hprime
      (fun p hp => (hw p hp).2.2.2.2 _) v hv hvs
    have vPrimes : IsPrimeSet v.primeFactors := fun _ => Nat.prime_of_mem_primeFactors
    have havoidE : Avoids E v.primeFactors := by
      intro p hp
      exact prime_not_dvd_prod_powers (vPrimes p hp) hprime
        (fun hpS => hvs p hpS (Nat.dvd_of_mem_primeFactors hp)) e
    have hvrep := replace_prime_exponents F v.primeFactors (fun _ => 0)
      (fun p => primeExponent p v) (fun p => c p (primeExponent p v)) vPrimes
      (fun p hp => (hc p (vPrimes p hp)
        (fun hpS => hvs p hpS (Nat.dvd_of_mem_primeFactors hp))).2 _) E hE havoidE
    have hremove : F (E * v) = g v := by
      have hvprod : (∏ p ∈ v.primeFactors, p ^ primeExponent p v) = v :=
        (Nat.prod_primeFactors_pow_factorization hv.ne').symm
      simpa [hvprod, g, V, PrimePartsSpec.primePowerProduct, mul_comm v E] using hvrep
    calc
      F (s * v) = F (E * v) * ∏ p ∈ S, w p (primeExponent p s) := by
        rw [← hsprod] at hforce
        exact hforce
      _ = _ := by rw [hremove]
  have hC : F E ≠ 0 := by
    obtain ⟨n, hn, hFn⟩ := hF
    obtain ⟨hs, hv, hss, hvs, _, heq⟩ := primeParts_spec S n hprime hn
    have h := hfactor _ _ hs hv hss hvs
    rw [heq] at h
    intro hz
    exact hFn (by simpa [g, hz] using h)
  have hV : IsMultiplicative V := (primePowerProduct_spec ∅ c).1
  change F E ≠ 0 ∧ _ ∧ ForcedCostSpec.HasRepresentationAwayOfDimension g S 1 ∧ _
  refine ⟨hC, hfactor, ?_, ?_⟩
  · refine ⟨ℂ, inferInstance, inferInstance, inferInstance, by simp,
      V, F E • (LinearMap.id : ℂ →ₗ[ℂ] ℂ), hV.1, ?_, ?_⟩
    · exact fun m n hm hn _ _ hcop => hV.2 m n hm hn hcop
    · intro n _ _
      simp [g, smul_eq_mul]
  · have h1 : Avoids 1 S := fun p hp => (hprime p hp).not_dvd_one
    refine ⟨fun _ => 1, fun _ => 1, fun _ _ => by simp,
      fun _ => h1, fun _ => h1, ?_⟩
    rw [Matrix.det_fin_one]
    change g (1 * 1) ≠ 0
    simpa [g, hV.1] using hC

theorem minimumDimension_eq_of_coprimeRank_one :
    RankOneSpec.minimumDimensionOfRankOneStatement := by
  classical
  intro F hF hr
  let S := (forcedPrimes_finite F hF).toFinset
  have hS (p : ℕ) : p ∈ S ↔ ForcedPrime F p := Set.Finite.mem_toFinset _
  obtain ⟨e, c, w, _, hw, _, hfactor, hrep, hminor⟩ := rankOneFactorization F S hF hr hS
  refine ⟨S, hS, ?_⟩
  have heq := minimumDimension_eq_of_forced_primes F _ S w 1 hF
    (fun p hp => ((hS p).mp hp).1)
    (fun p hp => ⟨(hw p hp).2.2.1, e p, by rw [(hw p hp).2.2.2.1]; exact one_ne_zero⟩)
    hfactor hrep hminor
  simpa using heq

end ArithmeticShiftLaws
