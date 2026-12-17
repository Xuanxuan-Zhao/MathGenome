import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.FitSystem
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.TailQuotient
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.IntrinsicTail
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.FitEquivalence
import Batteries.Tactic.OpenPrivate
import Mathlib.LinearAlgebra.Multilinear.Basis

namespace ArithmeticShiftLaws

open scoped BigOperators
open private exceptional_subset from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RegularExtension
open private primeTupleProduct primeTupleProduct_pos primeTupleProduct_supported
  exponent_primeTupleProduct from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.TailTable

private theorem map_primeTupleProduct {A : Type} [CommMonoid A] {V : ℕ → A}
    (hV : IsMultiplicative V) {Q : Finset ℕ} (hQ : IsPrimeSet Q) (k : Q → ℕ) :
    V (primeTupleProduct k) = ∏ p : Q, V (p.val ^ k p) := by
  classical
  change V (∏ p : Q, p.val ^ k p) = _
  have aux (t : Finset Q) : V (∏ p ∈ t, p.val ^ k p) = ∏ p ∈ t, V (p.val ^ k p) := by
    induction t using Finset.induction_on with
    | empty => simpa using hV.1
    | @insert p t hp ih =>
      rw [Finset.prod_insert hp, Finset.prod_insert hp, ← ih]
      apply hV.2 _ _ (pow_pos (hQ p.val p.property).pos _)
        (Finset.prod_pos fun q _ => pow_pos (hQ q.val q.property).pos _)
      apply Nat.Coprime.prod_right
      intro q hq
      exact ((Nat.coprime_primes (hQ p.val p.property) (hQ q.val q.property)).mpr
        (fun e => hp (Subtype.ext e ▸ hq))).pow _ _
  exact aux Finset.univ

theorem fitSystem_of_representation : FitEquivalenceSpec.fitSystem_of_representationStatement := by
  classical
  intro A _ _ _ F I Q₀ T h₀ hT V L hV
  obtain ⟨Q, hQ, _⟩ := exists_minimal_stablePrimeSet V
  obtain ⟨W, hW⟩ := exists_stableSubalgebra V Q hV.1 hQ
  obtain ⟨U⟩ := exists_tailIdentification F V L Q W hW hV hQ
  have hsub := exceptional_subset U h₀
  have hprime : IsPrimeSet Q₀ := fun p hp => hQ.1 p (hsub hp)
  let := I.toGermAlgebra.toCommRing
  let := I.toGermAlgebra.toAlgebra
  have hAlg := tailAlgebra_unique U hQ hV.1 I
  let q := Ideal.Quotient.mkₐ ℂ (stableIdeal V L Q W)
  let e : (W ⧸ stableIdeal V L Q W) →ₐ[ℂ] RowDual F :=
    AlgHom.ofLinearMap U.dualEquiv.toLinearMap U.unit_eq (fun x y => by
      change U.dualEquiv (x * y) = I.mul (U.dualEquiv x) (U.dualEquiv y)
      rw [U.mul_eq, ← hAlg])
  let π := e.comp q
  have hπ : Function.Surjective π :=
    U.dualEquiv.surjective.comp (Ideal.Quotient.mkₐ_surjective ℂ _)
  choose s b hzero hb using fun p : Q₀ => exists_primeSpace_basis F p.val
  let j (p : Q₀) : PrimeSpace F p.val →ₗ[ℂ] A :=
    (b p).constr ℂ (fun k => V (p.val ^ k.val))
  have hj (p : Q₀) (k : s p) : j p (b p k) = V (p.val ^ k.val) :=
    (b p).constr_basis ℂ _ k
  have hjone (p : Q₀) : j p (primeSpaceUnit F p.val) = 1 := by
    change j p (primeSpaceLabel F p.val 0) = 1
    rw [← hb p ⟨0, hzero p⟩, hj]
    simpa only [pow_zero] using hV.1.1
  have hfit (x : W) (ξ : ∀ p : Q₀, PrimeSpace F p.val) :
      L ((x : A) * ∏ p : Q₀, j p (ξ p)) = T ξ (π x) := by
    let lhs := (L.comp (LinearMap.mulLeft ℂ (x : A))).compMultilinearMap
      ((MultilinearMap.mkPiAlgebra ℂ Q₀ A).compLinearMap j)
    let rhs := (Module.Dual.eval ℂ (RowDual F) (π x)).compMultilinearMap T
    have he : lhs = rhs := by
      apply Module.Basis.ext_multilinear b
      intro k
      change L ((x : A) * ∏ p : Q₀, j p (b p (k p))) = T (fun p => b p (k p)) (π x)
      let n := primeTupleProduct (fun p => (k p).val)
      have hn : 0 < n := primeTupleProduct_pos hprime _
      have hn₀ : SupportedOnPrimes n Q₀ := primeTupleProduct_supported hprime _
      have hnQ : SupportedOnPrimes n Q := fun p hp hd => hsub (hn₀ p hp hd)
      simp only [hj]
      rw [← map_primeTupleProduct hV.1 hprime (fun p => (k p).val)]
      have ht := hT n hn hn₀ (π x)
      simp only [n, exponent_primeTupleProduct hprime, ← hb] at ht
      rw [ht]
      -- The row at n is the descended stable form, by taking the tail argument 1.
      have hr := U.row_apply n hn hnQ 1 Nat.zero_lt_one
        (fun p hp => (hQ.1 p hp).not_dvd_one) (π x)
      have hn1 : (⟨n * 1, Nat.mul_pos hn Nat.zero_lt_one⟩ : ℕ+) = ⟨n, hn⟩ :=
        Subtype.ext (Nat.mul_one n)
      rw [tailQuotientMap_one (L := L) hW hQ.1 hV.1, one_mul, hn1] at hr
      change _ = stableQuotientForm V L Q W n hn hnQ (U.dualEquiv.symm (U.dualEquiv (q x))) at hr
      rw [hr, LinearEquiv.symm_apply_apply, stableQuotientForm_mk, mul_comm]
    exact DFunLike.congr_fun he ξ
  let S : FitSystem F I Q₀ T A := ⟨W, π, hπ, j, hjone, L, hfit⟩
  exact ⟨S, Q, hQ, hsub, rfl, hW, U, fun _ => rfl,
    fun p => ⟨s p, b p, hzero p, fun k => ⟨hb p k, hj p k⟩⟩⟩

theorem representation_of_fitSystem :
    FitEquivalenceSpec.representation_of_fitSystemStatement := by
  classical
  intro A _ _ _ F I Q₀ T h₀ hT S
  let := I.toGermAlgebra.toCommRing
  let := I.toGermAlgebra.toAlgebra
  let G := regularTailMap F I Q₀
  have hprime : IsPrimeSet Q₀ := by
    intro p hp
    have he : p ∈ GermsSpec.exceptionalPrimes F := by
      rw [← h₀]
      exact hp
    exact he.1
  choose lift hlift using fun p k : ℕ => S.surjective_π (G (p ^ k))
  let H := primePowerProduct Q₀ lift
  have hH : IsMultiplicative H := (primePowerProduct_spec Q₀ lift).1
  have hπ (v : ℕ) (hv : 0 < v) (ha : Avoids v Q₀) : S.π (H v) = G v := by
    have hG := (regularTailMap_spec F I Q₀).1
    rw [primePowerProduct_unique Q₀ (fun p k => G (p ^ k)) G hG.1
      (fun a b ha hb _ _ hc => hG.2 a b ha hb hc) (fun _ _ _ _ _ => rfl) v hv ha]
    change S.π (∏ p ∈ v.primeFactors.filter (· ∉ Q₀), lift p (primeExponent p v)) = _
    rw [map_prod]
    exact Finset.prod_congr rfl fun p _ => hlift p _
  -- Zero exponents contribute the unit in each exceptional coordinate.
  let E (n : ℕ) : A := ∏ p : Q₀, S.j p (primeSpaceLabel F p.val (primeExponent p.val n))
  have hone (p : Q₀) : S.j p (primeSpaceLabel F p.val 0) = 1 := S.j_unit p
  have hE : IsMultiplicative E := by
    refine ⟨by simp [E, CoreSpec.primeExponent, hone], ?_⟩
    intro a b ha hb hab
    unfold E
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    change S.j p (primeSpaceLabel F p.val ((a * b).factorization p.val)) =
      S.j p (primeSpaceLabel F p.val (a.factorization p.val)) *
        S.j p (primeSpaceLabel F p.val (b.factorization p.val))
    rw [Nat.factorization_mul ha.ne' hb.ne', Finsupp.add_apply]
    by_cases hpa : p.val ∣ a
    · have hpb : ¬ p.val ∣ b := by
        intro hpb
        have hd := Nat.dvd_gcd hpa hpb
        rw [hab.gcd_eq_one] at hd
        exact (hprime p.val p.property).not_dvd_one hd
      rw [Nat.factorization_eq_zero_of_not_dvd hpb, add_zero, hone, mul_one]
    · rw [Nat.factorization_eq_zero_of_not_dvd hpa, zero_add, hone, one_mul]
  have hEavoid (n : ℕ) (ha : Avoids n Q₀) : E n = 1 :=
    Finset.prod_eq_one fun p _ => by
      change S.j p (primeSpaceLabel F p.val (n.factorization p.val)) = 1
      rw [Nat.factorization_eq_zero_of_not_dvd (ha p.val p.property), hone]
  let V (n : ℕ) : A := (H n : A) * E n
  have hVm : IsMultiplicative V := by
    refine ⟨by simp [V, hH.1, hE.1], ?_⟩
    intro a b ha hb hab
    simp only [V, hH.2 a b ha hb hab, hE.2 a b ha hb hab, Subalgebra.coe_mul]
    exact mul_mul_mul_comm _ _ _ _
  have hHsupported (n : ℕ) (hs : SupportedOnPrimes n Q₀) : H n = 1 := by
    have hempty : n.primeFactors.filter (· ∉ Q₀) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hp, hpQ⟩ := Finset.mem_filter.mp hp
      exact hpQ (hs p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))
    change (∏ p ∈ n.primeFactors.filter (· ∉ Q₀), lift p (primeExponent p n)) = 1
    rw [hempty, Finset.prod_empty]
  refine ⟨V, ⟨hVm, ?_⟩, ?_, ?_⟩
  · intro n hn
    change F n = S.L (V n)
    obtain ⟨hs, hv, hsQ, hvQ, hc, he⟩ := primeParts_spec Q₀ n hprime hn
    let s := primePart Q₀ n
    let v := primeFreePart Q₀ n
    rw [← he, hVm.2 s v hs hv hc]
    simp only [V, hHsupported s hsQ, hEavoid v hvQ, OneMemClass.coe_one, one_mul, mul_one]
    rw [mul_comm (E s), S.fit (H v), hπ v hv hvQ]
    exact (regularTailMap_normal F I Q₀ h₀ s v hs hsQ hv hvQ).trans (hT s hs hsQ (G v)).symm
  · intro p ν
    have hp := hprime p.val p.property
    have hs : SupportedOnPrimes (p.val ^ ν) Q₀ := by
      intro q hq hd
      have he := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd)
      exact he ▸ p.property
    simp only [V, hHsupported _ hs, OneMemClass.coe_one, one_mul]
    unfold E
    rw [Finset.prod_eq_single p]
    · simp only [CoreSpec.primeExponent, Nat.factorization_pow_self hp]
    · intro q _ hqp
      simp only [CoreSpec.primeExponent]
      rw [hp.factorization_pow, Finsupp.single_eq_of_ne, hone]
      exact fun h => hqp (Subtype.ext h)
    · simp
  · intro p hp ν hν
    have hpQ : p ∉ Q₀ := by
      intro hm
      have he : p ∈ GermsSpec.exceptionalPrimes F := by
        rw [← h₀]
        exact hm
      exact he.2 hp
    have ha : Avoids (p ^ ν) Q₀ := by
      intro q hq hd
      have hq' := hprime q hq
      exact hpQ ((Nat.prime_dvd_prime_iff_eq hq' hp.choose).mp (hq'.dvd_of_dvd_pow hd) ▸ hq)
    refine ⟨H (p ^ ν), ?_, ?_⟩
    · simp [V, hEavoid _ ha]
    · rw [hπ _ (pow_pos hp.choose.pos _) ha]
      exact (regularTailMap_spec F I Q₀).2 p hp ν hν hpQ

end ArithmeticShiftLaws
