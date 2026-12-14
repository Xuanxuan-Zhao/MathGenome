import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZSplit
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZResidue
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZZeta
namespace LocalUniformity.Eisenstein.ZSplit

open ZZetaSpec
open scoped BigOperators
noncomputable section

private theorem psi_zero : psi 0 = 0 := by simp [psi]
private theorem psi_two : psi 2 = -1 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  change ((quadraticChar (ZMod 3) 2 : ℤ) : ℂ) = -1
  rw [(quadraticChar_neg_one_iff_not_isSquare).2]
  · simp
  · rintro ⟨a, ha⟩
    revert a
    decide

theorem psi_values_conditional : Spec.psiValues := by
  refine ⟨?_, ?_⟩
  · intro h
    have hu : IsUnit (2 : ZMod 3) := by decide
    have he := DFunLike.congr_fun h (2 : ZMod 3)
    rw [psi_two, MulChar.one_apply hu] at he
    norm_num at he
  · intro n
    have he : (↑(n % 3) : ZMod 3) = (n : ZMod 3) := ZMod.natCast_mod n 3
    change psi (n : ZMod 3) = _
    rw [← he]
    have hn := Nat.mod_lt n (by decide : 0 < 3)
    interval_cases n % 3 <;> simp [psi_zero, psi_two]

private theorem above_split (p : ℕ) (hp : p.Prime) (h : p % 3 = 1) :
    ∃ P Q : PrimeIdeal, P ≠ Q ∧ Above p P ∧ Above p Q ∧
      idealNorm P.val = p ∧ idealNorm Q.val = p ∧
      ∀ R : PrimeIdeal, Above p R → R = P ∨ R = Q := by
  obtain ⟨_, _, _, _, _, _, P, Q, hPQ, hP, hQ, hprod, hnP, hnQ, hall, _⟩ :=
    Residue.split p hp h
  have hmem : (p : Integer) ∈ principal (p : Integer) := Ideal.subset_span (by simp)
  rw [hprod] at hmem
  refine ⟨⟨P, hP.isPrime⟩, ⟨Q, hQ.isPrime⟩, ?_, Ideal.mul_le_left hmem,
    Ideal.mul_le_right hmem, hnP, hnQ, ?_⟩
  · exact fun he => hPQ (congrArg Subtype.val he)
  · intro R hR
    exact (hall R.val.val R.property hR).imp
      (fun he => Subtype.ext (Subtype.ext he)) (fun he => Subtype.ext (Subtype.ext he))

private theorem above_inert (p : ℕ) (hp : p.Prime) (h : p % 3 = 2) :
    ∃ P : PrimeIdeal, Above p P ∧ idealNorm P.val = p ^ 2 ∧
      ∀ R : PrimeIdeal, Above p R → R = P := by
  obtain ⟨_, P, hP, hmax, hn, hall, _⟩ := Residue.inert p hp h
  refine ⟨⟨P, hmax.isPrime⟩, ?_, hn, fun R hR => Subtype.ext (Subtype.ext
    (hP ▸ hall R.val.val R.property hR))⟩
  change (p : Integer) ∈ P.val
  rw [hP]
  exact Ideal.subset_span (by simp)

private theorem prime_mod_three {p : ℕ} (hp : p.Prime) (h3 : p ≠ 3) :
    p % 3 = 1 ∨ p % 3 = 2 := by
  have hn : p % 3 ≠ 0 := by
    intro hm
    have hd := Nat.dvd_of_mod_eq_zero hm
    rcases (Nat.dvd_prime hp).mp hd with h | h
    · omega
    · exact h3 h.symm
  have := Nat.mod_lt p (by decide : 0 < 3)
  omega

private theorem product_character {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {p : ℕ} (hp : p.Prime) (h3 : p ≠ 3) (hq : ¬p ∣ q) :
    characterSequence (χ.mul psi) p = characterSequence χ p * characterSequence psi p := by
  have hp3 : ¬p ∣ 3 := fun h =>
    ((Nat.dvd_prime Nat.prime_three).mp h).elim hp.ne_one h3
  have hunit : IsUnit (p : ZMod (q.lcm 3)) :=
    (ZMod.isUnit_prime_iff_not_dvd hp).mpr (fun hd =>
      ((Nat.Prime.dvd_mul hp).mp (hd.trans (Nat.lcm_dvd_mul q 3))).elim hq hp3)
  obtain ⟨u, hu⟩ := hunit
  have change_value {m : ℕ} (φ : DirichletCharacter ℂ m) (hd : m ∣ q.lcm 3) :
      (φ.changeLevel hd) (p : ZMod (q.lcm 3)) = φ (p : ZMod m) := by
    rw [← hu, DirichletCharacter.changeLevel_eq_cast_of_dvd, hu, ZMod.cast_natCast hd]
  simp only [characterSequence, DirichletCharacter.mul, MulChar.mul_apply, change_value]

private theorem fiber_split {p : ℕ} {P Q : PrimeIdeal} (hPQ : P ≠ Q)
    (hP : Above p P) (hQ : Above p Q) (hall : ∀ R, Above p R → R = P ∨ R = Q)
    (f : PrimeIdeal → ℂ) :
    (∏' R : {R : PrimeIdeal // Above p R}, f R.val) = f P * f Q := by
  classical
  refine (tprod_subtype {R : PrimeIdeal | Above p R} f).trans ?_
  rw [tprod_eq_prod (s := {P,Q})]
  · simp [hPQ, hP, hQ]
  · intro R hR
    by_cases hr : Above p R
    · exact (hR (by simpa using hall R hr)).elim
    · simp [hr]

private theorem fiber_inert {p : ℕ} {P : PrimeIdeal}
    (hP : Above p P) (hall : ∀ R, Above p R → R = P) (f : PrimeIdeal → ℂ) :
    (∏' R : {R : PrimeIdeal // Above p R}, f R.val) = f P := by
  classical
  refine (tprod_subtype {R : PrimeIdeal | Above p R} f).trans ?_
  rw [tprod_eq_prod (s := {P})]
  · simp [hP]
  · intro R hR
    by_cases hr : Above p R
    · exact (hR (by simp [hall R hr])).elim
    · simp [hr]

theorem local_factors_conditional : Spec.localFactors := by
  intro q _ χ p hp h3 hq s _
  have hprod := product_character χ hp h3 hq
  refine ⟨hprod, ?_⟩
  let f (P : PrimeIdeal) := (1 - characterSequence χ (idealNorm P.val) *
    (idealNorm P.val : ℂ) ^ (-s))⁻¹
  change (∏' R : {R : PrimeIdeal // Above p R}, f R.val) = _
  rcases prime_mod_three hp h3 with h | h
  · obtain ⟨P, Q, hPQ, hP, hQ, hnP, hnQ, hall⟩ := above_split p hp h
    rw [fiber_split hPQ hP hQ hall f]
    dsimp [f]
    simp [hnP, hnQ, rationalFactor, hprod, psi_values_conditional.2 p, h]
  · obtain ⟨P, hP, hn, hall⟩ := above_inert p hp h
    rw [fiber_inert hP hall f]
    dsimp [f]
    simp only [hn, rationalFactor, hprod, psi_values_conditional.2 p, h, OfNat.ofNat_ne_zero,
      OfNat.ofNat_ne_one, ite_false, mul_neg_one, Nat.cast_pow]
    congr 1
    have hχ : characterSequence χ (p ^ 2) = characterSequence χ p ^ 2 := by
      simp [characterSequence, Nat.cast_pow]
    rw [hχ, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
    ring

private theorem finite_above {p : ℕ} (hp : p.Prime) :
    {P : PrimeIdeal | Above p P}.Finite := by
  classical
  by_cases h3 : p = 3
  · subst p
    have hr := Eis.ramified_prime
    let R : PrimeIdeal :=
      ⟨⟨principal ramifiedInteger, by
          have h : ramifiedInteger ≠ 0 := by
            intro hh
            have := hr.2.2.1
            simp [hh] at this
          simpa [principal] using h⟩, hr.2.2.2.2.1⟩
    refine (Set.finite_singleton R).subset fun P hp => ?_
    exact Set.mem_singleton_iff.mpr (Subtype.ext (Subtype.ext (hr.2.2.2.2.2 _ P.property hp)))
  · rcases prime_mod_three hp h3 with h | h
    · obtain ⟨P, Q, _, _, _, _, _, hall⟩ := above_split p hp h
      exact (Set.Finite.insert P (Set.finite_singleton Q)).subset fun R hR => hall R hR
    · obtain ⟨P, _, _, hall⟩ := above_inert p hp h
      exact (Set.finite_singleton P).subset fun R hR => hall R hR

theorem deletion_sets_conditional : Spec.deletionSets := by
  classical
  intro D hD
  let f : ∀ p : D, Finset PrimeIdeal := fun p => (finite_above (hD p p.property)).toFinset
  refine ⟨D.attach.biUnion f, ?_⟩
  intro P
  simp [f]

private theorem rationalFactor_ne_zero {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    rationalFactor χ p s ≠ 0 := by
  have h₁ : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hn : ‖(p : ℂ) ^ (-s)‖ < 1 := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
      Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg h₁ (neg_neg_of_pos hs)
  have hmul : ‖characterSequence χ p * (p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans_lt hn
  exact sub_ne_zero.mpr (fun h => (ne_of_lt hmul) (by rw [← h, norm_one]))

theorem multiplier_regular_conditional : Spec.multiplierRegular := by
  intro q _ χ D hD
  refine ⟨?_, fun s hs => Finset.prod_ne_zero_iff.mpr fun p hp =>
    mul_ne_zero (rationalFactor_ne_zero χ (hD p hp) hs)
      (rationalFactor_ne_zero (χ.mul psi) (hD p hp) hs)⟩
  suffices h : Differentiable ℂ (multiplier χ D) from
    (h.differentiableOn.analyticOnNhd isOpen_univ).mono (Set.subset_univ _)
  unfold multiplier
  refine Differentiable.fun_finsetProd fun p hp => ?_
  have : NeZero p := ⟨(hD p hp).ne_zero⟩
  unfold rationalFactor
  fun_prop

private theorem norm_top (I : NonzeroIdeal) (h : I.val = ⊤) : idealNorm I = 1 := by
  have hI : I.val = principal 1 := by simpa [principal] using h
  have hn := Eis.norm_index 1 one_ne_zero
  simp [normSquared] at hn
  exact_mod_cast hn ▸ (show (idealNorm I : ℝ) = Nat.card (Integer ⧸ principal 1) by
    simp [idealNorm, hI])

private theorem norm_mul_ideal (I J K : NonzeroIdeal) (h : K.val = I.val * J.val) :
    idealNorm K = idealNorm I * idealNorm J := by
  have hn (L : NonzeroIdeal) : (idealNorm L : ℝ) =
      normSquared (embedding (normalizedGenerator L)) := by
    have hL := (Eis.normalized_generator_spec L).1.1
    have hne : normalizedGenerator L ≠ 0 := by
      intro hz
      apply L.property
      rw [← hL, hz]
      simp [principal]
    simpa [idealNorm, hL] using Eis.norm_index _ hne
  exact_mod_cast (show (idealNorm K : ℝ) = (idealNorm I : ℝ) * (idealNorm J : ℝ) by
    rw [hn, hn, hn, Eis.normalized_generator_mul I J K h, map_mul]
    simp [normSquared, mul_pow])

private theorem complete_normWeight {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (S : Finset PrimeIdeal) : IsCompleteWeight (normWeight χ S) := by
  classical
  refine ⟨?_, ?_, 1, ?_⟩
  · intro I ht
    have he : ∀ P ∈ S, ¬ I.val ≤ P.val.val := by
      intro P _ h
      rw [ht, top_le_iff] at h
      exact P.property.ne_top h
    rw [normWeight, excludedWeight, ite_eq_left he, norm_top I ht]
    simp [characterSequence]
  · intro I J K h
    have he : (∀ P ∈ S, ¬ K.val ≤ P.val.val) ↔
        (∀ P ∈ S, ¬ I.val ≤ P.val.val) ∧ (∀ P ∈ S, ¬ J.val ≤ P.val.val) := by
      constructor
      · intro he
        exact ⟨fun p hp hi => he p hp (h.symm ▸ (p.property.mul_le).mpr (.inl hi)),
          fun p hp hj => he p hp (h.symm ▸ (p.property.mul_le).mpr (.inr hj))⟩
      · intro he p hp hk
        rw [h] at hk
        exact ((p.property.mul_le).mp hk).elim (he.1 p hp) (he.2 p hp)
    have hmul : excludedWeight S K = excludedWeight S I * excludedWeight S J := by
      classical
      unfold excludedWeight
      rw [if_congr he rfl rfl]
      split_ifs <;> simp_all
    simp only [normWeight, hmul, norm_mul_ideal I J K h, characterSequence, Nat.cast_mul, map_mul]
    ring
  · intro I
    unfold normWeight excludedWeight
    split_ifs
    · simpa [characterSequence] using χ.norm_le_one (idealNorm I : ZMod q)
    · simp

open Classical in
private theorem prime_weight {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (S : Finset PrimeIdeal) (P : PrimeIdeal) :
    normWeight χ S P.val = if P ∈ S then 0 else characterSequence χ (idealNorm P.val) := by
  classical
  have hmax := (Residue.prime_residue P.val P.property).1
  have he : (∀ Q ∈ S, ¬ P.val.val ≤ Q.val.val) ↔ P ∉ S := by
    refine ⟨fun h hp => h P hp le_rfl, ?_⟩
    intro hp Q hQ hPQ
    have he := hmax.eq_of_le Q.property.ne_top hPQ
    exact hp (show P ∈ S from (Subtype.ext (Subtype.ext he) : P = Q).symm ▸ hQ)
  simp only [normWeight, excludedWeight, if_congr he rfl rfl]
  by_cases hp : P ∈ S <;> simp [hp]

private def rationalPrime (P : PrimeIdeal) : Nat.Primes :=
  letI : P.val.val.IsPrime := P.property
  haveI : Finite (Integer ⧸ P.val.val) := (Residue.prime_residue P.val P.property).2.1
  ⟨ringChar (Integer ⧸ P.val.val), CharP.prime_ringChar (Integer ⧸ P.val.val)⟩

private theorem above_iff (p : Nat.Primes) (P : PrimeIdeal) :
    Above p.val P ↔ rationalPrime P = p := by
  let R := Integer ⧸ P.val.val
  change ((p.val : Integer) ∈ P.val.val) ↔ _
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  change (p.val : R) = 0 ↔ _
  rw [ringChar.spec, Nat.dvd_prime p.property]
  have hc := (rationalPrime P).property
  change (rationalPrime P).val = 1 ∨ (rationalPrime P).val = p.val ↔ _
  rw [or_iff_right hc.ne_one]
  exact ⟨Subtype.ext, congrArg Subtype.val⟩

private theorem groupedEuler {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (D : Finset ℕ) (S : Finset PrimeIdeal) (hD : Admissible q D) (hS : Deletes D S)
    (s : ℂ) (hs : 1 < s.re) (hEuler : eulerProductStatement) :
    HasProd (fun p : Nat.Primes => if p.val ∈ D then 1 else
      (rationalFactor χ p.val s * rationalFactor (χ.mul psi) p.val s)⁻¹)
      (idealSeries (normWeight χ S) s) := by
  classical
  let f (P : PrimeIdeal) := (1 - dirichletTerm (normWeight χ S) s P.val)⁻¹
  have h₀ : HasProd f (idealSeries (normWeight χ S) s) :=
    (hEuler (normWeight χ S) s (complete_normWeight χ S) hs).1
  refine (((Equiv.sigmaFiberEquiv rationalPrime).hasProd_iff).mpr h₀).sigma ?_
  intro p
  have he : rationalPrime ⁻¹' {p} = {P : PrimeIdeal | Above p.val P} :=
    Set.ext fun P => (above_iff p P).symm
  change HasProd (fun P : rationalPrime ⁻¹' {p} => f P.val) _
  rw [he]
  let : Finite {P : PrimeIdeal // Above p.val P} := (finite_above p.property).to_subtype
  have hm : Multipliable (fun P : {P : PrimeIdeal // Above p.val P} => f P.val) :=
    Multipliable.of_finite
  refine hm.hasProd_iff.mpr ?_
  have hdel (P : {P : PrimeIdeal // Above p.val P}) : P.val ∈ S ↔ p.val ∈ D := by
    refine ⟨?_, fun hp => (hS _).2 ⟨p.val, hp, P.property⟩⟩
    intro hp
    obtain ⟨r, hr, ha⟩ := (hS _).1 hp
    let r' : Nat.Primes := ⟨r, hD.1 r hr⟩
    have hEq := ((above_iff p P.val).1 P.property).symm.trans ((above_iff r' P.val).1 ha)
    exact (congrArg Subtype.val hEq).symm ▸ hr
  by_cases hp : p.val ∈ D
  · simp [hp, f, dirichletTerm, prime_weight, hdel]
  · have h3 : p.val ≠ 3 := fun e => hp (e.symm ▸ hD.2.2.1)
    have hq : ¬p.val ∣ q := fun h => hp (hD.2.2.2
      (Nat.mem_primeFactors.mpr ⟨p.property, h, NeZero.ne q⟩))
    have hl := (local_factors_conditional χ p.val p.property h3 hq s (by linarith)).2
    rw [ite_eq_right hp, ← hl]
    refine tprod_congr fun P => ?_
    simp [f, dirichletTerm, prime_weight, hdel, hp]

theorem factorization_conditional (hEuler : eulerProductStatement) : Spec.factorization := by
  classical
  intro q _ χ _ D S hD hS s hs
  refine ⟨(hEuler _ s (complete_normWeight χ S) hs).1, ?_⟩
  let F (p : ℕ) := rationalFactor χ p s * rationalFactor (χ.mul psi) p s
  let DS : Finset Nat.Primes := D.preimage (Subtype.val : Nat.Primes → ℕ) Subtype.val_injective.injOn
  have hmem (p : Nat.Primes) : p ∈ DS ↔ p.val ∈ D := Finset.mem_preimage
  have hfinite : HasProd (fun p : Nat.Primes => if p ∈ DS then F p.val else 1)
      (multiplier χ D s) := by
    have hh := hasProd_prod_of_ne_finset_one (L := SummationFilter.unconditional Nat.Primes) (s := DS)
      (f := fun p : Nat.Primes => if p ∈ DS then F p.val else 1)
      (fun p hp => ite_eq_right hp)
    convert hh using 1
    symm
    calc
      _ = ∏ p ∈ DS, F p.val := Finset.prod_congr rfl (fun p hp => ite_eq_left hp)
      _ = _ := by
        apply Finset.prod_preimage
        intro p hp hn
        exact (hn ⟨(⟨p, hD.1 p hp⟩ : Nat.Primes), rfl⟩).elim
  have hrational : HasProd (fun p : Nat.Primes => (F p.val)⁻¹)
      (χ.LFunction s * (χ.mul psi).LFunction s) := by
    rw [DirichletCharacter.LFunction_eq_LSeries _ hs, DirichletCharacter.LFunction_eq_LSeries _ hs]
    simpa [F, rationalFactor, characterSequence, mul_inv, mul_comm] using
      (χ.LSeries_eulerProduct_hasProd hs).mul ((χ.mul psi).LSeries_eulerProduct_hasProd hs)
  refine (groupedEuler χ D S hD hS s hs hEuler).unique ((hrational.mul hfinite).congr_fun ?_)
  intro p
  by_cases hp : p.val ∈ D
  · have hn : F p.val ≠ 0 :=
      mul_ne_zero (rationalFactor_ne_zero χ p.property (by linarith))
        (rationalFactor_ne_zero (χ.mul psi) p.property (by linarith))
    simp [hp, (hmem p).2 hp, hn]
  · rw [ite_eq_right hp, ite_eq_right (mt (hmem p).1 hp), mul_one]

private def pairR (r : ℝ) (j : ℕ) : ℝ :=
  (((3 * j + 1 : ℕ) : ℝ) ^ (-r)) - (((3 * j + 2 : ℕ) : ℝ) ^ (-r))

private theorem pair_at_one (j : ℕ) : pairR 1 j = pairedTerm j := by
  simp [pairR, pairedTerm, Real.rpow_neg_one]

private theorem pair_bound (j : ℕ) {r : ℝ} (h₁ : 1 ≤ r) (h₂ : r ≤ 2) :
    ‖pairR r j‖ ≤ 2 * ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := by
  let a : ℝ := ((3 * j + 1 : ℕ) : ℝ)
  let b : ℝ := ((3 * j + 2 : ℕ) : ℝ)
  have hab : a < b := by dsimp [a, b]; exact_mod_cast (by omega : 3 * j + 1 < 3 * j + 2)
  have hj : 1 ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j + 1)
  have hja : ((j + 1 : ℕ) : ℝ) ≤ a := by dsimp [a]; exact_mod_cast (by omega : j + 1 ≤ 3*j+1)
  obtain ⟨c, hc, he⟩ := exists_deriv_eq_slope (fun x : ℝ => x ^ (-r)) hab
    (fun x hx => (Real.hasDerivAt_rpow_const
      (.inl (show x ≠ 0 by linarith [hx.1]))).continuousAt.continuousWithinAt)
    (fun x hx => (Real.hasDerivAt_rpow_const
      (.inl (show x ≠ 0 by linarith [hx.1]))).differentiableAt.differentiableWithinAt)
  have hb : b - a = 1 := by simp [a, b, Nat.cast_add]; ring
  rw [Real.deriv_rpow_const, hb, div_one] at he
  have hp : pairR r j = r * c ^ (-r - 1) := by
    unfold pairR
    change a ^ (-r) - b ^ (-r) = _
    linarith [he]
  have hc₁ : 1 ≤ c := by linarith [hc.1]
  have hc₂ : 0 ≤ c := by positivity
  have hbnd : c ^ (-r - 1) ≤ ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hc₁ (by linarith)).trans
      (Real.rpow_le_rpow_of_nonpos (by positivity) (hja.trans hc.1.le) (by norm_num))
  rw [hp, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul h₂ hbnd (by positivity) (by norm_num)

private theorem bound_summable : Summable (fun j : ℕ => 2 * ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ)) :=
  ((Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1)).comp_injective
    (i := fun n : ℕ => n + 1) (fun _ _ h => Nat.add_right_cancel h)).mul_left 2

private theorem psi_series (r : ℝ) (hr : 1 < r) :
    psi.LFunction (r : ℂ) = ((∑' j, pairR r j : ℝ) : ℂ) := by
  have hs : 1 < (r : ℂ).re := by simpa using hr
  rw [DirichletCharacter.LFunction_eq_LSeries _ hs, LSeries]
  let f := LSeries.term (characterSequence psi) (r : ℂ)
  have hf : Summable f := psi.LSeriesSummable_of_one_lt_re hs
  change (∑' n, f n) = _
  rw [Nat.sumByResidueClasses hf 3]
  have hu : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  have hzero (j : ℕ) : f (3 * j) = 0 := by
    dsimp [f]
    rw [LSeries.term_of_ne_zero']
    · rw [psi_values_conditional.2, Nat.mul_mod_right, ite_eq_left rfl, zero_div]
    · exact_mod_cast (show r ≠ 0 by linarith)
  have hterm (j k : ℕ) (hk : k = 1 ∨ k = 2) :
      f (k + 3 * j) =
        characterSequence psi k * (((k + 3 * j : ℕ) : ℝ) ^ (-r) : ℝ) := by
    have hn : k + 3 * j ≠ 0 := by omega
    have he : characterSequence psi (k + 3 * j) = characterSequence psi k := by
      simp [characterSequence, Nat.cast_add, Nat.cast_mul, show (3 : ZMod 3) = 0 by decide]
    dsimp [f]
    rw [LSeries.term_of_ne_zero hn, he, div_eq_mul_inv, ← Complex.cpow_neg,
      Complex.ofReal_cpow (by positivity), Complex.ofReal_neg, Complex.ofReal_natCast]
  have h₁ (j : ℕ) : f (1 + 3 * j) = (((3 * j + 1 : ℕ) : ℝ) ^ (-r) : ℝ) := by
    rw [hterm j 1 (.inl rfl), psi_values_conditional.2 1, Nat.add_comm 1]
    norm_num
  have h₂ (j : ℕ) : f (2 + 3 * j) = -((((3 * j + 2 : ℕ) : ℝ) ^ (-r) : ℝ) : ℂ) := by
    rw [hterm j 2 (.inr rfl), psi_values_conditional.2 2, Nat.add_comm 2]
    norm_num
  have hsum₁ := hf.comp_injective (i := fun j : ℕ => 1 + 3 * j) (by intro i j h; dsimp at h; omega)
  have hsum₂ := hf.comp_injective (i := fun j : ℕ => 2 + 3 * j) (by intro i j h; dsimp at h; omega)
  rw [hu]
  simp only [Finset.sum_insert (show (0 : ZMod 3) ∉ ({1, 2} : Finset (ZMod 3)) by decide),
    Finset.sum_insert (show (1 : ZMod 3) ∉ ({2} : Finset (ZMod 3)) by decide),
    Finset.sum_singleton, show (0 : ZMod 3).val = 0 by decide,
    show (1 : ZMod 3).val = 1 by decide, show (2 : ZMod 3).val = 2 by decide, hzero, tsum_zero,
    zero_add]
  change (∑' j, (f ∘ (fun j : ℕ => 1 + 3 * j)) j) +
    (∑' j, (f ∘ (fun j : ℕ => 2 + 3 * j)) j) = _
  rw [← hsum₁.tsum_add hsum₂, Complex.ofReal_tsum]
  refine tsum_congr fun j => ?_
  simp [h₁, h₂, pairR, sub_eq_add_neg]

open Filter Set Topology in
theorem psi_at_one_conditional : Spec.psiAtOne := by
  have hsum : Summable pairedTerm := bound_summable.of_norm_bounded fun j => by
    rw [← pair_at_one]
    exact pair_bound j le_rfl (by norm_num)
  have hpos (j : ℕ) : 0 < pairedTerm j := by
    unfold pairedTerm
    exact sub_pos.mpr (inv_strictAnti₀ (by positivity) (by exact_mod_cast
      (by omega : 3 * j + 1 < 3 * j + 2)))
  refine ⟨hsum, ?_, hsum.tsum_pos (fun j => (hpos j).le) 0 (hpos 0)⟩
  have hc : ContinuousOn (fun r : ℝ => ∑' j, pairR r j) (Icc 1 2) := by
    refine continuousOn_tsum (fun j => ?_) bound_summable (fun j r hr => pair_bound j hr.1 hr.2)
    exact (by
      unfold pairR
      fun_prop (disch := positivity) : Continuous (fun r => pairR r j)).continuousOn
  have hlim : Tendsto (fun r : ℝ => ((∑' j, pairR r j : ℝ) : ℂ))
      (𝓝[>] 1) (𝓝 ((∑' j, pairR 1 j : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((hc 1 (by norm_num : (1 : ℝ) ∈ Icc 1 2)).mono_left
        (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
          (mem_of_superset (Ioc_mem_nhdsGT (by norm_num : (1 : ℝ) < 2))
            (fun _ hx => ⟨hx.1.le, hx.2⟩)))))
  have hl : Tendsto (fun r : ℝ => psi.LFunction (r : ℂ)) (𝓝[>] 1) (𝓝 (psi.LFunction 1)) := by
    have h := ((psi.differentiable_LFunction psi_values_conditional.1).continuous.comp
      Complex.continuous_ofReal).continuousAt (x := (1 : ℝ))
    simpa [Function.comp_def] using h.tendsto.mono_left nhdsWithin_le_nhds
  refine (tendsto_nhds_unique hl (hlim.congr' ?_)).trans ?_
  · filter_upwards [self_mem_nhdsWithin (s := Ioi (1 : ℝ))] with r hr
    exact (psi_series r hr).symm
  · simp only [pair_at_one]

private theorem psi_sq : psi ^ 2 = 1 := by
  apply MulChar.ext
  intro u
  rw [MulChar.pow_apply_coe, MulChar.one_apply_coe]
  have hu : (u : ZMod 3) ≠ 0 := Units.ne_zero u
  have hh : ∀ a : ZMod 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  rcases hh u with h | h | h
  · exact (hu h).elim
  · rw [h, map_one, one_pow]
  · rw [h, psi_two]; norm_num

private theorem psi_conductor : psi.conductor = 3 := by
  rcases (Nat.dvd_prime Nat.prime_three).mp psi.conductor_dvd_level with h | h
  · exact (psi_values_conditional.1 (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h)).elim
  · exact h

theorem companion_at_one_conditional : Spec.companionAtOne := by
  intro q _ χ hprimitive
  have hψ := psi_values_conditional.1
  have hn : psi.LFunction 1 ≠ 0 := by
    rw [psi_at_one_conditional.2.1]
    exact_mod_cast psi_at_one_conditional.2.2.ne'
  constructor
  · intro h
    have hc : χ.mul psi = psi.changeLevel (Nat.dvd_lcm_right q 3) := by
      simp [DirichletCharacter.mul, h, DirichletCharacter.changeLevel_one]
    refine ⟨?_, ?_⟩
    · rw [hc]
      exact hψ ∘ (DirichletCharacter.changeLevel_eq_one_iff _).mp
    have hL := DirichletCharacter.LFunction_changeLevel (Nat.dvd_lcm_right q 3) psi
      (s := 1) (.inl hψ)
    rw [hc, hL]
    refine ⟨rfl, mul_ne_zero hn (Finset.prod_ne_zero_iff.mpr ?_)⟩
    exact fun p hp => rationalFactor_ne_zero psi (Nat.prime_of_mem_primeFactors hp) (by norm_num)
  · intro h
    let ψ' := psi.changeLevel (Nat.dvd_lcm_right q 3)
    have hsq : ψ' ^ 2 = 1 := by
      rw [← map_pow, psi_sq, map_one]
    have he : χ.changeLevel (Nat.dvd_lcm_left q 3) = ψ' := by
      have hh := congrArg (· * ψ') h
      change (χ.changeLevel (Nat.dvd_lcm_left q 3) * ψ') * ψ' = 1 * ψ' at hh
      rwa [mul_assoc, ← sq, hsq, mul_one, one_mul] at hh
    have hq : q = 3 := by
      have hcond := congrArg DirichletCharacter.conductor he
      dsimp [ψ'] at hcond
      rw [DirichletCharacter.conductor_changeLevel, DirichletCharacter.conductor_changeLevel,
        hprimitive, psi_conductor] at hcond
      exact hcond
    subst q
    have hχ : χ = psi :=
      (DirichletCharacter.changeLevel_injective (Nat.dvd_lcm_left 3 3)) he
    exact hχ.symm ▸ ⟨hψ, rfl, hn⟩

end
end LocalUniformity.Eisenstein.ZSplit

theorem _root_.«LocalUniformity».«Eisenstein».«ZSplit».«companion_at_one» : _root_.«LocalUniformity».«Eisenstein».«ZSplit».«Spec».«companionAtOne» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZSplit».«companion_at_one_conditional»
theorem _root_.«LocalUniformity».«Eisenstein».«ZSplit».«deletion_sets» : _root_.«LocalUniformity».«Eisenstein».«ZSplit».«Spec».«deletionSets» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZSplit».«deletion_sets_conditional»
theorem _root_.«LocalUniformity».«Eisenstein».«ZSplit».«factorization» : _root_.«LocalUniformity».«Eisenstein».«ZSplit».«Spec».«factorization» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZSplit».«factorization_conditional» (@_root_.«LocalUniformity».«Eisenstein».«ZZeta».«euler_product»)
theorem _root_.«LocalUniformity».«Eisenstein».«ZSplit».«local_factors» : _root_.«LocalUniformity».«Eisenstein».«ZSplit».«Spec».«localFactors» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZSplit».«local_factors_conditional»
theorem _root_.«LocalUniformity».«Eisenstein».«ZSplit».«multiplier_regular» : _root_.«LocalUniformity».«Eisenstein».«ZSplit».«Spec».«multiplierRegular» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZSplit».«multiplier_regular_conditional»
theorem _root_.«LocalUniformity».«Eisenstein».«ZSplit».«psi_at_one» : _root_.«LocalUniformity».«Eisenstein».«ZSplit».«Spec».«psiAtOne» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZSplit».«psi_at_one_conditional»
theorem _root_.«LocalUniformity».«Eisenstein».«ZSplit».«psi_values» : _root_.«LocalUniformity».«Eisenstein».«ZSplit».«Spec».«psiValues» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZSplit».«psi_values_conditional»
