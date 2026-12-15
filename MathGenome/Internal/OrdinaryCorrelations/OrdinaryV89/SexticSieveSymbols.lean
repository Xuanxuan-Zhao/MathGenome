import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticSieveSymbols
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticSieveDefs
import Batteries.Tactic.OpenPrivate

namespace OrdinaryV89.SexticSieveSymbols

open LocalUniformity.Eisenstein UniqueFactorizationMonoid
open scoped BigOperators
open Classical

noncomputable section

open private valuation_eq_count from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Eis
open private finite_symbol_support not_unit_residue from
  MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSymbols

private def primes (b : NonzeroIdeal) : Finset (Ideal Integer) :=
  (normalizedFactors b.val).toFinset

private theorem valuation_count (P : Ideal Integer) (b : NonzeroIdeal) :
    idealValuation P b = (normalizedFactors b.val).count P :=
  valuation_eq_count P b

private theorem mem_primes (b : NonzeroIdeal) (P : Ideal Integer) :
    P ∈ primes b ↔ 0 < idealValuation P b := by
  rw [valuation_count, Multiset.count_pos]
  exact Multiset.mem_toFinset

private theorem prime_of_mem {b : NonzeroIdeal} {P : Ideal Integer} (h : P ∈ primes b) :
    Prime P :=
  prime_of_normalized_factor P (Multiset.mem_toFinset.mp h)

private theorem val_le_iff (b : NonzeroIdeal) {P : Ideal Integer} (hP : Prime P) :
    0 < idealValuation P b ↔ b.val ≤ P := by
  change 1 ≤ idealValuation P b ↔ _
  simpa only [pow_one] using
    Eis.valuation_le_iff P b (Ideal.isPrime_of_prime hP) hP.ne_zero 1

private theorem ext_val {a b : NonzeroIdeal} (h : ∀ P, idealValuation P a = idealValuation P b) :
    a = b := by
  apply Subtype.ext
  rw [← (Eis.prime_ideal_factorization a).2, ← (Eis.prime_ideal_factorization b).2]
  simp only [h]

private def product {ι : Type*} (s : Finset ι) (f : ι → NonzeroIdeal) : NonzeroIdeal :=
  ⟨∏ i ∈ s, (f i).val, Finset.prod_ne_zero_iff.mpr fun i _ => (f i).property⟩

private def power (a : NonzeroIdeal) (n : ℕ) : NonzeroIdeal :=
  ⟨a.val ^ n, pow_ne_zero _ a.property⟩

private theorem val_product {ι : Type*} (s : Finset ι) (f : ι → NonzeroIdeal)
    (P : Ideal Integer) : idealValuation P (product s f) = ∑ i ∈ s, idealValuation P (f i) := by
  simp only [valuation_count]
  induction s using Finset.induction_on with
  | empty =>
    change (normalizedFactors (∏ i ∈ (∅ : Finset ι), (f i).val)).count P = _
    rw [Finset.prod_empty, normalizedFactors_one, Multiset.count_zero, Finset.sum_empty]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, ← ih]
    change (normalizedFactors (∏ j ∈ insert i s, (f j).val)).count P = _
    rw [Finset.prod_insert hi]
    change (normalizedFactors ((f i).val * (product s f).val)).count P = _
    rw [normalizedFactors_mul (f i).property (product s f).property, Multiset.count_add]

private theorem val_power (a : NonzeroIdeal) (n : ℕ) (P : Ideal Integer) :
    idealValuation P (power a n) = n * idealValuation P a := by
  simp [valuation_count, power, normalizedFactors_pow]

private def primeProduct (s : Finset (Ideal Integer)) (hs : ∀ P ∈ s, Prime P)
    (v : Ideal Integer → ℕ) : NonzeroIdeal :=
  ⟨∏ P ∈ s, P ^ v P, Finset.prod_ne_zero_iff.mpr fun P hP => pow_ne_zero _ (hs P hP).ne_zero⟩

private theorem val_primeProduct (s : Finset (Ideal Integer)) (hs : ∀ P ∈ s, Prime P)
    (v : Ideal Integer → ℕ) (Q : Ideal Integer) :
    idealValuation Q (primeProduct s hs v) = if Q ∈ s then v Q else 0 := by
  let f (P : Ideal Integer) : NonzeroIdeal :=
    if h : P ∈ s then ⟨P ^ v P, pow_ne_zero _ (hs P h).ne_zero⟩ else ⟨1, one_ne_zero⟩
  have hprod : primeProduct s hs v = product s f := by
    apply Subtype.ext
    refine Finset.prod_congr rfl fun P hP => ?_
    simp [f, hP]
  rw [hprod, val_product]
  have hval (P : Ideal Integer) (hP : P ∈ s) :
      idealValuation Q (f P) = if P = Q then v P else 0 := by
    rw [valuation_count]
    dsimp [f]
    rw [dite_eq_left hP, normalizedFactors_pow, normalizedFactors_irreducible (hs P hP).irreducible,
      normalize_eq, Multiset.nsmul_singleton, Multiset.count_replicate]
  rw [Finset.sum_congr rfl hval]
  by_cases hQ : Q ∈ s
  · rw [ite_eq_left hQ, Finset.sum_eq_single_of_mem Q hQ (fun P _ h => ite_eq_right h), ite_eq_left rfl]
  · rw [ite_eq_right hQ]
    exact Finset.sum_eq_zero fun P hP => ite_eq_right (fun e : P = Q => hQ (e ▸ hP))

private theorem ideal_finprod_eq (s : Finset (Ideal Integer)) (v : Ideal Integer → ℕ)
    (h : ∀ P, P ∉ s → v P = 0) :
    (∏ᶠ P : Ideal Integer, P ^ v P) = ∏ P ∈ s, P ^ v P := by
  apply finprod_eq_prod_of_mulSupport_subset
  intro P hP
  by_contra hn
  exact hP (by simp [h P hn])

private def componentIdeal (b : NonzeroIdeal) (j : Fin 5) : NonzeroIdeal :=
  primeProduct (primes b) (fun _ => prime_of_mem)
    (fun P => if idealValuation P b = j.val + 1 then 1 else 0)

private theorem component_val (b : NonzeroIdeal) (j : Fin 5) (P : Ideal Integer) :
    idealValuation P (componentIdeal b j) = if idealValuation P b = j.val + 1 then 1 else 0 := by
  unfold componentIdeal
  rw [val_primeProduct]
  by_cases hP : P ∈ primes b
  · rw [ite_eq_left hP]
  · have hz : idealValuation P b = 0 := by
      have := mt (mem_primes b P).mpr hP
      omega
    simp [hP, hz]

private theorem component_eq (b : NonzeroIdeal) (j : Fin 5) :
    (componentIdeal b j).val = SexticSieveDefs.Spec.componentValue b j := by
  unfold componentIdeal primeProduct SexticSieveDefs.Spec.componentValue
  simp only [Set.mem_ofPred_eq, finprod_eq_if]
  change (∏ P ∈ primes b, P ^ (if idealValuation P b = j.val + 1 then 1 else 0 : ℕ)) =
    ∏ᶠ P : Ideal Integer, if idealValuation P b = j.val + 1 then P else 1
  have he (P : Ideal Integer) :
      P ^ (if idealValuation P b = j.val + 1 then 1 else 0 : ℕ) =
        if idealValuation P b = j.val + 1 then P else 1 := by split <;> simp_all
  simp_rw [← he]
  exact (ideal_finprod_eq _ _ fun P hP => ite_eq_right (fun h => hP ((mem_primes b P).mpr (by omega)))).symm

private theorem sup_eq_top_of_no_common (a b : NonzeroIdeal)
    (h : ∀ P, 0 < idealValuation P a → 0 < idealValuation P b → False) :
    a.val ⊔ b.val = ⊤ := by
  by_contra hn
  obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hn
  have ha := le_sup_left.trans hle
  have hb := le_sup_right.trans hle
  have hP0 : P ≠ ⊥ := fun he => a.property (le_bot_iff.mp (he ▸ ha))
  have hp := Ideal.prime_of_isPrime hP0 hP.isPrime
  exact h P ((val_le_iff a hp).mpr ha) ((val_le_iff b hp).mpr hb)

theorem component_decomposition : Spec.componentDecomposition := by
  intro b hb
  let a := componentIdeal b
  have hsq (j : Fin 5) : CoeffSpec.Squarefree (a j) := by
    intro P
    rw [component_val]
    split <;> omega
  have hcop (i j : Fin 5) (hij : i ≠ j) : (a i).val ⊔ (a j).val = ⊤ := by
    apply sup_eq_top_of_no_common
    intro P hi hj
    rw [component_val] at hi hj
    split at hi <;> split at hj
    · exact hij (Fin.ext (by omega))
    all_goals omega
  have hprod : (∏ j : Fin 5, (a j).val ^ (j.val + 1)) = b.val := by
    apply congrArg Subtype.val (show product Finset.univ (fun j => power (a j) (j.val + 1)) = b from ?_)
    apply ext_val
    intro P
    rw [val_product]
    simp_rw [val_power]
    change (∑ j : Fin 5, (j.val + 1) * idealValuation P (componentIdeal b j)) = _
    simp_rw [component_val]
    by_cases hz : idealValuation P b = 0
    · simp [hz]
    · have hlt := hb P
      let j : Fin 5 := ⟨idealValuation P b - 1, by omega⟩
      have hj : idealValuation P b = j.val + 1 := by change _ = _ - 1 + 1; omega
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
      · simp [hj]
      · intro i _ hi
        have he : idealValuation P b ≠ i.val + 1 := fun h => hi (Fin.ext (by omega))
        simp [he]
  refine ⟨⟨a, ⟨hsq, hcop, hprod⟩, ?_⟩, a, ⟨hsq, hcop, hprod⟩, component_eq b⟩
  intro c hc
  funext j
  apply ext_val
  intro P
  rw [component_val]
  obtain ⟨hc₁, hc₂, hc₃⟩ := hc
  have hs (i : Fin 5) := hc₁ i P
  have hsum : (∑ i : Fin 5, (i.val + 1) * idealValuation P (c i)) = idealValuation P b := by
    have he : product Finset.univ (fun i => power (c i) (i.val + 1)) = b := Subtype.ext hc₃
    rw [← he]
    simp_rw [val_product, val_power]
  have hone (i k : Fin 5) (hik : i ≠ k) (hi : 0 < idealValuation P (c i)) :
      idealValuation P (c k) = 0 := by
    have hp := prime_of_mem ((mem_primes (c i) P).mpr hi)
    by_contra hn
    have hh := sup_le ((val_le_iff _ hp).mp hi)
      ((val_le_iff _ hp).mp (Nat.pos_of_ne_zero hn))
    rw [hc₂ i k hik] at hh
    exact (Ideal.isPrime_of_prime hp).ne_top (top_le_iff.mp hh)
  by_cases hex : ∃ i, 0 < idealValuation P (c i)
  · obtain ⟨i, hi⟩ := hex
    have hvi : idealValuation P (c i) = 1 := by have := hs i; omega
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
      (fun k _ hk => by rw [hone i k (Ne.symm hk) hi, mul_zero]), hvi, mul_one] at hsum
    by_cases hj : j = i
    · subst j
      simp [hvi, ← hsum]
    · have he : idealValuation P b ≠ j.val + 1 := fun h => hj (Fin.ext (by omega))
      simp [hone i j (Ne.symm hj) hi, he]
  · have hn (i : Fin 5) := not_exists.mp hex i
    have hz (i : Fin 5) : idealValuation P (c i) = 0 := by have := hn i; omega
    simp [hz] at hsum
    simp [hz, ← hsum]


private theorem symbol_product {ι : Type*} (s : Finset ι) (f : ι → NonzeroIdeal)
    (x : Integer) : sexticSymbol (product s f) x = ∏ i ∈ s, sexticSymbol (f i) x := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact Symbols.symbol_unit_denominator 6 _ 1 x (by simp [product])
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, ← ih]
    exact Symbols.symbol_mul_denominator 6 1 (f i) (product s f) _ x (Finset.prod_insert hi)

private theorem symbol_power (a : NonzeroIdeal) (n : ℕ) (x : Integer) :
    sexticSymbol (power a n) x = sexticSymbol a x ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact Symbols.symbol_unit_denominator 6 _ 1 x (by simp [power])
  | succ n ih =>
    rw [pow_succ, ← ih]
    exact Symbols.symbol_mul_denominator 6 1 (power a n) a _ x (pow_succ _ _)

private theorem symbol_nat_power (a : NonzeroIdeal) (n : ℕ) (hn : 0 < n) (x : Integer) :
    residueSymbolPower 6 a (n : ℤ) x = sexticSymbol a x ^ n := by
  unfold residueSymbolPower sexticSymbol
  change _ = (∏ᶠ P : NonzeroIdeal, localSymbolPower 6 P 1 x ^ idealValuation P.val a) ^ n
  let f : ℂ →* ℂ := powMonoidHom n
  change _ = f _
  rw [f.map_finprod (finite_symbol_support 6 a 1 x)]
  apply finprod_congr
  intro P
  have he : localSymbolPower 6 P (n : ℤ) x = localSymbolPower 6 P 1 x ^ n := by
    by_cases hx : x ∈ P.val
    · simp [localSymbolPower, hx, hn.ne']
    · simp [localSymbolPower, hx]
  rw [he]
  change _ = (localSymbolPower 6 P 1 x ^ idealValuation P.val a) ^ n
  rw [← pow_mul, ← pow_mul, Nat.mul_comm]

theorem component_symbol : Spec.componentSymbol := by
  intro b hb a ha x
  have he (j : Fin 5) : a j = componentIdeal b j :=
    Subtype.ext ((ha j).trans (component_eq b j).symm)
  obtain ⟨_, c, hc, hc'⟩ := component_decomposition b hb
  have hca : c = a := funext fun j => Subtype.ext ((hc' j).trans (ha j).symm)
  subst c
  have hp : product Finset.univ (fun j => power (a j) (j.val + 1)) = b :=
    Subtype.ext hc.2.2
  rw [← hp, symbol_product]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [symbol_power, ← symbol_nat_power _ _ (Nat.succ_pos _)]
  push_cast
  rfl


private theorem prime_good {S : Set (Ideal Integer)} {moduli : Finset (Ideal Integer)}
    {b : NonzeroIdeal} {P : Ideal Integer} (hS : ValidExclusions moduli S)
    (hb : IsGood S b.val) (hP : P ∈ primes b) : (6 : Integer) ∉ P := by
  have hp := prime_of_mem hP
  have hn : P ∉ S := fun h => hb P h ((val_le_iff b hp).mp ((mem_primes b P).mp hP))
  intro h
  rw [show (6 : Integer) = 2 * 3 by decide] at h
  exact hn (hS.2.2.2 P hp.ne_zero (Ideal.isPrime_of_prime hp)
    ((Ideal.isPrime_of_prime hp).mem_or_mem h |>.imp id Or.inl))

private theorem radical_prod (b : NonzeroIdeal) :
    idealRadical b = ∏ P ∈ primes b, P := by
  unfold idealRadical
  rw [ideal_finprod_eq (primes b) _ (fun P hp => by
    have := mt (mem_primes b P).mpr hp
    omega)]
  have he (P : Ideal Integer) (hP : P ∈ primes b) :
      P ^ min 1 (idealValuation P b) = P := by
    rw [min_eq_left ((mem_primes b P).mp hP), pow_one]
  exact Finset.prod_congr rfl he

private theorem radical_inf (b : NonzeroIdeal) :
    idealRadical b = ⨅ P ∈ primes b, P := by
  rw [radical_prod]
  apply Ideal.prod_eq_iInf_of_pairwise_isCoprime
  intro P hP Q hQ hne
  have hp := prime_of_mem hP
  have hq := prime_of_mem hQ
  let : P.IsMaximal := (Residue.prime_residue ⟨P, hp.ne_zero⟩ (Ideal.isPrime_of_prime hp)).1
  let : Q.IsMaximal := (Residue.prime_residue ⟨Q, hq.ne_zero⟩ (Ideal.isPrime_of_prime hq)).1
  exact Ideal.isCoprime_of_isMaximal hne

private theorem radical_le_prime (b : NonzeroIdeal) {P : Ideal Integer} (hP : P ∈ primes b) :
    idealRadical b ≤ P := by
  rw [radical_inf]
  exact (iInf_le _ P).trans (iInf_le _ hP)

private theorem unit_iff_avoids_primes (b : NonzeroIdeal) (x : Integer) :
    IsUnit (Ideal.Quotient.mk (idealRadical b) x) ↔ ∀ P ∈ primes b, x ∉ P := by
  constructor
  · intro hu P hP hx
    have hp := prime_of_mem hP
    let : P.IsPrime := Ideal.isPrime_of_prime hp
    have he := hu.map (Ideal.Quotient.factor (radical_le_prime b hP))
    rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hx] at he
    exact not_isUnit_zero he
  · intro h
    by_contra hn
    have hbot : idealRadical b ≠ ⊥ := by
      have hb : b.val ≤ idealRadical b := by
        rw [radical_inf]
        exact le_iInf fun P => le_iInf fun hP =>
          (val_le_iff b (prime_of_mem hP)).mp ((mem_primes b P).mp hP)
      intro he
      rw [he] at hb
      exact b.property (le_bot_iff.mp hb)
    obtain ⟨P, hP, hle, hx⟩ := (not_unit_residue ⟨_, hbot⟩ x).mp hn
    change idealRadical b ≤ P.val at hle
    rw [radical_prod] at hle
    have hex := hP.prod_le.mp hle
    obtain ⟨Q, hQ, hQP⟩ := hex
    have hq := prime_of_mem hQ
    let : Q.IsMaximal := (Residue.prime_residue ⟨Q, hq.ne_zero⟩ (Ideal.isPrime_of_prime hq)).1
    exact h Q hQ ((Ideal.IsMaximal.eq_of_le ‹Q.IsMaximal› hP.ne_top hQP).symm ▸ hx)

private theorem local_eq_of_residue {P : NonzeroIdeal} {x y : Integer}
    (h : Ideal.Quotient.mk P.val x = Ideal.Quotient.mk P.val y) :
    localSymbolPower 6 P 1 x = localSymbolPower 6 P 1 y := by
  have hm : x ∈ P.val ↔ y ∈ P.val := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem, h]
  simp only [localSymbolPower, hm, h]

private theorem local_from_char {P : NonzeroIdeal} (hP : P.val.IsPrime)
    {A : MulChar (Integer ⧸ P.val) ℂ} (hA : ∀ u, A u = residueSymbol 6 P u) (x : Integer) :
    localSymbolPower 6 P 1 x = A (Ideal.Quotient.mk P.val x) := by
  let : P.val.IsPrime := hP
  by_cases hx : x ∈ P.val
  · rw [localSymbolPower, ite_eq_left hx, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact (A.map_nonunit not_isUnit_zero).symm
  · simp [localSymbolPower, hx, hA]

private theorem symbol_periodic (b : NonzeroIdeal) {x y : Integer}
    (h : Ideal.Quotient.mk (idealRadical b) x = Ideal.Quotient.mk (idealRadical b) y) :
    sexticSymbol b x = sexticSymbol b y := by
  apply finprod_congr
  intro P
  by_cases hv : 0 < idealValuation P.val b
  · rw [local_eq_of_residue ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
      (radical_le_prime _ ((mem_primes _ _).mpr hv)
        ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp h)))]
  · simp [Nat.eq_zero_of_not_pos hv]

private theorem symbol_one {moduli S b} (hS : ValidExclusions moduli S) (hb : IsGood S b.val) :
    sexticSymbol b 1 = 1 := by
  apply finprod_eq_one_of_forall_eq_one
  intro P
  by_cases hP : P.val ∈ primes b
  · have hp := Ideal.isPrime_of_prime (prime_of_mem hP)
    obtain ⟨A, hA, _⟩ := Symbols.residue_symbol_order 6 P (Or.inr (Or.inr rfl)) hp (prime_good hS hb hP)
    rw [local_from_char hp hA, map_one, map_one, one_pow]
  · have hv := mt (mem_primes b P.val).mpr hP
    simp [Nat.eq_zero_of_not_pos hv]

private theorem symbol_mul {moduli S b} (hS : ValidExclusions moduli S) (hb : IsGood S b.val)
    (x y : Integer) : sexticSymbol b (x * y) = sexticSymbol b x * sexticSymbol b y := by
  unfold sexticSymbol residueSymbolPower
  rw [← finprod_mul_distrib (finite_symbol_support 6 b 1 x) (finite_symbol_support 6 b 1 y)]
  apply finprod_congr
  intro P
  by_cases hP : P.val ∈ primes b
  · have hp := Ideal.isPrime_of_prime (prime_of_mem hP)
    obtain ⟨A, hA, _⟩ := Symbols.residue_symbol_order 6 P (Or.inr (Or.inr rfl)) hp (prime_good hS hb hP)
    simp_rw [local_from_char hp hA]
    rw [map_mul, map_mul, mul_pow]
  · have hv := mt (mem_primes b P.val).mpr hP
    simp [Nat.eq_zero_of_not_pos hv]

private theorem char_on_radical {moduli S b} (hS : ValidExclusions moduli S) (hb : IsGood S b.val) :
    ∃ A : MulChar (Integer ⧸ idealRadical b) ℂ,
      ∀ x, A (Ideal.Quotient.mk (idealRadical b) x) = sexticSymbol b x := by
  let f := fun q : Integer ⧸ idealRadical b => sexticSymbol b (Quotient.out q)
  have hf (x : Integer) : f (Ideal.Quotient.mk (idealRadical b) x) = sexticSymbol b x :=
    symbol_periodic b (Ideal.Quotient.mk_out _)
  refine ⟨{ toFun := f, map_one' := ?_, map_mul' := ?_, map_nonunit' := ?_ }, hf⟩
  · rw [← map_one (Ideal.Quotient.mk (idealRadical b)), hf, symbol_one hS hb]
  · intro u v
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective v
    rw [← map_mul, hf, hf, hf, symbol_mul hS hb]
  · intro u hu
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective u
    rw [hf]
    have hex : ∃ P ∈ primes b, x ∈ P := by
      by_contra! h
      exact hu ((unit_iff_avoids_primes b x).mpr h)
    obtain ⟨P, hP, hx⟩ := hex
    let Q : NonzeroIdeal := ⟨P, (prime_of_mem hP).ne_zero⟩
    exact finprod_eq_zero _ Q (by
      simp [Q, localSymbolPower, hx, ((mem_primes b P).mp hP).ne'])
      (finite_symbol_support 6 b 1 x)


private theorem isolate_prime (b : NonzeroIdeal) {P J : Ideal Integer}
    (hP : P ∈ primes b) (hJ : ¬ J ≤ P) (u : Integer) :
    ∃ x : Integer, Ideal.Quotient.mk P x = Ideal.Quotient.mk P u ∧
      Ideal.Quotient.mk J x = 1 ∧
      ∀ Q ∈ primes b, Q ≠ P → Ideal.Quotient.mk Q x = 1 := by
  let s := insert J ((primes b).erase P)
  let K := ∏ Q ∈ s, Q
  have hp := prime_of_mem hP
  let : P.IsMaximal := (Residue.prime_residue ⟨P, hp.ne_zero⟩ (Ideal.isPrime_of_prime hp)).1
  have hK : K ⊔ P = ⊤ := by
    apply Ideal.prod_sup_eq_top
    intro Q hQ
    rcases Finset.mem_insert.mp hQ with rfl | hQ'
    · by_contra h
      exact hJ (sup_eq_right.mp
        (Ideal.IsMaximal.eq_of_le ‹P.IsMaximal› h le_sup_right).symm)
    · have hq := prime_of_mem (Finset.mem_of_mem_erase hQ')
      let : Q.IsMaximal := (Residue.prime_residue ⟨Q, hq.ne_zero⟩ (Ideal.isPrime_of_prime hq)).1
      exact (Ideal.isCoprime_of_isMaximal (Finset.ne_of_mem_erase hQ')).sup_eq
  obtain ⟨t, ht, r, hr, he⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp hK)
  have htP : Ideal.Quotient.mk P t = 1 := by
    have h := congrArg (Ideal.Quotient.mk P) he
    simpa [Ideal.Quotient.eq_zero_iff_mem.mpr hr] using h
  let x := 1 + (u - 1) * t
  have hx (Q : Ideal Integer) (hQ : Q ∈ s) : Ideal.Quotient.mk Q x = 1 := by
    have htQ := (Ideal.prod_le_inf.trans (Finset.inf_le hQ)) ht
    simp [x, Ideal.Quotient.eq_zero_iff_mem.mpr htQ]
  refine ⟨x, ?_, hx J (Finset.mem_insert_self _ _), fun Q hQ hne =>
    hx Q (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hQ⟩))⟩
  simp [x, htP]

theorem primitive_column : Spec.primitiveColumn := by
  intro moduli S b hS hb hfree
  change Spec.HasPrimitiveCharacter (idealRadical b) (sexticSymbol b)
  obtain ⟨A, hA⟩ := char_on_radical hS hb
  refine ⟨A, hA, fun J hJ => ?_⟩
  have hex : ∃ P ∈ primes b, ¬ J ≤ P := by
    by_contra! h
    apply hJ.not_ge
    rw [radical_inf]
    exact le_iInf fun P => le_iInf (h P)
  obtain ⟨P, hP, hJP⟩ := hex
  have hp := prime_of_mem hP
  let Q : NonzeroIdeal := ⟨P, hp.ne_zero⟩
  let : P.IsPrime := Ideal.isPrime_of_prime hp
  obtain ⟨C, hC, ho⟩ := Symbols.residue_symbol_order 6 Q (Or.inr (Or.inr rfl))
    (Ideal.isPrime_of_prime hp) (prime_good hS hb hP)
  let n := idealValuation P b
  have hn : 0 < n := (mem_primes _ _).mp hP
  have hlt : n < 6 := hfree P
  have hne : C ^ n ≠ 1 := by
    intro h
    have hd := orderOf_dvd_of_pow_eq_one h
    rw [ho] at hd
    exact (not_le_of_gt hlt) (Nat.le_of_dvd hn hd)
  have hex : ∃ v : (Integer ⧸ P)ˣ, C v ^ n ≠ 1 := by
    by_contra! h
    apply hne
    apply MulChar.ext
    intro v
    rw [MulChar.pow_apply_coe, MulChar.one_apply_coe]
    exact h v
  obtain ⟨v, hv⟩ := hex
  obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (v : Integer ⧸ P)
  obtain ⟨x, hx, hxJ, hx'⟩ := isolate_prime b hP hJP u
  have hxP : Ideal.Quotient.mk P x = (v : Integer ⧸ P) := hx.trans hu
  refine ⟨x, (unit_iff_avoids_primes b x).mpr ?_, hxJ, ?_⟩
  · intro T hT hm
    have hz := Ideal.Quotient.eq_zero_iff_mem.mpr hm
    by_cases h : T = P
    · subst T
      rw [hxP] at hz
      exact not_isUnit_zero (hz ▸ v.isUnit)
    · have ht := prime_of_mem hT
      let : T.IsPrime := Ideal.isPrime_of_prime ht
      exact one_ne_zero ((hx' T hT h).symm.trans hz)
  · change (∏ᶠ R : NonzeroIdeal, localSymbolPower 6 R 1 x ^ idealValuation R.val b) ≠ 1
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := {Q})]
    · simpa [Q, local_from_char (P := Q) (Ideal.isPrime_of_prime hp) hC, hxP, n] using hv
    · intro R hR
      by_contra hr
      have hrQ : R.val ≠ P := fun he => hr (Finset.mem_singleton.mpr (Subtype.ext he))
      by_cases hT : R.val ∈ primes b
      · have ht := Ideal.isPrime_of_prime (prime_of_mem hT)
        obtain ⟨D, hD, _⟩ := Symbols.residue_symbol_order 6 R (Or.inr (Or.inr rfl)) ht
          (prime_good hS hb hT)
        apply hR
        change localSymbolPower 6 R 1 x ^ idealValuation R.val b = 1
        rw [local_from_char ht hD, hx' _ hT hrQ, map_one, one_pow]
      · exact hR (by simp [Nat.eq_zero_of_not_pos (mt (mem_primes b R.val).mpr hT)])


private theorem radical_le_iff (b : NonzeroIdeal) {P : Ideal Integer} (hP : Prime P) :
    idealRadical b ≤ P ↔ 0 < idealValuation P b := by
  refine ⟨fun h => (val_le_iff b hP).mpr (le_trans ?_ h), fun h =>
    radical_le_prime b ((mem_primes _ _).mpr h)⟩
  rw [radical_inf]
  exact le_iInf fun Q => le_iInf fun hQ =>
    (val_le_iff b (prime_of_mem hQ)).mp ((mem_primes _ _).mp hQ)

private def maskExponent (p : Prop) : ℕ := if p then 1 else 0

private def primeMask (s : Finset (Ideal Integer)) (hs : ∀ P ∈ s, Prime P)
    (p : Ideal Integer → Prop) : NonzeroIdeal :=
  primeProduct s hs (fun P => maskExponent (p P))

private theorem val_mask {s : Finset (Ideal Integer)} {hs : ∀ P ∈ s, Prime P}
    {p : Ideal Integer → Prop} (hp : ∀ P, p P → P ∈ s) (P : Ideal Integer) :
    idealValuation P (primeMask s hs p) = maskExponent (p P) := by
  unfold primeMask
  rw [val_primeProduct]
  split
  · rfl
  · rename_i hn
    simp [maskExponent, mt (hp P) hn]

private theorem mask_eq {s : Finset (Ideal Integer)} {hs : ∀ P ∈ s, Prime P}
    {p : Ideal Integer → Prop} (hp : ∀ P, p P → P ∈ s) :
    (primeMask s hs p).val = ∏ᶠ P ∈ {P : Ideal Integer | p P}, P := by
  simp only [Set.mem_ofPred_eq, finprod_eq_if]
  have he (P : Ideal Integer) : P ^ (maskExponent (p P) : ℕ) = if p P then P else 1 := by
    unfold maskExponent
    split <;> simp_all
  simp_rw [← he]
  exact (ideal_finprod_eq _ _ fun P hP => by simp [maskExponent, mt (hp P) hP]).symm

theorem common_radical_split : Spec.commonRadicalSplit := by
  intro b b'
  let p := fun P => 0 < idealValuation P b
  let m := fun P => p P ∧ idealValuation P b = idealValuation P b'
  let d := fun P => p P ∧ 0 < idealValuation P b' ∧ idealValuation P b ≠ idealValuation P b'
  have hp (P : Ideal Integer) : p P ↔ P ∈ primes b := (mem_primes b P).symm
  have hm (P) (h : m P) := (hp P).mp h.1
  have hd (P) (h : d P) := (hp P).mp h.1
  let mask := fun t => primeMask (primes b) (fun _ => prime_of_mem) t
  let R := mask p
  let M := mask m
  let D := mask d
  let G : NonzeroIdeal := ⟨R.val ⊔ idealRadical b', fun h =>
    R.property (le_bot_iff.mp ((le_sup_left : R.val ≤ R.val ⊔ idealRadical b').trans_eq h))⟩
  let K : NonzeroIdeal := ⟨M.val * D.val, mul_ne_zero M.property D.property⟩
  have hR : R.val = idealRadical b := by
    rw [radical_prod]
    apply Finset.prod_congr rfl
    intro P hP
    simp [maskExponent, (hp P).mpr hP]
  have hG : G.val = SexticSieveDefs.Spec.commonRadicalValue b b' := by
    change R.val ⊔ _ = idealRadical b ⊔ idealRadical b'
    rw [hR]
  have hK : K.val = SexticSieveDefs.Spec.matchingRadicalValue b b' *
      SexticSieveDefs.Spec.differingRadicalValue b b' :=
    congrArg₂ (· * ·) (mask_eq hm) (mask_eq hd)
  rw [← hG, ← hK]
  apply congrArg Subtype.val
  apply ext_val
  intro P
  have hKval : idealValuation P K = maskExponent (m P) + maskExponent (d P) := by
    rw [valuation_count]
    change (normalizedFactors (M.val * D.val)).count P = _
    rw [normalizedFactors_mul M.property D.property, Multiset.count_add,
      ← valuation_count, ← valuation_count, val_mask hm, val_mask hd]
  have hpos : 0 < idealValuation P G ↔ p P ∧ 0 < idealValuation P b' := by
    have he (hP : Prime P) : 0 < idealValuation P G ↔ p P ∧ 0 < idealValuation P b' := by
      rw [val_le_iff G hP]
      change R.val ⊔ idealRadical b' ≤ P ↔ _
      rw [hR, sup_le_iff, radical_le_iff b hP, radical_le_iff b' hP]
    exact ⟨fun h => (he (prime_of_mem ((mem_primes G P).mpr h))).mp h,
      fun h => (he (prime_of_mem ((hp P).mp h.1))).mpr h⟩
  have hle : idealValuation P G ≤ 1 := by
    by_contra hn
    have hprime := prime_of_mem ((mem_primes G P).mpr (by omega))
    have h₂ : G.val ≤ P ^ 2 :=
      (Eis.valuation_le_iff P G (Ideal.isPrime_of_prime hprime) hprime.ne_zero 2).mp (by omega)
    have hRG : R.val ≤ G.val := le_sup_left
    have hvr := (Eis.valuation_le_iff P R (Ideal.isPrime_of_prime hprime) hprime.ne_zero 2).mpr
      (hRG.trans h₂)
    rw [val_mask (fun Q h => (hp Q).mp h)] at hvr
    unfold maskExponent at hvr
    split at hvr <;> omega
  rw [hKval]
  by_cases h : p P ∧ 0 < idealValuation P b'
  · have hval : idealValuation P G = 1 := by have := hpos.mpr h; omega
    by_cases hh : idealValuation P b = idealValuation P b'
    · simp [maskExponent, m, d, h.1, h.2, hh, hval]
    · simp [maskExponent, m, d, h.1, h.2, hh, hval]
  · have hz := Nat.eq_zero_of_not_pos (mt hpos.mp h)
    have hm' : ¬m P := fun h' => h ⟨h'.1, h'.2 ▸ h'.1⟩
    have hd' : ¬d P := fun h' => h ⟨h'.1, h'.2.1⟩
    simp [maskExponent, hm', hd', hz]

private theorem matching_units (b b' : NonzeroIdeal) (x : Integer) :
    IsUnit (Ideal.Quotient.mk (SexticSieveDefs.Spec.matchingRadicalValue b b') x) ↔
      ∀ P : Ideal Integer, 0 < idealValuation P b → idealValuation P b = idealValuation P b' → x ∉ P := by
  let p := fun P => 0 < idealValuation P b ∧ idealValuation P b = idealValuation P b'
  have hp (P : Ideal Integer) (h : p P) : P ∈ primes b := (mem_primes _ _).mpr h.1
  let m := primeMask (primes b) (fun _ => prime_of_mem) p
  have hv (P : Ideal Integer) : idealValuation P m = maskExponent (p P) := val_mask hp P
  have hm : idealRadical m = m.val := by
    unfold idealRadical
    rw [← (Eis.prime_ideal_factorization m).2]
    apply finprod_congr
    intro P
    rw [hv]
    unfold maskExponent
    split <;> simp
  have hM : m.val = SexticSieveDefs.Spec.matchingRadicalValue b b' := mask_eq hp
  rw [← hM, ← hm, unit_iff_avoids_primes]
  have hpos (P : Ideal Integer) : 0 < maskExponent (p P) ↔ p P := by
    unfold maskExponent
    split <;> simp_all
  simp only [mem_primes, hv, hpos]
  exact ⟨fun h P h₁ h₂ => h P ⟨h₁, h₂⟩, fun h P hP => h P hP.1 hP.2⟩

private theorem diff_pos {P : Ideal Integer} {b b' : NonzeroIdeal}
    (hb : SexticSieveDefs.Spec.sixthPowerFreeValue b)
    (hb' : SexticSieveDefs.Spec.sixthPowerFreeValue b') :
    0 < Spec.differenceExponent P b b' ↔ idealValuation P b ≠ idealValuation P b' := by
  unfold Spec.differenceExponent
  have := hb P
  have := hb' P
  omega

private theorem conductor_of_diff {b b' d : NonzeroIdeal}
    (hb : SexticSieveDefs.Spec.sixthPowerFreeValue b)
    (hb' : SexticSieveDefs.Spec.sixthPowerFreeValue b')
    (hd : ∀ P, idealValuation P d = Spec.differenceExponent P b b') :
    SexticSieveDefs.Spec.conductorValue b b' = idealRadical d := by
  let s := primes b ∪ primes b'
  have hs : ∀ P ∈ s, Prime P := fun P h =>
    (Finset.mem_union.mp h).elim prime_of_mem prime_of_mem
  let a := fun P => 0 < idealValuation P b ∧ 0 < idealValuation P b' ∧
    idealValuation P b ≠ idealValuation P b'
  let c := fun P => 0 < idealValuation P b ∧
    ¬ SexticSieveDefs.Spec.commonRadicalValue b b' ≤ P
  let e := fun P => 0 < idealValuation P b' ∧
    ¬ SexticSieveDefs.Spec.commonRadicalValue b b' ≤ P
  have ha (P) (h : a P) : P ∈ s := Finset.mem_union_left _ ((mem_primes _ _).mpr h.1)
  have hc (P) (h : c P) : P ∈ s := Finset.mem_union_left _ ((mem_primes _ _).mpr h.1)
  have he (P) (h : e P) : P ∈ s := Finset.mem_union_right _ ((mem_primes _ _).mpr h.1)
  let A := primeMask s hs a
  let C := primeMask s hs c
  let E := primeMask s hs e
  have hprod : (A.val * C.val * E.val) = SexticSieveDefs.Spec.conductorValue b b' :=
    congrArg₂ (· * ·) (congrArg₂ (· * ·) (mask_eq ha) (mask_eq hc)) (mask_eq he)
  let K : NonzeroIdeal := ⟨A.val * C.val * E.val, mul_ne_zero
    (mul_ne_zero A.property C.property) E.property⟩
  have hval (P : Ideal Integer) : idealValuation P K =
      maskExponent (a P) + maskExponent (c P) + maskExponent (e P) := by
    rw [valuation_count]
    change (normalizedFactors (A.val * C.val * E.val)).count P = _
    rw [normalizedFactors_mul (mul_ne_zero A.property C.property) E.property,
      normalizedFactors_mul A.property C.property, Multiset.count_add, Multiset.count_add,
      ← valuation_count, ← valuation_count, ← valuation_count, val_mask ha, val_mask hc, val_mask he]
  rw [← hprod, show A.val * C.val * E.val = K.val from rfl, ← (Eis.prime_ideal_factorization K).2]
  apply finprod_congr
  intro P
  rw [hval, hd]
  change _ = P ^ min 1 (Spec.differenceExponent P b b')
  congr 1
  have hmin : min 1 (Spec.differenceExponent P b b') =
      if idealValuation P b = idealValuation P b' then 0 else 1 := by
    by_cases h : idealValuation P b = idealValuation P b'
    · rw [ite_eq_left h]
      have := mt (diff_pos hb hb').mp (not_not_intro h)
      omega
    · rw [ite_eq_right h]
      have := (diff_pos hb hb').mpr h
      omega
  rw [hmin]
  by_cases hP : P ∈ s
  · have hcommon : SexticSieveDefs.Spec.commonRadicalValue b b' ≤ P ↔
        0 < idealValuation P b ∧ 0 < idealValuation P b' := by
      change idealRadical b ⊔ idealRadical b' ≤ P ↔ _
      rw [sup_le_iff, radical_le_iff b (hs P hP), radical_le_iff b' (hs P hP)]
    simp only [a, c, e, hcommon, maskExponent]
    split <;> split <;> split <;> split <;> omega
  · have hb0 := mt (mem_primes b P).mpr (fun h => hP (Finset.mem_union_left _ h))
    have hb'0 := mt (mem_primes b' P).mpr (fun h => hP (Finset.mem_union_right _ h))
    simp [a, c, e, maskExponent, Nat.eq_zero_of_not_pos hb0, Nat.eq_zero_of_not_pos hb'0]

private theorem local_difference (P : NonzeroIdeal) (hP : P.val.IsPrime)
    (h6 : (6 : Integer) ∉ P.val) (x : Integer) (n m : ℕ) (hn : n < 6) (hm : m < 6)
    (hx : x ∈ P.val → 0 < n → n ≠ m) :
    localSymbolPower 6 P 1 x ^ n * star (localSymbolPower 6 P 1 x ^ m) =
      localSymbolPower 6 P 1 x ^ ((n + 6 - m) % 6) := by
  by_cases h : x ∈ P.val
  · have he : (n + 6 - m) % 6 = 0 ↔ n = m := by omega
    rw [localSymbolPower, ite_eq_left h]
    by_cases hz : n = 0 ∧ m = 0
    · simp [hz.1, hz.2]
    have hnm : n ≠ m := by
      intro h'
      exact hz ⟨by have := hx h; omega, by have := hx h; omega⟩
    have he' := mt he.mp hnm
    rw [zero_pow he']
    by_cases h0 : n = 0
    · simp [h0, show m ≠ 0 from fun e => hz ⟨h0, e⟩]
    · simp [h0]
  · obtain ⟨A, hA, ho⟩ := Symbols.residue_symbol_order 6 P (Or.inr (Or.inr rfl)) hP h6
    let : P.val.IsMaximal := (Residue.prime_residue P hP).1
    let : Field (Integer ⧸ P.val) := Ideal.Quotient.field _
    let v : (Integer ⧸ P.val)ˣ :=
      Units.mk0 (Ideal.Quotient.mk P.val x) (fun hz => h (Ideal.Quotient.eq_zero_iff_mem.mp hz))
    have hv : (v : Integer ⧸ P.val) = Ideal.Quotient.mk P.val x := rfl
    have hinv : A ^ (6 - m) = (A⁻¹) ^ m := by
      rw [inv_pow]
      apply eq_inv_of_mul_eq_one_right
      rw [← pow_add, show m + (6 - m) = 6 by omega, ← ho, pow_orderOf_eq_one]
    have he : A ^ ((n + 6 - m) % 6) = A ^ n * (A⁻¹) ^ m := by
      conv_lhs => rw [show (n + 6 - m) % 6 = (n + 6 - m) % orderOf A by rw [ho],
        pow_mod_orderOf]
      rw [show n + 6 - m = n + (6 - m) by omega, pow_add, hinv]
    have hev := congrArg (fun B : MulChar (Integer ⧸ P.val) ℂ => B v) he
    simp only [MulChar.mul_apply, MulChar.pow_apply_coe] at hev
    rw [hv, Symbols.residue_char_inv_apply P hP] at hev
    rw [local_from_char hP hA, star_pow]
    exact hev.symm

theorem column_product : Spec.columnProduct := by
  intro moduli S b b' hS hb hb' hf hf'
  let s := primes b ∪ primes b'
  have hs : ∀ P ∈ s, Prime P := fun P h =>
    (Finset.mem_union.mp h).elim prime_of_mem prime_of_mem
  let d := primeProduct s hs (fun P => Spec.differenceExponent P b b')
  have hd (P : Ideal Integer) : idealValuation P d = Spec.differenceExponent P b b' := by
    rw [val_primeProduct]
    split
    · rfl
    · rename_i h
      have hb0 := mt (mem_primes b P).mpr (fun hp => h (Finset.mem_union_left _ hp))
      have hb'0 := mt (mem_primes b' P).mpr (fun hp => h (Finset.mem_union_right _ hp))
      simp [Spec.differenceExponent, Nat.eq_zero_of_not_pos hb0, Nat.eq_zero_of_not_pos hb'0]
  have hfree : SexticSieveDefs.Spec.sixthPowerFreeValue d := fun P => by
    rw [hd]
    exact Nat.mod_lt _ (by decide)
  have hgood : IsGood S d.val := by
    intro P hP hle
    obtain ⟨hP0, hp⟩ := hS.2.2.1 P hP
    have hv := (val_le_iff d (Ideal.prime_of_isPrime hP0 hp)).mpr hle
    rw [hd] at hv
    have hne := (diff_pos hf hf').mp hv
    have hzero (a : NonzeroIdeal) (ha : IsGood S a.val) : idealValuation P a = 0 := by
      have := mt (val_le_iff a (Ideal.prime_of_isPrime hP0 hp)).mp (ha P hP)
      omega
    exact hne ((hzero b hb).trans (hzero b' hb').symm)
  have hcond := conductor_of_diff hf hf' hd
  have hprim := primitive_column moduli S d hS hgood hfree
  have hprimitive : Spec.HasPrimitiveCharacter
      (SexticSieveDefs.Spec.conductorValue b b') (sexticSymbol d) := hcond ▸ hprim
  refine ⟨d, hd, hcond, hgood, hprimitive, ?_, ?_⟩
  · intro hne
    have htop : idealRadical d ≠ ⊤ := by
      intro h
      apply hne (ext_val fun P => ?_)
      by_contra hneq
      have hP := (mem_primes d P).mpr (by rw [hd]; exact (diff_pos hf hf').mpr hneq)
      have hl := radical_le_prime d hP
      rw [h] at hl
      exact (Ideal.isPrime_of_prime (prime_of_mem hP)).ne_top (top_le_iff.mp hl)
    have htop' : SexticSieveDefs.Spec.conductorValue b b' ≠ ⊤ := hcond.symm ▸ htop
    exact ⟨htop', (hprimitive.choose_spec.2 ⊤ (lt_top_iff_ne_top.mpr htop')).imp
      fun x hx => ⟨hx.1, hx.2.2⟩⟩
  · intro x
    by_cases hu : IsUnit (Ideal.Quotient.mk (SexticSieveDefs.Spec.matchingRadicalValue b b') x)
    · rw [ite_eq_left hu, one_mul]
      have hm := (matching_units b b' x).mp hu
      unfold sexticSymbol residueSymbolPower
      let g := fun P : NonzeroIdeal => localSymbolPower 6 P 1 x ^ idealValuation P.val b'
      have hg : Function.HasFiniteMulSupport g := finite_symbol_support 6 b' 1 x
      have hgs : Function.HasFiniteMulSupport (fun P => star (g P)) := hg.subset (by
        intro P hP
        exact fun he => hP (by change star (g P) = 1; simp [he]))
      have hstar : star (∏ᶠ P, g P) = ∏ᶠ P, star (g P) :=
        map_finprod (starRingEnd ℂ) hg
      change (∏ᶠ P : NonzeroIdeal, localSymbolPower 6 P 1 x ^ idealValuation P.val b) *
        star (∏ᶠ P, g P) = _
      rw [hstar, ← finprod_mul_distrib (finite_symbol_support 6 b 1 x) hgs]
      · apply finprod_congr
        intro P
        change localSymbolPower 6 P 1 x ^ idealValuation P.val b *
            star (localSymbolPower 6 P 1 x ^ idealValuation P.val b') =
          localSymbolPower 6 P 1 x ^ idealValuation P.val d
        rw [hd]
        by_cases hP : P.val ∈ s
        · have hc : (6 : Integer) ∉ P.val := (Finset.mem_union.mp hP).elim
            (prime_good hS hb) (prime_good hS hb')
          exact local_difference P (Ideal.isPrime_of_prime (hs _ hP)) hc x _ _ (hf _) (hf' _)
            (fun hx hn he => hm _ hn he hx)
        · have hn := mt (mem_primes b P.val).mpr (fun h => hP (Finset.mem_union_left _ h))
          have hm' := mt (mem_primes b' P.val).mpr (fun h => hP (Finset.mem_union_right _ h))
          simp [Spec.differenceExponent, Nat.eq_zero_of_not_pos hn, Nat.eq_zero_of_not_pos hm']
    · rw [ite_eq_right hu, zero_mul]
      have hex : ∃ P : Ideal Integer, 0 < idealValuation P b ∧
          idealValuation P b = idealValuation P b' ∧ x ∈ P := by
        by_contra! h
        exact hu ((matching_units b b' x).mpr h)
      obtain ⟨P, hP, _, hx⟩ := hex
      let Q : NonzeroIdeal := ⟨P, (prime_of_mem ((mem_primes _ _).mpr hP)).ne_zero⟩
      have hz : sexticSymbol b x = 0 :=
        finprod_eq_zero _ Q (by simp [Q, localSymbolPower, hx, hP.ne'])
          (finite_symbol_support 6 b 1 x)
      rw [hz, zero_mul]

end

end OrdinaryV89.SexticSieveSymbols
