import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.CuspLocalFactors
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSeries
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCuspScale
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSymbols
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZResidue
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Eis
import Batteries.Tactic.OpenPrivate

namespace LocalUniformity.Eisenstein.CuspLocalFactors

open CuspSpec
open ZSeriesSpec (Character PrimaryPrime primeIdeal primeNorm characterValue reduceAt)
open ZZetaSpec (PrimeIdeal)

noncomputable section
open Classical
open scoped Matrix

private def ramifiedPrimeIdeal : PrimeIdeal :=
  ⟨⟨principal ramifiedInteger, fun h =>
    (show ramifiedInteger ≠ 0 by decide) (Ideal.span_singleton_eq_bot.mp h)⟩,
    Eis.ramified_prime.2.2.2.2.1⟩

private def auxiliaryPrimeIdeal (π : PrimaryPrime) : PrimeIdeal :=
  ⟨primeIdeal π, Ideal.span_singleton_prime π.property.2.ne_zero |>.2 π.property.2⟩

private theorem finite_level : Finite KubSpec.Residue :=
  Symbols.finite_residue ⟨principal KubSpec.level, fun h =>
    (show KubSpec.level ≠ 0 by decide) (Ideal.span_singleton_eq_bot.mp h)⟩

private theorem primitive_ramified_row (u : Integerˣ) {k : ℕ} (hk : 0 < k) (D : Integer) :
    KubSpec.Primitive (ZCuspScaleSpec.row u k 1 D) ↔
      IsCoprime ramifiedInteger D := by
  change IsCoprime ((u : Integer) * ramifiedInteger ^ k * 1) D ↔ _
  rw [mul_one, isCoprime_mul_unit_left_left u.isUnit, IsCoprime.pow_left_iff hk]

private theorem primary_prime_away_from_three (π : PrimaryPrime) :
    (3 : Integer) ∉ (primeIdeal π).val := by
  intro h
  have hπ := Eis.ramified_prime.2.2.2.2.2 _ (auxiliaryPrimeIdeal π).property h
  change principal π.val = principal ramifiedInteger at hπ
  have hRam : ramifiedInteger ∣ π.val := by
    have hm : π.val ∈ principal π.val := Ideal.mem_span_singleton_self _
    rw [hπ] at hm
    exact Ideal.mem_span_singleton.mp hm
  obtain ⟨a, ha⟩ := (Ideal.mem_span_singleton.mp π.property.1 :
    (3 : Integer) ∣ π.val - 1)
  have hd : ramifiedInteger ∣ (3 : Integer) := by
    refine ⟨-ramifiedInteger, ?_⟩
    rw [mul_neg, ← pow_two, Eis.ramified_prime.2.2.1, neg_neg]
  have he : ramifiedInteger ∣ π.val - 1 := ha ▸ hd.mul_right a
  have h1 : ramifiedInteger ∣ (1 : Integer) := by simpa using dvd_sub hRam he
  exact (show ¬ IsUnit ramifiedInteger from fun hu =>
    ramifiedPrimeIdeal.property.ne_top (Ideal.span_singleton_eq_top.mpr hu))
      (isUnit_of_dvd_one h1)

private theorem primary_not_ramified {c : Integer} (hc : IsPrimary c) :
    ¬ ramifiedInteger ∣ c := by
  intro hd
  have h3 : ramifiedInteger ∣ (3 : Integer) := by
    refine ⟨-ramifiedInteger, ?_⟩
    rw [mul_neg, ← pow_two, Eis.ramified_prime.2.2.1, neg_neg]
  have hsub : ramifiedInteger ∣ c - 1 :=
    h3.trans (Ideal.mem_span_singleton.mp hc)
  have h1 : ramifiedInteger ∣ (1 : Integer) := by simpa using dvd_sub hd hsub
  exact ramifiedPrimeIdeal.property.ne_top
    (Ideal.span_singleton_eq_top.mpr (isUnit_of_dvd_one h1))

private theorem primaryIdeal_spec {C : Integer} (hC : C ≠ 0) :
    ∃ (u : Integerˣ) (k : ℕ) (c : Integer),
      IsPrimary c ∧ principal c = (KubSpec.primaryIdeal C).val ∧
      C = (u : Integer) * ramifiedInteger ^ k * c := by
  unfold KubSpec.primaryIdeal
  refine Classical.epsilon_spec (p := fun I : NonzeroIdeal =>
    ∃ (u : Integerˣ) (k : ℕ) (c : Integer), IsPrimary c ∧ principal c = I.val ∧
      C = (u : Integer) * ramifiedInteger ^ k * c) ?_
  let I : NonzeroIdeal := ⟨principal C, fun h => hC (Ideal.span_singleton_eq_bot.mp h)⟩
  obtain ⟨hI, k, c, hc, hEq⟩ := (Eis.normalized_generator_spec I).1
  have hAssoc : Associated (normalizedGenerator I) C :=
    Ideal.span_singleton_eq_span_singleton.mp hI
  obtain ⟨u, hu⟩ := hAssoc
  have hc₀ : c ≠ 0 := by
    intro h
    subst c
    rw [mul_zero] at hEq
    rw [hEq, zero_mul] at hu
    exact hC hu.symm
  refine ⟨⟨principal c, fun h => hc₀ (Ideal.span_singleton_eq_bot.mp h)⟩,
    u, k, c, hc, rfl, ?_⟩
  rw [← hu, hEq]
  ring

theorem primary_ne_zero {c : Integer} (hc : IsPrimary c) : c ≠ 0 :=
  fun h => primary_not_ramified hc (h ▸ dvd_zero _)

private theorem primaryIdeal_of_decomposition (u : Integerˣ) (k : ℕ) {c : Integer}
    (hc : IsPrimary c) :
    (KubSpec.primaryIdeal ((u : Integer) * ramifiedInteger ^ k * c)).val = principal c := by
  let C := (u : Integer) * ramifiedInteger ^ k * c
  have hC : C ≠ 0 := mul_ne_zero
    (mul_ne_zero u.ne_zero (pow_ne_zero _ (by decide))) (primary_ne_zero hc)
  let I : NonzeroIdeal := ⟨principal C, fun h => hC (Ideal.span_singleton_eq_bot.mp h)⟩
  obtain ⟨u', k', c', hc', he, hC'⟩ := primaryIdeal_spec hC
  have h1 : IsNormalizedGenerator I (ramifiedInteger ^ k * c) := by
    refine ⟨Ideal.span_singleton_eq_span_singleton.mpr ⟨u, ?_⟩, k, c, hc, rfl⟩
    change ramifiedInteger ^ k * c * (u : Integer) = (u : Integer) * ramifiedInteger ^ k * c
    ring
  have h2 : IsNormalizedGenerator I (ramifiedInteger ^ k' * c') := by
    refine ⟨Ideal.span_singleton_eq_span_singleton.mpr ⟨u', ?_⟩, k', c', hc', rfl⟩
    rw [hC']
    ring
  have hh := ((Eis.normalized_generator_spec I).2 _ h1).trans
    (((Eis.normalized_generator_spec I).2 _ h2).symm)
  have hk : k = k' := by
    have hprime : Prime ramifiedInteger := by
      exact (Ideal.span_singleton_prime (by decide)).mp ramifiedPrimeIdeal.property
    have hK (x : Integer) (j : ℕ) (hx : IsPrimary x) :
        emultiplicity ramifiedInteger (ramifiedInteger ^ j * x) = j := by
      rw [emultiplicity_mul hprime, emultiplicity_pow_self_of_prime hprime,
        emultiplicity_eq_zero.mpr (primary_not_ramified hx), add_zero]
    have ht := congrArg (emultiplicity ramifiedInteger) hh
    rw [hK c k hc, hK c' k' hc'] at ht
    exact_mod_cast ht
  subst k'
  have hcc := mul_left_cancel₀ (pow_ne_zero k (show ramifiedInteger ≠ 0 by decide)) hh
  exact he.symm.trans (congrArg principal hcc.symm)

private theorem primary_cube_reduces_one (hexp : ZSeriesSpec.exponentStatement)
    {c : Integer} (hc : IsPrimary c) : KubSpec.reduce (c ^ 3) = 1 := by
  have h := congrArg Subtype.val (hexp.1 (ZSeriesSpec.primaryClass c hc))
  change KubSpec.reduce c ^ 3 = 1 at h
  simpa only [map_pow] using h

theorem isUnit_reduced_iff_coprime (c D : Integer) :
    IsUnit (ZSeriesSpec.reduceAt c D) ↔ IsCoprime c D := by
  let R := ZSeriesSpec.reduceAt c
  have hz : R c = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (↑(u⁻¹) : Integer ⧸ principal c)
    have h : R (b * D) = 1 := by
      rw [map_mul, ← hu]
      change Ideal.Quotient.mk (principal c) b * (u : Integer ⧸ principal c) = 1
      rw [hb, Units.inv_mul]
    have hd : c ∣ b * D - 1 := Ideal.mem_span_singleton.mp
      (Ideal.Quotient.eq_zero_iff_mem.mp (by
        change R (b * D - 1) = 0
        simp [h]))
    obtain ⟨a, ha⟩ := hd
    exact ⟨-a, b, by linear_combination ha⟩
  · intro hc
    obtain ⟨a, b, hab⟩ := hc.map R
    rw [hz, mul_zero, zero_add] at hab
    exact ⟨⟨R D, b, by simpa only [mul_comm (R D) b] using hab, hab⟩, rfl⟩

private theorem reduceAt_eq_of_dvd {m n x y : Integer} (hm : m ∣ n)
    (h : ZSeriesSpec.reduceAt n x = ZSeriesSpec.reduceAt n y) :
    ZSeriesSpec.reduceAt m x = ZSeriesSpec.reduceAt m y := by
  apply Ideal.Quotient.eq.mpr
  exact Ideal.mem_span_singleton.mpr (hm.trans (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h)))

private theorem prime_character (π : PrimaryPrime) :
    ∃ χ : MulChar (Integer ⧸ principal π.val) ℂ, orderOf χ = 3 ∧
      ∀ t : Integer, cubicSymbol (primeIdeal π) t = χ (ZSeriesSpec.reduceAt π.val t) := by
  have hp := (auxiliaryPrimeIdeal π).property
  obtain ⟨χ, he, ho⟩ := Symbols.residue_symbol_order 3 (primeIdeal π)
    (Or.inr (Or.inl rfl)) hp (primary_prime_away_from_three π)
  refine ⟨χ, ho, fun t => ?_⟩
  have h := Symbols.symbol_prime_power 3 1 (primeIdeal π) (primeIdeal π) 1 t hp (pow_one _).symm
  change cubicSymbol (primeIdeal π) t = _ at h
  rw [h, pow_one, localSymbolPower]
  split
  · rename_i ht
    have hz : ZSeriesSpec.reduceAt π.val t = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ht
    rw [hz]
    change (0 : ℂ) = χ (0 : Integer ⧸ (primeIdeal π).val)
    rw [he]
    simp [residueSymbol, residueRoot]
  · rw [zpow_one]
    exact (he _).symm

private theorem residue_reduce_representative (m : Integer) (d : Integer ⧸ principal m) :
    ZSeriesSpec.reduceAt m (representative m d) = d :=
  Function.rightInverse_surjInv Ideal.Quotient.mk_surjective d

private theorem reduce_rowMul (m : Integer) (v : KubSpec.Row) (g : KubSpec.Group) (j : Fin 2) :
    ZSeriesSpec.reduceAt m (KubSpec.rowMul v g j) =
      ZSeriesSpec.reduceAt m (v 0) * ZSeriesSpec.reduceAt m (g.val 0 j) +
        ZSeriesSpec.reduceAt m (v 1) * ZSeriesSpec.reduceAt m (g.val 1 j) := by
  simp [KubSpec.rowMul, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

private theorem reduce_dvd_iff (π : PrimaryPrime) (x : Integer) :
    π.val ∣ x ↔ ZSeriesSpec.reduceAt π.val x = 0 :=
  Ideal.mem_span_singleton.symm.trans Ideal.Quotient.eq_zero_iff_mem.symm

def primeSupport (I : NonzeroIdeal) : Set NonzeroIdeal :=
  {P | 0 < idealValuation P.val I}

private theorem primeSupport_finite (I : NonzeroIdeal) : (primeSupport I).Finite := by
  apply ((Eis.prime_ideal_factorization I).1.preimage Subtype.val_injective.injOn).subset
  intro P hP
  exact (Nat.pos_iff_ne_zero.mp hP)

open private val_pos_prime from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSymbols in
private theorem primeSupport_isPrime (I : NonzeroIdeal) (P : primeSupport I) :
    P.val.val.IsPrime :=
  val_pos_prime P.val I P.property

private theorem primeSupport_le (I : NonzeroIdeal) (P : primeSupport I) :
    I.val ≤ P.val.val := by
  rw [← pow_one P.val.val, ← Eis.valuation_le_iff P.val.val I (primeSupport_isPrime I P) P.val.property]
  exact P.property

private theorem primeSupport_characters (I : NonzeroIdeal)
    (hGood : ∀ P : primeSupport I, (3 : Integer) ∉ P.val.val) :
    ∃ χ : ∀ P : primeSupport I, MulChar (Integer ⧸ P.val.val) ℂ,
      (∀ P, orderOf (χ P) = 3) ∧
      ∀ a : Integer,
        cubicSymbol I a =
          ∏ᶠ P : primeSupport I, χ P (Ideal.Quotient.mk P.val.val a) ^ idealValuation P.val.val I := by
  have hχ (P : primeSupport I) := Symbols.residue_symbol_order 3 P.val (Or.inr (Or.inl rfl))
    (primeSupport_isPrime I P) (hGood P)
  choose χ hχeq hχord using hχ
  refine ⟨χ, hχord, fun a => ?_⟩
  unfold cubicSymbol residueSymbolPower
  calc
    _ = ∏ᶠ P ∈ primeSupport I, localSymbolPower 3 P 1 a ^ idealValuation P.val I := by
      rw [finprod_mem_def]
      apply finprod_congr
      intro P
      by_cases hP : P ∈ primeSupport I
      · rw [Set.mulIndicator_of_mem hP]
      · have hv : idealValuation P.val I = 0 := Nat.eq_zero_of_not_pos hP
        simp [hv, Set.mulIndicator_of_notMem hP]
    _ = _ := by
      rw [← finprod_set_coe_eq_finprod_mem]
      apply finprod_congr
      intro P
      congr 1
      unfold localSymbolPower
      by_cases ha : a ∈ P.val.val
      · rw [ite_eq_left ha, Ideal.Quotient.eq_zero_iff_mem.mpr ha, hχeq]
        simp [residueSymbol, residueRoot]
      · rw [ite_eq_right ha, zpow_one, hχeq]

private theorem primeSupport_surjective (I : NonzeroIdeal)
    (z : ∀ P : primeSupport I, Integer ⧸ P.val.val) :
    ∃ a : Integer, ∀ P : primeSupport I, Ideal.Quotient.mk P.val.val a = z P := by
  let S := primeSupport I
  let : Fintype S := (primeSupport_finite I).fintype
  let f (P : S) : Ideal Integer := P.val.val
  have hCop : Pairwise (fun P Q => IsCoprime (f P) (f Q)) := by
    intro P Q hn
    have hP := (Residue.prime_residue P.val (primeSupport_isPrime I P)).1
    have hQ := (Residue.prime_residue Q.val (primeSupport_isPrime I Q)).1
    have he : f P ≠ f Q := fun h => hn (Subtype.ext (Subtype.ext h))
    exact Ideal.isCoprime_iff_sup_eq.mpr (hP.coprime_of_ne hQ he)
  obtain ⟨b, hb⟩ := Ideal.quotientInfToPiQuotient_surj (I := f) hCop z
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective b
  refine ⟨a, fun P => ?_⟩
  rw [← ha, Ideal.quotientInfToPiQuotient_mk] at hb
  exact congrFun hb P

private theorem cubicCharacter (I : NonzeroIdeal)
    (hGood : ∀ P : primeSupport I, (3 : Integer) ∉ P.val.val) :
    ∃ χ : MulChar (Integer ⧸ I.val) ℂ, ∀ a : Integer, χ (Ideal.Quotient.mk I.val a) = cubicSymbol I a := by
  obtain ⟨χ, _, he⟩ := primeSupport_characters I hGood
  let r (d : Integer ⧸ I.val) := Function.surjInv (Ideal.Quotient.mk_surjective (I := I.val)) d
  have hr (d : Integer ⧸ I.val) : Ideal.Quotient.mk I.val (r d) = d :=
    Function.rightInverse_surjInv Ideal.Quotient.mk_surjective d
  have hmul (a b : Integer) : cubicSymbol I (a * b) = cubicSymbol I a * cubicSymbol I b := by
    rw [he, he, he]
    let := (primeSupport_finite I).fintype
    simp only [finprod_eq_prod_of_fintype, map_mul, mul_pow, Finset.prod_mul_distrib]
  have hone : cubicSymbol I 1 = 1 := by simp [he]
  let φ : MulChar (Integer ⧸ I.val) ℂ := {
    toFun d := cubicSymbol I (r d)
    map_one' := by
      have hh : Ideal.Quotient.mk I.val (r 1) = Ideal.Quotient.mk I.val 1 := by simp [hr]
      exact (Symbols.symbol_mk_eq 3 I 1 _ _ hh).trans hone
    map_mul' a b := by
      have hh : Ideal.Quotient.mk I.val (r (a * b)) = Ideal.Quotient.mk I.val (r a * r b) := by
        simp [hr]
      exact (Symbols.symbol_mk_eq 3 I 1 _ _ hh).trans (hmul _ _)
    map_nonunit' {a} ha := by
      have hh (P : NonzeroIdeal) (hp : P.val.IsPrime) (hle : I.val ≤ P.val) :
          (3 : Integer) ∉ P.val := by
        have h := (Eis.valuation_le_iff P.val I hp P.property 1).2 (by simpa using hle)
        exact hGood ⟨P, h⟩
      apply (Symbols.symbol_nonunit 3 I 1 (r a) (Or.inr (Or.inl rfl)) hh).mpr
      rwa [hr]
  }
  exact ⟨φ, fun a => Symbols.symbol_mk_eq 3 I 1 _ _ (hr _)⟩

private theorem cubicCharacter_trivial_iff (I : NonzeroIdeal)
    (hGood : ∀ P : primeSupport I, (3 : Integer) ∉ P.val.val)
    (ψ : MulChar (Integer ⧸ I.val) ℂ)
    (hψ : ∀ a : Integer, ψ (Ideal.Quotient.mk I.val a) = cubicSymbol I a) :
    ψ = 1 ↔ ∀ P : primeSupport I, 3 ∣ idealValuation P.val.val I := by
  obtain ⟨χ, hχord, hχ⟩ := primeSupport_characters I hGood
  constructor
  · intro htriv P
    by_contra hdiv
    have hne : χ P ^ idealValuation P.val.val I ≠ 1 := fun he =>
      hdiv (hχord P ▸ orderOf_dvd_of_pow_eq_one he)
    obtain ⟨u, hu⟩ := MulChar.ne_one_iff.mp hne
    let z : ∀ Q : primeSupport I, Integer ⧸ Q.val.val :=
      Function.update (fun _ => 1) P (u : Integer ⧸ P.val.val)
    obtain ⟨a, ha⟩ := primeSupport_surjective I z
    have he : ψ (Ideal.Quotient.mk I.val a) = (χ P ^ idealValuation P.val.val I) u := by
      rw [hψ, hχ, finprod_eq_single _ P]
      · rw [ha P]
        simp [z, MulChar.pow_apply_coe]
      · intro Q hQ
        rw [ha Q]
        simp [z, Function.update_of_ne hQ]
    have hzero : ¬ IsUnit (Ideal.Quotient.mk I.val a) → False := by
      intro h
      have hz := ψ.map_nonunit h
      rw [he] at hz
      exact ((u.isUnit.map (χ P ^ idealValuation P.val.val I)).ne_zero hz)
    have hun := Classical.byContradiction hzero
    rw [htriv, MulChar.one_apply hun] at he
    exact hu he.symm
  · intro hdiv
    apply MulChar.ext
    intro u
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (u : Integer ⧸ I.val)
    rw [← ha, hψ, hχ]
    rw [ha, MulChar.one_apply_coe]
    apply finprod_eq_one_of_forall_eq_one
    intro P
    let v := u.map (Ideal.Quotient.factor (primeSupport_le I P)).toMonoidHom
    have hv : (v : Integer ⧸ P.val.val) = Ideal.Quotient.mk P.val.val a := by
      change Ideal.Quotient.factor (primeSupport_le I P) (↑u) = _
      rw [← ha, Ideal.Quotient.factor_mk]
    have he : χ P ^ idealValuation P.val.val I = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp (hχord P ▸ hdiv P)
    rw [← hv, ← MulChar.pow_apply_coe, he, MulChar.one_apply_coe]

/-- Orthogonality of the cubic symbol over an ideal quotient. The
nonzero branch is the cardinality of the unit group. -/
private theorem cubic_residue_sum (I : NonzeroIdeal)
    (hGood : ∀ P : primeSupport I, (3 : Integer) ∉ P.val.val)
    (r : (Integer ⧸ I.val) → Integer) (hr : ∀ d, Ideal.Quotient.mk I.val (r d) = d) :
    (∑' d, cubicSymbol I (r d)) =
      if ∀ P : primeSupport I, 3 ∣ idealValuation P.val.val I then
        (Nat.card (Integer ⧸ I.val)ˣ : ℂ) else 0 := by
  let := Symbols.finite_residue I
  let := Fintype.ofFinite (Integer ⧸ I.val)
  obtain ⟨χ, hχ⟩ := cubicCharacter I hGood
  have he := cubicCharacter_trivial_iff I hGood χ hχ
  simp only [tsum_fintype, ← hχ, hr, ← he, Nat.card_eq_fintype_card]
  by_cases hh : χ = 1
  · rw [ite_eq_left hh, hh, MulChar.sum_one_eq_card_units]
  · rw [ite_eq_right hh, MulChar.sum_eq_zero_of_ne_one hh]

def elementIdeal (b : Integer) (hb : b ≠ 0) : NonzeroIdeal :=
  ⟨principal b, fun h => hb (Ideal.span_singleton_eq_bot.mp h)⟩

theorem primaryIdeal_isCoprime_three (b : Integer) (hb : IsPrimary b) :
    principal b ⊔ principal 3 = ⊤ := by
  by_contra h
  obtain ⟨P, hp, hle⟩ := Ideal.exists_le_maximal _ h
  have h3 : (3 : Integer) ∈ P := le_sup_right.trans hle (Ideal.mem_span_singleton_self _)
  have he := Eis.ramified_prime.2.2.2.2.2 P hp.isPrime h3
  have hin : b ∈ P := le_sup_left.trans hle (Ideal.mem_span_singleton_self _)
  rw [he] at hin
  exact primary_not_ramified hb (Ideal.mem_span_singleton.mp hin)

open private valuation_eq_count from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Eis in
theorem primary_cube_iff_valuations (b : Integer) (hb : IsPrimary b) :
    (∃ a : Integer, IsPrimary a ∧ b = a ^ 3) ↔
      ∀ P : primeSupport (elementIdeal b (primary_ne_zero hb)),
        3 ∣ idealValuation P.val.val (elementIdeal b (primary_ne_zero hb)) := by
  let I := elementIdeal b (primary_ne_zero hb)
  constructor
  · rintro ⟨a, ha, he⟩ P
    let Q : Ideal Integer := P.val.val
    change 3 ∣ idealValuation Q I
    have h := valuation_eq_count Q I
    change idealValuation Q I = _ at h
    rw [h]
    have hpow : I.val = (principal a) ^ 3 := by
      change principal b = (Ideal.span {a}) ^ 3
      exact (congrArg principal he).trans (Ideal.span_singleton_pow a 3).symm
    have hcount := congrArg (fun J : Ideal Integer =>
      (UniqueFactorizationMonoid.normalizedFactors J).count Q) hpow
    rw [hcount, UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_nsmul]
    exact dvd_mul_right _ _
  · intro hbDiv
    let f (P : Ideal Integer) := P ^ (idealValuation P I / 3)
    let Jval := ∏ᶠ P, f P
    have hfin : Function.HasFiniteMulSupport f := by
      apply (Eis.prime_ideal_factorization I).1.subset
      intro P hP
      by_contra hn
      have hz : idealValuation P I = 0 := by simpa [Function.support] using hn
      exact hP (by simp [f, hz])
    have hDiv (P : Ideal Integer) : 3 ∣ idealValuation P I := by
      by_cases h : idealValuation P I = 0
      · simp [h]
      · have hnf : P ≠ ⊥ := by
          intro he
          subst P
          exact h (by simp [idealValuation])
        exact hbDiv ⟨⟨P, hnf⟩, Nat.pos_of_ne_zero h⟩
    have hJ : Jval ^ 3 = I.val := by
      unfold Jval
      rw [finprod_pow hfin, ← (Eis.prime_ideal_factorization I).2]
      apply finprod_congr
      intro P
      simp only [f, ← pow_mul]
      rw [Nat.div_mul_cancel (hDiv P)]
    have hJ₀ : Jval ≠ ⊥ := by
      intro h
      have he : (⊥ : Ideal Integer) ^ 3 = ⊥ := by
        change (0 : Ideal Integer) ^ 3 = 0
        exact zero_pow (by decide)
      rw [h, he] at hJ
      exact I.property hJ.symm
    let J : NonzeroIdeal := ⟨Jval, hJ₀⟩
    have hJCop : J.val ⊔ principal 3 = ⊤ := by
      by_contra h
      obtain ⟨P, hp, hle⟩ := Ideal.exists_le_maximal _ h
      have h3 : (3 : Integer) ∈ P := le_sup_right.trans hle (Ideal.mem_span_singleton_self _)
      have he := Eis.ramified_prime.2.2.2.2.2 P hp.isPrime h3
      have hI : I.val ≤ P := hJ ▸ ((Ideal.pow_le_self (I := Jval) (by decide : 3 ≠ 0)).trans
        (le_sup_left.trans hle))
      have hin : b ∈ P := hI (Ideal.mem_span_singleton_self _)
      rw [he] at hin
      exact primary_not_ramified hb (Ideal.mem_span_singleton.mp hin)
    obtain ⟨a, ⟨ha, ha'⟩, _⟩ := Eis.primary_generator J hJCop
    have has : principal (a ^ 3) = I.val :=
      (Ideal.span_singleton_pow a 3).symm.trans ((congrArg (· ^ 3) ha).trans hJ)
    have hpa : IsPrimary (a ^ 3) := ZCuspScaleSpec.primaryElements.pow_mem ha' 3
    obtain ⟨b', _, hunique⟩ := Eis.primary_generator I (primaryIdeal_isCoprime_three b hb)
    exact ⟨a, ha', (hunique b ⟨rfl, hb⟩).trans (hunique (a ^ 3) ⟨has, hpa⟩).symm⟩

/-- The unramified part of the finite row sum is zero for noncubes and
equals the ideal totient on cubes. -/
private theorem primary_cubic_residue_sum (b : Integer) (hb : IsPrimary b)
    (r : (Integer ⧸ principal b) → Integer)
    (hr : ∀ d, Ideal.Quotient.mk (principal b) (r d) = d) :
    (∑' d, cubicSymbol (elementIdeal b (primary_ne_zero hb)) (r d)) = cubeCoefficient b := by
  let I := elementIdeal b (primary_ne_zero hb)
  have hGood (P : primeSupport I) : (3 : Integer) ∉ P.val.val := by
    intro h3
    have h := Eis.ramified_prime.2.2.2.2.2 _ (primeSupport_isPrime I P) h3
    have hin := primeSupport_le I P (Ideal.mem_span_singleton_self b)
    rw [h] at hin
    exact primary_not_ramified hb (Ideal.mem_span_singleton.mp hin)
  have he := cubic_residue_sum I hGood r hr
  by_cases hd : ∀ P : primeSupport I, 3 ∣ idealValuation P.val.val I
  · rw [ite_eq_left hd] at he
    rw [cubeCoefficient, ite_eq_left ((primary_cube_iff_valuations b hb).mpr hd)]
    exact he
  · rw [ite_eq_right hd] at he
    rw [cubeCoefficient, ite_eq_right (mt (primary_cube_iff_valuations b hb).mp hd)]
    exact he

/-- Explain the multiplicity in the reduction mod a from mod a b
without any assumption that a and b are relatively prime. -/
def quotientProductEquiv (a b : Integer) (ha : a ≠ 0) :
    (Integer ⧸ principal a) × (Integer ⧸ principal b) ≃ (Integer ⧸ principal (a * b)) :=
  Equiv.ofBijective (fun xy => ZSeriesSpec.reduceAt (a * b)
    (representative a xy.1 + a * representative b xy.2)) <| by
    constructor
    · rintro ⟨x, y⟩ ⟨x', y'⟩ h
      change ZSeriesSpec.reduceAt (a * b) (representative a x + a * representative b y) =
        ZSeriesSpec.reduceAt (a * b) (representative a x' + a * representative b y') at h
      have hx := reduceAt_eq_of_dvd (dvd_mul_right a b) h
      have hz : ZSeriesSpec.reduceAt a a = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
      simp only [map_add, map_mul, hz, zero_mul, add_zero, residue_reduce_representative] at hx
      subst x'
      have hh := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h)
      have he : (representative a x + a * representative b y) -
          (representative a x + a * representative b y') =
          a * (representative b y - representative b y') := by ring
      rw [he] at hh
      obtain ⟨k, hk⟩ := hh
      have hy : b ∣ representative b y - representative b y' :=
        ⟨k, mul_left_cancel₀ ha (by simpa [mul_assoc] using hk)⟩
      have h' := Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hy)
      change ZSeriesSpec.reduceAt b (representative b y) =
        ZSeriesSpec.reduceAt b (representative b y') at h'
      simp only [residue_reduce_representative] at h'
      exact Prod.ext rfl h'
    · intro d
      obtain ⟨D, hD⟩ := Ideal.Quotient.mk_surjective d
      let x := ZSeriesSpec.reduceAt a D
      obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp
        (Ideal.Quotient.eq.mp (residue_reduce_representative a x).symm)
      refine ⟨(x, ZSeriesSpec.reduceAt b k), ?_⟩
      rw [← hD]
      apply Ideal.Quotient.eq.mpr
      apply Ideal.mem_span_singleton.mpr
      obtain ⟨l, hl⟩ := Ideal.mem_span_singleton.mp
        (Ideal.Quotient.eq.mp (residue_reduce_representative b (ZSeriesSpec.reduceAt b k)))
      refine ⟨l, ?_⟩
      change (representative a x + a * representative b (ZSeriesSpec.reduceAt b k)) - D = (a * b) * l
      change D - representative a x = a * k at hk
      linear_combination -hk + a * hl

theorem sum_pullback_reduce (a b : Integer) (ha : a ≠ 0) (hb : b ≠ 0)
    (F : (Integer ⧸ principal a) → ℂ) :
    (∑' d : Integer ⧸ principal (a * b), F (ZSeriesSpec.reduceAt a (representative (a * b) d))) =
      (elementNorm b : ℂ) * ∑' d, F d := by
  let E := quotientProductEquiv a b ha
  let : Finite (Integer ⧸ principal a) := Symbols.finite_residue (elementIdeal a ha)
  let : Finite (Integer ⧸ principal b) := Symbols.finite_residue (elementIdeal b hb)
  let := Fintype.ofFinite (Integer ⧸ principal a)
  let := Fintype.ofFinite (Integer ⧸ principal b)
  have he (xy : (Integer ⧸ principal a) × (Integer ⧸ principal b)) :
      ZSeriesSpec.reduceAt a (representative (a * b) (E xy)) = xy.1 := by
    have h := reduceAt_eq_of_dvd (dvd_mul_right a b) (residue_reduce_representative (a * b) (E xy))
    change _ = ZSeriesSpec.reduceAt a (representative a xy.1 + a * representative b xy.2) at h
    have hz : ZSeriesSpec.reduceAt a a = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    simpa [hz, residue_reduce_representative] using h
  rw [← E.tsum_eq]
  simp_rw [he]
  rw [tsum_fintype, Fintype.sum_prod_type, tsum_fintype]
  have hCard : (elementNorm b : ℂ) = (Fintype.card (Integer ⧸ principal b) : ℂ) := by
    rw [elementNorm, ← Eis.norm_index b hb, Nat.card_eq_fintype_card, Complex.ofReal_natCast]
  simp [hCard, Finset.sum_mul, mul_comm]

def quotientCrtEquiv (a b : Integer) (hab : IsCoprime a b) :
    (Integer ⧸ principal (a * b)) ≃+* (Integer ⧸ principal a) × (Integer ⧸ principal b) := by
  let h : IsCoprime (principal a) (principal b) := (Ideal.isCoprime_span_singleton_iff a b).mpr hab
  exact (Ideal.quotEquivOfEq (Ideal.span_singleton_mul_span_singleton a b).symm).trans
    (Ideal.quotientMulEquivQuotientProd (principal a) (principal b) h)

private theorem quotientCrtEquiv_reduce (a b : Integer) (hab : IsCoprime a b) (D : Integer) :
    quotientCrtEquiv a b hab (ZSeriesSpec.reduceAt (a * b) D) =
      (ZSeriesSpec.reduceAt a D, ZSeriesSpec.reduceAt b D) := by
  let h := (Ideal.isCoprime_span_singleton_iff a b).mpr hab
  change Ideal.quotientMulEquivQuotientProd (Ideal.span {a}) (Ideal.span {b}) h
    ((Ideal.quotEquivOfEq (Ideal.span_singleton_mul_span_singleton a b).symm)
      (Ideal.Quotient.mk (Ideal.span {a * b}) D)) = _
  rw [Ideal.quotEquivOfEq_mk]
  apply Prod.ext
  · rw [Ideal.quotientMulEquivQuotientProd_fst, Ideal.Quotient.factor_mk]
    rfl
  · rw [Ideal.quotientMulEquivQuotientProd_snd, Ideal.Quotient.factor_mk]
    rfl

private theorem cubicSymbol_primary_unit (b : Integer) (hb : IsPrimary b)
    (a : Integer) (ha : IsCoprime b a) (hCube : ∃ c, IsPrimary c ∧ b = c ^ 3) :
    cubicSymbol (elementIdeal b (primary_ne_zero hb)) a = 1 := by
  let I := elementIdeal b (primary_ne_zero hb)
  have hGood (P : primeSupport I) : (3 : Integer) ∉ P.val.val := by
    intro h3
    have h := Eis.ramified_prime.2.2.2.2.2 _ (primeSupport_isPrime I P) h3
    have hin := primeSupport_le I P (Ideal.mem_span_singleton_self b)
    rw [h] at hin
    exact primary_not_ramified hb (Ideal.mem_span_singleton.mp hin)
  obtain ⟨χ, hχ⟩ := cubicCharacter I hGood
  have he := (cubicCharacter_trivial_iff I hGood χ hχ).mpr
    ((primary_cube_iff_valuations b hb).mp hCube)
  have hU := (isUnit_reduced_iff_coprime b a).mpr ha
  rw [← hχ, he]
  exact MulChar.one_apply hU

private theorem J_of_decomposition (u : Integerˣ) (k : ℕ) {c D : Integer}
    (hc : IsPrimary c) (hp : KubSpec.Primitive (ZCuspScaleSpec.row u k c D)) :
    KubSpec.J (ZCuspScaleSpec.row u k c D) = cubicSymbol (elementIdeal c (primary_ne_zero hc)) D := by
  let C := (u : Integer) * ramifiedInteger ^ k * c
  have hC : C ≠ 0 := mul_ne_zero (mul_ne_zero u.ne_zero (pow_ne_zero _ (by decide)))
    (primary_ne_zero hc)
  change IsCoprime C D at hp
  have he : KubSpec.primaryIdeal C = elementIdeal c (primary_ne_zero hc) :=
    Subtype.ext (primaryIdeal_of_decomposition u k hc)
  unfold KubSpec.J
  change (if C = 0 ∨ D = 0 then 1 else cubicSymbol (KubSpec.primaryIdeal C) D) = _
  rw [he]
  by_cases hD : D = 0
  · rw [ite_eq_left (Or.inr hD)]
    have hunit : IsUnit C := isCoprime_zero_right.mp (hD ▸ hp)
    have hunitc : IsUnit c := isUnit_of_dvd_unit (dvd_mul_left c _) hunit
    exact (Symbols.symbol_unit_denominator 3 _ 1 D (Ideal.span_singleton_eq_top.mpr hunitc)).symm
  · rw [ite_eq_right (not_or_intro hC hD)]

private theorem ramified_isCoprime (b : Integer) (hb : IsPrimary b) :
    IsCoprime ramifiedInteger b := by
  have hp : Prime ramifiedInteger :=
    (Ideal.span_singleton_prime (by decide)).mp ramifiedPrimeIdeal.property
  exact (hp.irreducible.isCoprime_or_dvd b).resolve_right (primary_not_ramified hb)

private theorem isCoprime_lambda_congr {D D' : Integer}
    (hr : KubSpec.reduce D = KubSpec.reduce D') :
    IsCoprime ramifiedInteger D ↔ IsCoprime ramifiedInteger D' := by
  have hp : Prime ramifiedInteger :=
    (Ideal.span_singleton_prime (by decide)).mp ramifiedPrimeIdeal.property
  have he (D : Integer) : IsCoprime ramifiedInteger D ↔ ¬ ramifiedInteger ∣ D :=
    ⟨fun h h' => hp.not_isUnit (h.isUnit_of_dvd h'),
      fun h => (hp.irreducible.isCoprime_or_dvd D).resolve_right h⟩
  have hl : ramifiedInteger ∣ KubSpec.level := dvd_pow_self _ (by decide)
  have hEq := reduceAt_eq_of_dvd hl hr
  rw [he, he, ← Ideal.mem_span_singleton, ← Ideal.mem_span_singleton,
    ← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem]
  exact not_congr (Iff.of_eq (congrArg (· = 0) hEq))

private theorem primitive_primary_row_iff (u : Integerˣ) (k : ℕ) (b D : Integer) :
    KubSpec.Primitive (ZCuspScaleSpec.row u k b D) ↔
      KubSpec.Primitive (ZCuspScaleSpec.row u k 1 D) ∧ IsCoprime b D := by
  change IsCoprime ((u : Integer) * ramifiedInteger ^ k * b) D ↔
    IsCoprime ((u : Integer) * ramifiedInteger ^ k * 1) D ∧ _
  rw [mul_one, IsCoprime.mul_left_iff]

private theorem primitive_unit_part_congr (u : Integerˣ) (k : ℕ) {D D' : Integer}
    (hr : KubSpec.reduce D = KubSpec.reduce D') :
    KubSpec.Primitive (ZCuspScaleSpec.row u k 1 D) ↔
      KubSpec.Primitive (ZCuspScaleSpec.row u k 1 D') := by
  cases k with
  | zero =>
      change IsCoprime ((u : Integer) * ramifiedInteger ^ 0 * 1) D ↔
        IsCoprime ((u : Integer) * ramifiedInteger ^ 0 * 1) D'
      simp only [pow_zero, mul_one]
      exact iff_of_true ⟨(↑(u⁻¹) : Integer), 0, by simp⟩ ⟨(↑(u⁻¹) : Integer), 0, by simp⟩
  | succ k =>
      rw [primitive_ramified_row _ (Nat.succ_pos k), primitive_ramified_row _ (Nat.succ_pos k)]
      exact isCoprime_lambda_congr hr

private def ramifiedValueAt (ν : Character) (g : KubSpec.Group) (u : Integerˣ) (k : ℕ)
    (b : Integer) (d : KubSpec.Residue) : ℂ :=
  if h : ∃ D, KubSpec.reduce D = d ∧ KubSpec.Primitive (ZCuspScaleSpec.row u k b D) then
    ZCuspScaleSpec.cuspFactor g (cuspCharacter ν) (ZCuspScaleSpec.row u k b (Classical.choose h))
  else 0

private theorem ramifiedValueAt_cube (hexp : ZSeriesSpec.exponentStatement)
    (hscale : ZCuspScaleSpec.scalingStatement) (hlift : ZCuspScaleSpec.scaledLiftStatement)
    (ν : Character) (g : KubSpec.Group) (u : Integerˣ) (k : ℕ) (b : Integer)
    (hb : IsPrimary b) (hcube : ∃ c, IsPrimary c ∧ b = c ^ 3) (d : KubSpec.Residue) :
    ramifiedValueAt ν g u k b d = ramifiedValue ν g u k d := by
  have hb1 : KubSpec.reduce b = 1 := by
    obtain ⟨c, hc, he⟩ := hcube
    rw [he, primary_cube_reduces_one hexp hc]
  have hPrimary : IsPrimary (1 : Integer) := ZCuspScaleSpec.primaryElements.one_mem
  have hEquiv :
      (∃ D, KubSpec.reduce D = d ∧ KubSpec.Primitive (ZCuspScaleSpec.row u k b D)) ↔
        (∃ D, KubSpec.reduce D = d ∧ KubSpec.Primitive (ZCuspScaleSpec.row u k 1 D)) := by
    constructor
    · rintro ⟨D, hD, hprim⟩
      exact ⟨D, hD, ((primitive_primary_row_iff u k b D).mp hprim).1⟩
    · rintro ⟨D, hD, hprim⟩
      obtain ⟨D', hD', hprim'⟩ := hlift u k 1 D b hPrimary hb hprim
      exact ⟨D', by simpa [map_mul, hb1, hD] using hD', by simpa using hprim'⟩
  unfold ramifiedValue ramifiedValueAt
  split
  · rename_i h
    rw [dite_eq_left (hEquiv.mp h)]
    let D := Classical.choose (hEquiv.mp h)
    let D' := Classical.choose h
    have hD := Classical.choose_spec (hEquiv.mp h)
    have hD' := Classical.choose_spec h
    have h := hscale g (cuspCharacter ν) u k 1 D b hb b D' hPrimary hb hD.2 hD'.2
      (by simp) (by rw [map_mul, hb1, one_mul]; exact hD'.1.trans hD.1.symm)
    have hchar : ZCuspScaleSpec.primaryResidue b hb = 1 := Subtype.ext hb1
    have hunit : IsCoprime b ((u : Integer) * ramifiedInteger ^ k) := by
      have hh : IsCoprime (ramifiedInteger ^ k) b := (ramified_isCoprime b hb).pow_left
      exact ((isCoprime_mul_unit_left_left u.isUnit _ _).mpr hh).symm
    have hs : cubicSymbol (KubSpec.primaryIdeal b) ((u : Integer) * ramifiedInteger ^ k) = 1 := by
      have hI : KubSpec.primaryIdeal b = elementIdeal b (primary_ne_zero hb) := Subtype.ext
        (by change _ = principal b; simpa using primaryIdeal_of_decomposition (1 : Integerˣ) 0 hb)
      rw [hI]
      exact cubicSymbol_primary_unit b hb _ hunit hcube
    simpa [hchar, hs] using h
  · rename_i hn
    rw [dite_eq_right (mt hEquiv.mpr hn)]

private theorem primary_symbol_zero_of_not_coprime (b D : Integer) (hb : IsPrimary b)
    (hD : ¬ IsCoprime b D) : cubicSymbol (elementIdeal b (primary_ne_zero hb)) D = 0 := by
  let I := elementIdeal b (primary_ne_zero hb)
  have hGood (P : NonzeroIdeal) (hp : P.val.IsPrime) (hle : I.val ≤ P.val) :
      (3 : Integer) ∉ P.val := by
    intro h3
    have he := Eis.ramified_prime.2.2.2.2.2 _ hp h3
    have hm := hle (Ideal.mem_span_singleton_self b)
    rw [he] at hm
    exact primary_not_ramified hb (Ideal.mem_span_singleton.mp hm)
  exact (Symbols.symbol_nonunit 3 I 1 D (Or.inr (Or.inl rfl)) hGood).mpr
    (mt (isUnit_reduced_iff_coprime b D).mp hD)

private theorem base_residue_term (hlocal : ZCuspScaleSpec.residueStatement)
    (ν : Character) (g : KubSpec.Group) (u : Integerˣ) (k : ℕ) (b D : Integer)
    (hb : IsPrimary b) :
    (if KubSpec.Primitive (ZCuspScaleSpec.row u k b D) then
      KubSpec.J (ZCuspScaleSpec.row u k b D) *
        ZCuspScaleSpec.cuspFactor g (cuspCharacter ν) (ZCuspScaleSpec.row u k b D)
      else 0) =
      ramifiedValueAt ν g u k b (KubSpec.reduce D) *
        cubicSymbol (elementIdeal b (primary_ne_zero hb)) D := by
  by_cases hprim : KubSpec.Primitive (ZCuspScaleSpec.row u k b D)
  · have hLift : ∃ D' : Integer, KubSpec.reduce D' = KubSpec.reduce D ∧
        KubSpec.Primitive (ZCuspScaleSpec.row u k b D') := ⟨D, rfl, hprim⟩
    rw [ite_eq_left hprim, ramifiedValueAt, dite_eq_left hLift, J_of_decomposition u k hb hprim]
    have h := Classical.choose_spec hLift
    rw [hlocal g (cuspCharacter ν) u k b (Classical.choose hLift) b D hb hb h.2 hprim rfl h.1]
    exact mul_comm _ _
  · rw [ite_eq_right hprim, ramifiedValueAt]
    split
    · rename_i h
      have hl := Classical.choose_spec h
      have hprim' := (primitive_primary_row_iff u k b (Classical.choose h)).mp hl.2
      have hpart := (primitive_unit_part_congr u k hl.1).mp hprim'.1
      have hnon : ¬ IsCoprime b D := fun hh =>
        hprim ((primitive_primary_row_iff u k b D).mpr ⟨hpart, hh⟩)
      rw [primary_symbol_zero_of_not_coprime b D hb hnon, mul_zero]
    · simp

private theorem primitive_unit_part_mul_primary (u : Integerˣ) (k : ℕ)
    {β : Integer} (hβ : IsPrimary β) (D : Integer) :
    KubSpec.Primitive (ZCuspScaleSpec.row u k 1 (β * D)) ↔
      KubSpec.Primitive (ZCuspScaleSpec.row u k 1 D) := by
  change IsCoprime ((u : Integer) * ramifiedInteger ^ k * 1) (β * D) ↔
    IsCoprime ((u : Integer) * ramifiedInteger ^ k * 1) D
  rw [IsCoprime.mul_right_iff]
  have he : IsCoprime ((u : Integer) * ramifiedInteger ^ k * 1) β := by
    rw [mul_one, isCoprime_mul_unit_left_left u.isUnit]
    exact (ramified_isCoprime β hβ).pow_left
  rw [mul_one] at he ⊢
  simp [he]

private theorem ramifiedValueAt_scale (hscale : ZCuspScaleSpec.scalingStatement)
    (hlift : ZCuspScaleSpec.scaledLiftStatement)
    (ν : Character) (g : KubSpec.Group) (u : Integerˣ) (k : ℕ) (β : Integer)
    (hβ : IsPrimary β) (d : KubSpec.Residue) :
    ramifiedValueAt ν g u k β (KubSpec.reduce β * d) =
      ((cuspCharacter ν) (ZCuspScaleSpec.primaryResidue β hβ) : ℂ) *
        cubicSymbol (KubSpec.primaryIdeal β) ((u : Integer) * ramifiedInteger ^ k) *
          ramifiedValue ν g u k d := by
  have hOne : IsPrimary (1 : Integer) := ZCuspScaleSpec.primaryElements.one_mem
  have he :
      (∃ D, KubSpec.reduce D = KubSpec.reduce β * d ∧
        KubSpec.Primitive (ZCuspScaleSpec.row u k β D)) ↔
      (∃ D, KubSpec.reduce D = d ∧
        KubSpec.Primitive (ZCuspScaleSpec.row u k 1 D)) := by
    constructor
    · rintro ⟨D, hD, hprim⟩
      obtain ⟨D', hD'⟩ := Ideal.Quotient.mk_surjective d
      change KubSpec.reduce D' = d at hD'
      have hred : KubSpec.reduce (β * D') = KubSpec.reduce D := by rw [map_mul, hD', hD]
      have hp := ((primitive_primary_row_iff u k β D).mp hprim).1
      have hp' := (primitive_unit_part_congr u k hred).mpr hp
      exact ⟨D', hD', (primitive_unit_part_mul_primary u k hβ D').mp hp'⟩
    · rintro ⟨D, hD, hp⟩
      obtain ⟨D', hD', hp'⟩ := hlift u k 1 D β hOne hβ hp
      refine ⟨D', ?_, by simpa using hp'⟩
      rw [hD', map_mul, hD]
  unfold ramifiedValueAt ramifiedValue
  split
  · rename_i h
    rw [dite_eq_left (he.mp h)]
    have hD := Classical.choose_spec (he.mp h)
    have hD' := Classical.choose_spec h
    exact hscale g (cuspCharacter ν) u k 1 _ β hβ β _ hOne hβ hD.2 hD'.2
      (by simp) (by rw [map_mul, hD.1]; exact hD'.1)
  · rename_i h
    rw [dite_eq_right (mt he.mpr h), mul_zero]

private theorem ramifiedMean_scale (hscale : ZCuspScaleSpec.scalingStatement)
    (hlift : ZCuspScaleSpec.scaledLiftStatement)
    (ν : Character) (g : KubSpec.Group) (u : Integerˣ) (k : ℕ) (β : Integer) (hβ : IsPrimary β) :
    residueMean KubSpec.level (ramifiedValueAt ν g u k β) =
      ((cuspCharacter ν) (ZCuspScaleSpec.primaryResidue β hβ) : ℂ) *
        cubicSymbol (KubSpec.primaryIdeal β) ((u : Integer) * ramifiedInteger ^ k) *
          residueMean KubSpec.level (ramifiedValue ν g u k) := by
  let := finite_level
  let := Fintype.ofFinite KubSpec.Residue
  have hCop : IsCoprime KubSpec.level β := (ramified_isCoprime β hβ).pow_left
  obtain ⟨v, hv⟩ := (isUnit_reduced_iff_coprime KubSpec.level β).mpr hCop
  change (v : KubSpec.Residue) = KubSpec.reduce β at hv
  unfold residueMean
  rw [tsum_fintype, tsum_fintype, ← v.mulLeft_bijective.sum_comp (ramifiedValueAt ν g u k β)]
  simp only [hv, ramifiedValueAt_scale hscale hlift ν g u k β hβ,
    ← Finset.mul_sum, mul_div_assoc]

theorem elementNorm_mul (a b : Integer) :
    elementNorm (a * b) = elementNorm a * elementNorm b := by
  simp [elementNorm, normSquared, map_mul, mul_pow]

theorem elementNorm_pow (a : Integer) (k : ℕ) :
    elementNorm (a ^ k) = elementNorm a ^ k := by
  induction k with
  | zero => simp [elementNorm, normSquared]
  | succ k ih => simp only [pow_succ, elementNorm_mul, ih]

private theorem base_local_coefficient (hexp : ZSeriesSpec.exponentStatement)
    (hlocal : ZCuspScaleSpec.residueStatement) (hscale : ZCuspScaleSpec.scalingStatement)
    (hlift : ZCuspScaleSpec.scaledLiftStatement)
    (ν : Character) (g : KubSpec.Group) (u : Integerˣ) (k : ℕ) (b : Integer)
    (hb : IsPrimary b) :
    unfoldedCoefficient ν .base g ((u : Integer) * ramifiedInteger ^ k * b) =
      ramifiedCoefficient ν g u k * cubeCoefficient b := by
  let C := (u : Integer) * ramifiedInteger ^ k * b
  let R := KubSpec.level
  let L := R * ramifiedInteger ^ k
  have hR : R ≠ 0 := by decide
  have hLam : ramifiedInteger ^ k ≠ 0 := pow_ne_zero _ (by decide)
  have hL : L ≠ 0 := mul_ne_zero hR hLam
  have hb₀ := primary_ne_zero hb
  have hCop : IsCoprime L b :=
    ((ramified_isCoprime b hb).pow_left (m := 4)).mul_left ((ramified_isCoprime b hb).pow_left)
  have hIdeal : principal (C * R) = principal (L * b) := by
    have hC : C * R = (u : Integer) * (L * b) := by dsimp [C, L]; ring
    change Ideal.span {C * R} = Ideal.span {L * b}
    rw [hC, ← Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_eq_top.mpr u.isUnit,
      Ideal.top_mul]
  let E := (Ideal.quotEquivOfEq hIdeal).trans (quotientCrtEquiv L b hCop)
  have hE (D : Integer) :
      E (ZSeriesSpec.reduceAt (C * R) D) = (ZSeriesSpec.reduceAt L D, ZSeriesSpec.reduceAt b D) := by
    dsimp only [E]
    rw [RingEquiv.trans_apply]
    change quotientCrtEquiv L b hCop ((Ideal.quotEquivOfEq hIdeal)
      (Ideal.Quotient.mk (principal (C * R)) D)) = _
    rw [Ideal.quotEquivOfEq_mk]
    exact quotientCrtEquiv_reduce L b hCop D
  let F (d : Integer ⧸ principal L) := ramifiedValueAt ν g u k b
    (KubSpec.reduce (representative L d))
  let G (d : Integer ⧸ principal b) := cubicSymbol (elementIdeal b hb₀) (representative b d)
  have hsum :
      unfoldedCoefficient ν .base g C =
        ((∑' i, F i) * (∑' j, G j)) / (elementNorm R : ℂ) := by
    unfold unfoldedCoefficient
    change (∑' d : Integer ⧸ principal (C * R), _) / _ = _
    congr 1
    rw [← E.toEquiv.symm.tsum_eq]
    let : Finite (Integer ⧸ principal L) := Symbols.finite_residue (elementIdeal L hL)
    let : Finite (Integer ⧸ principal b) := Symbols.finite_residue (elementIdeal b hb₀)
    let := Fintype.ofFinite (Integer ⧸ principal L)
    let := Fintype.ofFinite (Integer ⧸ principal b)
    rw [tsum_fintype, tsum_fintype, tsum_fintype, Fintype.sum_prod_type, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    let D := representative (C * R) (E.symm (x,z))
    have hD := hE D
    rw [residue_reduce_representative (C * R) (E.symm (x,z)), E.apply_symm_apply] at hD
    have hDx := (congrArg Prod.fst hD).symm
    have hDz := (congrArg Prod.snd hD).symm
    have hF : KubSpec.reduce D = KubSpec.reduce (representative L x) :=
      reduceAt_eq_of_dvd (dvd_mul_right R (ramifiedInteger ^ k))
        (hDx.trans (residue_reduce_representative L x).symm)
    have hG : cubicSymbol (elementIdeal b hb₀) D = G z :=
      Symbols.symbol_mk_eq 3 _ 1 D _ (hDz.trans (residue_reduce_representative b z).symm)
    change (if KubSpec.Primitive (ZCuspScaleSpec.row u k b D) then
      KubSpec.J (ZCuspScaleSpec.row u k b D) *
        ZCuspScaleSpec.cuspFactor g (cuspCharacter ν) (ZCuspScaleSpec.row u k b D) * 1
      else 0) = F x * G z
    simpa only [mul_one, hF, hG] using base_residue_term hlocal ν g u k b D hb
  have heG : (∑' j, G j) = cubeCoefficient b :=
    primary_cubic_residue_sum b hb _ (residue_reduce_representative b)
  change unfoldedCoefficient ν .base g C = _
  rw [hsum, heG]
  by_cases hCube : ∃ c, IsPrimary c ∧ b = c ^ 3
  · have hFsum : (∑' i, F i) = (3 : ℂ) ^ k *
        (∑' d, ramifiedValue ν g u k d) := by
      simp_rw [F, ramifiedValueAt_cube hexp hscale hlift ν g u k b hb hCube]
      rw [show L = R * ramifiedInteger ^ k from rfl]
      change (∑' d : Integer ⧸ principal (R * ramifiedInteger ^ k),
        ramifiedValue ν g u k (ZSeriesSpec.reduceAt R (representative (R * ramifiedInteger ^ k) d))) = _
      rw [sum_pullback_reduce R (ramifiedInteger ^ k) hR hLam (ramifiedValue ν g u k),
        elementNorm_pow, show elementNorm ramifiedInteger = 3 from Eis.ramified_prime.2.2.2.1,
        Complex.ofReal_pow, Complex.ofReal_ofNat]
    rw [hFsum]
    have hCard : (elementNorm R : ℂ) = (Nat.card (Integer ⧸ principal R) : ℂ) := by
      rw [elementNorm, ← Eis.norm_index R hR, Complex.ofReal_natCast]
    rw [hCard]
    unfold ramifiedCoefficient residueMean
    ring
  · simp [cubeCoefficient, hCube]

private theorem primaryIdeal_eq_elementIdeal (c : Integer) (hc : IsPrimary c) :
    KubSpec.primaryIdeal c = elementIdeal c (primary_ne_zero hc) := by
  apply Subtype.ext
  change _ = principal c
  simpa using primaryIdeal_of_decomposition (1 : Integerˣ) 0 hc

private theorem symbol_primary_mul (a b : Integer) (ha : IsPrimary a) (hb : IsPrimary b)
    (D : Integer) :
    cubicSymbol (elementIdeal (a * b) (mul_ne_zero (primary_ne_zero ha) (primary_ne_zero hb))) D =
      cubicSymbol (elementIdeal a (primary_ne_zero ha)) D *
        cubicSymbol (elementIdeal b (primary_ne_zero hb)) D :=
  Symbols.symbol_mul_denominator 3 1 _ _ _ D (Ideal.span_singleton_mul_span_singleton a b).symm

private theorem symbol_at_prime_pow (π : PrimaryPrime) (l : ℕ) (D : Integer) :
    cubicSymbol (elementIdeal (π.val ^ l) (pow_ne_zero _ π.property.2.ne_zero)) D =
      cubicSymbol (primeIdeal π) D ^ l := by
  have hp := (auxiliaryPrimeIdeal π).property
  have h := Symbols.symbol_prime_power 3 1 (primeIdeal π) (primeIdeal π) 1 D hp
    (pow_one _).symm
  change cubicSymbol (primeIdeal π) D = _ at h
  rw [pow_one] at h
  rw [h]
  exact Symbols.symbol_prime_power 3 1 (primeIdeal π) _ l D hp
    (Ideal.span_singleton_pow π.val l).symm

private theorem symbol_at_prime_congr (π : PrimaryPrime) {D E : Integer}
    (h : reduceAt π.val D = reduceAt π.val E) :
    cubicSymbol (primeIdeal π) D = cubicSymbol (primeIdeal π) E :=
  Symbols.symbol_mk_eq 3 _ 1 _ _ h

private theorem symbol_at_prime_mul (π : PrimaryPrime) (D E : Integer) :
    cubicSymbol (primeIdeal π) (D * E) =
      cubicSymbol (primeIdeal π) D * cubicSymbol (primeIdeal π) E := by
  obtain ⟨χ, _, hχ⟩ := prime_character π
  simp only [hχ, map_mul]

private theorem symbol_at_prime_cube (π : PrimaryPrime) (b : Integer)
    (hπ : ¬ π.val ∣ b) (hcube : ∃ a : Integer, IsPrimary a ∧ b = a ^ 3) :
    cubicSymbol (primeIdeal π) b = 1 := by
  obtain ⟨χ, hχord, hχ⟩ := prime_character π
  obtain ⟨a, _, rfl⟩ := hcube
  have ha : ¬ π.val ∣ a := fun hd => hπ (hd.trans (dvd_pow_self _ (by decide)))
  have hCop : IsCoprime π.val a := (π.property.2.irreducible.isCoprime_or_dvd a).resolve_right ha
  have hu := (isUnit_reduced_iff_coprime π.val a).mpr hCop
  rw [hχ, map_pow, map_pow, ← χ.pow_apply' (by decide : (3 : ℕ) ≠ 0)]
  rw [show χ ^ 3 = 1 from hχord ▸ pow_orderOf_eq_one χ, MulChar.one_apply hu]

private theorem extra_congr (ν : Character) (π : PrimaryPrime) (f : Family)
    (hf : f = .u π ∨ f = .v π) (v w : KubSpec.Row)
    (h : ∀ j, reduceAt π.val (v j) = reduceAt π.val (w j)) :
    extra ν f v = extra ν f w := by
  rcases hf with rfl | rfl
  · exact symbol_at_prime_congr π (h 0)
  · simp only [extra, reduce_dvd_iff, h 0, symbol_at_prime_congr π (h 1)]

private theorem extra_scale_cube (ν : Character) (π : PrimaryPrime) (f : Family)
    (hf : f = .u π ∨ f = .v π) (b : Integer) (v : KubSpec.Row)
    (hπ : ¬ π.val ∣ b) (hχ : cubicSymbol (primeIdeal π) b = 1) :
    extra ν f (fun j => b * v j) = extra ν f v := by
  rcases hf with rfl | rfl
  · simp [extra, symbol_at_prime_mul, hχ]
  · have hd : π.val ∣ b * v 0 ↔ π.val ∣ v 0 :=
      ⟨fun hp => (π.property.2.dvd_mul.mp hp).resolve_left hπ, fun hp => dvd_mul_of_dvd_right hp _⟩
    simp [extra, hd, symbol_at_prime_mul, hχ]

private def primeValueAt (ν : Character) (π : PrimaryPrime) (f : Family)
    (g : KubSpec.Group) (u : Integerˣ) (k l : ℕ) (b D : Integer) : ℂ :=
  let w := KubSpec.rowMul (ZCuspScaleSpec.row u k (π.val ^ l * b) D) g⁻¹
  if l = 0 then extra ν f w
  else if reduceAt π.val D = 0 then 0
  else cubicSymbol (primeIdeal π) D ^ l * extra ν f w

private theorem primeValueAt_congr (ν : Character) (π : PrimaryPrime) (f : Family)
    (hf : f = .u π ∨ f = .v π) (g : KubSpec.Group) (u : Integerˣ)
    (k l : ℕ) (b : Integer) {D E : Integer}
    (h : reduceAt π.val D = reduceAt π.val E) :
    primeValueAt ν π f g u k l b D = primeValueAt ν π f g u k l b E := by
  have hx : extra ν f (KubSpec.rowMul (ZCuspScaleSpec.row u k (π.val ^ l * b) D) g⁻¹) =
      extra ν f (KubSpec.rowMul (ZCuspScaleSpec.row u k (π.val ^ l * b) E) g⁻¹) := by
    apply extra_congr ν π f hf
    intro j
    simp only [reduce_rowMul, ZCuspScaleSpec.row, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, h]
  simp only [primeValueAt, hx, h, symbol_at_prime_congr π h]

private theorem primeValueAt_scale_cube (ν : Character) (π : PrimaryPrime) (f : Family)
    (hf : f = .u π ∨ f = .v π) (g : KubSpec.Group) (u : Integerˣ)
    (k l : ℕ) (b D : Integer) (hπ : ¬ π.val ∣ b)
    (hcube : ∃ a : Integer, IsPrimary a ∧ b = a ^ 3) :
    primeValueAt ν π f g u k l b (b * D) = primeValueAt ν π f g u k l 1 D := by
  have hχ := symbol_at_prime_cube π b hπ hcube
  have hrow :
      KubSpec.rowMul (ZCuspScaleSpec.row u k (π.val ^ l * b) (b * D)) g⁻¹ =
        fun j => b * KubSpec.rowMul (ZCuspScaleSpec.row u k (π.val ^ l * 1) D) g⁻¹ j := by
    funext j
    simp [KubSpec.rowMul, Matrix.vecMul, dotProduct, Fin.sum_univ_two, ZCuspScaleSpec.row]
    ring
  have hd : reduceAt π.val (b * D) = 0 ↔ reduceAt π.val D = 0 := by
    rw [← reduce_dvd_iff, ← reduce_dvd_iff]
    exact ⟨fun hp => (π.property.2.dvd_mul.mp hp).resolve_left hπ, fun hp => dvd_mul_of_dvd_right hp _⟩
  simp only [primeValueAt, hrow, extra_scale_cube ν π f hf b _ hπ hχ, hd,
    symbol_at_prime_mul, hχ, one_mul]

private theorem coprime_prime_power_iff (π : PrimaryPrime) (l : ℕ) (D : Integer) :
    IsCoprime (π.val ^ l) D ↔ l = 0 ∨ reduceAt π.val D ≠ 0 := by
  cases l with
  | zero => simp [isCoprime_one_left]
  | succ l =>
      simp only [IsCoprime.pow_left_iff (Nat.succ_pos l), Nat.succ_ne_zero, false_or]
      exact ⟨fun h hd => π.property.2.not_isUnit (h.isUnit_of_dvd ((reduce_dvd_iff π D).mpr hd)),
        fun h => (π.property.2.irreducible.isCoprime_or_dvd D).resolve_right
          (fun hd => h ((reduce_dvd_iff π D).mp hd))⟩

private theorem aux_residue_term (ν : Character) (π : PrimaryPrime) (f : Family)
    (g : KubSpec.Group) (u : Integerˣ) (k l : ℕ) (b D : Integer) (hb : IsPrimary b) :
    (let v := ZCuspScaleSpec.row u k (π.val ^ l * b) D
     if KubSpec.Primitive v then KubSpec.J v * ZCuspScaleSpec.cuspFactor g (cuspCharacter ν) v *
       extra ν f (KubSpec.rowMul v g⁻¹) else 0) =
    ramifiedValueAt ν g u k (π.val ^ l * b) (KubSpec.reduce D) *
      primeValueAt ν π f g u k l b D *
        cubicSymbol (elementIdeal b (primary_ne_zero hb)) D := by
  let β := π.val ^ l * b
  let v := ZCuspScaleSpec.row u k β D
  let F := ZCuspScaleSpec.cuspFactor g (cuspCharacter ν) v
  let X := extra ν f (KubSpec.rowMul v g⁻¹)
  let A := ramifiedValueAt ν g u k β (KubSpec.reduce D)
  let B := cubicSymbol (elementIdeal b (primary_ne_zero hb)) D
  let T := cubicSymbol (primeIdeal π) D ^ l
  have hp : IsPrimary (π.val ^ l) := ZCuspScaleSpec.primaryElements.pow_mem π.property.1 l
  have hβ : IsPrimary β := ZCuspScaleSpec.primaryElements.mul_mem hp hb
  have he := base_residue_term ZCuspScale.factor_depends_on_residue ν g u k β D hβ
  have hs : cubicSymbol (elementIdeal β (primary_ne_zero hβ)) D = T * B :=
    (symbol_primary_mul _ _ hp hb D).trans (congrArg (· * B) (symbol_at_prime_pow π l D))
  change (if KubSpec.Primitive v then KubSpec.J v * F else 0) =
    A * cubicSymbol (elementIdeal β (primary_ne_zero hβ)) D at he
  rw [hs] at he
  change (if KubSpec.Primitive v then KubSpec.J v * F * X else 0) =
    A * (if l = 0 then X else if reduceAt π.val D = 0 then 0 else T * X) * B
  by_cases hl : l = 0
  · rw [ite_eq_left hl]
    have ht : T = 1 := by simp [T, hl]
    rw [ht, one_mul] at he
    rw [show A * X * B = (A * B) * X by ring, ← he]
    split <;> simp
  · rw [ite_eq_right hl]
    by_cases hd : reduceAt π.val D = 0
    · rw [ite_eq_left hd]
      have hn : ¬ KubSpec.Primitive v := by
        intro hv
        have h := (((primitive_primary_row_iff u k β D).mp hv).2).of_mul_left_left
        exact ((coprime_prime_power_iff π l D).mp h).elim hl (fun h' => h' hd)
      simp [hn]
    · rw [ite_eq_right hd, show A * (T * X) * B = (A * (T * B)) * X by ring, ← he]
      split <;> simp

set_option maxHeartbeats 650000 in
private theorem sum_three_residue_factors (m a p b : Integer)
    (hm : principal m = principal ((a * p) * b))
    (ha : a ≠ 0) (hp : p ≠ 0) (hb : b ≠ 0)
    (hap : IsCoprime a p) (hab : IsCoprime a b) (hpb : IsCoprime p b)
    (F : (Integer ⧸ principal a) → ℂ) (G : (Integer ⧸ principal p) → ℂ)
    (H : (Integer ⧸ principal b) → ℂ) :
    (∑' d : Integer ⧸ principal m,
      let D := representative m d
      F (reduceAt a D) * G (reduceAt p D) * H (reduceAt b D)) =
      (∑' x, F x) * (∑' y, G y) * (∑' z, H z) := by
  let E₁ := (Ideal.quotEquivOfEq hm).trans (quotientCrtEquiv (a * p) b (hab.mul_left hpb))
  let E₂ := quotientCrtEquiv a p hap
  let E := E₁.toEquiv.trans (Equiv.prodCongr E₂.toEquiv (Equiv.refl _))
  have he (D : Integer) :
      E (reduceAt m D) = ((reduceAt a D, reduceAt p D), reduceAt b D) := by
    have he₁ : E₁ (reduceAt m D) = (reduceAt (a * p) D, reduceAt b D) := by
      dsimp only [E₁]
      rw [RingEquiv.trans_apply]
      change quotientCrtEquiv (a * p) b (hab.mul_left hpb) ((Ideal.quotEquivOfEq hm)
        (Ideal.Quotient.mk (principal m) D)) = _
      rw [Ideal.quotEquivOfEq_mk]
      exact quotientCrtEquiv_reduce (a * p) b _ D
    change (E₂ (E₁ (reduceAt m D)).1, (E₁ (reduceAt m D)).2) = _
    rw [he₁]
    exact congrArg (·, reduceAt b D) (quotientCrtEquiv_reduce a p hap D)
  rw [← E.symm.tsum_eq]
  have hr (v : ((Integer ⧸ principal a) × (Integer ⧸ principal p)) × (Integer ⧸ principal b)) :
      ((reduceAt a (representative m (E.symm v)), reduceAt p (representative m (E.symm v))),
        reduceAt b (representative m (E.symm v))) = v := by
    rw [← he, residue_reduce_representative, E.apply_symm_apply]
  have hterm (v : ((Integer ⧸ principal a) × (Integer ⧸ principal p)) × (Integer ⧸ principal b)) :
      (let D := representative m (E.symm v)
       F (reduceAt a D) * G (reduceAt p D) * H (reduceAt b D)) =
      F v.1.1 * G v.1.2 * H v.2 :=
    congrArg (fun xyz => F xyz.1.1 * G xyz.1.2 * H xyz.2) (hr v)
  rw [tsum_congr hterm]
  let : Finite (Integer ⧸ principal a) := Symbols.finite_residue (elementIdeal a ha)
  let : Finite (Integer ⧸ principal p) := Symbols.finite_residue (elementIdeal p hp)
  let : Finite (Integer ⧸ principal b) := Symbols.finite_residue (elementIdeal b hb)
  let FG (xy : (Integer ⧸ principal a) × (Integer ⧸ principal p)) := F xy.1 * G xy.2
  have hFG : (∑' x, F x) * (∑' y, G y) = ∑' xy, FG xy :=
    Summable.tsum_mul_tsum Summable.of_finite Summable.of_finite Summable.of_finite
  rw [hFG]
  exact (Summable.tsum_mul_tsum (f := FG) (g := H)
    Summable.of_finite Summable.of_finite Summable.of_finite).symm

private theorem prime_sum_cube (ν : Character) (π : PrimaryPrime) (f : Family)
    (hf : f = .u π ∨ f = .v π) (g : KubSpec.Group) (u : Integerˣ)
    (k l : ℕ) (b : Integer) (hπ : ¬ π.val ∣ b)
    (hcube : ∃ a : Integer, IsPrimary a ∧ b = a ^ 3) :
    (∑' d : Integer ⧸ principal (π.val * π.val ^ l),
      primeValueAt ν π f g u k l b (representative _ d)) =
      (elementNorm π.val : ℂ) * primeCoefficient ν π f g u k l := by
  let F (d : Integer ⧸ principal π.val) := primeValueAt ν π f g u k l b (representative π.val d)
  calc
    _ = (∑' d : Integer ⧸ principal (π.val * π.val ^ l), F (reduceAt π.val (representative _ d))) :=
      tsum_congr fun d =>
        primeValueAt_congr ν π f hf g u k l b (residue_reduce_representative _ _).symm
    _ = (elementNorm (π.val ^ l) : ℂ) * ∑' d, F d :=
      sum_pullback_reduce π.val _ π.property.2.ne_zero (pow_ne_zero _ π.property.2.ne_zero) F
    _ = _ := by
      have hc : IsCoprime π.val b :=
        (π.property.2.irreducible.isCoprime_or_dvd b).resolve_right hπ
      obtain ⟨v, hv⟩ := (isUnit_reduced_iff_coprime π.val b).mpr hc
      let : Finite (Integer ⧸ principal π.val) := Symbols.finite_residue (primeIdeal π)
      let := Fintype.ofFinite (Integer ⧸ principal π.val)
      have hperm (d : Integer ⧸ principal π.val) :
          F ((v : Integer ⧸ principal π.val) * d) =
            primeValueAt ν π f g u k l 1 (representative π.val d) := by
        refine (primeValueAt_congr ν π f hf g u k l b ?_).trans
          (primeValueAt_scale_cube ν π f hf g u k l b _ hπ hcube)
        rw [residue_reduce_representative, map_mul, residue_reduce_representative, hv]
      have hsum : (∑' d, F d) =
          ∑' d : Integer ⧸ principal π.val, primeValueAt ν π f g u k l 1 (representative π.val d) := by
        rw [tsum_fintype, tsum_fintype, ← v.mulLeft_bijective.sum_comp F]
        simp only [hperm]
      rw [hsum, elementNorm_pow, Complex.ofReal_pow]
      have hN : elementNorm π.val = primeNorm π := (Eis.norm_index π.val π.property.2.ne_zero).symm
      rw [hN, primeCoefficient, residueMean]
      simp only [primeValueAt, mul_one, residue_reduce_representative]
      change _ = (primeNorm π : ℂ) * ((primeNorm π : ℂ) ^ l * (_ / (idealNorm (primeIdeal π) : ℂ)))
      have hn : (idealNorm (primeIdeal π) : ℂ) ≠ 0 := by
        exact_mod_cast (Nat.card_pos (α := Integer ⧸ principal π.val)).ne'
      unfold primeNorm
      rw [Complex.ofReal_natCast]
      field_simp

private theorem ramified_sum_aux_cube (ν : Character) (π : PrimaryPrime)
    (g : KubSpec.Group) (u : Integerˣ) (k l : ℕ) (b : Integer) (hb : IsPrimary b)
    (hcube : ∃ a : Integer, IsPrimary a ∧ b = a ^ 3) :
    (∑' d : Integer ⧸ principal (KubSpec.level * ramifiedInteger ^ k),
      ramifiedValueAt ν g u k (π.val ^ l * b) (KubSpec.reduce (representative _ d))) =
      (elementNorm KubSpec.level : ℂ) * ramifiedCoefficient ν g u k *
        primeMultiplier ν π u k ^ l := by
  let R := KubSpec.level
  let β := π.val ^ l * b
  let U := (u : Integer) * ramifiedInteger ^ k
  have hpow : IsPrimary (π.val ^ l) := ZCuspScaleSpec.primaryElements.pow_mem π.property.1 l
  have hβ : IsPrimary β := ZCuspScaleSpec.primaryElements.mul_mem hpow hb
  have hR : R ≠ 0 := by decide
  have hb1 : KubSpec.reduce b = 1 := by
    obtain ⟨a, ha, rfl⟩ := hcube
    exact primary_cube_reduces_one ZSeries.primary_residue_exponent ha
  have hclass : toSeriesResidues (ZCuspScaleSpec.primaryResidue β hβ) =
      ZSeriesSpec.primaryClass π.val π.property.1 ^ l := by
    apply Subtype.ext
    change KubSpec.reduce (π.val ^ l * b) = KubSpec.reduce π.val ^ l
    rw [map_mul, map_pow, hb1, mul_one]
  have hchar : ((cuspCharacter ν) (ZCuspScaleSpec.primaryResidue β hβ) : ℂ) =
      characterValue ν π.val ^ l := by
    rw [ZSeriesSpec.characterValue, dite_eq_left π.property.1]
    change ((ν (toSeriesResidues (ZCuspScaleSpec.primaryResidue β hβ))) : ℂ) = _
    rw [hclass, map_pow, Units.val_pow_eq_pow_val]
  have hCop : IsCoprime b U := by
    change IsCoprime b ((u : Integer) * ramifiedInteger ^ k)
    exact ((isCoprime_mul_unit_left_left u.isUnit _ _).mpr ((ramified_isCoprime b hb).pow_left)).symm
  have hsym : cubicSymbol (KubSpec.primaryIdeal β) U = cubicSymbol (primeIdeal π) U ^ l := by
    rw [primaryIdeal_eq_elementIdeal β hβ, symbol_primary_mul _ _ hpow hb,
      symbol_at_prime_pow, cubicSymbol_primary_unit b hb U hCop hcube, mul_one]
  have hn : (elementNorm R : ℂ) = (Nat.card (Integer ⧸ principal R) : ℂ) := by
    rw [elementNorm, ← Eis.norm_index R hR, Complex.ofReal_natCast]
  change (∑' d : Integer ⧸ principal (R * ramifiedInteger ^ k),
      ramifiedValueAt ν g u k β (reduceAt R (representative _ d))) = _
  rw [sum_pullback_reduce R _ hR (pow_ne_zero _ (by decide))
    (ramifiedValueAt ν g u k β)]
  have hmean := ramifiedMean_scale ZCuspScale.factor_scaling ZCuspScale.scaled_lift ν g u k β hβ
  rw [hchar, hsym, ← mul_pow] at hmean
  change residueMean R (ramifiedValueAt ν g u k β) =
    primeMultiplier ν π u k ^ l * residueMean R (ramifiedValue ν g u k) at hmean
  have hcard : (Nat.card (Integer ⧸ principal R) : ℂ) ≠ 0 := by
    let := finite_level
    exact_mod_cast (Nat.card_pos (α := KubSpec.Residue)).ne'
  have hsum := congrArg (fun z : ℂ => z * (Nat.card (Integer ⧸ principal R) : ℂ)) hmean
  simp only [residueMean, div_mul_cancel₀ _ hcard, mul_assoc] at hsum
  rw [hsum, elementNorm_pow, show elementNorm ramifiedInteger = 3 from Eis.ramified_prime.2.2.2.1,
    Complex.ofReal_pow, Complex.ofReal_ofNat, hn]
  change _ = (Nat.card (Integer ⧸ principal R) : ℂ) *
    ((3 : ℂ) ^ k * ((∑' d : Integer ⧸ principal R, ramifiedValue ν g u k d) /
      (Nat.card (Integer ⧸ principal R) : ℂ))) * primeMultiplier ν π u k ^ l
  field_simp [hcard]

set_option maxHeartbeats 1200000 in
private theorem auxiliary_local_coefficient (ν : Character) (g : KubSpec.Group)
    (u : Integerˣ) (k : ℕ) (b : Integer) (hb : IsPrimary b)
    (π : PrimaryPrime) (l : ℕ) (hπ : ¬ π.val ∣ b) (f : Family)
    (hf : f = .u π ∨ f = .v π) :
    unfoldedCoefficient ν f g ((u : Integer) * ramifiedInteger ^ k * (π.val ^ l * b)) =
      ramifiedCoefficient ν g u k * primeMultiplier ν π u k ^ l *
        primeCoefficient ν π f g u k l * cubeCoefficient b := by
  let C := (u : Integer) * ramifiedInteger ^ k * (π.val ^ l * b)
  let R := KubSpec.level
  let L := R * ramifiedInteger ^ k
  let M := π.val * π.val ^ l
  have hmod : modulus f = R * π.val := by rcases hf with rfl | rfl <;> rfl
  have hR : R ≠ 0 := by decide
  have hL : L ≠ 0 := mul_ne_zero hR (pow_ne_zero _ (by decide))
  have hM : M ≠ 0 := mul_ne_zero π.property.2.ne_zero (pow_ne_zero _ π.property.2.ne_zero)
  have hpR (a : Integer) (ha : IsPrimary a) : IsCoprime L a :=
    ((ramified_isCoprime a ha).pow_left (m := 4)).mul_left ((ramified_isCoprime a ha).pow_left)
  have hLM : IsCoprime L M :=
    (hpR π.val π.property.1).mul_right (hpR π.val π.property.1).pow_right
  have hπb : IsCoprime π.val b :=
    (π.property.2.irreducible.isCoprime_or_dvd b).resolve_right hπ
  have hMb : IsCoprime M b := hπb.mul_left hπb.pow_left
  have hIdeal : principal (C * modulus f) = principal ((L * M) * b) := by
    have he : C * modulus f = (u : Integer) * ((L * M) * b) := by
      rw [hmod]
      dsimp [C, L, M]
      ring
    change Ideal.span {C * modulus f} = Ideal.span {(L * M) * b}
    rw [he, ← Ideal.span_singleton_mul_span_singleton,
      Ideal.span_singleton_eq_top.mpr u.isUnit, Ideal.top_mul]
  let F (d : Integer ⧸ principal L) :=
    ramifiedValueAt ν g u k (π.val ^ l * b) (KubSpec.reduce (representative L d))
  let G (d : Integer ⧸ principal M) := primeValueAt ν π f g u k l b (representative M d)
  let H (d : Integer ⧸ principal b) :=
    cubicSymbol (elementIdeal b (primary_ne_zero hb)) (representative b d)
  have hsum :
      unfoldedCoefficient ν f g C =
        ((∑' i, F i) * (∑' j, G j) * (∑' z, H z)) / (elementNorm (modulus f) : ℂ) := by
    unfold unfoldedCoefficient
    congr 1
    rw [← sum_three_residue_factors _ L M b hIdeal hL hM (primary_ne_zero hb)
      hLM (hpR b hb) hMb F G H]
    apply tsum_congr
    intro d
    let D := representative (C * modulus f) d
    have hF : KubSpec.reduce (representative L (reduceAt L D)) = KubSpec.reduce D :=
      reduceAt_eq_of_dvd (dvd_mul_right R (ramifiedInteger ^ k)) (residue_reduce_representative L _)
    have hG : primeValueAt ν π f g u k l b (representative M (reduceAt M D)) =
        primeValueAt ν π f g u k l b D :=
      primeValueAt_congr ν π f hf g u k l b <|
        reduceAt_eq_of_dvd (dvd_mul_right π.val (π.val ^ l)) (residue_reduce_representative M _)
    have hH : cubicSymbol (elementIdeal b (primary_ne_zero hb)) (representative b (reduceAt b D)) =
        cubicSymbol (elementIdeal b (primary_ne_zero hb)) D :=
      Symbols.symbol_mk_eq 3 _ 1 _ _ (residue_reduce_representative b _)
    change _ = F (reduceAt L D) * G (reduceAt M D) * H (reduceAt b D)
    dsimp only [F, G, H]
    rw [hF, hG, hH]
    exact aux_residue_term ν π f g u k l b D hb
  change unfoldedCoefficient ν f g C = _
  rw [hsum, show (∑' z, H z) = cubeCoefficient b from
    primary_cubic_residue_sum b hb _ (residue_reduce_representative b)]
  by_cases hc : ∃ a : Integer, IsPrimary a ∧ b = a ^ 3
  · rw [show (∑' d, F d) = _ from ramified_sum_aux_cube ν π g u k l b hb hc,
      show (∑' d, G d) = _ from prime_sum_cube ν π f hf g u k l b hπ hc,
      hmod, elementNorm_mul, Complex.ofReal_mul]
    have norm_ne (a : Integer) (ha : a ≠ 0) : (elementNorm a : ℂ) ≠ 0 := by
      have he : embedding a ≠ 0 := (map_ne_zero_iff _ embedding_injective).mpr ha
      simp [elementNorm, normSquared, he]
    field_simp [norm_ne R hR, norm_ne π.val π.property.2.ne_zero]
    ring
  · simp [cubeCoefficient, hc]

theorem local_coefficients : CuspLocalFactorsSpec.localCoefficientStatement := by
  intro ν g u k b hb
  exact ⟨base_local_coefficient ZSeries.primary_residue_exponent
    ZCuspScale.factor_depends_on_residue ZCuspScale.factor_scaling ZCuspScale.scaled_lift
    ν g u k b hb, fun π l hπ f hf => auxiliary_local_coefficient ν g u k b hb π l hπ f hf⟩

end
end LocalUniformity.Eisenstein.CuspLocalFactors
