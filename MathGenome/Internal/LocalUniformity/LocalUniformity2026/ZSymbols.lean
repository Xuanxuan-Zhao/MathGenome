import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZSymbols
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZResidue
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Batteries.Tactic.OpenPrivate

namespace LocalUniformity.Eisenstein.Symbols

open Classical Function UniqueFactorizationMonoid
open scoped BigOperators ComplexConjugate

noncomputable section

attribute [local instance] Ideal.Quotient.field

set_option maxHeartbeats 600000

open private principal_mem principal_nonzero valuation_eq_count from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Eis
open private primitive_cube primitive_sixth bijOn_roots from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZResidue

private lemma phase_add (z w : ℂ) : phase (z + w) = phase z * phase w := by
  have h : (trace ((z + w) / lambda)).re =
      (trace (z / lambda)).re + (trace (w / lambda)).re := by
    simp [trace, add_div, star_add, Complex.add_re]
    ring
  unfold phase additivePhase
  rw [h, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

private lemma norm_phase (z : ℂ) : ‖phase z‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private lemma generator_spec (I : NonzeroIdeal) :
    principal (normalizedGenerator I) = I.val :=
  (Eis.normalized_generator_spec I).1.1

private lemma generator_embedding_ne_zero (I : NonzeroIdeal) :
    embedding (normalizedGenerator I) ≠ 0 := by
  have hn := (principal_nonzero _).mp ((generator_spec I).symm ▸ I.property)
  exact fun h => hn (embedding_injective (h.trans (map_zero _).symm))

private lemma phase_integral (a : Integer) : phase (embedding a) = 1 := by
  have h := (phase_dual (embedding a)).mpr ⟨a, rfl⟩ 1 ⟨1, map_one _⟩
  simpa using h

theorem residue_phase_mk : SymbolsSpec.phaseOnRepresentativesStatement := by
  intro I a
  let b : Integer := Quotient.out (Ideal.Quotient.mk I.val a)
  have hb : Ideal.Quotient.mk I.val b = Ideal.Quotient.mk I.val a := Ideal.Quotient.mk_out _
  have hm := (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp hb
  rw [← generator_spec I, principal_mem] at hm
  obtain ⟨c, hc⟩ := hm
  have hab : b = normalizedGenerator I * c + a := by
    rw [← hc, sub_add_cancel]
  change phase (embedding b / embedding (normalizedGenerator I)) = _
  conv_lhs => rw [hab]
  rw [map_add, map_mul, add_div, mul_comm (embedding (normalizedGenerator I)),
    mul_div_cancel_right₀ _ (generator_embedding_ne_zero I), phase_add, phase_integral, one_mul]

private def phaseChar (I : NonzeroIdeal) : AddChar (Integer ⧸ I.val) ℂ where
  toFun := residuePhase I
  map_zero_eq_one' := by
    rw [← map_zero (Ideal.Quotient.mk I.val), residue_phase_mk, map_zero, zero_div]
    simp [phase, trace, additivePhase]
  map_add_eq_mul' := by
    intro x y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_add, residue_phase_mk, residue_phase_mk, residue_phase_mk, map_add,
      add_div, phase_add]

theorem residue_phase_primitive : SymbolsSpec.primitiveStatement := by
  intro P hP
  let := (Residue.prime_residue P hP).1
  refine ⟨phaseChar P, fun _ => rfl, AddChar.IsPrimitive.of_ne_one ?_⟩
  intro h
  let g : ℂ := embedding (normalizedGenerator P)
  have hall : ∀ w ∈ lattice, phase (g⁻¹ * w) = 1 := by
    rintro w ⟨a, rfl⟩
    rw [mul_comm, ← div_eq_mul_inv, ← residue_phase_mk P a]
    change phaseChar P (Ideal.Quotient.mk P.val a) = 1
    simp [h]
  obtain ⟨x, hx⟩ := (phase_dual g⁻¹).mp hall
  have hmul : x * normalizedGenerator P = 1 := by
    apply embedding_injective
    rw [map_mul, hx, map_one]
    exact inv_mul_cancel₀ (generator_embedding_ne_zero P)
  apply hP.ne_top
  apply Ideal.eq_top_of_isUnit_mem _ _ isUnit_one
  rw [← generator_spec P, principal_mem]
  exact ⟨x, by rw [mul_comm, hmul]⟩

private lemma prime_gauss_eq (P : NonzeroIdeal) [Fintype (Integer ⧸ P.val)]
    (A : MulChar (Integer ⧸ P.val) ℂ) :
    primeGaussSum P A = gaussSum A (phaseChar P) := by
  exact finsum_eq_sum_of_fintype _

private lemma prime_jacobi_eq (P : NonzeroIdeal) [Fintype (Integer ⧸ P.val)]
    (A B : MulChar (Integer ⧸ P.val) ℂ) :
    primeJacobiSum P A B = jacobiSum A B := by
  exact finsum_eq_sum_of_fintype _

private lemma phaseChar_primitive (P : NonzeroIdeal) (hP : P.val.IsPrime) :
    (phaseChar P).IsPrimitive := by
  obtain ⟨ψ, hψ, hp⟩ := residue_phase_primitive P hP
  have he : ψ = phaseChar P := DFunLike.ext _ _ hψ
  exact he ▸ hp

private lemma conj_mulChar {F : Type*} [Field F] [Fintype F] (A : MulChar F ℂ) (a : F) :
    conj (A a) = A⁻¹ a := by
  rw [MulChar.inv_apply_eq_inv']
  by_cases ha : a = 0
  · rw [ha, A.map_zero, map_zero, inv_zero]
  let u : Fˣ := Units.mk0 a ha
  have h : (A a) ^ Fintype.card Fˣ = 1 := by
    change (A (u : F)) ^ Fintype.card Fˣ = 1
    rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
  have hn : ‖A a‖ = 1 := by
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Fintype.card_ne_zero : Fintype.card Fˣ ≠ 0)).mp
    rw [← norm_pow, h, norm_one]
  rw [Complex.inv_def, ← Complex.sq_norm, hn]
  simp

/-- Over a finite residue field, inversion of a multiplicative character
is pointwise complex conjugation, including at zero. -/
theorem residue_char_inv_apply (P : NonzeroIdeal) (hP : P.val.IsPrime)
    (A : MulChar (Integer ⧸ P.val) ℂ) (a : Integer ⧸ P.val) :
    A⁻¹ a = conj (A a) := by
  let h := Residue.prime_residue P hP
  let := h.1
  let := h.2.1
  let := Fintype.ofFinite (Integer ⧸ P.val)
  exact (conj_mulChar A a).symm

private lemma conj_phaseChar (P : NonzeroIdeal) (a : Integer ⧸ P.val) :
    conj (phaseChar P a) = (phaseChar P)⁻¹ a := by
  rw [AddChar.inv_apply', Complex.inv_def, ← Complex.sq_norm]
  have hn : ‖phaseChar P a‖ = 1 := norm_phase _
  simp [hn]

theorem prime_gauss_norm : SymbolsSpec.gaussNormStatement := by
  intro P hP A hA
  let h := Residue.prime_residue P hP
  let := h.1
  let := h.2.1
  let := Fintype.ofFinite (Integer ⧸ P.val)
  have hc : conj (gaussSum A (phaseChar P)) = gaussSum A⁻¹ (phaseChar P)⁻¹ := by
    simp only [gaussSum, map_sum, map_mul, conj_mulChar, conj_phaseChar]
  rw [prime_gauss_eq, Complex.sq_norm]
  have he := gaussSum_mul_gaussSum_eq_card hA (phaseChar_primitive P hP)
  rw [← hc, Complex.mul_conj] at he
  simpa [idealNorm, Nat.card_eq_fintype_card] using congrArg Complex.re he

theorem prime_gauss_conj : SymbolsSpec.gaussConjStatement := by
  intro P hP A hA
  let h := Residue.prime_residue P hP
  let := h.1
  let := h.2.1
  let := Fintype.ofFinite (Integer ⧸ P.val)
  change primeGaussSum P A * primeGaussSum P A⁻¹ = A (-1) * (idealNorm P : ℂ)
  have hs := mul_gaussSum_inv_eq_gaussSum A⁻¹ (phaseChar P)
  rw [MulChar.inv_apply', inv_neg_one] at hs
  rw [prime_gauss_eq, prime_gauss_eq, ← hs, mul_left_comm,
    gaussSum_mul_gaussSum_eq_card hA (phaseChar_primitive P hP),
    idealNorm, Nat.card_eq_fintype_card]

theorem prime_gauss_jacobi : SymbolsSpec.gaussJacobiStatement := by
  intro P hP A B hAB
  let := (Residue.prime_residue P hP).1
  let := (Residue.prime_residue P hP).2.1
  let := Fintype.ofFinite (Integer ⧸ P.val)
  simp only [prime_gauss_eq, prime_jacobi_eq]
  rw [mul_comm (jacobiSum A B)]
  exact (jacobiSum_mul_nontrivial hAB (phaseChar P)).symm

private lemma supported_pos {d : ℕ} (hd : SymbolsSpec.SupportedDegree d) : 0 < d := by
  rcases hd with rfl | rfl | rfl <;> decide

private lemma primitive_minus_one {R : Type*} [CommRing R] [Nontrivial R]
    (h2 : (2 : R) ≠ 0) : IsPrimitiveRoot (-1 : R) 2 := by
  apply IsPrimitiveRoot.iff_orderOf.mpr
  have hd : orderOf (-1 : R) ∣ 2 := orderOf_dvd_of_pow_eq_one (by simp)
  exact ((Nat.dvd_prime (by decide : Nat.Prime 2)).mp hd).resolve_left fun h => h2 (by
    have hn := orderOf_eq_one_iff.mp h
    linear_combination -hn)

private lemma primitive_integral_and_residue (d : ℕ) (P : NonzeroIdeal)
    [P.val.IsPrime] (hd : SymbolsSpec.SupportedDegree d) (hP : (d : Integer) ∉ P.val) :
    ∃ u : Integer, IsPrimitiveRoot u d ∧ IsPrimitiveRoot (Ideal.Quotient.mk P.val u) d := by
  let f := Ideal.Quotient.mk P.val
  have hf : (d : Integer ⧸ P.val) ≠ 0 := by
    rw [← map_natCast f]
    exact fun h => hP (Ideal.Quotient.eq_zero_iff_mem.mp h)
  rcases hd with rfl | rfl | rfl
  · exact ⟨-1, primitive_minus_one (R := Integer) (by decide), by simpa [f] using primitive_minus_one hf⟩
  · exact ⟨integralOmega, by simpa using primitive_cube (RingHom.id Integer) (by decide),
      primitive_cube f hf⟩
  · have h23 : (2 : Integer ⧸ P.val) * 3 ≠ 0 := by norm_num; exact hf
    exact ⟨-integralOmega,
      by simpa using primitive_sixth (RingHom.id Integer) (by decide) (by decide),
      primitive_sixth f (left_ne_zero_of_mul h23) (right_ne_zero_of_mul h23)⟩

private lemma residue_data (d : ℕ) (P : NonzeroIdeal) (hd : SymbolsSpec.SupportedDegree d)
    (hP : P.val.IsPrime) (hc : (d : Integer) ∉ P.val) :
    d ∣ idealNorm P - 1 ∧
      Set.BijOn (Ideal.Quotient.mk P.val) {z : Integer | z ^ d = 1}
        {z : Integer ⧸ P.val | z ^ d = 1} := by
  let : P.val.IsPrime := hP
  let : P.val.IsMaximal := (Residue.prime_residue P hP).1
  let : Finite (Integer ⧸ P.val) := (Residue.prime_residue P hP).2.1
  let : Fintype (Integer ⧸ P.val) := Fintype.ofFinite _
  let : NeZero d := ⟨(supported_pos hd).ne'⟩
  obtain ⟨u, hu, hres⟩ := primitive_integral_and_residue d P hd hc
  refine ⟨?_, bijOn_roots _ hu hres⟩
  rw [← IsPrimitiveRoot.iff_orderOf.mp hres, idealNorm, Nat.card_eq_fintype_card]
  exact orderOf_dvd_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one _
    (hres.ne_zero (supported_pos hd).ne'))

theorem residue_root : SymbolsSpec.rootStatement := by
  intro d P hd hP hc
  let : P.val.IsMaximal := (Residue.prime_residue P hP).1
  let : Finite (Integer ⧸ P.val) := (Residue.prime_residue P hP).2.1
  let : Fintype (Integer ⧸ P.val) := Fintype.ofFinite _
  obtain ⟨hdvd, hb⟩ := residue_data d P hd hP hc
  refine ⟨by simp [residueRoot], ?_⟩
  intro a ha u
  have hpow : (a ^ ((idealNorm P - 1) / d)) ^ d = 1 := by
    rw [← pow_mul, Nat.div_mul_cancel hdvd, idealNorm, Nat.card_eq_fintype_card]
    exact FiniteField.pow_card_sub_one_eq_one a ha
  obtain ⟨v, hv, hev⟩ := hb.surjOn hpow
  have hex : ∃ v : Integer, v ^ d = 1 ∧
      Ideal.Quotient.mk P.val v = a ^ ((idealNorm P - 1) / d) := ⟨v, hv, hev⟩
  have hroot : residueRoot d P a ^ d = 1 ∧
      Ideal.Quotient.mk P.val (residueRoot d P a) = a ^ ((idealNorm P - 1) / d) := by
    simp only [residueRoot, ite_eq_right ha]
    exact Classical.epsilon_spec hex
  exact ⟨fun h => hb.injOn h.1 hroot.1 (h.2.trans hroot.2.symm), fun h => h ▸ hroot⟩

private lemma residue_root_spec {d : ℕ} {P : NonzeroIdeal} (hd : SymbolsSpec.SupportedDegree d)
    (hP : P.val.IsPrime) (hc : (d : Integer) ∉ P.val) {a : Integer ⧸ P.val} (ha : a ≠ 0) :
    residueRoot d P a ^ d = 1 ∧
      Ideal.Quotient.mk P.val (residueRoot d P a) = a ^ ((idealNorm P - 1) / d) :=
  ((residue_root d P hd hP hc).2 a ha _).mpr rfl

theorem residue_symbol_order : SymbolsSpec.orderStatement := by
  intro d P hd hP hc
  let F := Integer ⧸ P.val
  let : P.val.IsMaximal := (Residue.prime_residue P hP).1
  let : Finite F := (Residue.prime_residue P hP).2.1
  let : IsCyclic Fˣ := (Residue.prime_residue P hP).2.2
  let : Field F := Ideal.Quotient.field _
  let f := Ideal.Quotient.mk P.val
  have hzero : residueSymbol d P 0 = 0 := by simp [residueSymbol, residueRoot]
  have hmul (a b : F) : residueSymbol d P (a * b) = residueSymbol d P a * residueSymbol d P b := by
    by_cases ha : a = 0
    · simp [ha, hzero]
    by_cases hb : b = 0
    · simp [hb, hzero]
    have h := (residue_root d P hd hP hc).2 (a * b) (mul_ne_zero ha hb)
      (residueRoot d P a * residueRoot d P b)
    have he := h.mp ⟨by rw [mul_pow, (residue_root_spec hd hP hc ha).1,
                          (residue_root_spec hd hP hc hb).1, one_mul],
                     by rw [map_mul, (residue_root_spec hd hP hc ha).2,
                          (residue_root_spec hd hP hc hb).2, mul_pow]⟩
    simp only [residueSymbol, ← map_mul, he]
  let A : MulChar F ℂ :=
    { toFun := residueSymbol d P
      map_one' := by
        have he := ((residue_root d P hd hP hc).2 1 one_ne_zero 1).mp (by simp)
        simp [residueSymbol, ← he]
      map_mul' := hmul
      map_nonunit' := fun a ha => by
        rw [show a = 0 from not_ne_iff.mp (mt isUnit_iff_ne_zero.mpr ha)]
        exact hzero }
  refine ⟨A, fun _ => rfl, Nat.dvd_antisymm ?_ ?_⟩
  · apply orderOf_dvd_of_pow_eq_one
    apply MulChar.ext
    intro a
    have hr := (residue_root_spec hd hP hc (Units.ne_zero a)).1
    rw [MulChar.pow_apply_coe, MulChar.one_apply_coe]
    change embedding (residueRoot d P (a : F)) ^ d = 1
    rw [← map_pow, hr, map_one]
  · obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
    have hgn : orderOf g = idealNorm P - 1 := by
      rw [hg, Nat.card_units]
      rfl
    have hdvd := (residue_data d P hd hP hc).1
    let u := residueRoot d P (g : F)
    have hf : f u = (g : F) ^ ((idealNorm P - 1) / d) :=
      (residue_root_spec hd hP hc (Units.ne_zero g)).2
    have hdiv : d ∣ orderOf g := hgn.symm ▸ hdvd
    have hdg : orderOf (f u) = d := by
      rw [hf, ← hgn, ← Units.val_pow_eq_pow_val, orderOf_units,
        orderOf_pow_orderOf_div (orderOf_pos g).ne' hdiv]
    have hp := congrArg (fun C : MulChar F ℂ => C g) (pow_orderOf_eq_one A)
    rw [MulChar.pow_apply_coe, MulChar.one_apply_coe] at hp
    change embedding u ^ orderOf A = 1 at hp
    have hu := embedding_injective (by rwa [map_pow, map_one] :
      embedding (u ^ orderOf A) = embedding 1)
    rw [← hdg]
    exact orderOf_dvd_of_pow_eq_one (by rw [← map_pow, hu, map_one])

private lemma valuation_count (P : Ideal Integer) (I : NonzeroIdeal) :
    idealValuation P I = (normalizedFactors I.val).count P :=
  valuation_eq_count P I

private lemma finite_symbol_support (d : ℕ) (I : NonzeroIdeal) (j : ℤ) (a : Integer) :
    HasFiniteMulSupport (fun P : NonzeroIdeal => localSymbolPower d P j a ^ idealValuation P.val I) := by
  apply ((Eis.prime_ideal_factorization I).1.preimage
    (show Set.InjOn Subtype.val _ from Subtype.val_injective.injOn)).subset
  intro P hP
  by_contra h
  have hv : idealValuation P.val I = 0 := by simpa [Function.support] using h
  exact hP (by simp [hv])

private lemma val_pos_prime (P I : NonzeroIdeal) (h : 0 < idealValuation P.val I) :
    P.val.IsPrime := by
  rw [valuation_count] at h
  exact Ideal.isPrime_of_prime (prime_of_normalized_factor _
    (Multiset.count_pos.mp h))

private lemma val_pos_iff (P I : NonzeroIdeal) (hP : P.val.IsPrime) :
    0 < idealValuation P.val I ↔ I.val ≤ P.val := by
  simpa only [pow_one, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero] using
    Eis.valuation_le_iff P.val I hP P.property 1

theorem symbol_mul_denominator : SymbolsSpec.multipDenominatorStatement := by
  intro d j I J K a hK
  unfold residueSymbolPower
  rw [← finprod_mul_distrib (finite_symbol_support d I j a) (finite_symbol_support d J j a)]
  apply finprod_congr
  intro P
  rw [valuation_count P.val K, hK, normalizedFactors_mul I.property J.property,
    Multiset.count_add, ← valuation_count P.val I, ← valuation_count P.val J, pow_add]

theorem symbol_prime_power : SymbolsSpec.primePowerStatement := by
  intro d j P I k a hP hI
  have hp := Ideal.prime_of_isPrime P.property hP
  have hv (Q : NonzeroIdeal) : idealValuation Q.val I = if Q = P then k else 0 := by
    rw [valuation_count, hI, hp.irreducible.normalizedFactors_pow, normalize_eq,
      Multiset.count_replicate]
    simp [Subtype.ext_iff, eq_comm]
  unfold residueSymbolPower
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := {P})]
  · simp [hv]
  · intro Q hQ
    by_contra hn
    have he : Q ≠ P := by simpa using hn
    exact hQ (by simp [hv, he])

theorem symbol_unit_denominator : SymbolsSpec.unitDenominatorStatement := by
  intro d I j a hI
  unfold residueSymbolPower
  apply finprod_eq_one_of_forall_eq_one
  intro P
  rw [valuation_count, hI, ← Ideal.one_eq_top, normalizedFactors_one, Multiset.count_zero, pow_zero]

theorem symbol_mk_eq : SymbolsSpec.symbolOnRepresentativesStatement := by
  intro d I j a b hab
  have hsub := (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp hab
  unfold residueSymbolPower
  apply finprod_congr
  intro P
  by_cases hv : idealValuation P.val I = 0
  · rw [hv, pow_zero, pow_zero]
  have hpos := Nat.pos_of_ne_zero hv
  have hle := (val_pos_iff P I (val_pos_prime P I hpos)).mp hpos
  have he := (Ideal.Quotient.mk_eq_mk_iff_sub_mem a b).mpr (hle hsub)
  have hm : a ∈ P.val ↔ b ∈ P.val := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem, he]
  simp only [localSymbolPower, hm, he]

private lemma not_unit_residue (I : NonzeroIdeal) (a : Integer) :
    ¬ IsUnit (Ideal.Quotient.mk I.val a) ↔
      ∃ P : NonzeroIdeal, P.val.IsPrime ∧ I.val ≤ P.val ∧ a ∈ P.val := by
  constructor
  · intro h
    have hproper : I.val ⊔ principal a ≠ ⊤ := by
      intro he
      have h1 := (Ideal.eq_top_iff_one _).mp he
      obtain ⟨s, hs, t, ht, hst⟩ := Submodule.mem_sup.mp h1
      obtain ⟨b, hb⟩ := (principal_mem t a).mp ht
      apply h
      apply isUnit_iff_exists_inv.mpr
      refine ⟨Ideal.Quotient.mk I.val b, ?_⟩
      have hh := congrArg (Ideal.Quotient.mk I.val) hst
      rwa [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hs, zero_add, hb, map_mul, map_one] at hh
    obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hproper
    have hIP : I.val ≤ P := le_sup_left.trans hle
    have hP0 : P ≠ ⊥ := by
      intro he
      rw [he] at hIP
      exact I.property (le_bot_iff.mp hIP)
    exact ⟨⟨P, hP0⟩, hP.isPrime, hIP,
      (le_sup_right.trans hle) (Ideal.mem_span_singleton_self a)⟩
  · rintro ⟨P, hP, hle, hm⟩ hu
    let : P.val.IsPrime := hP
    have he := hu.map (Ideal.Quotient.factor hle)
    rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hm] at he
    exact not_isUnit_zero he

theorem symbol_nonunit : SymbolsSpec.nonunitStatement := by
  intro d I j a hd hI
  rw [not_unit_residue]
  have hs := finite_symbol_support d I j a
  constructor
  · intro hz
    unfold residueSymbolPower at hz
    rw [finprod_eq_prod _ hs, Finset.prod_eq_zero_iff] at hz
    obtain ⟨P, _, hPzero⟩ := hz
    have hv : 0 < idealValuation P.val I := by
      by_contra he
      simp [Nat.eq_zero_of_not_pos he] at hPzero
    have hp := val_pos_prime P I hv
    have hle := (val_pos_iff P I hp).mp hv
    refine ⟨P, hp, hle, ?_⟩
    by_contra hm
    have hn : Ideal.Quotient.mk P.val a ≠ 0 := fun he => hm (Ideal.Quotient.eq_zero_iff_mem.mp he)
    have hr := (residue_root_spec hd hp (hI P hp hle) hn).1
    have hc : residueSymbol d P (Ideal.Quotient.mk P.val a) ≠ 0 := by
      intro he
      have hh := congrArg embedding hr
      rw [map_pow, map_one] at hh
      change residueSymbol d P (Ideal.Quotient.mk P.val a) ^ d = 1 at hh
      simp [he, zero_pow (supported_pos hd).ne'] at hh
    exact (pow_ne_zero _ (zpow_ne_zero _ hc)) (by simpa [localSymbolPower, hm] using hPzero)
  · rintro ⟨P, hP, hle, hm⟩
    exact finprod_eq_zero _ P (by
      simp [localSymbolPower, hm, zero_pow ((val_pos_iff P I hP).mpr hle).ne']) hs

private lemma local_power_eq (d e : ℕ) (P : NonzeroIdeal) (a : Integer)
    (hd : SymbolsSpec.SupportedDegree d) (hP : P.val.IsPrime)
    (h6 : (6 : Integer) ∉ P.val) (hcast : (d : Integer) ∉ P.val)
    (hde : e * d = 6) (heuler : (idealNorm P - 1) / 6 * e = (idealNorm P - 1) / d) :
    localSymbolPower 6 P (e : ℤ) a = localSymbolPower d P 1 a := by
  by_cases ha : a ∈ P.val
  · simp [localSymbolPower, ha]
  let x := Ideal.Quotient.mk P.val a
  have hx : x ≠ 0 := fun h => ha (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hr := residue_root_spec (Or.inr (Or.inr rfl)) hP h6 hx
  have he := ((residue_root d P hd hP hcast).2 x hx (residueRoot 6 P x ^ e)).mp
    ⟨by rw [← pow_mul, hde, hr.1], by rw [map_pow, hr.2, ← pow_mul, heuler]⟩
  simp only [localSymbolPower, ite_eq_right ha, zpow_natCast, zpow_one, residueSymbol]
  change embedding (residueRoot 6 P x) ^ e = embedding (residueRoot d P x)
  rw [← map_pow, he]

theorem symbol_good_powers : SymbolsSpec.goodPowersStatement := by
  intro moduli S I hS hI a
  have hlocal (P : NonzeroIdeal) (hv : 0 < idealValuation P.val I) :
      (2 : Integer) ∉ P.val ∧ (3 : Integer) ∉ P.val ∧ (6 : Integer) ∉ P.val := by
    have hp := val_pos_prime P I hv
    have hle := (val_pos_iff P I hp).mp hv
    have hnot : P.val ∉ S := fun hs => hI P.val hs hle
    have h2 : (2 : Integer) ∉ P.val := fun h => hnot (hS.2.2.2 _ P.property hp (Or.inl h))
    have h3 : (3 : Integer) ∉ P.val := fun h => hnot (hS.2.2.2 _ P.property hp (Or.inr (Or.inl h)))
    refine ⟨h2, h3, fun he => ?_⟩
    rw [show (6 : Integer) = 2 * 3 by decide] at he
    exact (hp.mem_or_mem he).elim h2 h3
  have heq (d e : ℕ) (hd : d = 2 ∨ d = 3) (hde : e * d = 6) :
      residueSymbolPower 6 I (e : ℤ) a = residueSymbolPower d I 1 a := by
    unfold residueSymbolPower
    apply finprod_congr
    intro P
    by_cases hv : idealValuation P.val I = 0
    · simp [hv]
    have hv' := Nat.pos_of_ne_zero hv
    obtain ⟨h2, h3, h6⟩ := hlocal P hv'
    have hp := val_pos_prime P I hv'
    have hdvd := (residue_data 6 P (Or.inr (Or.inr rfl)) hp h6).1
    obtain ⟨k, hk⟩ := hdvd
    congr 1
    rcases hd with rfl | rfl
    · have he : e = 3 := by omega
      subst e
      exact local_power_eq 2 3 P a (Or.inl rfl) hp h6 h2 hde (by omega)
    · have he : e = 2 := by omega
      subst e
      exact local_power_eq 3 2 P a (Or.inr (Or.inl rfl)) hp h6 h3 hde (by omega)
  exact ⟨heq 3 2 (Or.inr rfl) rfl, heq 2 3 (Or.inl rfl) rfl⟩

/-- On a unit, the product convention agrees with integer powers of the symbol. -/
theorem symbol_power_of_unit (d : ℕ) (I : NonzeroIdeal) (j : ℤ) (a : Integer)
    (ha : IsUnit (Ideal.Quotient.mk I.val a)) :
    residueSymbolPower d I j a = residueSymbolPower d I 1 a ^ j := by
  let powHom : ℂ →* ℂ :=
    { toFun := fun x => x ^ j
      map_one' := one_zpow j
      map_mul' := fun x y => mul_zpow x y j }
  have hm (P : NonzeroIdeal) (hv : 0 < idealValuation P.val I) : a ∉ P.val := by
    intro hm
    exact (not_unit_residue I a).mpr
      ⟨P, val_pos_prime P I hv, (val_pos_iff P I (val_pos_prime P I hv)).mp hv, hm⟩ ha
  unfold residueSymbolPower
  change _ = powHom (∏ᶠ P : NonzeroIdeal, localSymbolPower d P 1 a ^ idealValuation P.val I)
  rw [powHom.map_finprod (finite_symbol_support d I 1 a)]
  apply finprod_congr
  intro P
  by_cases hv : idealValuation P.val I = 0
  · simp [hv]
  have hn := hm P (Nat.pos_of_ne_zero hv)
  simp only [powHom, MonoidHom.coe_mk, OneHom.coe_mk, localSymbolPower, ite_eq_right hn, zpow_one]
  rw [← zpow_natCast (residueSymbol d P (Ideal.Quotient.mk P.val a)),
    ← zpow_mul, ← zpow_natCast (_ ^ j), ← zpow_mul, mul_comm]

theorem finite_residue (I : NonzeroIdeal) : Finite (Integer ⧸ I.val) := by
  have hn := (principal_nonzero _).mp ((generator_spec I).symm ▸ I.property)
  have he := Eis.norm_index (normalizedGenerator I) hn
  rw [generator_spec I] at he
  have hpos : 0 < (Nat.card (Integer ⧸ I.val) : ℝ) := by
    rw [he, normSquared]
    exact pow_pos (norm_pos_iff.mpr (generator_embedding_ne_zero I)) _
  exact (Nat.card_pos_iff.mp (by exact_mod_cast hpos)).2

/-- The finite sum can be evaluated with any system of residue representatives. -/
theorem normalized_gauss_eq_sum (I : NonzeroIdeal) [Fintype (Integer ⧸ I.val)] (j : ℤ)
    (r : (Integer ⧸ I.val) → Integer) (hr : ∀ x, Ideal.Quotient.mk I.val (r x) = x) :
    normalizedGaussSum I j = (Real.sqrt (idealNorm I : ℝ) : ℂ)⁻¹ *
      ∑ x : Integer ⧸ I.val, residueSymbolPower 6 I j (r x) *
        phase (embedding (r x) / embedding (normalizedGenerator I)) := by
  unfold normalizedGaussSum
  rw [finsum_eq_sum_of_fintype]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [symbol_mk_eq 6 I j _ _ ((Ideal.Quotient.mk_out x).trans (hr x).symm)]
  rw [← residue_phase_mk I (r x), hr x]

abbrev residueRoot := Eisenstein.residueRoot
abbrev residueSymbol := Eisenstein.residueSymbol
abbrev localSymbolPower := Eisenstein.localSymbolPower
abbrev residueSymbolPower := Eisenstein.residueSymbolPower
abbrev cubicSymbol := Eisenstein.cubicSymbol
abbrev sexticSymbol := Eisenstein.sexticSymbol
abbrev quadraticSymbol := Eisenstein.quadraticSymbol
abbrev residuePhase := Eisenstein.residuePhase
abbrev normalizedGaussSum := Eisenstein.normalizedGaussSum
abbrev primeGaussSum := Eisenstein.primeGaussSum
abbrev primeJacobiSum := Eisenstein.primeJacobiSum

end
end LocalUniformity.Eisenstein.Symbols
