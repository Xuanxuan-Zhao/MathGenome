import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZQuadratic
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSymbols
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.QuadraticFormula
namespace LocalUniformity.Eisenstein.ZQuadratic

open Classical
open scoped BigOperators
open QuadraticGaussSpec

noncomputable section

attribute [local instance] Ideal.Quotient.field

open private generator_spec generator_embedding_ne_zero phase_integral phase_add phaseChar
  phaseChar_primitive residue_root_spec from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSymbols
open private principal_mem from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Eis

private abbrev R (I : NonzeroIdeal) := Integer ⧸ I.val
private abbrev mk (I : NonzeroIdeal) := Ideal.Quotient.mk I.val
private abbrev g (I : NonzeroIdeal) := normalizedGenerator I
private abbrev z (I : NonzeroIdeal) := embedding (g I)

private lemma not_mem_two {I : NonzeroIdeal} (h : oddIdeal I) (ht : I.val ≠ ⊤) :
    (2 : Integer) ∉ I.val := by
  intro h2
  have hle : principal 2 ≤ I.val := (Ideal.span_singleton_le_iff_mem (I := I.val)).mpr h2
  exact ht ((sup_eq_left.mpr hle).symm.trans h)

private lemma two_ne_zero {P : NonzeroIdeal} (hP : P.val.IsPrime) (hodd : oddIdeal P) :
    (2 : R P) ≠ 0 := by
  rw [← map_ofNat (mk P) 2, ne_eq, Ideal.Quotient.eq_zero_iff_mem]
  exact not_mem_two hodd hP.ne_top

private lemma char_ne_two {P : NonzeroIdeal} (hP : P.val.IsPrime) (hodd : oddIdeal P) :
    ringChar (R P) ≠ 2 := by
  intro h
  haveI := ringChar.charP (R P)
  apply two_ne_zero hP hodd
  have he := CharP.cast_eq_zero (R P) (ringChar (R P))
  simpa [h] using he

private lemma sqrt_norm (I : NonzeroIdeal) :
    Real.sqrt (idealNorm I : ℝ) = ‖z I‖ := by
  have hn : g I ≠ 0 := fun h => generator_embedding_ne_zero I (by simp [h])
  have he := Eis.norm_index _ hn
  rw [generator_spec I] at he
  rw [idealNorm, he, normSquared, Real.sqrt_sq (norm_nonneg _)]

private lemma residue_symbol_quadratic (P : NonzeroIdeal) (hP : P.val.IsPrime)
    (hodd : oddIdeal P) (x : R P) :
    letI : P.val.IsMaximal := (Residue.prime_residue P hP).1
    letI : Finite (R P) := Symbols.finite_residue P
    letI : Fintype (R P) := Fintype.ofFinite _
    residueSymbol 2 P x = (quadraticChar (R P) x : ℂ) := by
  letI : P.val.IsMaximal := (Residue.prime_residue P hP).1
  letI : Finite (R P) := Symbols.finite_residue P
  letI : Fintype (R P) := Fintype.ofFinite _
  change residueSymbol 2 P x = (quadraticChar (R P) x : ℂ)
  by_cases hx : x = 0
  · simp [hx, residueSymbol, residueRoot]
  have hc := char_ne_two hP hodd
  have hq := FiniteField.odd_card_of_char_ne_two hc
  have he : (idealNorm P - 1) / 2 = Fintype.card (R P) / 2 := by
    rw [idealNorm, Nat.card_eq_fintype_card]
    change (Fintype.card (R P) - 1) / 2 = Fintype.card (R P) / 2
    omega
  have hr := quadraticChar_eq_pow_of_char_ne_two' hc x
  have hroot : ((quadraticChar (R P) x : ℤ) : Integer) = residueRoot 2 P x := by
    apply ((Symbols.residue_root 2 P (Or.inl rfl) hP (not_mem_two hodd hP.ne_top)).2 x hx _).mp
    refine ⟨?_, ?_⟩
    · rcases quadraticChar_dichotomy hx with h | h <;> simp [h]
    · rw [map_intCast, he, hr]
  simp [residueSymbol, ← hroot]

private lemma prime_symbol (P : NonzeroIdeal) (hP : P.val.IsPrime) (a : Integer) :
    quadraticSymbol P a = residueSymbol 2 P (mk P a) := by
  unfold quadraticSymbol
  rw [Symbols.symbol_prime_power 2 1 P P 1 a hP (pow_one _).symm, pow_one]
  by_cases ha : a ∈ P.val
  · have hz : mk P a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
    simp [localSymbolPower, ha, hz, residueSymbol, residueRoot]
  · simp [localSymbolPower, ha]

private lemma prime_symbol_eq (P : NonzeroIdeal) (hP : P.val.IsPrime) (hodd : oddIdeal P)
    (a : Integer) :
    letI : P.val.IsMaximal := (Residue.prime_residue P hP).1
    letI : Finite (R P) := Symbols.finite_residue P
    letI : Fintype (R P) := Fintype.ofFinite _
    quadraticSymbol P a = (quadraticChar (R P) (mk P a) : ℂ) := by
  rw [prime_symbol P hP]
  exact residue_symbol_quadratic P hP hodd _

private lemma gamma_representatives (hd : QuadraticSpec.phaseDescentStatement) (I : NonzeroIdeal)
    [Fintype (R I)] (r : R I → Integer) (hr : ∀ x, mk I (r x) = x) :
    QuadraticSpec.gammaValue (g I) =
      (Real.sqrt (idealNorm I : ℝ) : ℂ)⁻¹ * ∑ x : R I, phase (embedding (r x) ^ 2 / z I) := by
  have hg : g I ≠ 0 := fun h => generator_embedding_ne_zero I (by simp [h])
  let e := Ideal.quotientEquivAlgOfEq Integer (generator_spec I)
  letI : Fintype (QuadraticSpec.Residues (g I)) := Fintype.ofEquiv (R I) e.toEquiv.symm
  unfold QuadraticSpec.gammaValue
  rw [← sqrt_norm, finsum_eq_sum_of_fintype]
  congr 1
  apply Fintype.sum_equiv e.toEquiv _ _
  intro x
  apply hd.1 _ hg
  have he : e x = mk I (Quotient.out x) := by
    exact (congrArg e (Ideal.Quotient.mk_out x)).symm
  change Ideal.Quotient.mk (principal (g I)) (Quotient.out x) =
    Ideal.Quotient.mk (principal (g I)) (r (e x))
  apply e.injective
  rw [Ideal.quotientEquivAlgOfEq_mk, Ideal.quotientEquivAlgOfEq_mk, hr, he]

private lemma quadratic_phase_sum {F : Type*} [Field F] [Fintype F]
    (hc : ringChar F ≠ 2) (ψ : AddChar F ℂ) (hp : ψ.IsPrimitive) {u : F} (hu : u ≠ 0) :
    (∑ x : F, ψ (u * x ^ 2)) =
      (quadraticChar F u : ℂ) * ∑ y : F, (quadraticChar F y : ℂ) * ψ y := by
  let k : F → ℂ := fun x => (quadraticChar F x : ℂ)
  have hk (a b : F) : k (a * b) = k a * k b := by
    dsimp only [k]
    rw [map_mul, Int.cast_mul]
  have hsq : k u * k u = 1 := by
    simpa [k, pow_two] using congrArg (Int.castRingHom ℂ) (quadraticChar_sq_one hu)
  have hsum : (∑ y : F, ψ (u * y)) = 0 :=
    AddChar.sum_eq_zero_of_ne_one (hp hu)
  calc
    (∑ x : F, ψ (u * x ^ 2)) =
        ∑ y : F, ∑ x ∈ Finset.univ.filter (fun x : F => x ^ 2 = y), ψ (u * x ^ 2) := by
      symm
      simpa using (Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset F)) (t := (Finset.univ : Finset F))
        (g := fun x : F => x ^ 2) (fun _ _ => Finset.mem_univ _) (fun x => ψ (u * x ^ 2)))
    _ = ∑ y : F, (k y + 1) * ψ (u * y) := by
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_congr rfl (g := fun _ => ψ (u * y)) (fun x hx => by
        rw [(Finset.mem_filter.mp hx).2]), Finset.sum_const, nsmul_eq_mul]
      have h := congrArg (Int.castRingHom ℂ) (quadraticChar_card_sqrts hc y)
      simpa [k, Set.toFinset_ofPred] using congrArg (fun c : ℂ => c * ψ (u * y)) h
    _ = ∑ y : F, k y * ψ (u * y) := by simp [add_mul, Finset.sum_add_distrib, hsum]
    _ = ∑ y : F, k u * (k (u * y) * ψ (u * y)) := by
      apply Finset.sum_congr rfl
      intro y _
      rw [hk, ← mul_assoc (k u), ← mul_assoc (k u), hsq, one_mul]
    _ = k u * ∑ y : F, k y * ψ y := by
      rw [← Finset.mul_sum]
      congr 1
      exact Fintype.sum_equiv (Equiv.mulLeft₀ u hu) _ _ (fun _ => rfl)

theorem prime_conditional (hd : QuadraticSpec.phaseDescentStatement) : primeStatement := by
  intro P hP ho
  letI : P.val.IsMaximal := (Residue.prime_residue P hP).1
  letI : Finite (R P) := Symbols.finite_residue P
  letI : Fintype (R P) := Fintype.ofFinite _
  rw [gamma_representatives hd P Quotient.out Ideal.Quotient.mk_out]
  unfold quadraticGauss
  rw [finsum_eq_sum_of_fintype]
  congr 1
  calc
    _ = ∑ x : R P, phaseChar P (1 * x ^ 2) := by
      apply Finset.sum_congr rfl
      intro x _
      have hx : mk P (Quotient.out x ^ 2) = x ^ 2 := by rw [map_pow, Ideal.Quotient.mk_out]
      simp only [one_mul, ← hx]
      change phase (_ / _) = residuePhase P (mk P (Quotient.out x ^ 2))
      rw [Symbols.residue_phase_mk, map_pow]
    _ = ∑ y : R P, (quadraticChar (R P) y : ℂ) * phaseChar P y := by
      simpa using quadratic_phase_sum (char_ne_two hP ho) (phaseChar P)
        (phaseChar_primitive P hP) (one_ne_zero : (1 : R P) ≠ 0)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      rw [prime_symbol_eq P hP ho, Ideal.Quotient.mk_out]
      rfl

private def mulIdeal (B C : NonzeroIdeal) : NonzeroIdeal :=
  ⟨B.val * C.val, mul_ne_zero B.property C.property⟩

private lemma idealNorm_mul (B C : NonzeroIdeal) :
    idealNorm (mulIdeal B C) = idealNorm B * idealNorm C := by
  apply Nat.cast_injective (R := ℝ)
  push_cast
  have h := sqrt_norm (mulIdeal B C)
  have hb := sqrt_norm B
  have hc := sqrt_norm C
  have hz : z (mulIdeal B C) = z B * z C := by
    change embedding (normalizedGenerator (mulIdeal B C)) = _
    rw [Eis.normalized_generator_mul B C (mulIdeal B C) rfl, map_mul]
  calc
    _ = ‖z (mulIdeal B C)‖ ^ 2 := by rw [← h, Real.sq_sqrt (by positivity)]
    _ = ‖z B‖ ^ 2 * ‖z C‖ ^ 2 := by rw [hz, norm_mul, mul_pow]
    _ = _ := by rw [← hb, ← hc, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]

private lemma odd_of_le {B C : NonzeroIdeal} (h : B.val ≤ C.val) (ho : oddIdeal B) :
    oddIdeal C := top_unique (ho ▸ sup_le_sup_right h (principal 2))

private lemma char8_power (n : ℕ) (hn : n % 2 = 1) :
    ((ZMod.χ₈ (n : ZMod 8) : ℤ) : ℂ) = (-1 : ℂ) ^ ((n ^ 2 - 1) / 8) := by
  rw [ZMod.χ₈_nat_eq_if_mod_eight, neg_one_pow_eq_pow_mod_two]
  have hm : (n ^ 2 - 1) / 8 % 2 = ((n % 8) ^ 2 - 1) / 8 % 2 := by
    have hq := Nat.mod_add_div n 8
    have he : n ^ 2 = (n % 8) ^ 2 + 16 * ((n / 8) * (n % 8) + 4 * (n / 8) ^ 2) := by
      calc
        n ^ 2 = (n % 8 + 8 * (n / 8)) ^ 2 := congrArg (· ^ 2) hq.symm
        _ = _ := by ring
    have hh : 1 ≤ (n % 8) ^ 2 := Nat.succ_le_of_lt (pow_pos (by omega) _)
    have he' : n ^ 2 - 1 = (n % 8) ^ 2 - 1 + 16 * ((n / 8) * (n % 8) + 4 * (n / 8) ^ 2) := by omega
    rw [he', ← Nat.mod_mul_right_div_self _ 8 2,
      ← Nat.mod_mul_right_div_self ((n % 8) ^ 2 - 1) 8 2]
    simp [Nat.add_mod, Nat.mul_mod]
  rw [hm]
  have hm8 := Nat.mod_lt n (by decide : 0 < 8)
  have ho8 : n % 8 % 2 = 1 := by omega
  interval_cases h : n % 8 <;> (try norm_num [h, hn] at ho8) <;> norm_num [h, hn]

private lemma prime_supplement (P : NonzeroIdeal) (hP : P.val.IsPrime) (ho : oddIdeal P) :
    idealNorm P % 2 = 1 ∧
      quadraticSymbol P (-1) = (ZMod.χ₄ (idealNorm P : ZMod 4) : ℂ) ∧
      quadraticSymbol P integralOmega = 1 ∧
      quadraticSymbol P 2 = (ZMod.χ₈ (idealNorm P : ZMod 8) : ℂ) := by
  letI : P.val.IsMaximal := (Residue.prime_residue P hP).1
  letI : Finite (R P) := Symbols.finite_residue P
  letI : Fintype (R P) := Fintype.ofFinite _
  have hc := char_ne_two hP ho
  have hq : idealNorm P = Fintype.card (R P) := Nat.card_eq_fintype_card
  refine ⟨hq ▸ ?_, ?_, ?_, ?_⟩
  · exact FiniteField.odd_card_of_char_ne_two hc
  · rw [prime_symbol_eq P hP ho, map_neg, map_one, quadraticChar_neg_one hc, hq]
  · rw [prime_symbol_eq P hP ho]
    have ho3 : integralOmega ^ 3 = 1 := by decide
    have ho4 : integralOmega ^ 4 = integralOmega := by
      rw [show (4 : ℕ) = 3 + 1 by decide, pow_add, ho3, one_mul, pow_one]
    have hs : IsSquare (mk P integralOmega) := ⟨mk P (integralOmega ^ 2), by
      rw [← map_mul, ← pow_two, ← pow_mul, ho4]⟩
    have hn : mk P integralOmega ≠ 0 := by
      intro h
      have hh := congrArg (mk P) ho3
      rw [map_pow, h, zero_pow (by decide : (3 : ℕ) ≠ 0), map_one] at hh
      exact zero_ne_one hh
    rw [(quadraticChar_one_iff_isSquare hn).mpr hs, Int.cast_one]
  · rw [prime_symbol_eq P hP ho, map_ofNat, quadraticChar_two hc, hq]

theorem supplementary_conditional : supplementaryStatement := by
  have aux (I : NonzeroIdeal) (ho : oddIdeal I) :
      idealNorm I % 2 = 1 ∧
        quadraticSymbol I (-1) = (ZMod.χ₄ (idealNorm I : ZMod 4) : ℂ) ∧
        quadraticSymbol I integralOmega = 1 ∧
        quadraticSymbol I 2 = (ZMod.χ₈ (idealNorm I : ZMod 8) : ℂ) := by
    let motive (J : Ideal Integer) :=
      ∀ (hJ : J ≠ ⊥) (hodd : oddIdeal ⟨J, hJ⟩),
        idealNorm ⟨J, hJ⟩ % 2 = 1 ∧
          quadraticSymbol ⟨J, hJ⟩ (-1) = (ZMod.χ₄ (idealNorm ⟨J, hJ⟩ : ZMod 4) : ℂ) ∧
          quadraticSymbol ⟨J, hJ⟩ integralOmega = 1 ∧
          quadraticSymbol ⟨J, hJ⟩ 2 = (ZMod.χ₈ (idealNorm ⟨J, hJ⟩ : ZMod 8) : ℂ)
    apply UniqueFactorizationMonoid.induction_on_prime (P := motive) I.val _ _ _ I.property ho
    · intro hJ
      exact (hJ rfl).elim
    · intro J hJ hn _
      have htop := Ideal.isUnit_iff.mp hJ
      subst J
      have hnorm : idealNorm ⟨⊤, hn⟩ = 1 := Nat.card_unique
      unfold quadraticSymbol
      simp [hnorm, Symbols.symbol_unit_denominator 2 ⟨⊤, hn⟩ 1 _ rfl]
    · intro J P hJ hP ih hprod ho
      let A : NonzeroIdeal := ⟨P, hP.ne_zero⟩
      let B : NonzeroIdeal := ⟨J, hJ⟩
      change oddIdeal (mulIdeal A B) at ho
      have ha := prime_supplement A (Ideal.isPrime_of_prime hP) (odd_of_le Ideal.mul_le_left ho)
      have hb := ih hJ (odd_of_le Ideal.mul_le_right ho)
      change idealNorm B % 2 = 1 ∧ quadraticSymbol B (-1) = (ZMod.χ₄ (idealNorm B : ZMod 4) : ℂ) ∧
        quadraticSymbol B integralOmega = 1 ∧
          quadraticSymbol B 2 = (ZMod.χ₈ (idealNorm B : ZMod 8) : ℂ) at hb
      have he : (⟨P * J, hprod⟩ : NonzeroIdeal) = mulIdeal A B := rfl
      change _ at he
      rw [he]
      simp only [quadraticSymbol] at ha hb ⊢
      simp only [Symbols.symbol_mul_denominator 2 1 A B (mulIdeal A B) _ rfl,
        idealNorm_mul, Nat.cast_mul, map_mul, Int.cast_mul, ha.2.1, ha.2.2.1, ha.2.2.2,
        hb.2.1, hb.2.2.1, hb.2.2.2, mul_one, and_self, and_true]
      simp [Nat.mul_mod, ha.1, hb.1]
  intro I hI
  obtain ⟨hn, h1, hw, h2⟩ := aux I hI
  refine ⟨?_, hw, h2.trans (char8_power _ hn)⟩
  rw [h1, ZMod.χ₄_eq_neg_one_pow hn, Int.cast_pow, Int.cast_neg, Int.cast_one]
  congr 1
  omega

theorem prime_square_conditional (hd : QuadraticSpec.phaseDescentStatement) :
    primeSquareStatement := by
  intro P hP ho
  letI : P.val.IsMaximal := (Residue.prime_residue P hP).1
  letI : Finite (R P) := Symbols.finite_residue P
  letI : Fintype (R P) := Fintype.ofFinite _
  let A := (quadraticChar (R P)).ringHomComp (Int.castRingHom ℂ)
  have hA : A ≠ 1 := MulChar.ringHomComp_ne_one_iff Int.cast_injective |>.mpr
    (quadraticChar_ne_one (char_ne_two hP ho))
  have hi : A⁻¹ = A := by
    apply DFunLike.ext
    intro x
    rw [MulChar.inv_apply_eq_inv']
    change (↑(quadraticChar (R P) x) : ℂ)⁻¹ = ↑(quadraticChar (R P) x)
    by_cases hx : x = 0
    · simp [hx]
    · rcases quadraticChar_dichotomy hx with h | h <;> simp [h]
  have hg : quadraticGauss P = (Real.sqrt (idealNorm P : ℝ) : ℂ)⁻¹ * primeGaussSum P A := by
    unfold quadraticGauss primeGaussSum
    congr 1
    apply finsum_congr
    intro x
    rw [prime_symbol_eq P hP ho, Ideal.Quotient.mk_out]
    rfl
  have hnorm : (Real.sqrt (idealNorm P : ℝ) : ℂ) ^ 2 = (idealNorm P : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_natCast]
  have hn : (idealNorm P : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := R P)).ne'
  have h := Symbols.prime_gauss_conj P hP A hA
  rw [hi, ← pow_two] at h
  have ha : A (-1) = quadraticSymbol P (-1) := by
    rw [prime_symbol_eq P hP ho]
    change (↑(quadraticChar (R P) (-1)) : ℂ) = _
    simp only [map_neg, map_one]
  rw [prime_conditional hd P hP ho, hg, mul_pow, inv_pow, hnorm, h, ha]
  field_simp

private lemma generator_mem (I : NonzeroIdeal) : g I ∈ I.val := by
  rw [← generator_spec I]
  exact Ideal.subset_span (Set.mem_singleton _)

private lemma unit_mk_of_coprime {I : Ideal Integer} {x : Integer}
    (h : I ⊔ principal x = ⊤) : IsUnit (Ideal.Quotient.mk I x) := by
  have hs : (1 : Integer) ∈ I ⊔ principal x := by rw [h]; trivial
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hs
  obtain ⟨c, hc⟩ := (principal_mem b x).mp hb
  have he := congrArg (Ideal.Quotient.mk I) hab
  rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_add, hc, map_mul, map_one] at he
  exact IsUnit.of_mul_eq_one _ he

private lemma crt_representatives (B C : NonzeroIdeal) (hc : B.val ⊔ C.val = ⊤) :
    ∃ e : R B × R C ≃ R (mulIdeal B C), ∀ x,
      e x = mk (mulIdeal B C) (g C * Quotient.out x.1 + g B * Quotient.out x.2) := by
  have hu : IsUnit (mk B (g C)) :=
    unit_mk_of_coprime (by rwa [generator_spec])
  have hv : IsUnit (mk C (g B)) :=
    unit_mk_of_coprime (by rwa [generator_spec, sup_comm])
  let e := Ideal.quotientMulEquivQuotientProd B.val C.val (Ideal.isCoprime_iff_sup_eq.mpr hc)
  refine ⟨((Units.mulLeft hu.unit).prodCongr (Units.mulLeft hv.unit)).trans e.toEquiv.symm, ?_⟩
  intro x
  apply e.injective
  change e (e.symm _) = _
  rw [e.apply_symm_apply]
  apply Prod.ext
  · change (↑hu.unit : R B) * x.1 = (e (Ideal.Quotient.mk (B.val * C.val) _)).1
    rw [show (↑hu.unit : R B) = mk B (g C) from hu.unit_spec]
    simp [e, map_add, map_mul, Ideal.Quotient.factor_mk, Ideal.Quotient.mk_out, mk,
      Ideal.Quotient.eq_zero_iff_mem.mpr (generator_mem B)]
  · change (↑hv.unit : R C) * x.2 = (e (Ideal.Quotient.mk (B.val * C.val) _)).2
    rw [show (↑hv.unit : R C) = mk C (g B) from hv.unit_spec]
    simp [e, map_add, map_mul, Ideal.Quotient.factor_mk, Ideal.Quotient.mk_out, mk,
      Ideal.Quotient.eq_zero_iff_mem.mpr (generator_mem C)]

private lemma generator_mul (B C : NonzeroIdeal) :
    g (mulIdeal B C) = g B * g C := Eis.normalized_generator_mul B C _ rfl

private lemma norm_factor (B C : NonzeroIdeal) :
    (Real.sqrt (idealNorm (mulIdeal B C) : ℝ) : ℂ)⁻¹ =
      (Real.sqrt (idealNorm B : ℝ) : ℂ)⁻¹ * (Real.sqrt (idealNorm C : ℝ) : ℂ)⁻¹ := by
  rw [idealNorm_mul, Nat.cast_mul, Real.sqrt_mul (by positivity), Complex.ofReal_mul, mul_inv]

private def twistedGamma (I : NonzeroIdeal) (t : Integer) : ℂ :=
  (Real.sqrt (idealNorm I : ℝ) : ℂ)⁻¹ *
    ∑ᶠ x : R I, phase (embedding t * embedding (Quotient.out x) ^ 2 / z I)

private lemma twistedGamma_one (hd : QuadraticSpec.phaseDescentStatement) (I : NonzeroIdeal) :
    twistedGamma I 1 = QuadraticSpec.gammaValue (g I) := by
  letI : Finite (R I) := Symbols.finite_residue I
  letI : Fintype (R I) := Fintype.ofFinite _
  rw [gamma_representatives hd I Quotient.out Ideal.Quotient.mk_out]
  simp [twistedGamma, finsum_eq_sum_of_fintype]

private lemma twisted_phase_eq (I : NonzeroIdeal) (t a b : Integer)
    (h : mk I a = mk I b) :
    phase (embedding t * embedding a ^ 2 / z I) =
      phase (embedding t * embedding b ^ 2 / z I) := by
  have hd := (Ideal.Quotient.mk_eq_mk_iff_sub_mem a b).mp h
  rw [← generator_spec I, principal_mem] at hd
  obtain ⟨k, hk⟩ := hd
  have ha : a = b + g I * k := by rw [← hk]; ring
  have he : embedding t * embedding a ^ 2 / z I =
      embedding t * embedding b ^ 2 / z I + embedding (t * k * (a + b)) := by
    simp only [map_mul, map_add]
    field_simp [generator_embedding_ne_zero I]
    rw [ha, map_add, map_mul]
    ring
  rw [he, phase_add, phase_integral, mul_one]

private lemma twistedGamma_mul (B C : NonzeroIdeal) (hc : B.val ⊔ C.val = ⊤) (t : Integer) :
    twistedGamma (mulIdeal B C) t = twistedGamma B (t * g C) * twistedGamma C (t * g B) := by
  letI : Fintype (R B) := @Fintype.ofFinite _ (Symbols.finite_residue B)
  letI : Fintype (R C) := @Fintype.ofFinite _ (Symbols.finite_residue C)
  letI : Fintype (R (mulIdeal B C)) := @Fintype.ofFinite _ (Symbols.finite_residue _)
  obtain ⟨e, he⟩ := crt_representatives B C hc
  unfold twistedGamma
  simp only [finsum_eq_sum_of_fintype]
  rw [norm_factor, mul_mul_mul_comm]
  congr 1
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type', ← e.sum_comp]
  apply Finset.sum_congr rfl
  intro x _
  change phase (embedding t * embedding (Quotient.out (e x)) ^ 2 / z (mulIdeal B C)) = _
  rw [twisted_phase_eq (mulIdeal B C) t (Quotient.out (e x))
    (g C * Quotient.out x.1 + g B * Quotient.out x.2)
    ((Ideal.Quotient.mk_out _).trans (he x))]
  let a := Quotient.out x.1
  let b := Quotient.out x.2
  change phase (embedding t * embedding (g C * a + g B * b) ^ 2 / z (mulIdeal B C)) = _
  have hz : z (mulIdeal B C) = z B * z C := by
    change embedding (g (mulIdeal B C)) = _
    rw [generator_mul, map_mul]
  have hh :
      embedding t * embedding (g C * a + g B * b) ^ 2 / z (mulIdeal B C) =
      embedding (t * g C) * embedding a ^ 2 / z B +
        embedding (t * g B) * embedding b ^ 2 / z C + embedding (2 * t * a * b) := by
    rw [hz]
    simp only [map_add, map_mul, map_ofNat]
    field_simp [generator_embedding_ne_zero B, generator_embedding_ne_zero C]
    <;> ring
  rw [hh, phase_add, phase_add, phase_integral, mul_one]

private lemma prime_twist (P : NonzeroIdeal) (hp : P.val.IsPrime) (ho : oddIdeal P)
    (t : Integer) (ht : mk P t ≠ 0) :
    twistedGamma P t = quadraticSymbol P t * quadraticGauss P := by
  letI : P.val.IsMaximal := (Residue.prime_residue P hp).1
  letI : Finite (R P) := Symbols.finite_residue P
  letI : Fintype (R P) := Fintype.ofFinite _
  unfold twistedGamma quadraticGauss
  simp only [finsum_eq_sum_of_fintype]
  rw [mul_left_comm, prime_symbol_eq P hp ho]
  congr 1
  calc
    _ = ∑ x : R P, phaseChar P (mk P t * x ^ 2) := by
      apply Finset.sum_congr rfl
      intro x _
      have hx : mk P (t * Quotient.out x ^ 2) = mk P t * x ^ 2 := by
        rw [map_mul, map_pow, Ideal.Quotient.mk_out]
      rw [← hx]
      change _ = residuePhase P (mk P (t * Quotient.out x ^ 2))
      rw [Symbols.residue_phase_mk, map_mul, map_pow]
    _ = (quadraticChar (R P) (mk P t) : ℂ) *
        ∑ y : R P, (quadraticChar (R P) y : ℂ) * phaseChar P y :=
      quadratic_phase_sum (char_ne_two hp ho) (phaseChar P) (phaseChar_primitive P hp) ht
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro x _
      rw [prime_symbol_eq P hp ho, Ideal.Quotient.mk_out]
      rfl

private lemma quadratic_den_mul (B C : NonzeroIdeal) (a : Integer) :
    quadraticSymbol (mulIdeal B C) a = quadraticSymbol B a * quadraticSymbol C a :=
  Symbols.symbol_mul_denominator 2 1 B C _ a rfl

private lemma odd_induction {M : NonzeroIdeal → Prop}
    (unit : ∀ I : NonzeroIdeal, I.val = ⊤ → M I)
    (step : ∀ P I : NonzeroIdeal, P.val.IsPrime → oddIdeal P → oddIdeal I →
      M I → M (mulIdeal P I)) (I : NonzeroIdeal) (ho : oddIdeal I) : M I := by
  let motive (J : Ideal Integer) := ∀ (hJ : J ≠ ⊥), oddIdeal ⟨J, hJ⟩ → M ⟨J, hJ⟩
  apply UniqueFactorizationMonoid.induction_on_prime (P := motive) I.val _ _ _ I.property ho
  · intro hn
    exact (hn rfl).elim
  · intro J hJ hn _
    exact unit ⟨J, hn⟩ (Ideal.isUnit_iff.mp hJ)
  · intro J P hJ hP ih hn hodd
    let A : NonzeroIdeal := ⟨P, hP.ne_zero⟩
    let B : NonzeroIdeal := ⟨J, hJ⟩
    exact step A B (Ideal.isPrime_of_prime hP)
      (odd_of_le Ideal.mul_le_left hodd) (odd_of_le Ideal.mul_le_right hodd)
      (ih hJ (odd_of_le Ideal.mul_le_right hodd))

private lemma quadratic_num_mul (I : NonzeroIdeal) (ho : oddIdeal I) (a b : Integer) :
    quadraticSymbol I (a * b) = quadraticSymbol I a * quadraticSymbol I b := by
  refine odd_induction (M := fun J => quadraticSymbol J (a * b) =
    quadraticSymbol J a * quadraticSymbol J b) ?_ ?_ I ho
  · intro I hI
    simp [quadraticSymbol, Symbols.symbol_unit_denominator 2 I 1 _ hI]
  · intro P I hp hP hI ih
    letI := (Residue.prime_residue P hp).1
    letI : Finite (R P) := Symbols.finite_residue P
    letI : Fintype (R P) := Fintype.ofFinite _
    simp only [quadratic_den_mul, ih, prime_symbol_eq P hp hP, map_mul, Int.cast_mul]
    ring

private lemma generator_odd (I : NonzeroIdeal) (ho : oddIdeal I) : QuadraticSpec.odd (g I) := by
  exact unit_mk_of_coprime (by rw [generator_spec, sup_comm]; exact ho)

private lemma quadraticGauss_mul (B C : NonzeroIdeal) (hB : oddIdeal B) (hC : oddIdeal C)
    (hc : B.val ⊔ C.val = ⊤) :
    quadraticGauss (mulIdeal B C) =
      (quadraticSymbol B (g C) * quadraticSymbol C (g B)) * (quadraticGauss B * quadraticGauss C) := by
  letI : Fintype (R B) := @Fintype.ofFinite _ (Symbols.finite_residue B)
  letI : Fintype (R C) := @Fintype.ofFinite _ (Symbols.finite_residue C)
  letI : Fintype (R (mulIdeal B C)) := @Fintype.ofFinite _ (Symbols.finite_residue _)
  obtain ⟨e, he⟩ := crt_representatives B C hc
  unfold quadraticGauss
  simp only [finsum_eq_sum_of_fintype]
  rw [norm_factor]
  rw [show ∀ a b c d f : ℂ, f * ((a * b) * (c * d)) = (a * c) * (f * (b * d)) by
    intros; ring]
  congr 1
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type', Finset.mul_sum, ← e.sum_comp]
  apply Finset.sum_congr rfl
  intro x _
  let a := Quotient.out x.1
  let b := Quotient.out x.2
  let r := g C * a + g B * b
  have hr : mk (mulIdeal B C) r = e x := (he x).symm
  have hqb : mk B r = mk B (g C * a) := by
    simp [r, map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (generator_mem B)]
  have hqc : mk C r = mk C (g B * b) := by
    simp [r, map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (generator_mem C)]
  have hphase : residuePhase (mulIdeal B C) (e x) = residuePhase B x.1 * residuePhase C x.2 := by
    rw [← hr, Symbols.residue_phase_mk, ← Ideal.Quotient.mk_out x.1, ← Ideal.Quotient.mk_out x.2,
      Symbols.residue_phase_mk, Symbols.residue_phase_mk, ← phase_add]
    congr 1
    change embedding r / z (mulIdeal B C) = embedding a / z B + embedding b / z C
    have hz : z (mulIdeal B C) = z B * z C := by
      change embedding (g (mulIdeal B C)) = _
      rw [generator_mul, map_mul]
    rw [hz]
    simp only [r, map_add, map_mul]
    field_simp [generator_embedding_ne_zero B, generator_embedding_ne_zero C] <;> ring
  change quadraticSymbol (mulIdeal B C) (Quotient.out (e x)) * residuePhase _ (e x) = _
  rw [show quadraticSymbol (mulIdeal B C) (Quotient.out (e x)) =
    quadraticSymbol (mulIdeal B C) r from Symbols.symbol_mk_eq 2 (mulIdeal B C) 1 _ _
      ((Ideal.Quotient.mk_out _).trans hr.symm)]
  rw [quadratic_den_mul, hphase,
    show quadraticSymbol B r = quadraticSymbol B (g C * a) from Symbols.symbol_mk_eq 2 B 1 _ _ hqb,
    show quadraticSymbol C r = quadraticSymbol C (g B * b) from Symbols.symbol_mk_eq 2 C 1 _ _ hqc,
    quadratic_num_mul B hB, quadratic_num_mul C hC]
  change (quadraticSymbol B (g C) * quadraticSymbol B a) *
      (quadraticSymbol C (g B) * quadraticSymbol C b) * (residuePhase B x.1 * residuePhase C x.2) =
    (quadraticSymbol B (g C) * quadraticSymbol C (g B)) *
      ((quadraticSymbol B a * residuePhase B x.1) * (quadraticSymbol C b * residuePhase C x.2))
  ring

private lemma generator_unit (I : NonzeroIdeal) (hI : I.val = ⊤) : g I = 1 := by
  symm
  apply (Eis.normalized_generator_spec I).2
  refine ⟨?_, ⟨0, 1, ?_, by simp⟩⟩
  · rw [hI, principal, Ideal.span_singleton_one]
  · simp [IsPrimary]

private lemma twistedGamma_unit (I : NonzeroIdeal) (hI : I.val = ⊤) (t : Integer) :
    twistedGamma I t = 1 := by
  letI : Subsingleton (R I) := Ideal.Quotient.subsingleton_iff.mpr hI
  letI : Unique (R I) := ⟨⟨mk I 0⟩, fun _ => Subsingleton.elim _ _⟩
  have hn : idealNorm I = 1 := Nat.card_unique
  unfold twistedGamma
  rw [hn, finsum_eq_single _ (mk I 0) (fun x hx => (hx (Subsingleton.elim _ _)).elim)]
  rw [twisted_phase_eq I t _ 0 (Ideal.Quotient.mk_out _)]
  simp [phase, trace, additivePhase]

private lemma quadraticGauss_unit (I : NonzeroIdeal) (hI : I.val = ⊤) :
    quadraticGauss I = 1 := by
  letI : Subsingleton (R I) := Ideal.Quotient.subsingleton_iff.mpr hI
  letI : Unique (R I) := ⟨⟨mk I 0⟩, fun _ => Subsingleton.elim _ _⟩
  have hn : idealNorm I = 1 := Nat.card_unique
  unfold quadraticGauss
  rw [hn, finsum_eq_single _ (mk I 0) (fun x hx => (hx (Subsingleton.elim _ _)).elim)]
  rw [Symbols.residue_phase_mk]
  simp [quadraticSymbol, Symbols.symbol_unit_denominator 2 I 1 _ hI,
    phase, trace, additivePhase]

/-- The prime above three satisfies the odd-prime hypotheses of the Gauss identities. -/
theorem ramifiedPrime_odd (P : NonzeroIdeal) (hP : P.val = principal ramifiedInteger) :
    P.val.IsPrime ∧ oddIdeal P := by
  constructor
  · rw [hP]
    exact Eis.ramified_prime.2.2.2.2.1
  · unfold oddIdeal
    rw [hP, ← Ideal.isCoprime_iff_sup_eq, principal, principal, Ideal.isCoprime_span_singleton_iff]
    exact ⟨-ramifiedInteger, -1, by decide⟩

private lemma coprime_generators (B C : NonzeroIdeal) :
    IsCoprime (g B) (g C) ↔ B.val ⊔ C.val = ⊤ := by
  rw [← Ideal.isCoprime_span_singleton_iff, ← principal, ← principal, generator_spec,
    generator_spec, Ideal.isCoprime_iff_sup_eq]

private lemma not_zero_of_coprime (P : NonzeroIdeal) (hp : P.val.IsPrime)
    (t : Integer) (ht : IsCoprime (g P) t) : mk P t ≠ 0 := by
  rw [← Ideal.isCoprime_span_singleton_iff, ← principal, ← principal, generator_spec,
    Ideal.isCoprime_iff_sup_eq] at ht
  letI := (Residue.prime_residue P hp).1
  exact (unit_mk_of_coprime ht).ne_zero

private def idealOfFactors (s : Finset NonzeroIdeal) : NonzeroIdeal :=
  ⟨∏ P ∈ s, P.val, Finset.prod_ne_zero_iff.mpr fun P _ => P.property⟩

private lemma factor_insert {P : NonzeroIdeal} {s : Finset NonzeroIdeal} (h : P ∉ s) :
    idealOfFactors (insert P s) = mulIdeal P (idealOfFactors s) :=
  Subtype.ext (Finset.prod_insert h)

private lemma factor_generator (s : Finset NonzeroIdeal) :
    g (idealOfFactors s) = ∏ P ∈ s, g P := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, generator_unit _ (by simp [idealOfFactors, Ideal.one_eq_top])]
  | insert P s hn ih => rw [factor_insert hn, generator_mul, ih, Finset.prod_insert hn]

private lemma factor_coprime (P : NonzeroIdeal) (s : Finset NonzeroIdeal)
    (hP : P.val.IsPrime) (hp : P ∉ s) (hs : ∀ Q ∈ s, Q.val.IsPrime) :
    P.val ⊔ (idealOfFactors s).val = ⊤ := by
  rw [sup_comm]
  apply Ideal.prod_sup_eq_top
  intro Q hQ
  exact (Residue.prime_residue Q (hs Q hQ)).1.coprime_of_ne
    (Residue.prime_residue P hP).1 (fun h => hp ((Subtype.ext h : Q = P) ▸ hQ))

private lemma factor_odd (s : Finset NonzeroIdeal) (h : ∀ P ∈ s, oddIdeal P) :
    oddIdeal (idealOfFactors s) :=
  Ideal.prod_sup_eq_top h

/-- The factor-set formulation of the Gauss identities applies to every odd squarefree ideal. -/
theorem oddPrimeFactors_of_squarefree (I : NonzeroIdeal) (ho : oddIdeal I)
    (hs : Squarefree I.val) : ∃ s : Finset NonzeroIdeal, OddPrimeFactors I s := by
  let m := UniqueFactorizationMonoid.normalizedFactors I.val
  have nodup : m.Nodup :=
    (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors I.property).mp hs
  let inner (P : m.toFinset) : NonzeroIdeal :=
    ⟨P.val, by
      intro h
      have hm : P.val ∈ m := Multiset.mem_toFinset.mp P.property
      rw [h] at hm
      exact UniqueFactorizationMonoid.zero_notMem_normalizedFactors I.val hm⟩
  let liftPrime : (m.toFinset : Set (Ideal Integer)) ↪ NonzeroIdeal :=
    ⟨inner, fun _ _ h => Subtype.ext (congrArg (fun P : NonzeroIdeal => P.val) h)⟩
  refine ⟨m.toFinset.attach.map liftPrime, ?_, ?_⟩
  · intro P hp
    obtain ⟨Q, _, rfl⟩ := Finset.mem_map.mp hp
    have hQ := (Ideal.mem_normalizedFactors_iff I.property).mp (Multiset.mem_toFinset.mp Q.property)
    exact ⟨hQ.1, odd_of_le hQ.2 ho⟩
  · rw [Finset.prod_map]
    change I.val = ∏ P ∈ m.toFinset.attach, (P.val : Ideal Integer)
    calc
      I.val = ∏ P ∈ m.toFinset, id P := by
        rw [← Finset.prod_val]
        rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr nodup]
        exact (Ideal.prod_normalizedFactors_eq_self I.property).symm
      _ = _ := (Finset.prod_attach m.toFinset id).symm

private lemma twist_squarefree (s : Finset NonzeroIdeal)
    (hs : ∀ P ∈ s, P.val.IsPrime ∧ oddIdeal P) (t : Integer)
    (ht : IsCoprime (g (idealOfFactors s)) t) :
    twistedGamma (idealOfFactors s) t =
      quadraticSymbol (idealOfFactors s) t * quadraticGauss (idealOfFactors s) := by
  induction s using Finset.induction_on generalizing t with
  | empty =>
    have h : (idealOfFactors ∅).val = ⊤ := by simp [idealOfFactors, Ideal.one_eq_top]
    rw [twistedGamma_unit _ h, quadraticGauss_unit _ h]
    simp [quadraticSymbol, Symbols.symbol_unit_denominator 2 (idealOfFactors ∅) 1 _ h]
  | insert P s hn ih =>
    have hP := hs P (Finset.mem_insert_self _ _)
    have hS Q (hQ : Q ∈ s) := hs Q (Finset.mem_insert_of_mem hQ)
    let B := idealOfFactors s
    have hc : P.val ⊔ B.val = ⊤ := factor_coprime P s hP.1 hn fun Q hQ => (hS Q hQ).1
    have hB : oddIdeal B := factor_odd s fun Q hQ => (hS Q hQ).2
    rw [factor_insert hn, generator_mul, IsCoprime.mul_left_iff] at ht
    have hpc := (coprime_generators P B).mpr hc
    rw [factor_insert hn, twistedGamma_mul P B hc,
      prime_twist P hP.1 hP.2 _ (not_zero_of_coprime P hP.1 _ (ht.1.mul_right hpc)),
      ih hS _ (ht.2.mul_right hpc.symm), quadraticGauss_mul P B hP.2 hB hc,
      quadratic_den_mul, quadratic_num_mul P hP.2, quadratic_num_mul B hB]
    ring

private lemma quadratic_one (I : NonzeroIdeal) (ho : oddIdeal I) : quadraticSymbol I 1 = 1 := by
  refine odd_induction (M := fun J => quadraticSymbol J 1 = 1) ?_ ?_ I ho
  · intro I h
    exact Symbols.symbol_unit_denominator 2 I 1 _ h
  · intro P J hp hP _ hj
    rw [quadratic_den_mul, hj, mul_one, prime_symbol_eq P hp hP, map_one, map_one, Int.cast_one]

theorem gauss_conditional (hd : QuadraticSpec.phaseDescentStatement) : gaussStatement := by
  intro I s h
  have he : I = idealOfFactors s := Subtype.ext h.2
  have ho : oddIdeal (idealOfFactors s) := factor_odd s fun P hP => (h.1 P hP).2
  rw [he, ← twistedGamma_one hd]
  rw [twist_squarefree s h.1 1 isCoprime_one_right, quadratic_one _ ho, one_mul]

theorem product_conditional (hd : QuadraticSpec.phaseDescentStatement) : productStatement := by
  intro I s h
  have he : I = idealOfFactors s := Subtype.ext h.2
  rw [he]
  clear he
  have hs := h.1
  clear h I
  induction s using Finset.induction_on with
  | empty =>
    rw [← twistedGamma_one hd, twistedGamma_unit, Finset.prod_empty]
    simp [idealOfFactors, Ideal.one_eq_top]
  | insert P s hn ih =>
    let B := idealOfFactors s
    have hP := hs P (Finset.mem_insert_self _ _)
    have hS Q (hQ : Q ∈ s) := hs Q (Finset.mem_insert_of_mem hQ)
    have hc : P.val ⊔ B.val = ⊤ := factor_coprime P s hP.1 hn fun Q hQ => (hS Q hQ).1
    have hB : oddIdeal B := factor_odd s fun Q hQ => (hS Q hQ).2
    have hpc := (coprime_generators P B).mpr hc
    have hb : OddPrimeFactors B s := ⟨hS, rfl⟩
    have hsplit : quadraticSymbol B (g P) = ∏ Q ∈ s, quadraticSymbol Q (g P) := by
      change quadraticSymbol (idealOfFactors s) (g P) = _
      clear * - hn
      induction s using Finset.induction_on with
      | empty => simp [quadraticSymbol, Symbols.symbol_unit_denominator 2 (idealOfFactors ∅) 1 _
          (by simp [idealOfFactors, Ideal.one_eq_top])]
      | insert Q s hQ ih =>
        rw [factor_insert hQ, quadratic_den_mul, Finset.prod_insert hQ, ih (fun h => hn (Finset.mem_insert_of_mem h))]
    rw [factor_insert hn, ← twistedGamma_one hd, twistedGamma_mul P B hc, one_mul, one_mul,
      prime_twist P hP.1 hP.2 _ (not_zero_of_coprime P hP.1 _ hpc),
      twist_squarefree s hS _ hpc.symm, ← prime_conditional hd P hP.1 hP.2,
      ← gauss_conditional hd B s hb, ih hS, hsplit,
      Finset.prod_insert hn, Finset.erase_insert hn, ← factor_generator, ← Finset.prod_mul_distrib]
    congr 1
    apply Finset.prod_congr rfl
    intro Q hQ
    have hne : P ≠ Q := fun heq => hn (heq.symm ▸ hQ)
    rw [Finset.erase_insert_of_ne hne,
      Finset.prod_insert (fun h => hn (Finset.mem_of_mem_erase h)),
      quadratic_num_mul Q (hS Q hQ).2]
    ring

theorem sextic_gauss_conditional (hd : QuadraticSpec.phaseDescentStatement) : sexticGaussStatement := by
  intro I s moduli S hs hS hI
  rw [gauss_conditional hd I s hs]
  unfold quadraticGauss normalizedGaussSum
  simp_rw [(Symbols.symbol_good_powers moduli S I hS hI _).2]

private def RecipPair (B C : NonzeroIdeal) : Prop :=
  quadraticSymbol B (g C) * quadraticSymbol C (g B) = QuadraticSpec.reciprocityValue (g B) (g C)

private lemma recip_symm (B C : NonzeroIdeal) (h : RecipPair B C) : RecipPair C B := by
  unfold RecipPair QuadraticSpec.reciprocityValue at *
  simpa only [mul_comm] using h

private lemma gamma_ne_zero (hn : QuadraticSpec.normStatement) (I : NonzeroIdeal) (h : oddIdeal I) :
    QuadraticSpec.gammaValue (g I) ≠ 0 := by
  have hgen : g I ≠ 0 := fun h => generator_embedding_ne_zero I (by simp [h])
  intro hz
  have he := hn (g I) hgen (generator_odd I h)
  rw [hz, norm_zero] at he
  exact zero_ne_one he

private lemma recip_prime (hd : QuadraticSpec.phaseDescentStatement)
    (hn : QuadraticSpec.normStatement) (P Q : NonzeroIdeal)
    (hp : P.val.IsPrime) (hq : Q.val.IsPrime) (hP : oddIdeal P) (hQ : oddIdeal Q)
    (hc : P.val ⊔ Q.val = ⊤) : RecipPair P Q := by
  have hpc := (coprime_generators P Q).mpr hc
  unfold RecipPair QuadraticSpec.reciprocityValue
  rw [eq_div_iff (mul_ne_zero (gamma_ne_zero hn P hP) (gamma_ne_zero hn Q hQ)),
    ← generator_mul, ← twistedGamma_one hd (mulIdeal P Q), twistedGamma_mul P Q hc, one_mul, one_mul,
    prime_twist P hp hP _ (not_zero_of_coprime P hp _ hpc),
    prime_twist Q hq hQ _ (not_zero_of_coprime Q hq _ hpc.symm),
    ← prime_conditional hd P hp hP, ← prime_conditional hd Q hq hQ]
  ring

private lemma recip_unit (hd : QuadraticSpec.phaseDescentStatement)
    (hn : QuadraticSpec.normStatement) (B C : NonzeroIdeal) (hB : B.val = ⊤)
    (hC : oddIdeal C) : RecipPair B C := by
  have hg : QuadraticSpec.gammaValue (g B) = 1 := by
    rw [← twistedGamma_one hd, twistedGamma_unit _ hB]
  unfold RecipPair QuadraticSpec.reciprocityValue
  rw [hg, generator_unit B hB, one_mul, one_mul, quadratic_one C hC,
    div_self (gamma_ne_zero hn C hC), mul_one]
  exact Symbols.symbol_unit_denominator 2 B 1 _ hB

private lemma recip_mul (hb : QuadraticSpec.bicharacterStatement) (A B C : NonzeroIdeal)
    (hA : oddIdeal A) (hB : oddIdeal B) (hC : oddIdeal C)
    (h₁ : RecipPair A C) (h₂ : RecipPair B C) : RecipPair (mulIdeal A B) C := by
  unfold RecipPair at *
  rw [quadratic_den_mul, generator_mul, quadratic_num_mul C hC,
    (hb.2.1 (g A) (g B) (g C) (generator_odd A hA) (generator_odd B hB) (generator_odd C hC)).1,
    ← h₁, ← h₂]
  ring

theorem reciprocity_conditional (hd : QuadraticSpec.phaseDescentStatement)
    (hn : QuadraticSpec.normStatement) (hb : QuadraticSpec.bicharacterStatement) :
    reciprocityStatement := by
  have extend (C : NonzeroIdeal) (hC : oddIdeal C)
      (hp : ∀ P : NonzeroIdeal, P.val.IsPrime → oddIdeal P →
        P.val ⊔ C.val = ⊤ → RecipPair P C)
      (B : NonzeroIdeal) (hB : oddIdeal B) : B.val ⊔ C.val = ⊤ → RecipPair B C := by
    refine odd_induction (M := fun J => J.val ⊔ C.val = ⊤ → RecipPair J C) ?_ ?_ B hB
    · intro I hI _
      exact recip_unit hd hn I C hI hC
    · intro P I hP hoP hoI ih hc
      have hh := (coprime_generators (mulIdeal P I) C).mpr hc
      rw [generator_mul, IsCoprime.mul_left_iff] at hh
      exact recip_mul hb P I C hoP hoI hC
        (hp P hP hoP ((coprime_generators P C).mp hh.1))
        (ih ((coprime_generators I C).mp hh.2))
  intro B C hB hC hc
  apply extend C hC _ B hB hc
  intro P hp hP hpc
  apply recip_symm C P
  apply extend P hP _ C hC (by rwa [sup_comm])
  intro Q hq hQ hqc
  exact recip_prime hd hn Q P hq hp hQ hP hqc

end
end LocalUniformity.Eisenstein.ZQuadratic

theorem _root_.«LocalUniformity».«Eisenstein».«ZQuadratic».«gauss» : _root_.«LocalUniformity».«Eisenstein».«QuadraticGaussSpec».«gaussStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZQuadratic».«gauss_conditional» (@_root_.«LocalUniformity».«Eisenstein».«QuadraticFormula».«phase_descent»)
theorem _root_.«LocalUniformity».«Eisenstein».«ZQuadratic».«prime» : _root_.«LocalUniformity».«Eisenstein».«QuadraticGaussSpec».«primeStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZQuadratic».«prime_conditional» (@_root_.«LocalUniformity».«Eisenstein».«QuadraticFormula».«phase_descent»)
theorem _root_.«LocalUniformity».«Eisenstein».«ZQuadratic».«prime_square» : _root_.«LocalUniformity».«Eisenstein».«QuadraticGaussSpec».«primeSquareStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZQuadratic».«prime_square_conditional» (@_root_.«LocalUniformity».«Eisenstein».«QuadraticFormula».«phase_descent»)
theorem _root_.«LocalUniformity».«Eisenstein».«ZQuadratic».«product» : _root_.«LocalUniformity».«Eisenstein».«QuadraticGaussSpec».«productStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZQuadratic».«product_conditional» (@_root_.«LocalUniformity».«Eisenstein».«QuadraticFormula».«phase_descent»)
theorem _root_.«LocalUniformity».«Eisenstein».«ZQuadratic».«reciprocity» : _root_.«LocalUniformity».«Eisenstein».«QuadraticGaussSpec».«reciprocityStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZQuadratic».«reciprocity_conditional» (@_root_.«LocalUniformity».«Eisenstein».«QuadraticFormula».«phase_descent») (@_root_.«LocalUniformity».«Eisenstein».«QuadraticFormula».«norm_gamma») (@_root_.«LocalUniformity».«Eisenstein».«QuadraticFormula».«bicharacter»)
theorem _root_.«LocalUniformity».«Eisenstein».«ZQuadratic».«sextic_gauss» : _root_.«LocalUniformity».«Eisenstein».«QuadraticGaussSpec».«sexticGaussStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZQuadratic».«sextic_gauss_conditional» (@_root_.«LocalUniformity».«Eisenstein».«QuadraticFormula».«phase_descent»)
theorem _root_.«LocalUniformity».«Eisenstein».«ZQuadratic».«supplementary» : _root_.«LocalUniformity».«Eisenstein».«QuadraticGaussSpec».«supplementaryStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZQuadratic».«supplementary_conditional»
