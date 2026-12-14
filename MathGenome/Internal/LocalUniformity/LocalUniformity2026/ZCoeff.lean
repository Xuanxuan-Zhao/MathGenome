import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZCoeff
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Recip
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZQuadratic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Batteries.Tactic.OpenPrivate

namespace LocalUniformity.Eisenstein.ZCoeff

open CoeffSpec UniqueFactorizationMonoid
open scoped BigOperators

noncomputable section
attribute [local instance] Ideal.Quotient.field

open private nonzeroIdeals_induction cubic_neg_one from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Recip
open private generator_spec generator_embedding_ne_zero phase_add from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSymbols
open private val_pos_prime val_pos_iff not_unit_residue residue_root_spec from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSymbols
open private principal_mem principal_mul from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Eis
open private valuation_eq_count mobius_eq_factors from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Eis

def G : GType := GValue
def a : aType := aValue

private theorem good_of_le {m : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    {I J : NonzeroIdeal} (h : Good m S I) (hIJ : I.val ≤ J.val) : Good m S J :=
  ⟨h.1, fun P hP hJP => h.2 P hP (hIJ.trans hJP)⟩

private theorem good_sup {m : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    {I : NonzeroIdeal} (h : Good m S I) (d : Integer) (hd : d = 2 ∨ d = 3) :
    I.val ⊔ principal d = ⊤ := by
  by_contra hn
  obtain ⟨P, hP, hp⟩ := Ideal.exists_le_maximal _ hn
  have hi : I.val ≤ P := le_sup_left.trans hp
  have hP0 : P ≠ ⊥ := fun he => I.property (le_bot_iff.mp (he ▸ hi))
  have hdP : d ∈ P := (show principal d ≤ P from le_sup_right.trans hp) (Ideal.mem_span_singleton_self d)
  apply h.2 P (h.1.2.2.2 P hP0 hP.isPrime ?_) hi
  rcases hd with rfl | rfl
  · exact Or.inl hdP
  · exact Or.inr (Or.inl hdP)

private theorem good_prime_six {m : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    {P : NonzeroIdeal} (h : Good m S P) (hP : P.val.IsPrime) : (6 : Integer) ∉ P.val := by
  have hnot : P.val ∉ S := fun hS => h.2 P.val hS le_rfl
  intro h6
  rw [show (6 : Integer) = 2 * 3 by decide] at h6
  apply hnot (h.1.2.2.2 _ P.property hP ?_)
  rcases hP.mem_or_mem h6 with h2 | h3
  · exact Or.inl h2
  · exact Or.inr (Or.inl h3)

private theorem quotient_unit (I : NonzeroIdeal) (a : Integer)
    (h : I.val ⊔ principal a = ⊤) : IsUnit (Ideal.Quotient.mk I.val a) := by
  obtain ⟨s, hs, t, ht, hst⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp h)
  obtain ⟨b, rfl⟩ := (principal_mem t a).mp ht
  apply isUnit_iff_exists_inv.mpr
  refine ⟨Ideal.Quotient.mk I.val b, ?_⟩
  have he := congrArg (Ideal.Quotient.mk I.val) hst
  rwa [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hs, zero_add, map_mul, map_one] at he

private theorem sextic_prime_apply (P : NonzeroIdeal) (hP : P.val.IsPrime)
    (A : MulChar (Integer ⧸ P.val) ℂ) (hA : ∀ x, A x = residueSymbol 6 P x)
    (j : ℤ) (a : Integer) :
    residueSymbolPower 6 P j a = (A ^ j) (Ideal.Quotient.mk P.val a) := by
  let := (Residue.prime_residue P hP).1
  rw [Symbols.symbol_prime_power 6 j P P 1 a hP (pow_one _).symm, pow_one, localSymbolPower]
  by_cases ha : a ∈ P.val
  · rw [ite_eq_left ha, Ideal.Quotient.eq_zero_iff_mem.mpr ha, (A ^ j).map_nonunit not_isUnit_zero]
  · have hu : IsUnit (Ideal.Quotient.mk P.val a) := isUnit_iff_ne_zero.mpr (fun he => ha (Ideal.Quotient.eq_zero_iff_mem.mp he))
    rw [ite_eq_right ha, ← hA]
    obtain ⟨u, hu⟩ := hu
    rw [← hu]
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg j
    · simp [MulChar.pow_apply_coe]
    · simp [MulChar.pow_apply_coe, MulChar.inv_apply_eq_inv']

private theorem sextic_power_mul {m : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    (I : NonzeroIdeal) (h : Good m S I) (j : ℤ) (a b : Integer) :
    residueSymbolPower 6 I j (a * b) =
      residueSymbolPower 6 I j a * residueSymbolPower 6 I j b := by
  revert h
  refine nonzeroIdeals_induction (fun J => Good m S J →
    residueSymbolPower 6 J j (a * b) =
      residueSymbolPower 6 J j a * residueSymbolPower 6 J j b) I ?_ ?_
  · intro J hJ _
    simp [Symbols.symbol_unit_denominator 6 J j _ hJ]
  · intro P J K hP hK ih hKgood
    have hPg := good_of_le hKgood (hK.symm ▸ Ideal.mul_le_left)
    have hJg := good_of_le hKgood (hK.symm ▸ Ideal.mul_le_right)
    obtain ⟨A, hA, _⟩ := Symbols.residue_symbol_order 6 P (Or.inr (Or.inr rfl)) hP
      (good_prime_six hPg hP)
    simp only [Symbols.symbol_mul_denominator 6 j P J K _ hK, ih hJg,
      sextic_prime_apply P hP A hA, map_mul]
    ac_rfl

private theorem sextic_one {m : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    (I : NonzeroIdeal) (h : Good m S I) (j : ℤ) : residueSymbolPower 6 I j 1 = 1 := by
  revert h
  refine nonzeroIdeals_induction (fun J => Good m S J → residueSymbolPower 6 J j 1 = 1)
    I (fun J hJ _ => Symbols.symbol_unit_denominator 6 J j 1 hJ) ?_
  intro P J K hP hK ih hKgood
  have hPg := good_of_le hKgood (hK.symm ▸ Ideal.mul_le_left)
  have hJg := good_of_le hKgood (hK.symm ▸ Ideal.mul_le_right)
  obtain ⟨A, hA, _⟩ := Symbols.residue_symbol_order 6 P (Or.inr (Or.inr rfl)) hP
    (good_prime_six hPg hP)
  rw [Symbols.symbol_mul_denominator 6 j P J K _ hK, sextic_prime_apply P hP A hA,
    map_one, map_one, ih hJg, one_mul]

private theorem square_cube {m : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    (I : NonzeroIdeal) (h : Good m S I) (a : Integer) (ha : IsUnit (Ideal.Quotient.mk I.val a)) :
    sexticSymbol I a ^ 2 = cubicSymbol I a ∧ sexticSymbol I a ^ 3 = quadraticSymbol I a := by
  have hp := Symbols.symbol_good_powers m S I h.1 h.2 a
  rw [Symbols.symbol_power_of_unit 6 I 2 a ha, Symbols.symbol_power_of_unit 6 I 3 a ha,
    zpow_ofNat, zpow_ofNat] at hp
  exact hp

private theorem coprime_square_cube {m : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    {B C : NonzeroIdeal} (hB : Good m S B) (hC : Good m S C) (hBC : Coprime B C) :
    (sexticSymbol B (normalizedGenerator C)) ^ 2 = (sexticSymbol C (normalizedGenerator B)) ^ 2 ∧
      (sexticSymbol B (normalizedGenerator C)) ^ 3 = quadraticSymbol B (normalizedGenerator C) ∧
      (sexticSymbol C (normalizedGenerator B)) ^ 3 = quadraticSymbol C (normalizedGenerator B) := by
  have huB := quotient_unit B (normalizedGenerator C) (by rwa [generator_spec])
  have huC := quotient_unit C (normalizedGenerator B) (by rwa [generator_spec, sup_comm])
  obtain ⟨hb2, hb3⟩ := square_cube B hB _ huB
  obtain ⟨hc2, hc3⟩ := square_cube C hC _ huC
  have he := Recip.cubic_reciprocity C B _ _ (generator_spec C) (generator_spec B)
    (Eis.normalized_generator_primary C (good_sup hC 3 (Or.inr rfl)))
    (Eis.normalized_generator_primary B (good_sup hB 3 (Or.inr rfl))) (sup_comm B.val C.val ▸ hBC)
  exact ⟨hb2.trans (he.trans hc2.symm), hb3, hc3⟩

private theorem sextic_pow_six {m : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    {I : NonzeroIdeal} (hI : Good m S I) (a : Integer) (ha : IsUnit (Ideal.Quotient.mk I.val a)) :
    sexticSymbol I a ^ 6 = 1 := by
  have hpow := Symbols.symbol_power_of_unit 6 I 6 a ha
  rw [zpow_ofNat] at hpow
  rw [← show residueSymbolPower 6 I 1 a ^ 6 = sexticSymbol I a ^ 6 from rfl, ← hpow]
  unfold residueSymbolPower
  apply finprod_eq_one_of_forall_eq_one
  intro P
  by_cases hv : idealValuation P.val I = 0
  · simp [hv]
  have hp := val_pos_prime P I (Nat.pos_of_ne_zero hv)
  have hIP := (val_pos_iff P I hp).mp (Nat.pos_of_ne_zero hv)
  have h6 := good_prime_six (good_of_le hI hIP) hp
  have hn : a ∉ P.val :=
    fun hm => (not_unit_residue I a).mpr ⟨P, hp, hIP, hm⟩ ha
  have hx := fun he => hn (Ideal.Quotient.eq_zero_iff_mem.mp he)
  have hr := (residue_root_spec (Or.inr (Or.inr rfl)) hp h6 hx).1
  rw [localSymbolPower, ite_eq_right hn, zpow_ofNat, residueSymbol, ← map_pow, hr, map_one, one_pow]

theorem sextic_reciprocity : sexticReciprocityStatement := by
  have hquad := ZQuadratic.reciprocity
  intro m S B C hB hC hBC
  have huC := quotient_unit C (normalizedGenerator B) (by rwa [generator_spec, sup_comm])
  obtain ⟨he, hB3, hC3⟩ := coprime_square_cube hB hC hBC
  rw [← hquad B C (good_sup hB 2 (Or.inl rfl)) (good_sup hC 2 (Or.inl rfl)) hBC, ← hB3, ← hC3]
  have h6 := sextic_pow_six hC _ huC
  have hne : sexticSymbol C (normalizedGenerator B) ≠ 0 := by
    intro h
    simp [h] at h6
  apply (div_eq_iff hne).2
  calc
    sexticSymbol B (normalizedGenerator C) =
        sexticSymbol B (normalizedGenerator C) *
          sexticSymbol C (normalizedGenerator B) ^ 6 := by rw [h6, mul_one]
    _ = sexticSymbol B (normalizedGenerator C) ^ 3 *
          sexticSymbol C (normalizedGenerator B) ^ 3 *
          sexticSymbol C (normalizedGenerator B) := by
      conv_rhs => rw [pow_succ' _ 2, he]
      ring


private theorem twoIdeal_eq : twoIdeal.val = principal 2 := by
  change principal (-2) = principal 2
  exact Ideal.span_singleton_neg 2

private theorem primary_neg_two : IsPrimary (-2) := by
  change (-2 : Integer) - 1 ∈ principal 3
  rw [show (-2 : Integer) - 1 = -3 by decide]
  exact (principal 3).neg_mem (Ideal.mem_span_singleton_self 3)

theorem symbol_four : symbolFourStatement := by
  intro m S I hI
  have hu : IsUnit (Ideal.Quotient.mk I.val (-2)) := quotient_unit I _ (by change I.val ⊔ twoIdeal.val = ⊤; rw [twoIdeal_eq]; exact good_sup hI 2 (Or.inl rfl))
  obtain ⟨he, _⟩ := square_cube I hI (-2) hu
  calc
    sexticSymbol I 4 = sexticSymbol I (-2) ^ 2 := by
      rw [show (4 : Integer) = (-2) * (-2) by decide, sexticSymbol, sextic_power_mul I hI, pow_two]
      rfl
    _ = cubicSymbol I (-2) := he
    _ = cubicSymbol twoIdeal (normalizedGenerator I) := by
      apply Recip.cubic_reciprocity twoIdeal I _ _ rfl (generator_spec I) primary_neg_two
        (Eis.normalized_generator_primary I (good_sup hI 3 (Or.inr rfl)))
      rw [twoIdeal_eq, sup_comm]
      exact good_sup hI 2 (Or.inl rfl)

private def unitIdeal : NonzeroIdeal := ⟨⊤, top_ne_bot⟩

private theorem generator_unitIdeal : normalizedGenerator unitIdeal = 1 := by
  refine Eq.symm <| (Eis.normalized_generator_spec unitIdeal).2 1 ⟨?_, 0, 1, ?_, by simp⟩
  · exact Ideal.span_singleton_one
  · simp [IsPrimary]

private theorem good_gamma_ne_zero {m : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    (hquad : QuadraticGaussSpec.reciprocityStatement) (I : NonzeroIdeal) (hI : Good m S I) :
    QuadraticSpec.gammaValue (normalizedGenerator I) ≠ 0 := by
  have he := hquad I unitIdeal (good_sup hI 2 (Or.inl rfl))
    (top_sup_eq _) (sup_top_eq _)
  have hq : quadraticSymbol I 1 = 1 := by
    rw [← (Symbols.symbol_good_powers m S I hI.1 hI.2 1).2, sextic_one I hI]
  have ht : quadraticSymbol unitIdeal (normalizedGenerator I) = 1 :=
    Symbols.symbol_unit_denominator 2 unitIdeal 1 _ rfl
  rw [generator_unitIdeal, hq, ht, one_mul] at he
  intro hz
  simp [QuadraticSpec.reciprocityValue, hz] at he

theorem G_mul : GMulStatement := by
  have hquad := ZQuadratic.reciprocity
  intro m S B C K hB hC hK
  have h1 := good_gamma_ne_zero hquad B hB
  have h2 := good_gamma_ne_zero hquad C hC
  unfold GValue QuadraticSpec.reciprocityValue
  rw [Eis.normalized_generator_mul B C K hK, sexticSymbol, Symbols.symbol_mul_denominator 6 1 B C K 4 hK,
    star_mul]
  change star (sexticSymbol C 4) * star (sexticSymbol B 4) * _ = _
  field_simp


private theorem generator_mk_zero (I : NonzeroIdeal) :
    Ideal.Quotient.mk I.val (normalizedGenerator I) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (generator_spec I ▸
    Ideal.mem_span_singleton_self (normalizedGenerator I))

private theorem sum_representative_crt (B C K : NonzeroIdeal) (hBC : Coprime B C)
    (hK : K.val = B.val * C.val) :
    Function.Bijective
      (fun p : (Integer ⧸ B.val) × (Integer ⧸ C.val) =>
        Ideal.Quotient.mk K.val
          (normalizedGenerator C * Quotient.out p.1 + normalizedGenerator B * Quotient.out p.2)) := by
  let e := (Ideal.quotEquivOfEq hK).trans
    (Ideal.quotientMulEquivQuotientProd B.val C.val (Ideal.isCoprime_iff_sup_eq.mpr hBC))
  have huB := quotient_unit B (normalizedGenerator C) (by rwa [generator_spec])
  have huC := quotient_unit C (normalizedGenerator B) (by rwa [generator_spec, sup_comm])
  let f := Equiv.prodCongr huB.unit.mulLeft huC.unit.mulLeft
  have he : (fun p : (Integer ⧸ B.val) × (Integer ⧸ C.val) =>
        e (Ideal.Quotient.mk K.val
          (normalizedGenerator C * Quotient.out p.1 + normalizedGenerator B * Quotient.out p.2))) =
      f := by
    funext p
    ext <;> simp [e, f, generator_mk_zero]
  have hf : (fun p : (Integer ⧸ B.val) × (Integer ⧸ C.val) =>
        Ideal.Quotient.mk K.val
          (normalizedGenerator C * Quotient.out p.1 + normalizedGenerator B * Quotient.out p.2)) =
      e.symm ∘ f := by
    funext p
    rw [Function.comp_apply, ← congrFun he p, RingEquiv.symm_apply_apply]
  rw [hf]
  exact e.symm.bijective.comp f.bijective

set_option maxHeartbeats 800000 in
theorem gauss_mul : gaussMulStatement := by
  classical
  intro m S B C K hB hC _ _ hBC hK j
  let := Symbols.finite_residue B
  let := Fintype.ofFinite (Integer ⧸ B.val)
  let := Symbols.finite_residue C
  let := Fintype.ofFinite (Integer ⧸ C.val)
  let := Symbols.finite_residue K
  let := Fintype.ofFinite (Integer ⧸ K.val)
  let b := normalizedGenerator B
  let c := normalizedGenerator C
  let r (p : (Integer ⧸ B.val) × (Integer ⧸ C.val)) :=
    c * Quotient.out p.1 + b * Quotient.out p.2
  let e : (Integer ⧸ B.val) × (Integer ⧸ C.val) ≃ Integer ⧸ K.val :=
    Equiv.ofBijective (fun p => Ideal.Quotient.mk K.val (r p)) (sum_representative_crt B C K hBC hK)
  have hn : idealNorm K = idealNorm B * idealNorm C := by
    simpa only [idealNorm, Nat.card_eq_fintype_card, Fintype.card_prod] using
      (Fintype.card_congr e).symm
  let F (I : NonzeroIdeal) (x : Integer ⧸ I.val) :=
    residueSymbolPower 6 I j (Quotient.out x) * residuePhase I x
  have hterm (p : (Integer ⧸ B.val) × (Integer ⧸ C.val)) :
      F K (e p) = (residueSymbolPower 6 B j c * residueSymbolPower 6 C j b) *
        (F B p.1 * F C p.2) := by
    have hrep : Ideal.Quotient.mk K.val (Quotient.out (e p)) =
        Ideal.Quotient.mk K.val (r p) := Ideal.Quotient.mk_out (e p)
    have hb : Ideal.Quotient.mk B.val (r p) =
        Ideal.Quotient.mk B.val (c * Quotient.out p.1) := by
      simp [r, b, generator_mk_zero]
    have hc : Ideal.Quotient.mk C.val (r p) =
        Ideal.Quotient.mk C.val (b * Quotient.out p.2) := by
      simp [r, c, generator_mk_zero]
    have hphase : residuePhase K (e p) = residuePhase B p.1 * residuePhase C p.2 := by
      change residuePhase K (Ideal.Quotient.mk K.val (r p)) = _
      rw [Symbols.residue_phase_mk, ← Ideal.Quotient.mk_out p.1, ← Ideal.Quotient.mk_out p.2,
        Symbols.residue_phase_mk, Symbols.residue_phase_mk, Eis.normalized_generator_mul B C K hK]
      rw [show normalizedGenerator B = b from rfl, show normalizedGenerator C = c from rfl]
      dsimp only [r]
      rw [map_add, map_mul, map_mul, map_mul, add_div]
      have hbe : embedding b ≠ 0 := generator_embedding_ne_zero B
      have hce : embedding c ≠ 0 := generator_embedding_ne_zero C
      rw [show embedding c * embedding (Quotient.out p.1) / (embedding b * embedding c) =
          embedding (Quotient.out p.1) / embedding b by field_simp,
        show embedding b * embedding (Quotient.out p.2) / (embedding b * embedding c) =
          embedding (Quotient.out p.2) / embedding c by field_simp]
      exact phase_add _ _
    unfold F
    rw [Symbols.symbol_mk_eq 6 K j _ _ hrep, Symbols.symbol_mul_denominator 6 j B C K _ hK,
      Symbols.symbol_mk_eq 6 B j _ _ hb, Symbols.symbol_mk_eq 6 C j _ _ hc,
      sextic_power_mul B hB, sextic_power_mul C hC, hphase]
    ring
  have hs : ∑ x, F K x =
      (residueSymbolPower 6 B j c * residueSymbolPower 6 C j b) *
        ((∑ x, F B x) * ∑ x, F C x) := by
    rw [← e.sum_comp (F K)]
    calc
      _ = ∑ p : (Integer ⧸ B.val) × (Integer ⧸ C.val),
          (residueSymbolPower 6 B j c * residueSymbolPower 6 C j b) * (F B p.1 * F C p.2) :=
        by
          apply Finset.sum_congr rfl
          intro p _
          exact hterm p
      _ = _ := by
        rw [← Finset.mul_sum, Fintype.sum_prod_type]
        congr 1
        simp_rw [← Finset.mul_sum]
        rw [← Finset.sum_mul]
  unfold normalizedGaussSum
  simp only [finsum_eq_sum_of_fintype]
  change _ * (∑ x, F K x) = _ * _ * (_ * ∑ x, F B x) * (_ * ∑ x, F C x)
  rw [hs, hn, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), Complex.ofReal_mul, mul_inv]
  ring

private theorem angular_mul (z w : ℂ) : angular (z * w) = angular z * angular w := by
  simp only [angular, norm_mul, Complex.ofReal_mul, div_mul_div_comm]

theorem a_mul : aMulStatement := by
  intro m S B C K hB hC hBs hCs hBC hK
  have ht := gauss_mul m S B C K hB hC hBs hCs hBC hK 2
  have huB := quotient_unit B (normalizedGenerator C) (by rwa [generator_spec])
  have huC := quotient_unit C (normalizedGenerator B) (by rwa [generator_spec, sup_comm])
  have he := (coprime_square_cube hB hC hBC).1
  rw [Symbols.symbol_power_of_unit 6 B 2 _ huB, Symbols.symbol_power_of_unit 6 C 2 _ huC,
    zpow_ofNat, zpow_ofNat] at ht
  unfold aValue
  rw [Eis.normalized_generator_mul B C K hK, map_mul, angular_mul, star_mul, ht]
  change _ * (sexticSymbol B (normalizedGenerator C) ^ 2 *
    sexticSymbol C (normalizedGenerator B) ^ 2 * _ * _) = _
  rw [he]
  ring


private theorem idealNorm_sqrt (I : NonzeroIdeal) :
    Real.sqrt (idealNorm I : ℝ) = ‖embedding (normalizedGenerator I)‖ := by
  have hn : normalizedGenerator I ≠ 0 := by
    intro hz
    exact I.property (by rw [← generator_spec, hz]; exact Ideal.span_singleton_eq_bot.mpr rfl)
  have he := Eis.norm_index _ hn
  rw [generator_spec] at he
  rw [idealNorm, he, normSquared, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]

private theorem norm_angular_generator (I : NonzeroIdeal) :
    ‖angular (embedding (normalizedGenerator I))‖ = 1 := by
  simp [angular,
    norm_ne_zero_iff.mpr (generator_embedding_ne_zero I)]

private theorem normalized_prime_gauss (P : NonzeroIdeal) (hp : P.val.IsPrime)
    (A : MulChar (Integer ⧸ P.val) ℂ) (hA : ∀ x, A x = residueSymbol 6 P x) (j : ℤ) :
    normalizedGaussSum P j =
      (Real.sqrt (idealNorm P : ℝ) : ℂ)⁻¹ * primeGaussSum P (A ^ j) := by
  unfold normalizedGaussSum primeGaussSum
  congr 1
  apply finsum_congr
  intro x
  rw [sextic_prime_apply P hp A hA, Ideal.Quotient.mk_out]

private theorem nontrivial_pow {R : Type*} [CommMonoid R] {A : R}
    (ho : orderOf A = 6) {k : ℕ} (hk : 0 < k) (hk6 : k < 6) : A ^ k ≠ 1 := by
  intro he
  have hd := orderOf_dvd_of_pow_eq_one he
  rw [ho] at hd
  exact (not_le_of_gt hk6) (Nat.le_of_dvd hk hd)

private theorem normalizedGaussNormPrime {m : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    (P : NonzeroIdeal) (hP : P.val.IsPrime) (h : Good m S P) :
    ‖normalizedGaussSum P 2‖ = 1 := by
  obtain ⟨A, hA, ho⟩ := Symbols.residue_symbol_order 6 P (Or.inr (Or.inr rfl)) hP
    (good_prime_six h hP)
  have hn := Symbols.prime_gauss_norm P hP (A ^ 2) (nontrivial_pow ho (by decide) (by decide))
  rw [normalized_prime_gauss P hP A hA, zpow_ofNat, norm_mul, norm_inv, idealNorm_sqrt,
    Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  have ht : ‖primeGaussSum P (A ^ 2)‖ = ‖embedding (normalizedGenerator P)‖ := by
    rw [← idealNorm_sqrt, ← hn, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  rw [ht, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (generator_embedding_ne_zero P))]

private theorem normalizedGaussUnit (I : NonzeroIdeal) (hI : I.val = ⊤) (j : ℤ) :
    normalizedGaussSum I j = 1 := by
  have hU : I = unitIdeal := Subtype.ext hI
  subst I
  have : Subsingleton (Integer ⧸ unitIdeal.val) := Ideal.Quotient.subsingleton_iff.mpr rfl
  let := Fintype.ofFinite (Integer ⧸ unitIdeal.val)
  have hc : Fintype.card (Integer ⧸ unitIdeal.val) = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨0, fun _ => Subsingleton.elim _ _⟩
  have hcard : idealNorm unitIdeal = 1 := by
    rw [idealNorm, Nat.card_eq_fintype_card, hc]
  rw [Symbols.normalized_gauss_eq_sum unitIdeal j (fun _ => 0) (fun _ => Subsingleton.elim _ _)]
  simp [hcard, hc, Symbols.symbol_unit_denominator 6 unitIdeal j 0 rfl, phase, trace, additivePhase]

private theorem squarefree_step {P J K : NonzeroIdeal} (hP : P.val.IsPrime)
    (hK : K.val = P.val * J.val) (hs : CoeffSpec.Squarefree K) :
    CoeffSpec.Squarefree P ∧ CoeffSpec.Squarefree J ∧ Coprime P J := by
  classical
  have hp := Ideal.prime_of_isPrime P.property hP
  have hc (Q : Ideal Integer) :
      idealValuation Q K = (if Q = P.val then 1 else 0) + idealValuation Q J := by
    change Eis.idealValuation Q K = _ + Eis.idealValuation Q J
    rw [valuation_eq_count Q K, hK, normalizedFactors_mul P.property J.property,
      normalizedFactors_irreducible hp.irreducible, normalize_eq, Multiset.count_add,
      Multiset.count_singleton, valuation_eq_count Q J]
  have hpos : idealValuation P.val J = 0 := by
    have h := hs P.val
    rw [hc, ite_eq_left rfl] at h
    omega
  refine ⟨?_, fun Q => le_trans (Nat.le_add_left _ _) ((hc Q) ▸ hs Q), ?_⟩
  · intro Q
    change Eis.idealValuation Q P ≤ 1
    rw [valuation_eq_count, normalizedFactors_irreducible hp.irreducible, normalize_eq, Multiset.count_singleton]
    split <;> omega
  · have hPmax := (Residue.prime_residue P hP).1
    by_contra hn
    have hpj : J.val ≤ P.val := sup_eq_left.mp (hPmax.eq_of_le hn le_sup_left).symm
    have h := (val_pos_iff P J hP).2 hpj
    omega

theorem a_norm : aNormStatement := by
  intro m S I
  have hn : Good m S I → CoeffSpec.Squarefree I → ‖normalizedGaussSum I 2‖ = 1 := by
    refine nonzeroIdeals_induction (fun J => Good m S J → CoeffSpec.Squarefree J →
      ‖normalizedGaussSum J 2‖ = 1) I ?_ ?_
    · intro J hJ _ _
      rw [normalizedGaussUnit J hJ, norm_one]
    · intro P J K hp hK ih hgood hs
      have hPg := good_of_le hgood (hK.symm ▸ Ideal.mul_le_left)
      have hJg := good_of_le hgood (hK.symm ▸ Ideal.mul_le_right)
      obtain ⟨hpS, hjS, hPJ⟩ := squarefree_step hp hK hs
      have hunitP := quotient_unit P (normalizedGenerator J) (by rwa [generator_spec])
      have hunitJ := quotient_unit J (normalizedGenerator P) (by rwa [generator_spec, sup_comm])
      have hnP := Complex.norm_eq_one_of_pow_eq_one (sextic_pow_six hPg _ hunitP) (by decide)
      have hnJ := Complex.norm_eq_one_of_pow_eq_one (sextic_pow_six hJg _ hunitJ) (by decide)
      rw [gauss_mul m S P J K hPg hJg hpS hjS hPJ hK 2,
        Symbols.symbol_power_of_unit 6 P 2 _ hunitP, Symbols.symbol_power_of_unit 6 J 2 _ hunitJ]
      change ‖sexticSymbol P (normalizedGenerator J) ^ (2 : ℤ) *
        sexticSymbol J (normalizedGenerator P) ^ (2 : ℤ) * _ * _‖ = _
      simp [hnP, hnJ, normalizedGaussNormPrime P hp hPg, ih hJg hjS]
  intro hg hs
  simp [aValue, norm_angular_generator, hn hg hs]


private theorem jacobi_quadratic {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (A : MulChar F ℂ) (hA : A ≠ 1) (Q : MulChar F ℂ)
    (hQ : ∀ x, Q x = (quadraticChar F x : ℂ)) :
    jacobiSum A Q = A 4 * jacobiSum A A := by
  classical
  have h2 : (2 : F) ≠ 0 := by
    intro h
    exact hF (CharP.ringChar_of_prime_eq_zero Nat.prime_two (by exact_mod_cast h))
  let e : F ≃ F :=
    ⟨fun x => 2 * x - 1, fun y => (y + 1) / 2,
      fun x => by dsimp; field_simp; ring, fun y => by dsimp; field_simp; ring⟩
  have hcount (x : F) :
      (((Finset.univ.filter fun y : F => y ^ 2 = x).card : ℕ) : ℂ) = 1 + Q x := by
    have h := quadraticChar_card_sqrts hF x
    rw [Set.toFinset_ofPred] at h
    simpa [hQ, add_comm] using congrArg (fun z : ℤ => (z : ℂ)) h
  have hs : ∑ x : F, A (1 - x) = 0 := by
    let f : F ≃ F := ⟨fun x => 1 - x, fun x => 1 - x,
      fun x => by dsimp; ring, fun x => by dsimp; ring⟩
    exact (f.sum_comp A).trans (MulChar.sum_eq_zero_of_ne_one hA)
  calc
    jacobiSum A Q = ∑ x : F, A (1 - x) * Q x := by
      let f : F ≃ F := ⟨fun x => 1 - x, fun x => 1 - x,
        fun x => by dsimp; ring, fun x => by dsimp; ring⟩
      rw [jacobiSum, ← f.sum_comp (fun x => A x * Q (1 - x))]
      exact Finset.sum_congr rfl (fun x _ => by
        change A (1 - x) * Q (1 - (1 - x)) = _
        rw [show (1 - (1 - x) : F) = x by ring])
    _ = ∑ x : F, A (1 - x) * (1 + Q x) := by
      simp only [mul_add, mul_one, Finset.sum_add_distrib, hs, zero_add]
    _ = ∑ y : F, A (1 - y ^ 2) := by
      rw [← Finset.sum_fiberwise' Finset.univ (fun y : F => y ^ 2) (fun x => A (1 - x))]
      simp only [Finset.sum_const, nsmul_eq_mul, hcount, mul_comm]
    _ = A 4 * jacobiSum A A := by
      rw [← e.sum_comp (fun y => A (1 - y ^ 2)), jacobiSum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      change A (1 - (2 * x - 1) ^ 2) = A 4 * (A x * A (1 - x))
      rw [← map_mul, ← map_mul]
      congr 1
      ring

private theorem prime_quadratic_apply (P : NonzeroIdeal) (hP : P.val.IsPrime)
    (hP2 : (2 : Integer) ∉ P.val) (A : MulChar (Integer ⧸ P.val) ℂ)
    (hA : ∀ x, A x = residueSymbol 2 P x) :
    letI := (Residue.prime_residue P hP).1
    letI := (Residue.prime_residue P hP).2.1
    letI := Fintype.ofFinite (Integer ⧸ P.val)
    letI := Classical.decEq (Integer ⧸ P.val)
    ∀ x, A x = (quadraticChar (Integer ⧸ P.val) x : ℂ) := by
  classical
  let := (Residue.prime_residue P hP).1
  let := (Residue.prime_residue P hP).2.1
  let := Fintype.ofFinite (Integer ⧸ P.val)
  have hF : ringChar (Integer ⧸ P.val) ≠ 2 := by
    intro he
    apply hP2
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simpa [he, map_ofNat] using CharP.cast_eq_zero (Integer ⧸ P.val) (ringChar (Integer ⧸ P.val))
  intro x
  by_cases hx : x = 0
  · rw [hx, quadraticChar_zero, Int.cast_zero]
    exact A.map_nonunit not_isUnit_zero
  let u : Integer := (quadraticChar (Integer ⧸ P.val) x : Integer)
  have hcard : (idealNorm P - 1) / 2 = Fintype.card (Integer ⧸ P.val) / 2 := by
    rw [idealNorm, Nat.card_eq_fintype_card]
    have := FiniteField.odd_card_of_char_ne_two hF
    omega
  have hu := (Symbols.residue_root 2 P (Or.inl rfl) hP hP2).2 x hx u
  have hu' : u = residueRoot 2 P x := hu.mp ⟨by
    rcases quadraticChar_dichotomy hx with he | he <;> simp [u, he], by
    rw [hcard]
    simpa [u] using quadraticChar_eq_pow_of_char_ne_two' hF x⟩
  rw [hA, residueSymbol, ← hu']
  exact map_intCast embedding _

open private cubic_prime_apply prime_three_not_mem from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Recip
open private prime_jacobi_eq from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSymbols

private theorem prime_sextic_even_odd {m : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    (P : NonzeroIdeal) (hp : P.val.IsPrime) (hg : Good m S P)
    (A : MulChar (Integer ⧸ P.val) ℂ) (hA : ∀ x, A x = residueSymbol 6 P x) :
    (∀ x, (A ^ 2) x = residueSymbol 3 P x) ∧
      (∀ x, (A ^ 3) x = residueSymbol 2 P x) := by
  let := (Residue.prime_residue P hp).1
  have h2 : (2 : Integer) ∉ P.val := by
    intro h
    exact good_prime_six hg hp (by rw [show (6 : Integer) = 3 * 2 by decide]; exact P.val.mul_mem_left _ h)
  have h3 := prime_three_not_mem hp (good_sup hg 3 (Or.inr rfl))
  obtain ⟨C, hC, _⟩ := Symbols.residue_symbol_order 3 P (Or.inr (Or.inl rfl)) hp h3
  obtain ⟨Q, hQ, _⟩ := Symbols.residue_symbol_order 2 P (Or.inl rfl) hp h2
  have hq (a : Integer) : quadraticSymbol P a = Q (Ideal.Quotient.mk P.val a) := by
    unfold quadraticSymbol
    rw [Symbols.symbol_prime_power 2 1 P P 1 a hp (pow_one _).symm, pow_one, localSymbolPower]
    by_cases ha : a ∈ P.val
    · rw [ite_eq_left ha, Ideal.Quotient.eq_zero_iff_mem.mpr ha, Q.map_nonunit not_isUnit_zero]
    · rw [ite_eq_right ha, zpow_one, hQ]
  constructor
  · intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have he := (Symbols.symbol_good_powers m S P hg.1 hg.2 a).1
    rwa [sextic_prime_apply P hp A hA, zpow_ofNat, cubic_prime_apply P hp C hC, hC] at he
  · intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have he := (Symbols.symbol_good_powers m S P hg.1 hg.2 a).2
    rwa [sextic_prime_apply P hp A hA, zpow_ofNat, hq, hQ] at he

set_option maxHeartbeats 800000 in
theorem prime_gauss_product : primeGaussProductStatement := by
  have hgamma := ZQuadratic.sextic_gauss
  classical
  intro m S P hg hp
  let := (Residue.prime_residue P hp).1
  let := (Residue.prime_residue P hp).2.1
  let := Fintype.ofFinite (Integer ⧸ P.val)
  have h2 : (2 : Integer) ∉ P.val := by
    intro h
    exact good_prime_six hg hp (by
      rw [show (6 : Integer) = 3 * 2 by decide]; exact P.val.mul_mem_left _ h)
  have hF : ringChar (Integer ⧸ P.val) ≠ 2 := by
    intro he
    apply h2
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simpa [he, map_ofNat] using CharP.cast_eq_zero (Integer ⧸ P.val) (ringChar (Integer ⧸ P.val))
  obtain ⟨A, hA, ho⟩ := Symbols.residue_symbol_order 6 P (Or.inr (Or.inr rfl)) hp
    (good_prime_six hg hp)
  obtain ⟨hcubic, hquad⟩ := prime_sextic_even_odd P hp hg A hA
  have hA1 : A ≠ 1 := by simpa only [pow_one] using nontrivial_pow ho (k := 1) (by decide) (by decide)
  have hA2 : A ^ 2 ≠ 1 := nontrivial_pow ho (by decide) (by decide)
  have hA4 : A ^ 4 ≠ 1 := nontrivial_pow ho (by decide) (by decide)
  let τ := primeGaussSum P
  let d : ℂ := (Real.sqrt (idealNorm P : ℝ) : ℂ)
  have hd : d ≠ 0 := by
    dsimp [d]
    rw [idealNorm_sqrt]
    exact_mod_cast (norm_ne_zero_iff.mpr (generator_embedding_ne_zero P))
  have hd2 : d ^ 2 = (idealNorm P : ℂ) := by
    dsimp [d]
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  have hγ : QuadraticSpec.gammaValue (normalizedGenerator P) = normalizedGaussSum P 3 :=
    hgamma P {P} m S ⟨by simpa [QuadraticGaussSpec.oddIdeal] using And.intro hp (good_sup hg 2 (Or.inl rfl)), by simp⟩ hg.1 hg.2
  have hj := jacobi_quadratic hF A hA1 (A ^ 3) (prime_quadratic_apply P hp h2 _ hquad)
  rw [← prime_jacobi_eq, ← prime_jacobi_eq] at hj
  have h13 := Symbols.prime_gauss_jacobi P hp A (A ^ 3) (by rwa [← pow_succ'])
  have h11 := Symbols.prime_gauss_jacobi P hp A A (by rwa [← pow_two])
  rw [← pow_succ', hj] at h13
  have h11' : primeGaussSum P A ^ 2 = primeJacobiSum P A A * primeGaussSum P (A ^ 2) := by
    simpa only [pow_two] using h11
  change primeGaussSum P A * primeGaussSum P (A ^ 3) =
    A 4 * primeJacobiSum P A A * primeGaussSum P (A ^ 4) at h13
  have h6 : A ^ 6 = 1 := ho ▸ pow_orderOf_eq_one A
  have hinv : (A ^ 2)⁻¹ = A ^ 4 := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_add]
    exact h6
  have hminus : (A ^ 2) (-1) = 1 := by
    apply MulChar.val_neg_one_eq_one_of_odd_order (by decide : Odd 3)
    rwa [← pow_mul]
  have h24 := Symbols.prime_gauss_conj P hp (A ^ 2) hA2
  rw [hinv, hminus, one_mul, ← hd2] at h24
  have hcube := Recip.prime_cubic_gauss_cube P hp
    (prime_three_not_mem hp (good_sup hg 3 (Or.inr rfl))) (A ^ 2) hcubic
  rw [← hd2] at hcube
  have hτ : τ A ≠ 0 := by
    have hn := Symbols.prime_gauss_norm P hp A hA1
    have hp0 : (0 : ℝ) < idealNorm P := by
      have hn' := norm_pos_iff.mpr (generator_embedding_ne_zero P)
      rw [← idealNorm_sqrt] at hn'
      exact Real.sqrt_pos.mp hn'
    intro he
    change primeGaussSum P A = 0 at he
    rw [he, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hn
    linarith
  have hfirst : τ (A ^ 3) * τ (A ^ 2) = A 4 * τ A * τ (A ^ 4) := by
    apply mul_left_cancel₀ hτ
    change primeGaussSum P A * _ = primeGaussSum P A * _
    calc
      _ = (primeGaussSum P A * primeGaussSum P (A ^ 3)) * primeGaussSum P (A ^ 2) := by ring
      _ = (A 4 * primeGaussSum P (A ^ 4)) * primeGaussSum P A ^ 2 := by
        rw [h13, h11']
        ring
      _ = _ := by ring
  have hmain : A 4 * (τ A * τ (A ^ 2)) = -embedding (normalizedGenerator P) * τ (A ^ 3) := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hd)
    change A 4 * (primeGaussSum P A * primeGaussSum P (A ^ 2)) * d ^ 2 = _
    calc
      _ = (A 4 * primeGaussSum P A * primeGaussSum P (A ^ 4)) *
          primeGaussSum P (A ^ 2) ^ 2 := by rw [← h24]; ring
      _ = _ := by
        rw [← hfirst]
        linear_combination primeGaussSum P (A ^ 3) * hcube
  have hχ : sexticSymbol P 4 = A 4 := by
    simpa [sexticSymbol, map_ofNat] using sextic_prime_apply P hp A hA 1 4
  have hu := quotient_unit P 4 (by
    rw [show principal 4 = principal 2 ^ 2 by
      rw [pow_two, ← principal_mul]; rfl]
    exact Ideal.sup_pow_eq_top (good_sup hg 2 (Or.inl rfl)))
  have hnorm := Complex.norm_eq_one_of_pow_eq_one (sextic_pow_six hg _ hu) (by decide)
  have hχinv : star (sexticSymbol P 4) = (A 4)⁻¹ := by
    rw [← hχ]
    exact (Complex.inv_eq_conj hnorm).symm
  have hχne : A 4 ≠ 0 := by rw [← hχ]; exact norm_ne_zero_iff.mp (by rw [hnorm]; norm_num)
  unfold GValue angular
  rw [hγ, normalized_prime_gauss P hp A hA 1, normalized_prime_gauss P hp A hA 2,
    normalized_prime_gauss P hp A hA 3, zpow_one, zpow_ofNat, zpow_ofNat, hχinv, ← idealNorm_sqrt]
  change d⁻¹ * τ A * (d⁻¹ * τ (A ^ 2)) =
    -(embedding (normalizedGenerator P) / d) * ((A 4)⁻¹ * (d⁻¹ * τ (A ^ 3)))
  field_simp
  linear_combination hmain


private theorem mobius_unit (I : NonzeroIdeal) (hI : I.val = ⊤) :
    idealMobius I = 1 := by
  rw [mobius_eq_factors, hI, ← Ideal.one_eq_top, normalizedFactors_one]
  simp

private theorem mobius_step {P J K : NonzeroIdeal} (hP : P.val.IsPrime)
    (hK : K.val = P.val * J.val) (hJ : CoeffSpec.Squarefree J) (hs : CoeffSpec.Squarefree K) :
    idealMobius K = -idealMobius J := by
  classical
  have hn (I : NonzeroIdeal) (hI : CoeffSpec.Squarefree I) : (normalizedFactors I.val).Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro Q
    exact (valuation_eq_count Q I) ▸ hI Q
  rw [mobius_eq_factors K, mobius_eq_factors J, ite_eq_left (hn K hs), ite_eq_left (hn J hJ),
    hK, normalizedFactors_mul P.property J.property,
    normalizedFactors_irreducible (Ideal.prime_of_isPrime P.property hP).irreducible,
    Multiset.card_add, Multiset.card_singleton, add_comm, pow_succ, mul_neg_one]

private theorem gamma_unit (hquad : QuadraticGaussSpec.reciprocityStatement) :
    QuadraticSpec.gammaValue 1 = 1 := by
  have h := hquad unitIdeal unitIdeal (top_sup_eq _) (top_sup_eq _) (top_sup_eq _)
  have hs (a : Integer) : quadraticSymbol unitIdeal a = 1 :=
    Symbols.symbol_unit_denominator 2 unitIdeal 1 _ rfl
  rw [hs, one_mul, generator_unitIdeal] at h
  unfold QuadraticSpec.reciprocityValue at h
  rw [one_mul] at h
  have hn : QuadraticSpec.gammaValue 1 ≠ 0 := by
    intro he
    simp [he] at h
  rw [eq_comm, div_eq_iff (mul_ne_zero hn hn)] at h
  exact mul_left_cancel₀ hn (by rw [mul_one]; simpa only [one_mul] using h.symm)

private theorem G_unit (hquad : QuadraticGaussSpec.reciprocityStatement)
    (I : NonzeroIdeal) (hI : I.val = ⊤) : GValue I = 1 := by
  have hU : I = unitIdeal := Subtype.ext hI
  subst I
  unfold GValue sexticSymbol
  rw [generator_unitIdeal, gamma_unit hquad, Symbols.symbol_unit_denominator 6 unitIdeal 1 4 rfl]
  simp

private theorem angular_star_mul (I : NonzeroIdeal) :
    star (angular (embedding (normalizedGenerator I))) * angular (embedding (normalizedGenerator I)) =
      1 := by
  rw [mul_comm]
  change angular (embedding (normalizedGenerator I)) *
    (starRingEnd ℂ) (angular (embedding (normalizedGenerator I))) = 1
  rw [Complex.mul_conj, ← Complex.sq_norm, norm_angular_generator]
  norm_num

set_option maxHeartbeats 800000 in
theorem a_gauss : aGaussStatement := by
  have hquad := ZQuadratic.reciprocity
  intro m S I
  refine nonzeroIdeals_induction (fun J => Good m S J → CoeffSpec.Squarefree J →
    aValue J * normalizedGaussSum J 1 = (idealMobius J : ℂ) * GValue J) I ?_ ?_
  · intro J hJ _ _
    have hU : J = unitIdeal := Subtype.ext hJ
    subst J
    simp [aValue, generator_unitIdeal, angular, normalizedGaussUnit unitIdeal rfl,
      mobius_unit unitIdeal rfl, G_unit hquad unitIdeal rfl]
  · intro P J K hp hK ih hKg hKs
    have hPg := good_of_le hKg (hK.symm ▸ Ideal.mul_le_left)
    have hJg := good_of_le hKg (hK.symm ▸ Ideal.mul_le_right)
    obtain ⟨hPs, hJs, hPJ⟩ := squarefree_step hp hK hKs
    obtain ⟨_, hp3, hj3⟩ := coprime_square_cube hPg hJg hPJ
    have htwist : sexticSymbol P (normalizedGenerator J) ^ 3 * sexticSymbol J (normalizedGenerator P) ^ 3 =
        QuadraticSpec.reciprocityValue (normalizedGenerator P) (normalizedGenerator J) := by
      rw [hp3, hj3]
      exact hquad P J (good_sup hPg 2 (Or.inl rfl)) (good_sup hJg 2 (Or.inl rfl)) hPJ
    have hpair (k : ℤ) := gauss_mul m S P J K hPg hJg hPs hJs hPJ hK k
    have huP := quotient_unit P (normalizedGenerator J) (by rwa [generator_spec])
    have huJ := quotient_unit J (normalizedGenerator P) (by rwa [generator_spec, sup_comm])
    have hprime := prime_gauss_product m S P hPg hp
    have hind := ih hJg hJs
    unfold aValue at hind ⊢
    rw [Eis.normalized_generator_mul P J K hK, map_mul, angular_mul, star_mul, hpair 1, hpair 2,
      Symbols.symbol_power_of_unit 6 P 2 _ huP, Symbols.symbol_power_of_unit 6 J 2 _ huJ,
      zpow_ofNat, zpow_ofNat, mobius_step hp hK hJs hKs, Int.cast_neg, G_mul m S P J K hPg hJg hK]
    change _ * _ * _ = _
    calc
      _ = (sexticSymbol P (normalizedGenerator J) ^ 3 * sexticSymbol J (normalizedGenerator P) ^ 3) *
          (star (angular (embedding (normalizedGenerator P))) *
            (normalizedGaussSum P 1 * normalizedGaussSum P 2)) *
          (star (angular (embedding (normalizedGenerator J))) * normalizedGaussSum J 2 *
            normalizedGaussSum J 1) := by
        simp only [sexticSymbol]
        ring
      _ = _ := by
        rw [htwist, hprime, hind]
        simp only [neg_mul, mul_neg, ← mul_assoc (star _) (angular _) (GValue _),
          angular_star_mul, one_mul]
        ring

private theorem sextic_neg_one_eq_quadratic {m : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    (I : NonzeroIdeal) (hI : Good m S I) : sexticSymbol I (-1) = quadraticSymbol I (-1) := by
  have hu : IsUnit (Ideal.Quotient.mk I.val (-1)) := by simp
  obtain ⟨h2, h3⟩ := square_cube I hI (-1) hu
  rw [cubic_neg_one I (good_sup hI 3 (Or.inr rfl))] at h2
  rw [← h3, pow_succ', h2, mul_one]


private theorem good_odd_generator {m : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    {I : NonzeroIdeal} (hI : Good m S I) :
    QuadraticSpec.odd (normalizedGenerator I) := by
  apply quotient_unit ⟨principal 2, Ideal.span_singleton_eq_bot.not.mpr (by decide)⟩
  rw [generator_spec, sup_comm]
  exact good_sup hI 2 (Or.inl rfl)

private theorem good_generator_ne_zero (I : NonzeroIdeal) : normalizedGenerator I ≠ 0 := by
  intro h
  exact generator_embedding_ne_zero I (by rw [h, map_zero])

private theorem good_unit_four {m : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    {I : NonzeroIdeal} (hI : Good m S I) :
    IsUnit (QuadraticSpec.residue 4 (normalizedGenerator I)) := by
  have h4 : principal 4 = principal 2 ^ 2 := by
    rw [pow_two, ← principal_mul]
    rfl
  apply quotient_unit ⟨principal 4, Ideal.span_singleton_eq_bot.not.mpr (by decide)⟩
  change principal 4 ⊔ principal (normalizedGenerator I) = ⊤
  rw [generator_spec, sup_comm, h4]
  exact Ideal.sup_pow_eq_top (good_sup hI 2 (Or.inl rfl))

private theorem G_good_norm (hNorm : QuadraticSpec.normStatement)
    {m : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    (I : NonzeroIdeal) (hI : Good m S I) : ‖GValue I‖ = 1 := by
  have h4 : principal 4 = principal 2 ^ 2 := by
    rw [pow_two, ← principal_mul]
    rfl
  have hu := quotient_unit I 4 (by rw [h4]; exact Ideal.sup_pow_eq_top (good_sup hI 2 (Or.inl rfl)))
  have h6 := sextic_pow_six hI 4 hu
  simp [GValue, hNorm _ (good_generator_ne_zero I) (good_odd_generator hI),
    Complex.norm_eq_one_of_pow_eq_one h6 (by decide : (6 : ℕ) ≠ 0)]

private theorem cubic_two_congr {a b : Integer}
    (h : QuadraticSpec.residue 4 a = QuadraticSpec.residue 4 b) :
    cubicSymbol twoIdeal a = cubicSymbol twoIdeal b := by
  apply Symbols.symbol_mk_eq
  have hle : principal 4 ≤ twoIdeal.val := by
    rw [twoIdeal_eq, show principal 4 = principal 2 * principal 2 by
      rw [← principal_mul]; rfl]
    exact Ideal.mul_le_left
  exact congrArg (Ideal.Quotient.factor hle) h

private theorem G_congr (hInv : QuadraticSpec.invarianceStatement)
    {m m' : Finset (Ideal Integer)} {S S' : Set (Ideal Integer)}
    {I J : NonzeroIdeal} (hI : Good m S I) (hJ : Good m' S' J)
    (he : QuadraticSpec.residue 4 (normalizedGenerator I) =
        QuadraticSpec.residue 4 (normalizedGenerator J)) : GValue I = GValue J := by
  unfold GValue
  rw [symbol_four m S I hI, symbol_four m' S' J hJ, cubic_two_congr he,
    hInv.1 _ _ (good_generator_ne_zero I) (good_generator_ne_zero J)
      (good_odd_generator hI) (good_odd_generator hJ) he]

/-- Reduction to the invariance and modulus assertions in the four-term lemma. -/
private theorem residue_phase_of_four_term (hInv : QuadraticSpec.invarianceStatement)
    (hNorm : QuadraticSpec.normStatement) : residuePhaseStatement := by
  classical
  let hasRep (x : QuadraticSpec.Residues 4) (I : NonzeroIdeal) :=
    (∃ m S, Good m S I) ∧ QuadraticSpec.residue 4 (normalizedGenerator I) = x
  let f (x : QuadraticSpec.Residues 4) : ℂ :=
    if hx : ∃ I, hasRep x I then GValue (Classical.choose hx) else 1
  refine ⟨f, ?_⟩
  intro m S I hI
  refine ⟨good_unit_four hI, ?_, G_good_norm hNorm I hI⟩
  let x := QuadraticSpec.residue 4 (normalizedGenerator I)
  have hx : ∃ J, hasRep x J := ⟨I, ⟨⟨m, S, hI⟩, rfl⟩⟩
  change GValue I = f x
  rw [show f x = _ from dite_eq_left hx]
  obtain ⟨⟨m', S', hg⟩, he⟩ := Classical.choose_spec hx
  exact G_congr hInv hI hg he.symm

private theorem sextic_neg_one_sq {m : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    (I : NonzeroIdeal) (hI : Good m S I) : sexticSymbol I (-1) ^ 2 = 1 := by
  rw [(square_cube I hI (-1) (by simp)).1, cubic_neg_one I (good_sup hI 3 (Or.inr rfl))]

/-- Reduction of the diagonal sign to the four-term formula and the prime Gauss square. -/
private theorem sextic_neg_one_of_four_term (hInv : QuadraticSpec.invarianceStatement)
    (hBi : QuadraticSpec.bicharacterStatement)
    (hTable : QuadraticSpec.tableStatement)
    (hPrime : QuadraticGaussSpec.primeSquareStatement) : sexticNegOneStatement := by
  intro m S I
  refine nonzeroIdeals_induction (fun J => Good m S J →
    sexticSymbol J (-1) = QuadraticSpec.reciprocityValue (normalizedGenerator J) (normalizedGenerator J))
    I ?_ ?_
  · intro J hJ _
    have hU : J = unitIdeal := Subtype.ext hJ
    subst J
    simp [sexticSymbol, Symbols.symbol_unit_denominator 6 unitIdeal 1 (-1) rfl,
      generator_unitIdeal, QuadraticSpec.reciprocityValue, hTable.1]
  · intro P J K hP hK ih hKg
    have hPg := good_of_le hKg (hK.symm ▸ Ideal.mul_le_left)
    have hJg := good_of_le hKg (hK.symm ▸ Ideal.mul_le_right)
    have hoP := good_odd_generator hPg
    have hoJ := good_odd_generator hJg
    have odd_one : QuadraticSpec.odd 1 := by simp [QuadraticSpec.odd, QuadraticSpec.residue]
    have hp : QuadraticSpec.reciprocityValue (normalizedGenerator P) (normalizedGenerator P) =
        sexticSymbol P (-1) := by
      unfold QuadraticSpec.reciprocityValue
      have ht := hInv.2 1 (normalizedGenerator P) (by decide) odd_one hoP
      rw [one_mul, hTable.1] at ht
      rw [← pow_two, ht, ← pow_two, hPrime P hP (good_sup hPg 2 (Or.inl rfl)),
        ← sextic_neg_one_eq_quadratic P hPg, one_div]
      exact inv_eq_of_mul_eq_one_right (by rw [← pow_two, sextic_neg_one_sq P hPg])
    have he := (hBi.1 _ _ hoP hoJ).2
    have hs : QuadraticSpec.reciprocityValue (normalizedGenerator P) (normalizedGenerator J) ^ 2 = 1 := by
      rcases (hBi.1 _ _ hoP hoJ).1 with he' | he'
      · rw [he', one_pow]
      · have hneg : QuadraticSpec.reciprocityValue (normalizedGenerator P) (normalizedGenerator J) = -1 := by
          simpa using he'
        rw [hneg]
        norm_num
    have hm : sexticSymbol K (-1) = sexticSymbol P (-1) * sexticSymbol J (-1) :=
      Symbols.symbol_mul_denominator 6 1 P J K (-1) hK
    rw [hm, Eis.normalized_generator_mul P J K hK,
      (hBi.2.1 _ _ _ hoP hoJ (by
        unfold QuadraticSpec.odd at *
        rw [map_mul]
        exact hoP.mul hoJ)).1,
      (hBi.2.1 _ _ _ hoP hoP hoJ).2,
      (hBi.2.1 _ _ _ hoJ hoP hoJ).2, ← he, hp, ← ih hJg]
    calc
      _ = sexticSymbol P (-1) * sexticSymbol J (-1) *
          QuadraticSpec.reciprocityValue (normalizedGenerator P) (normalizedGenerator J) ^ 2 := by
        rw [hs, mul_one]
      _ = _ := by ring

theorem residue_phase : residuePhaseStatement :=
  residue_phase_of_four_term QuadraticFormula.invariance QuadraticFormula.norm_gamma

theorem sextic_neg_one : sexticNegOneStatement :=
  sextic_neg_one_of_four_term QuadraticFormula.invariance QuadraticFormula.bicharacter
    QuadraticFormula.table ZQuadratic.prime_square

end
end LocalUniformity.Eisenstein.ZCoeff
