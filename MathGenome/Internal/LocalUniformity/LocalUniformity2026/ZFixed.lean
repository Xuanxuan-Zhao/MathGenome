import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZFixed
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCoeff
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.FiniteFourier
import Batteries.Tactic.OpenPrivate

namespace LocalUniformity.Eisenstein.ZFixed

open FixedSpec
open scoped BigOperators ComplexConjugate
noncomputable section

open private generator_spec from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSymbols
open private principal_mem principal_mul principal_nonzero from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Eis
open private good_sup quotient_unit from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCoeff
open private coprime_three_of_primary from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Recip

private theorem principal_nine_le_three : principal 9 ≤ principal 3 := by
  rw [show principal 9 = principal 3 * principal 3 by rw [← principal_mul]; rfl]
  exact Ideal.mul_le_left

private theorem principal_sixteen_le_four : principal 16 ≤ principal 4 := by
  rw [show principal 16 = principal 4 * principal 4 by rw [← principal_mul]; rfl]
  exact Ideal.mul_le_left

theorem modulus : modulusStatement := by
  classical
  intro moduli S huv
  let s := insert (principal 16) (insert (principal 9) (huv.2.1.toFinset ∪ moduli))
  have hs0 : ∀ P ∈ s, P ≠ ⊥ := by
    intro P hP
    simp only [s, Finset.mem_insert, Finset.mem_union, Set.Finite.mem_toFinset] at hP
    rcases hP with rfl | rfl | hP | hP
    · exact (principal_nonzero _).mpr (by decide)
    · exact (principal_nonzero _).mpr (by decide)
    · exact (huv.2.2.1 P hP).1
    · exact huv.1 P hP
  let M : NonzeroIdeal := ⟨∏ P ∈ s, P, by
    apply Finset.prod_ne_zero_iff.mpr
    exact hs0⟩
  have hle (P : Ideal Integer) (hP : P ∈ s) : M.val ≤ P :=
    Ideal.prod_le_inf.trans (Finset.inf_le hP)
  have h16 := hle (principal 16) (by simp [s])
  have h9 := hle (principal 9) (by simp [s])
  refine ⟨M, ⟨h16, h9, fun P hP => hle P (by simp [s, hP]),
    fun P hP => hle P (by simp [s, hP]), ?_⟩, h9.trans principal_nine_le_three⟩
  intro P hp hMP
  have hp0 : P ≠ ⊥ := fun e => M.property (le_bot_iff.mp (e ▸ hMP))
  obtain ⟨D, hD, hDP⟩ := hp.prod_le.mp hMP
  simp only [s, Finset.mem_insert, Finset.mem_union, Set.Finite.mem_toFinset] at hD
  rcases hD with rfl | rfl | hD | hD
  · apply huv.2.2.2 P hp0 hp
    left
    exact hp.mem_of_pow_mem 4 (hDP (Ideal.mem_span_singleton_self (16 : Integer)))
  · apply huv.2.2.2 P hp0 hp
    right; left
    exact hp.mem_of_pow_mem 2 (hDP (Ideal.mem_span_singleton_self (9 : Integer)))
  · have hmax := (Residue.prime_residue ⟨D, (huv.2.2.1 D hD).1⟩ (huv.2.2.1 D hD).2).1
    exact hmax.eq_of_le hp.ne_top hDP ▸ hD
  · exact huv.2.2.2 P hp0 hp (Or.inr (Or.inr ⟨D, hD, hDP⟩))

private theorem quotient_congr {M D : Ideal Integer} (h : M ≤ D) {x y : Integer}
    (e : Ideal.Quotient.mk M x = Ideal.Quotient.mk M y) :
    Ideal.Quotient.mk D x = Ideal.Quotient.mk D y :=
  congrArg (Ideal.Quotient.factor h) e

private theorem sup_eq_top_of_good {S : Set (Ideal Integer)} {I M : NonzeroIdeal}
    (hg : IsGood S I.val) (hs : ∀ P : Ideal Integer, P.IsPrime → M.val ≤ P → P ∈ S) :
    I.val ⊔ M.val = ⊤ := by
  by_contra hn
  obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hn
  exact hg P (hs P hP.isPrime (le_sup_right.trans hle)) (le_sup_left.trans hle)

private theorem primary_mk {a : Integer} :
    IsPrimary a ↔ Ideal.Quotient.mk (principal 3) a = 1 := by
  change a - 1 ∈ principal 3 ↔ _
  rw [← map_one (Ideal.Quotient.mk (principal 3)), Ideal.Quotient.eq]

private theorem group_finite (M : NonzeroIdeal) (h : M.val ≤ principal 3) :
    Finite (PrimaryResidues M h) := by
  letI := Symbols.finite_residue M
  exact Finite.of_injective _ (Units.val_injective.comp Subtype.val_injective)

/-- Each residue in the primary subgroup has a good ideal representative. -/
theorem representatives : representativesStatement := by
  intro moduli S M h hv hm
  refine ⟨group_finite M h, ?_, ?_⟩
  · intro I hi
    have hu : IsUnit (Ideal.Quotient.mk M.val (normalizedGenerator I)) :=
      quotient_unit M _ (by rw [generator_spec, sup_comm]; exact sup_eq_top_of_good hi hm.2.2.2.2)
    obtain ⟨u, hu⟩ := hu
    refine ⟨⟨u, ?_⟩, hu.symm⟩
    apply Units.ext
    change Ideal.Quotient.factor h (u : Integer ⧸ M.val) = 1
    rw [hu, Ideal.Quotient.factor_mk]
    exact primary_mk.mp (Eis.normalized_generator_primary I (good_sup ⟨hv, hi⟩ 3 (Or.inr rfl)))
  · intro v
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (I := M.val) (v.val : Integer ⧸ M.val)
    have hgood : IsGood S (principal x) := by
      intro P hPS hle
      have hxP : x ∈ P := hle (Ideal.mem_span_singleton_self x)
      letI : P.IsPrime := (hv.2.2.1 P hPS).2
      have hu := (v.val.isUnit.map (Ideal.Quotient.factor (hm.2.2.1 P hPS)).toMonoidHom)
      rw [← hx, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, Ideal.Quotient.factor_mk,
        Ideal.Quotient.eq_zero_iff_mem.mpr hxP] at hu
      exact not_isUnit_zero hu
    have hx0 : x ≠ 0 := by
      intro e
      apply hgood (principal ramifiedInteger)
      · apply hv.2.2.2 (principal ramifiedInteger)
        · exact (principal_nonzero _).mpr (by decide)
        · exact Eis.ramified_prime.2.2.2.2.1
        · right; left
          exact (principal_mem _ _).mpr ⟨-ramifiedInteger, by decide⟩
      · rw [e, principal, Ideal.span_singleton_eq_bot.mpr rfl]
        exact bot_le
    let I : NonzeroIdeal := ⟨principal x, (principal_nonzero _).mpr hx0⟩
    have hp : IsPrimary x := by
      apply primary_mk.mpr
      have hev := congrArg (fun u : (Integer ⧸ principal 3)ˣ => (u : Integer ⧸ principal 3))
        (MonoidHom.mem_ker.mp v.property)
      change Ideal.Quotient.factor h (v.val : Integer ⧸ M.val) = 1 at hev
      rwa [← hx, Ideal.Quotient.factor_mk] at hev
    have he := (Eis.primary_generator I (coprime_three_of_primary (I := I) rfl hp)).unique
      ⟨generator_spec I, Eis.normalized_generator_primary I
        (coprime_three_of_primary (I := I) rfl hp)⟩ ⟨rfl, hp⟩
    exact ⟨I, hgood, show Ideal.Quotient.mk M.val (normalizedGenerator I) = _ by rwa [he]⟩

theorem expansion : expansionStatement := by
  classical
  intro moduli S M h _ _ f B hf
  let A := Additive (PrimaryResidues M h)
  letI : Finite A := group_finite M h
  letI : Fintype A := Fintype.ofFinite A
  letI : Fintype (AddChar A ℂ) := AddChar.instFintype A ℂ
  let g : A → ℂ := fun v => f v.toMul
  refine ⟨FiniteFourierSpec.coefficient g, ?_, ?_⟩
  · intro χ
    change ‖𝔼 v : A, g v * star (χ v)‖ ≤ B
    refine (RCLike.norm_expect_le (K := ℂ)).trans ?_
    convert Finset.expect_le_expect (s := Finset.univ)
      (f := fun v : A => ‖g v * star (χ v)‖) (g := fun _ => B) (fun v _ => ?_) using 1
    · exact (Fintype.expect_const B).symm
    · simpa [norm_mul, Complex.norm_conj, FiniteFourier.unitary χ v, g] using hf v.toMul
  · intro v
    change g (Additive.ofMul v) = ∑ᶠ χ : AddChar A ℂ, FiniteFourierSpec.coefficient g χ * χ (Additive.ofMul v)
    rw [finsum_eq_sum_of_fintype]
    exact FiniteFourier.inversion g (Additive.ofMul v)

open private unitIdeal generator_unitIdeal G_unit good_odd_generator good_generator_ne_zero
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCoeff

private def idealMul (I J : NonzeroIdeal) : NonzeroIdeal :=
  ⟨I.val * J.val, by rw [Ne, Ideal.mul_eq_bot]; exact not_or.mpr ⟨I.property, J.property⟩⟩

private theorem idealMul_good {S : Set (Ideal Integer)} {I J : NonzeroIdeal}
    (hp : ∀ P ∈ S, P.IsPrime) (hi : IsGood S I.val) (hj : IsGood S J.val) :
    IsGood S (idealMul I J).val := by
  intro P hP hle
  exact ((hp P hP).mul_le.mp hle).elim (hi P hP) (hj P hP)

private theorem idealMul_rep {M : NonzeroIdeal} {h : M.val ≤ principal 3}
    {I J : NonzeroIdeal} {v u : PrimaryResidues M h}
    (hi : Represents I v) (hj : Represents J u) : Represents (idealMul I J) (v * u) := by
  unfold Represents at *
  rw [Eis.normalized_generator_mul I J (idealMul I J) rfl, map_mul, hi, hj]
  rfl

private theorem unitIdeal_rep {M : NonzeroIdeal} {h : M.val ≤ principal 3} :
    Represents unitIdeal (1 : PrimaryResidues M h) := by
  unfold Represents
  rw [generator_unitIdeal, map_one]
  rfl

private theorem unitIdeal_good {S : Set (Ideal Integer)} (hp : ∀ P ∈ S, P.IsPrime) :
    IsGood S unitIdeal.val := fun P hP h => (hp P hP).ne_top (top_le_iff.mp h)

private theorem gamma_congr {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    {I J : NonzeroIdeal} (hi : CoeffSpec.Good moduli S I) (hj : CoeffSpec.Good moduli S J)
    (he : QuadraticSpec.residue 4 (normalizedGenerator I) =
      QuadraticSpec.residue 4 (normalizedGenerator J)) :
    QuadraticSpec.gammaValue (normalizedGenerator I) =
      QuadraticSpec.gammaValue (normalizedGenerator J) :=
  QuadraticFormula.invariance.1 _ _ (good_generator_ne_zero I) (good_generator_ne_zero J)
    (good_odd_generator hi) (good_odd_generator hj) he

theorem phases : phasesStatement := by
  classical
  intro moduli S M h hv hm
  let A := PrimaryResidues M h
  have hp (P) (hP : P ∈ S) := (hv.2.2.1 P hP).2
  obtain ⟨g, hg⟩ := ZCoeff.residue_phase
  let G : A → ℂ := fun v => g (Ideal.Quotient.factor (hm.1.trans principal_sixteen_le_four) v.val.val)
  have hG (I : NonzeroIdeal) (v : A) (hi : IsGood S I.val) (hr : Represents I v) :
      G v = CoeffSpec.GValue I := by
    unfold G
    rw [← hr]
    exact (hg moduli S I ⟨hv, hi⟩).2.1.symm
  let R : A → A → ℂ := fun v u => G (v * u) / (G v * G u)
  choose r hgood hrep using (representatives moduli S M h hv hm).2.2
  have hnorm (v : A) : ‖G v‖ = 1 := by
    rw [hG (r v) v (hgood v) (hrep v)]
    exact (hg moduli S (r v) ⟨hv, hgood v⟩).2.2
  have hne (v : A) : G v ≠ 0 := by
    intro he
    simpa [he] using hnorm v
  have hR (I J : NonzeroIdeal) (v u : A) (hi : IsGood S I.val) (hj : IsGood S J.val)
      (hri : Represents I v) (hrj : Represents J u) :
      R v u = QuadraticSpec.reciprocityValue (normalizedGenerator I) (normalizedGenerator J) := by
    unfold R
    rw [hG _ _ (idealMul_good hp hi hj) (idealMul_rep hri hrj),
      ZCoeff.G_mul moduli S I J (idealMul I J) ⟨hv, hi⟩ ⟨hv, hj⟩ rfl,
      ← hG I v hi hri, ← hG J u hj hrj, mul_comm, mul_div_cancel_right₀ _ (mul_ne_zero (hne v) (hne u))]
  have hsign (v u : A) := QuadraticFormula.bicharacter.1 (normalizedGenerator (r v))
    (normalizedGenerator (r u)) (good_odd_generator ⟨hv, hgood v⟩)
    (good_odd_generator ⟨hv, hgood u⟩)
  have hsign' (v u : A) : R v u ∈ ({1, -1} : Set ℂ) ∧ R v u = R u v := by
    rw [hR _ _ _ _ (hgood v) (hgood u) (hrep v) (hrep u),
      hR _ _ _ _ (hgood u) (hgood v) (hrep u) (hrep v)]
    exact hsign v u
  have hb (v u t : A) : R (v * u) t = R v t * R u t ∧
      R v (u * t) = R v u * R v t := by
    simp only [hR _ _ _ _ (idealMul_good hp (hgood v) (hgood u)) (hgood t)
        (idealMul_rep (hrep v) (hrep u)) (hrep t),
      hR _ _ _ _ (hgood v) (idealMul_good hp (hgood u) (hgood t))
        (hrep v) (idealMul_rep (hrep u) (hrep t)),
      hR _ _ _ _ (hgood v) (hgood t) (hrep v) (hrep t),
      hR _ _ _ _ (hgood u) (hgood t) (hrep u) (hrep t),
      hR _ _ _ _ (hgood v) (hgood u) (hrep v) (hrep u),
      Eis.normalized_generator_mul _ _ (idealMul _ _) rfl]
    exact QuadraticFormula.bicharacter.2.1 _ _ _
      (good_odd_generator ⟨hv, hgood v⟩) (good_odd_generator ⟨hv, hgood u⟩)
      (good_odd_generator ⟨hv, hgood t⟩)
  have hmul (v u : A) : G (v * u) = G v * G u * R v u := by
    unfold R
    rw [mul_comm, div_mul_cancel₀ _ (mul_ne_zero (hne v) (hne u))]
  have hG1 : G (1 : A) = 1 := by
    rw [hG unitIdeal 1 (unitIdeal_good hp) unitIdeal_rep, G_unit ZQuadratic.reciprocity _ rfl]
  have hR_sq (v u : A) : R v u * R v u = 1 := by
    rcases Set.mem_insert_iff.mp (hsign' v u).1 with he | he
    · simp [he]
    · rw [Set.mem_singleton_iff.mp he]
      norm_num
  have hinvR (v u : A) : R v u⁻¹ = R v u := by
    have h1 : R v 1 = 1 := by
      have he := (hb v 1 1).2
      rw [one_mul, hR_sq] at he
      exact he
    have he := (hb v u u⁻¹).2
    rw [mul_inv_cancel, h1] at he
    calc
      R v u⁻¹ = (R v u * R v u) * R v u⁻¹ := by rw [hR_sq, one_mul]
      _ = R v u := by rw [mul_assoc, ← he, mul_one]
  have hinv (v : A) : G v⁻¹ = star (G v) * R v v := by
    have he := hmul v v⁻¹
    rw [mul_inv_cancel, hG1, hinvR] at he
    have hstar : star (G v) * G v = 1 := by
      change conj (G v) * G v = 1
      rw [Complex.conj_mul', hnorm v]
      norm_num
    calc
      G v⁻¹ = (star (G v) * G v) * G v⁻¹ * (R v v * R v v) := by
        rw [hstar, one_mul, hR_sq, mul_one]
      _ = star (G v) * (G v * G v⁻¹ * R v v) * R v v := by ring
      _ = star (G v) * R v v := by rw [← he, mul_one]
  refine ⟨G, R, hG, hR, hG1, hnorm, hsign', hb, hmul, hinv, ?_⟩
  intro v u
  rw [div_eq_mul_inv, hmul, hinv, hinvR]
  ring

open private sextic_power_mul sextic_one square_cube sextic_pow_six twoIdeal_eq
  primary_neg_two from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCoeff
open private nonzeroIdeals_induction norm_generator_cast norm_add_int_multiple
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Recip
open private modThree_dvd_iff from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Eis

private theorem primary_digits {x : Integer} (hx : IsPrimary x) :
    ∃ i j : ℤ, i ∈ ({-1, 0, 1} : Set ℤ) ∧ j ∈ ({-1, 0, 1} : Set ℤ) ∧
      x - (1 + ramifiedInteger ^ 2 * (i : Integer) + ramifiedInteger ^ 3 * (j : Integer))
        ∈ principal 9 := by
  obtain ⟨t, ht⟩ := (principal_mem _ _).mp hx
  let j := (t.im + 1) % 3 - 1
  let i := (-t.re - j + 1) % 3 - 1
  have mem_digits (n : ℤ) :
      (n + 1) % 3 - 1 ∈ ({-1, 0, 1} : Set ℤ) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  have hdiv : (3 : Integer) ∣ t + (i : Integer) + ramifiedInteger * (j : Integer) := by
    rw [modThree_dvd_iff]
    have hl : ramifiedInteger = (⟨1, 2⟩ : Integer) := by decide
    simp only [hl, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
      QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_intCast,
      QuadraticAlgebra.im_intCast, Int.cast_id]
    dsimp [i, j]
    constructor <;> omega
  obtain ⟨z, hz⟩ := hdiv
  refine ⟨i, j, mem_digits _, mem_digits _, (principal_mem _ _).mpr ⟨z, ?_⟩⟩
  have hl := Eis.ramified_prime.2.2.1
  rw [pow_succ _ 2, hl]
  linear_combination ht + 3 * hz

private theorem symbol_eq_of_powers {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    {I J : NonzeroIdeal} {w : Integer} (hi : CoeffSpec.Good moduli S I)
    (hj : CoeffSpec.Good moduli S J) (hwi : IsUnit (Ideal.Quotient.mk I.val w))
    (hwj : IsUnit (Ideal.Quotient.mk J.val w))
    (hc : cubicSymbol I w = cubicSymbol J w) (hq : quadraticSymbol I w = quadraticSymbol J w) :
    sexticSymbol I w = sexticSymbol J w := by
  obtain ⟨hi2, hi3⟩ := square_cube I hi w hwi
  obtain ⟨hj2, hj3⟩ := square_cube J hj w hwj
  have h2 := hi2.trans (hc.trans hj2.symm)
  have h3 := hi3.trans (hq.trans hj3.symm)
  have hn : sexticSymbol I w ^ 2 ≠ 0 := by
    apply pow_ne_zero
    intro e
    have hs := sextic_pow_six hi w hwi
    simp [e] at hs
  apply mul_right_cancel₀ hn
  calc
    sexticSymbol I w * sexticSymbol I w ^ 2 = sexticSymbol I w ^ 3 := by ring
    _ = sexticSymbol J w ^ 3 := h3
    _ = sexticSymbol J w * sexticSymbol I w ^ 2 := by rw [h2]; ring

private theorem quadratic_two_congr {I J : NonzeroIdeal}
    (hi : QuadraticGaussSpec.oddIdeal I) (hj : QuadraticGaussSpec.oddIdeal J)
    (he : QuadraticSpec.residue 16 (normalizedGenerator I) =
      QuadraticSpec.residue 16 (normalizedGenerator J)) :
    quadraticSymbol I 2 = quadraticSymbol J 2 := by
  have hmod : idealNorm I ≡ idealNorm J [MOD 16] := by
    apply Int.natCast_modEq_iff.mp
    rw [norm_generator_cast I, norm_generator_cast J, Int.modEq_iff_dvd]
    obtain ⟨z, hz⟩ := (principal_mem _ _).mp ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp he.symm)
    have he' : normalizedGenerator J = normalizedGenerator I + ((16 : ℤ) : Integer) * z := by
      linear_combination hz
    rw [he', norm_add_int_multiple]
    refine ⟨2 * (normalizedGenerator I).re * z.re - (normalizedGenerator I).re * z.im -
      (normalizedGenerator I).im * z.re + 2 * (normalizedGenerator I).im * z.im + 16 * z.norm, ?_⟩
    ring
  have hpos (K : NonzeroIdeal) : 1 ≤ idealNorm K := by
    letI := Symbols.finite_residue K
    exact Nat.card_pos
  rw [(ZQuadratic.supplementary I hi).2.2, (ZQuadratic.supplementary J hj).2.2,
    neg_one_pow_eq_pow_mod_two ((idealNorm I ^ 2 - 1) / 8),
    neg_one_pow_eq_pow_mod_two ((idealNorm J ^ 2 - 1) / 8),
    ← Nat.mod_mul_right_div_self (idealNorm I ^ 2 - 1) 8 2,
    ← Nat.mod_mul_right_div_self (idealNorm J ^ 2 - 1) 8 2]
  have hsq (K : NonzeroIdeal) : 1 ≤ idealNorm K ^ 2 := Nat.succ_le_of_lt (pow_pos (hpos K) _)
  have he' := (hmod.pow 2).sub (hsq I) (hsq J) (Nat.ModEq.refl 1)
  exact congrArg (fun n : ℕ => (-1 : ℂ) ^ (n / 8)) he'

private theorem prime_sup_of_not_mem {P : NonzeroIdeal} (hp : P.val.IsPrime)
    {a : Integer} (ha : a ∉ P.val) : P.val ⊔ principal a = ⊤ := by
  by_contra hn
  have hmax := (Residue.prime_residue P hp).1
  have he := hmax.eq_of_le hn (le_sup_left : P.val ≤ P.val ⊔ principal a)
  exact ha (he.symm ▸ (show principal a ≤ P.val ⊔ principal a from le_sup_right) (Ideal.mem_span_singleton_self a))

/-- The two supplementary moduli and the primes in the support of the numerator
determine the sextic symbol as the denominator varies through good ideals. -/
private theorem same_residue_symbol {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    {M I J : NonzeroIdeal} (hv : ValidExclusions moduli S)
    (hm : AdmissibleModulus moduli S M) (hi : IsGood S I.val) (hj : IsGood S J.val)
    (he : Ideal.Quotient.mk M.val (normalizedGenerator I) =
      Ideal.Quotient.mk M.val (normalizedGenerator J)) :
    ∀ w, Supported S w → sexticSymbol I w = sexticSymbol J w := by
  have hi2 : QuadraticGaussSpec.oddIdeal I := good_sup ⟨hv, hi⟩ 2 (Or.inl rfl)
  have hj2 : QuadraticGaussSpec.oddIdeal J := good_sup ⟨hv, hj⟩ 2 (Or.inl rfl)
  have hi3 := good_sup ⟨hv, hi⟩ 3 (Or.inr rfl)
  have hj3 := good_sup ⟨hv, hj⟩ 3 (Or.inr rfl)
  have hip := Eis.normalized_generator_primary I hi3
  have hjp := Eis.normalized_generator_primary J hj3
  have h4 : QuadraticSpec.residue 4 (normalizedGenerator I) =
      QuadraticSpec.residue 4 (normalizedGenerator J) :=
    quotient_congr (hm.1.trans principal_sixteen_le_four) he
  have h9 := quotient_congr hm.2.1 he
  obtain ⟨i, j, hi_digit, hj_digit, hid⟩ := primary_digits hip
  have hjd := (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp
    (h9.symm.trans ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr hid))
  have hneg : sexticSymbol I (-1) = sexticSymbol J (-1) := by
    rw [ZCoeff.sextic_neg_one moduli S I ⟨hv, hi⟩, ZCoeff.sextic_neg_one moduli S J ⟨hv, hj⟩,
      QuadraticSpec.reciprocityValue, QuadraticSpec.reciprocityValue,
      gamma_congr ⟨hv, hi⟩ ⟨hv, hj⟩ h4, ← Eis.normalized_generator_mul I I (idealMul I I) rfl,
      ← Eis.normalized_generator_mul J J (idealMul J J) rfl]
    have hp (P) (hP : P ∈ S) := (hv.2.2.1 P hP).2
    rw [gamma_congr ⟨hv, idealMul_good hp hi hi⟩ ⟨hv, idealMul_good hp hj hj⟩]
    simp only [Eis.normalized_generator_mul _ _ (idealMul _ _) rfl, map_mul, h4]
  have hω : sexticSymbol I integralOmega = sexticSymbol J integralOmega := by
    have hu : IsUnit integralOmega := (Eis.units_classification integralOmega).mpr (by simp)
    apply symbol_eq_of_powers ⟨hv, hi⟩ ⟨hv, hj⟩ (hu.map _) (hu.map _)
    · rw [Recip.cubic_omega_supplement I _ i j (generator_spec I) hi_digit hj_digit hid,
        Recip.cubic_omega_supplement J _ i j (generator_spec J) hi_digit hj_digit hjd]
    · rw [(ZQuadratic.supplementary I hi2).2.1, (ZQuadratic.supplementary J hj2).2.1]
  have hmultip (a b : Integer) (ha : sexticSymbol I a = sexticSymbol J a)
      (hb : sexticSymbol I b = sexticSymbol J b) :
      sexticSymbol I (a * b) = sexticSymbol J (a * b) := by
    calc
      sexticSymbol I (a * b) = sexticSymbol I a * sexticSymbol I b :=
        sextic_power_mul I ⟨hv, hi⟩ 1 a b
      _ = sexticSymbol J a * sexticSymbol J b := by rw [ha, hb]
      _ = sexticSymbol J (a * b) := (sextic_power_mul J ⟨hv, hj⟩ 1 a b).symm
  have hone : sexticSymbol I 1 = sexticSymbol J 1 :=
    (sextic_one I ⟨hv, hi⟩ 1).trans (sextic_one J ⟨hv, hj⟩ 1).symm
  have hunit (u : Integer) (hu : IsUnit u) : sexticSymbol I u = sexticSymbol J u := by
    have hu' := (Eis.units_classification u).mp hu
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu'
    have hω2 := hmultip _ _ hω hω
    rcases hu' with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hone
    · exact hneg
    · exact hω
    · simpa using hmultip _ _ hneg hω
    · simpa only [pow_two] using hω2
    · simpa [pow_two] using hmultip _ _ hneg hω2
  have hprime (P : NonzeroIdeal) (hp : P.val.IsPrime) (hPS : P.val ∈ S) :
      sexticSymbol I (normalizedGenerator P) = sexticSymbol J (normalizedGenerator P) := by
    have hIP : I.val ⊔ P.val = ⊤ := sup_eq_top_of_good hi (by
      intro Q hQ hPQ
      exact (Residue.prime_residue P hp).1.eq_of_le hQ.ne_top hPQ ▸ hPS)
    have hJP : J.val ⊔ P.val = ⊤ := sup_eq_top_of_good hj (by
      intro Q hQ hPQ
      exact (Residue.prime_residue P hp).1.eq_of_le hQ.ne_top hPQ ▸ hPS)
    have hPcon := quotient_congr (hm.2.2.1 P.val hPS) he
    apply symbol_eq_of_powers ⟨hv, hi⟩ ⟨hv, hj⟩
      (quotient_unit I _ (by rwa [generator_spec])) (quotient_unit J _ (by rwa [generator_spec]))
    · by_cases h3 : (3 : Integer) ∈ P.val
      · have hgen := Eis.normalized_generator_ramified P (Eis.ramified_prime.2.2.2.2.2 _ hp h3)
        rw [hgen, Recip.cubic_lambda_supplement I _ i j (generator_spec I) hi_digit hj_digit hid,
          Recip.cubic_lambda_supplement J _ i j (generator_spec J) hi_digit hj_digit hjd]
      · have hprimary := Eis.normalized_generator_primary P (prime_sup_of_not_mem hp h3)
        rw [Recip.cubic_reciprocity P I _ _ (generator_spec P) (generator_spec I)
            hprimary hip (by rwa [sup_comm]),
          Recip.cubic_reciprocity P J _ _ (generator_spec P) (generator_spec J)
            hprimary hjp (by rwa [sup_comm])]
        exact Symbols.symbol_mk_eq 3 P 1 _ _ hPcon
    · by_cases h2 : (2 : Integer) ∈ P.val
      · let twoIdeal := CoeffSpec.twoIdeal
        obtain ⟨Q, hQ, _, _, huniq, _⟩ := (Residue.inert 2 Nat.prime_two rfl).2
        have hPe : P.val = twoIdeal.val := (huniq _ hp h2).trans (hQ.trans twoIdeal_eq.symm)
        have hPt : P = twoIdeal := Subtype.ext hPe
        have hgen : normalizedGenerator P = -2 := by
          symm
          apply (Eis.normalized_generator_spec P).2
          exact ⟨hPt.symm ▸ rfl, 0, -2, primary_neg_two, by simp⟩
        have hqI := (square_cube I ⟨hv, hi⟩ (-2) (quotient_unit I _ (by
          rw [show principal (-2) = principal 2 from twoIdeal_eq]; exact hi2))).2
        have hqJ := (square_cube J ⟨hv, hj⟩ (-2) (quotient_unit J _ (by
          rw [show principal (-2) = principal 2 from twoIdeal_eq]; exact hj2))).2
        have htI := (square_cube I ⟨hv, hi⟩ 2 (quotient_unit I _ hi2)).2
        have htJ := (square_cube J ⟨hv, hj⟩ 2 (quotient_unit J _ hj2)).2
        rw [hgen, ← hqI, ← hqJ, show (-2 : Integer) = (-1) * 2 by decide]
        simp only [sexticSymbol, sextic_power_mul I ⟨hv, hi⟩, sextic_power_mul J ⟨hv, hj⟩, mul_pow]
        change sexticSymbol I (-1) ^ 3 * sexticSymbol I 2 ^ 3 =
          sexticSymbol J (-1) ^ 3 * sexticSymbol J 2 ^ 3
        rw [hneg, htI, htJ, quadratic_two_congr hi2 hj2 (quotient_congr hm.1 he)]
      · have hp2 : QuadraticGaussSpec.oddIdeal P := prime_sup_of_not_mem hp h2
        have eI := ZQuadratic.reciprocity I P hi2 hp2 hIP
        have eJ := ZQuadratic.reciprocity J P hj2 hp2 hJP
        have hs : quadraticSymbol P (normalizedGenerator I) =
            quadraticSymbol P (normalizedGenerator J) :=
          Symbols.symbol_mk_eq 2 P 1 _ _ hPcon
        have hR : QuadraticSpec.reciprocityValue (normalizedGenerator I) (normalizedGenerator P) =
            QuadraticSpec.reciprocityValue (normalizedGenerator J) (normalizedGenerator P) := by
          unfold QuadraticSpec.reciprocityValue
          have hgoodP : QuadraticSpec.odd (normalizedGenerator P) :=
            (quotient_unit ⟨principal 2, (principal_nonzero _).mpr (by decide)⟩ _ (by
              rw [generator_spec, sup_comm]; exact hp2))
          rw [gamma_congr ⟨hv, hi⟩ ⟨hv, hj⟩ h4]
          rw [QuadraticFormula.invariance.1 _ _
              (mul_ne_zero (good_generator_ne_zero I) (good_generator_ne_zero P))
              (mul_ne_zero (good_generator_ne_zero J) (good_generator_ne_zero P))
              (by exact (good_odd_generator ⟨hv, hi⟩).mul hgoodP)
              (by exact (good_odd_generator ⟨hv, hj⟩).mul hgoodP)
              (by simp only [map_mul, h4])]
        have hn : quadraticSymbol P (normalizedGenerator I) ≠ 0 := by
          intro hz
          rw [hz, mul_zero] at eI
          have he := (QuadraticFormula.bicharacter.1 _ _
            (good_odd_generator ⟨hv, hi⟩) (quotient_unit
              ⟨principal 2, (principal_nonzero _).mpr (by decide)⟩ _ (by
                rw [generator_spec, sup_comm]; exact hp2))).1
          rw [← eI] at he
          norm_num at he
        exact mul_right_cancel₀ hn (eI.trans (hR.trans (eJ.symm.trans (by rw [hs]))))
  have hfactor (W : NonzeroIdeal)
      (hs : ∀ P : Ideal Integer, P.IsPrime → W.val ≤ P → P ∈ S) :
      sexticSymbol I (normalizedGenerator W) = sexticSymbol J (normalizedGenerator W) := by
    revert hs
    refine nonzeroIdeals_induction (fun W =>
      (∀ P : Ideal Integer, P.IsPrime → W.val ≤ P → P ∈ S) →
        sexticSymbol I (normalizedGenerator W) = sexticSymbol J (normalizedGenerator W))
      W ?_ ?_
    · intro W hW _
      have hWU : W = unitIdeal := Subtype.ext hW
      rw [hWU, generator_unitIdeal]
      exact hone
    · intro P V W hp hW ih hs
      rw [Eis.normalized_generator_mul P V W hW]
      apply hmultip
      · exact hprime P hp (hs _ hp (hW.symm ▸ Ideal.mul_le_left))
      · exact ih (fun Q hQ hVQ => hs Q hQ ((hW.symm ▸ Ideal.mul_le_right).trans hVQ))
  intro w hw
  let W : NonzeroIdeal := ⟨principal w, (principal_nonzero _).mpr hw.1⟩
  have hwEq : principal (normalizedGenerator W) = principal w := generator_spec W
  have hwAssoc : Associated (normalizedGenerator W) w := by
    exact associated_of_dvd_dvd
      (Ideal.span_singleton_le_span_singleton.mp hwEq.ge)
      (Ideal.span_singleton_le_span_singleton.mp hwEq.le)
  obtain ⟨u, hu⟩ := hwAssoc
  rw [← hu]
  exact hmultip _ _ (hfactor W (fun P hp hWP =>
    hw.2 P hp (hWP (Ideal.mem_span_singleton_self w)))) (hunit _ u.isUnit)

/-- Numerator support is the only restriction needed for a common modulus. -/
theorem characters : charactersStatement := by
  classical
  intro moduli S M h hv hm w hw
  choose r hg hr using (representatives moduli S M h hv hm).2.2
  have hcon (I J : NonzeroIdeal) (v : PrimaryResidues M h) (hi : IsGood S I.val)
      (hj : IsGood S J.val) (hri : Represents I v) (hrj : Represents J v) :
      sexticSymbol I w = sexticSymbol J w :=
    same_residue_symbol hv hm hi hj (hri.trans hrj.symm) w hw
  have hp (P) (hP : P ∈ S) := (hv.2.2.1 P hP).2
  refine ⟨{ toFun := fun v => sexticSymbol (r v.toMul) w
            map_zero_eq_one' := ?_
            map_add_eq_mul' := ?_ }, ?_⟩
  · change sexticSymbol (r 1) w = 1
    rw [hcon _ unitIdeal 1 (hg 1) (unitIdeal_good hp) (hr 1) unitIdeal_rep]
    exact Symbols.symbol_unit_denominator 6 unitIdeal 1 w rfl
  · intro v u
    change sexticSymbol (r (v.toMul * u.toMul)) w =
      sexticSymbol (r v.toMul) w * sexticSymbol (r u.toMul) w
    rw [hcon _ (idealMul (r v.toMul) (r u.toMul)) _ (hg _)
      (idealMul_good hp (hg _) (hg _)) (hr _) (idealMul_rep (hr _) (hr _))]
    exact Symbols.symbol_mul_denominator 6 1 _ _ _ w rfl
  · intro I v hi hri
    exact hcon _ I v (hg v) hi (hr v) hri

end
end LocalUniformity.Eisenstein.ZFixed
