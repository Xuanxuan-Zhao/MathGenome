import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticSeparatePhases
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticMixedGauss
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticBlockSizes
import Mathlib.NumberTheory.MulChar.Lemmas

namespace OrdinaryV89.SexticSeparatePhases

open LocalUniformity.Eisenstein
open CoeffSpec (Coprime Squarefree Good)
open SexticSieveDefs.Spec
open SexticSieveSymbols.Spec (HasPrimitiveCharacter differenceExponent)
open SexticMixedGauss.Spec (gaussValue normalizedTransformValue)
open Spec (gen res phaseCharacter commonPhase)
open scoped BigOperators
open Classical

noncomputable section

open private V imul ipow val_ext val_mul val_pow le_iff_val val_rad radical_eq rpart
  val_g gpart g_eq dpart ypart xpart val_y val_x d_eq y_eq x_eq
  separation commonKind val_kind differing_eq divides_prime prime_of_val_ne_zero
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticBlockSizes
open private sup_eq_top_of_no_common symbol_power
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticSieveSymbols
open private good_odd_generator good_generator_ne_zero
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCoeff

private def QuotientCharacter (I : NonzeroIdeal) (f : Integer → ℂ) : Prop :=
  ∃ A : MulChar (Integer ⧸ I.val) ℂ, ∀ a, A (Ideal.Quotient.mk I.val a) = f a

private theorem quotient_character {I f} (hf : HasPrimitiveCharacter I.val f) :
    QuotientCharacter I f :=
  ⟨hf.choose, hf.choose_spec.1⟩

private theorem char_mul {I f} (hf : QuotientCharacter I f) (a b : Integer) :
    f (a * b) = f a * f b := by
  obtain ⟨A, hA⟩ := hf
  simp only [← hA, map_mul]

private theorem char_star {I : NonzeroIdeal} {f : Integer → ℂ} (hf : HasPrimitiveCharacter I.val f) :
    HasPrimitiveCharacter I.val (fun a => star (f a)) := by
  obtain ⟨A, hA, hp⟩ := hf
  refine ⟨star A, fun a => by simp [hA], fun J hJ => ?_⟩
  obtain ⟨a, hu, he, hn⟩ := hp J hJ
  exact ⟨a, hu, he, fun hs => hn (by simpa using congrArg star hs)⟩

private theorem char_prod {I J f g} (hIJ : Coprime I J)
    (hf : QuotientCharacter I f) (hg : QuotientCharacter J g) :
    QuotientCharacter (imul I J) (fun a => f a * g a) := by
  obtain ⟨A, hA⟩ := hf
  obtain ⟨B, hB⟩ := hg
  let E : (Integer ⧸ (imul I J).val) ≃+* (Integer ⧸ I.val) × (Integer ⧸ J.val) :=
    Ideal.quotientMulEquivQuotientProd I.val J.val (Ideal.isCoprime_iff_sup_eq.mpr hIJ)
  let C : MulChar (Integer ⧸ (imul I J).val) ℂ :=
    { toFun := fun a => A (E a).1 * B (E a).2
      map_one' := by rw [map_one]; simp
      map_mul' := fun a b => by simp only [map_mul, Prod.fst_mul, Prod.snd_mul]; ring
      map_nonunit' := fun a ha => by
        by_cases h : IsUnit (E a).1
        · have hn : ¬ IsUnit (E a).2 := fun h' =>
            ha (by simpa using (Prod.isUnit_iff.mpr ⟨h, h'⟩).map E.symm.toMonoidHom)
          rw [B.map_nonunit hn, mul_zero]
        · rw [A.map_nonunit h, zero_mul] }
  refine ⟨C, fun a => ?_⟩
  change A (E (Ideal.Quotient.mk _ a)).1 * B (E (Ideal.Quotient.mk _ a)).2 = _
  change A ((Ideal.quotientMulEquivQuotientProd I.val J.val _)
    (Ideal.Quotient.mk (I.val * J.val) a)).1 *
    B ((Ideal.quotientMulEquivQuotientProd I.val J.val _)
    (Ideal.Quotient.mk (I.val * J.val) a)).2 = _
  rw [Ideal.quotientMulEquivQuotientProd_fst, Ideal.quotientMulEquivQuotientProd_snd,
    Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk, hA, hB]

private theorem crt_transform (c₀ x y c : NonzeroIdeal) (f : Integer → ℂ)
    (hf : HasPrimitiveCharacter c₀.val f) (hx : HasPrimitiveCharacter x.val (sexticSymbol x))
    (hy : HasPrimitiveCharacter y.val (sexticSymbol y))
    (hcx : Coprime c₀ x) (hcy : Coprime c₀ y) (hxy : Coprime x y)
    (hc : c.val = c₀.val * x.val * y.val) (h : Integer) :
    normalizedTransformValue c (phaseCharacter f x y) h =
      normalizedTransformValue c₀ f h * normalizedTransformValue x (sexticSymbol x) h *
        normalizedTransformValue y (fun a => star (sexticSymbol y a)) h *
        f (gen x * gen y) * sexticSymbol x (gen c₀ * gen y) *
        star (sexticSymbol y (gen c₀ * gen x)) := by
  have hf' := quotient_character hf
  have hx' := quotient_character hx
  have hy' := quotient_character (char_star hy)
  have hcop : Coprime (imul c₀ x) y := by
    change c₀.val * x.val ⊔ y.val = ⊤
    rw [Ideal.mul_sup_eq_of_coprime_right hxy, hcy]
  unfold phaseCharacter
  rw [SexticMixedGauss.gauss_crt (imul c₀ x) y c _ _ hcop hc
    (char_prod hcx hf' hx') hy',
    SexticMixedGauss.gauss_crt c₀ x (imul c₀ x) _ _ hcx rfl hf' hx',
    SexticIdeals.normalized_generator_mul c₀ x (imul c₀ x) rfl,
    char_mul hf', char_mul hx']
  ring

theorem gauss_product : Spec.gaussProductStatement := by
  intro c₀ x y c f hf hx hy hcx hcy hxy hc
  exact crt_transform c₀ x y c f hf hx hy hcx hcy hxy hc 1

theorem mobius_coprimality : Spec.mobiusCoprimalityStatement := by
  intro x y
  let g : NonzeroIdeal := ⟨x.val ⊔ y.val, by
    intro h
    apply x.property
    apply le_bot_iff.mp
    exact (show x.val ≤ x.val ⊔ y.val from le_sup_left).trans_eq h⟩
  have hs := SexticIdeals.mobius_divisor_sum g
  have he := congrArg (Int.castAddHom ℂ) hs
  rw [(Int.castAddHom ℂ).map_finsum_of_injective Int.cast_injective] at he
  simpa only [Int.coe_castAddHom, Int.cast_ite, Int.cast_zero, Int.cast_one,
    g, sup_le_iff, CoeffSpec.Coprime] using he

private theorem char_norm_le {I f} (hf : QuotientCharacter I f) (a : Integer) :
    ‖f a‖ ≤ 1 := by
  obtain ⟨A, hA⟩ := hf
  let := Symbols.finite_residue I
  let := Fintype.ofFinite (Integer ⧸ I.val)ˣ
  let : NeZero (Fintype.card (Integer ⧸ I.val)ˣ) := ⟨Fintype.card_ne_zero⟩
  rw [← hA]
  by_cases h : IsUnit (Ideal.Quotient.mk I.val a)
  · obtain ⟨u, hu⟩ := h
    rw [← hu]
    exact (Complex.norm_eq_one_of_mem_rootsOfUnity (A.apply_mem_rootsOfUnity u)).le
  · simp [A.map_nonunit h]

private theorem char_star_eq_inv {I f} (hf : QuotientCharacter I f) (a : Integer) :
    star (f a) = (f a)⁻¹ := by
  obtain ⟨A, hA⟩ := hf
  let := Symbols.finite_residue I
  rw [← hA, ← MulChar.star_apply, MulChar.star_eq_inv, MulChar.inv_apply_eq_inv']

private theorem reciprocity_congr {a b a' b' : Integer}
    (ha : a ≠ 0) (hb : b ≠ 0) (ha' : a' ≠ 0) (hb' : b' ≠ 0)
    (ua : QuadraticSpec.odd a) (ub : QuadraticSpec.odd b)
    (ua' : QuadraticSpec.odd a') (ub' : QuadraticSpec.odd b')
    (ra : QuadraticSpec.residue 4 a = QuadraticSpec.residue 4 a')
    (rb : QuadraticSpec.residue 4 b = QuadraticSpec.residue 4 b') :
    QuadraticSpec.reciprocityValue a b = QuadraticSpec.reciprocityValue a' b' := by
  have hm : QuadraticSpec.residue 4 (a * b) = QuadraticSpec.residue 4 (a' * b') := by
    simp only [map_mul, ra, rb]
  have uab : QuadraticSpec.odd (a * b) := by
    unfold QuadraticSpec.odd at *
    rw [map_mul]
    exact ua.mul ub
  have uab' : QuadraticSpec.odd (a' * b') := by
    unfold QuadraticSpec.odd at *
    rw [map_mul]
    exact ua'.mul ub'
  unfold QuadraticSpec.reciprocityValue
  rw [QuadraticFormula.invariance.1 _ _ ha ha' ua ua' ra,
    QuadraticFormula.invariance.1 _ _ hb hb' ub ub' rb,
    QuadraticFormula.invariance.1 _ _ (mul_ne_zero ha hb) (mul_ne_zero ha' hb') uab uab' hm]

private theorem fixed_sign {moduli S} (r₁ r₂ : QuadraticSpec.Residues 4) :
    ∃ s : ℂ, ‖s‖ ≤ 1 ∧ ∀ x y : NonzeroIdeal,
      Good moduli S x → Good moduli S y → res x = r₁ → res y = r₂ →
      QuadraticSpec.reciprocityValue (gen x) (gen y) = s := by
  by_cases h : ∃ x y : NonzeroIdeal, Good moduli S x ∧ Good moduli S y ∧
      res x = r₁ ∧ res y = r₂
  · obtain ⟨x', y', hx', hy', hr₁, hr₂⟩ := h
    refine ⟨QuadraticSpec.reciprocityValue (gen x') (gen y'), ?_, ?_⟩
    · have hm := (QuadraticFormula.bicharacter.1 _ _
        (good_odd_generator hx') (good_odd_generator hy')).1
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
      rcases hm with hh | hh <;> rw [hh] <;> simp
    · intro x y hx hy hxR hyR
      exact reciprocity_congr (good_generator_ne_zero x) (good_generator_ne_zero y)
        (good_generator_ne_zero x') (good_generator_ne_zero y')
        (good_odd_generator hx) (good_odd_generator hy)
        (good_odd_generator hx') (good_odd_generator hy')
        (hxR.trans hr₁.symm) (hyR.trans hr₂.symm)
  · exact ⟨0, by simp, fun x y hx hy h₁ h₂ => (h ⟨x, y, hx, hy, h₁, h₂⟩).elim⟩

private theorem squarefree_primitive {moduli S x} (hx : Good moduli S x) (hs : Squarefree x) :
    HasPrimitiveCharacter x.val (sexticSymbol x) := by
  have hr : rpart x = x := val_ext fun P => by rw [val_rad, min_eq_right (hs P)]
  rw [← congrArg Subtype.val hr, radical_eq]
  exact SexticSieveSymbols.primitive_column moduli S x hx.1 hx.2
    (fun P => (hs P).trans_lt (by decide))

/-- Extend both coefficients to the full product of the two families, then insert
the ideal Möbius sum. Off the coprime locus, its value is zero. -/
theorem separated_sum : Spec.separatedSumStatement := by
  intro moduli S c₀ e f hS hf r₁ r₂ z₁ z₂
  obtain ⟨s, hs, hsign⟩ := fixed_sign (moduli := moduli) (S := S) r₁ r₂
  let Lphase (x : NonzeroIdeal) : ℂ :=
    z₁ x * gaussValue x (sexticSymbol x) * f (gen x) *
      sexticSymbol x (gen c₀) * sexticSymbol x (gen e)
  let Rphase (y : NonzeroIdeal) : ℂ :=
    star (z₂ y) * gaussValue y (fun a => star (sexticSymbol y a)) * f (gen y) *
      star (sexticSymbol y (gen c₀)) * star (sexticSymbol y (gen e))
  let admissible (x : NonzeroIdeal) := IsGood S x.val ∧ Squarefree x
  have prim (x : NonzeroIdeal) (hx : admissible x) :
      HasPrimitiveCharacter x.val (sexticSymbol x) := by
    exact squarefree_primitive ⟨hS, hx.1⟩ hx.2
  let a₁ := fun x => if admissible x then Lphase x else 0
  let a₂ := fun y => if admissible y then Rphase y else 0
  refine ⟨s, a₁, a₂, hs, ?_, ?_, ?_⟩
  · intro x
    by_cases hx : admissible x
    · have hpx := prim x hx
      have hχ := char_norm_le (quotient_character hpx)
      rw [show a₁ x = Lphase x by simp [a₁, hx]]
      simp only [Lphase, norm_mul, SexticMixedGauss.gauss_norm _ _ hpx, mul_one]
      calc
        _ ≤ ‖z₁ x‖ * 1 * 1 * 1 := by
          gcongr <;> first | exact char_norm_le (quotient_character hf) _ | exact hχ _
        _ = _ := by simp
    · simp [a₁, hx]
  · intro y
    by_cases hy : admissible y
    · have hpy := char_star (prim y hy)
      have hχ := char_norm_le (quotient_character hpy)
      rw [show a₂ y = Rphase y by simp [a₂, hy]]
      simp only [Rphase, norm_mul, norm_star, SexticMixedGauss.gauss_norm _ _ hpy, mul_one]
      calc
        _ ≤ ‖z₂ y‖ * 1 * 1 * 1 := by
          gcongr <;> first
            | exact char_norm_le (quotient_character hf) _
            | simpa only [norm_star] using hχ _
        _ = _ := by simp
    · simp [a₂, hy]
  · intro L R hL hR c hc omitUnitPair h K
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hxL
    apply Finset.sum_congr rfl
    intro y hyR
    obtain ⟨hx, hxsf, hcx, rx⟩ := hL x hxL
    obtain ⟨hy, hysf, hcy, ry⟩ := hR y hyR
    have hpx := prim x ⟨hx, hxsf⟩
    have hpy := prim y ⟨hy, hysf⟩
    have hpy' := char_star hpy
    rw [mobius_coprimality x y]
    by_cases hd : omitUnitPair = true ∧ x.val = ⊤ ∧ y.val = ⊤
    · simp [hd]
    by_cases hxy : Coprime x y
    · have hactive : Coprime x y ∧ ¬ (omitUnitPair = true ∧ x.val = ⊤ ∧ y.val = ⊤) :=
        ⟨hxy, hd⟩
      rw [ite_eq_left hactive, ite_eq_right hd, ite_eq_left hxy, one_mul]
      have hcross : sexticSymbol x (gen y) * star (sexticSymbol y (gen x)) = s := by
        rw [char_star_eq_inv (quotient_character hpy), ← div_eq_mul_inv,
          ZCoeff.sextic_reciprocity moduli S x y ⟨hS, hx⟩ ⟨hS, hy⟩ hxy]
        exact hsign x y ⟨hS, hx⟩ ⟨hS, hy⟩ rx ry
      rw [crt_transform c₀ x y (c x y) f hf hpx hpy hcx hcy hxy (hc x hxL y hyR) h,
        SexticMixedGauss.gauss_frequency _ _ hf, SexticMixedGauss.gauss_frequency _ _ hpx,
        SexticMixedGauss.gauss_frequency _ _ hpy',
        char_mul (quotient_character hf), char_mul (quotient_character hpx),
        char_mul (quotient_character hpy') (gen c₀) (gen x)]
      simp only [phaseCharacter, commonPhase, a₁, a₂, admissible, hx, hxsf, hy, hysf, and_self,
        ite_true, Lphase, Rphase, star_star]
      rw [← hcross]
      ring
    · simp [hd, hxy]

local notation "ν" => idealValuation

open private val_le_iff from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticSieveSymbols
open private sextic_pow_six from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCoeff

private theorem coprime_valuations {a b : NonzeroIdeal} (h : Coprime a b) (P : Ideal Integer) :
    ν P a = 0 ∨ ν P b = 0 := by
  by_contra! hn
  have hp := prime_of_val_ne_zero hn.1
  have hl := sup_le ((val_le_iff a hp).mp (Nat.pos_of_ne_zero hn.1))
    ((val_le_iff b hp).mp (Nat.pos_of_ne_zero hn.2))
  exact (Ideal.isPrime_of_prime hp).ne_top (top_le_iff.mp (h ▸ hl))

private theorem symbol_fifth {moduli S y} (hy : Good moduli S y) (hs : Squarefree y)
    (a : Integer) : sexticSymbol (ipow y 5) a = star (sexticSymbol y a) := by
  have hp := quotient_character (squarefree_primitive hy hs)
  rw [show sexticSymbol (ipow y 5) a = sexticSymbol y a ^ 5 from symbol_power y 5 a,
    char_star_eq_inv hp]
  by_cases hu : IsUnit (Ideal.Quotient.mk y.val a)
  · apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ, sextic_pow_six hy a hu]
  · obtain ⟨A, hA⟩ := hp
    rw [← hA, A.map_nonunit hu]
    norm_num

private theorem good_mul {S} {a b : NonzeroIdeal} (ha : IsGood S a.val)
    (hb : IsGood S b.val) (hS : ∀ P ∈ S, (P : Ideal Integer).IsPrime) :
    IsGood S (imul a b).val := by
  intro P hP h
  exact (((hS P hP).mul_le).mp h).elim (ha P hP) (hb P hP)

/-- Truncating the columns to their fixed parts determines the mixed local exponents
there. A linear prime in the second column contributes exponent five. -/
theorem fixed_character : Spec.fixedCharacterStatement := by
  intro moduli S u v hu hv huf hvf
  obtain ⟨d, hd, hcond, _, hprim, _, _⟩ :=
    SexticSieveSymbols.column_product moduli S u v hu.1 hu.2 hv.2 huf hvf
  let c₀ := rpart d
  have hc₀ : c₀.val = conductorValue u v := (radical_eq d).trans hcond.symm
  refine ⟨d, c₀, hc₀, hd, hc₀.symm ▸ hprim, ?_⟩
  intro x y b b' hx hy hxs hys hxu hxv hyu hyv hxy hb hb'
  have b_eq : b = imul u x := Subtype.ext hb
  have b'_eq : b' = imul v y := Subtype.ext hb'
  have vb (P) : ν P b = ν P u + ν P x := b_eq ▸ val_mul P u x
  have vb' (P) : ν P b' = ν P v + ν P y := b'_eq ▸ val_mul P v y
  have disj (P) : (ν P x = 0 ∨ ν P u = 0) ∧ (ν P x = 0 ∨ ν P v = 0) ∧
      (ν P y = 0 ∨ ν P u = 0) ∧ (ν P y = 0 ∨ ν P v = 0) ∧
      (ν P x = 0 ∨ ν P y = 0) :=
    ⟨coprime_valuations hxu P, coprime_valuations hxv P, coprime_valuations hyu P,
      coprime_valuations hyv P, coprime_valuations hxy P⟩
  have hbf : sixthPowerFreeValue b := fun P => by
    have := huf P
    have := hxs P
    have := (disj P).1
    rw [vb]
    omega
  have hbf' : sixthPowerFreeValue b' := fun P => by
    have := hvf P
    have := hys P
    have := (disj P).2.2.2.1
    rw [vb']
    omega
  have hbg : IsGood S b.val := by
    rw [b_eq]
    exact good_mul hu.2 hx.2 (fun P hP => (hu.1.2.2.1 P hP).2)
  have hbg' : IsGood S b'.val := by
    rw [b'_eq]
    exact good_mul hv.2 hy.2 (fun P hP => (hu.1.2.2.1 P hP).2)
  obtain ⟨D, hD, hCD, _, hprimD, _, hprod⟩ :=
    SexticSieveSymbols.column_product moduli S b b' hu.1 hbg hbg' hbf hbf'
  have hxcase (P) (h : ν P x ≠ 0) :
      ν P u = 0 ∧ ν P v = 0 ∧ ν P x = 1 ∧ ν P y = 0 := by
    obtain ⟨h₁, h₂, _, _, h₅⟩ := disj P
    have := hxs P
    omega
  have hycase (P) (h : ν P y ≠ 0) :
      ν P u = 0 ∧ ν P v = 0 ∧ ν P x = 0 ∧ ν P y = 1 := by
    obtain ⟨_, _, h₃, h₄, h₅⟩ := disj P
    have := hys P
    omega
  have above (P) (h : ν P x ≠ 0 ∨ ν P y ≠ 0) : ν P d = 0 := by
    have h₁ : ν P u = 0 ∧ ν P v = 0 := h.elim
      (fun h => ⟨(hxcase P h).1, (hxcase P h).2.1⟩)
      (fun h => ⟨(hycase P h).1, (hycase P h).2.1⟩)
    simp [hd, differenceExponent, h₁.1, h₁.2]
  have hcopX : Coprime c₀ x := by
    apply sup_eq_top_of_no_common
    intro P hc hxP
    rw [show ν P c₀ = min 1 (ν P d) from val_rad d P, above P (Or.inl hxP.ne')] at hc
    simp at hc
  have hcopY : Coprime c₀ y := by
    apply sup_eq_top_of_no_common
    intro P hc hyP
    rw [show ν P c₀ = min 1 (ν P d) from val_rad d P, above P (Or.inr hyP.ne')] at hc
    simp at hc
  have hexp (P) : ν P D = ν P d + ν P x + 5 * ν P y := by
    by_cases hX : ν P x = 0
    · by_cases hY : ν P y = 0
      · simp [hD, hd, differenceExponent, vb, vb', hX, hY]
      · obtain ⟨hu, hv, hx, hy⟩ := hycase P hY
        simp [hD, differenceExponent, vb, vb', above P (Or.inr hY), hu, hv, hx, hy]
    · obtain ⟨hu, hv, hx, hy⟩ := hxcase P hX
      simp [hD, differenceExponent, vb, vb', above P (Or.inl hX), hu, hv, hx, hy]
  have hmatch : matchingRadicalValue b b' = matchingRadicalValue u v := by
    have hset : {P : Ideal Integer | 0 < ν P b ∧ ν P b = ν P b'} =
        {P : Ideal Integer | 0 < ν P u ∧ ν P u = ν P v} := by
      apply Set.ext
      intro P
      change (0 < ν P b ∧ ν P b = ν P b') ↔ (0 < ν P u ∧ ν P u = ν P v)
      rw [vb, vb']
      by_cases hX : ν P x = 0
      · by_cases hY : ν P y = 0
        · simp [hX, hY]
        · obtain ⟨hu, hv, hx, hy⟩ := hycase P hY
          simp [hu, hv, hx, hy]
      · obtain ⟨hu, hv, hx, hy⟩ := hxcase P hX
        simp [hu, hv, hx, hy]
    unfold matchingRadicalValue
    rw [hset]
  have hrad : rpart D = imul (imul c₀ x) y := by
    apply val_ext
    intro P
    rw [val_rad, val_mul, val_mul]
    simp only [V, hexp, show ν P c₀ = min 1 (ν P d) from val_rad d P]
    by_cases hX : ν P x = 0
    · by_cases hY : ν P y = 0
      · simp [hX, hY]
      · simp [(hycase P hY).2.2.1, (hycase P hY).2.2.2, above P (Or.inr hY)]
    · simp [(hxcase P hX).2.2.1, (hxcase P hX).2.2.2, above P (Or.inl hX)]
  have hD_eq : D = imul (imul d x) (ipow y 5) := by
    apply val_ext
    intro P
    rw [val_mul, val_mul, val_pow]
    exact hexp P
  have hchar : sexticSymbol D = phaseCharacter (sexticSymbol d) x y := by
    funext a
    rw [phaseCharacter, hD_eq]
    have hm (I J : NonzeroIdeal) : sexticSymbol (imul I J) a = sexticSymbol I a * sexticSymbol J a :=
      Symbols.symbol_mul_denominator 6 1 I J (imul I J) a rfl
    rw [hm, hm, symbol_fifth hy hys]
  refine ⟨hcopX, hcopY, hmatch, hCD.trans ((radical_eq D).symm.trans (congrArg Subtype.val hrad)),
    hchar ▸ hprimD, ?_⟩
  intro a
  have hmask := congrArg (fun I : Ideal Integer =>
    if IsUnit (Ideal.Quotient.mk I a) then (1 : ℂ) else 0) hmatch
  have hh := hprod a
  rw [hchar] at hh
  exact hh.trans (congrArg (fun k => k * phaseCharacter (sexticSymbol d) x y a) hmask)

open private valuation_eq_count from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Eis

private def oneIdeal : NonzeroIdeal := ⟨⊤, top_ne_bot⟩

private theorem top_iff_valuations_zero (a : NonzeroIdeal) :
    a.val = ⊤ ↔ ∀ P, ν P a = 0 := by
  have h₁ (P) : ν P oneIdeal = 0 := by
    change Eis.idealValuation P oneIdeal = 0
    rw [valuation_eq_count]
    have htop : oneIdeal.val = (1 : Ideal Integer) := Ideal.one_eq_top.symm
    rw [htop, UniqueFactorizationMonoid.normalizedFactors_one, Multiset.count_zero]
  constructor
  · intro h P
    have he : a = oneIdeal := Subtype.ext h
    rw [he, h₁]
  · intro h
    exact congrArg Subtype.val (val_ext fun P => (h P).trans (h₁ P).symm : a = oneIdeal)


theorem column_data : Spec.columnDataStatement := by
  intro S b b' g d₁ d₂ y₁ y₂ x₁ x₂ hb hb' hbf hbf' hg hd₁ hd₂ hy₁ hy₂ hx₁ hx₂ u v hu hv
  have hg' : g = gpart b b' := Subtype.ext (hg.trans (g_eq b b').symm)
  have ed₁ : d₁ = dpart b g := Subtype.ext (hd₁.trans (d_eq b g).symm)
  have ed₂ : d₂ = dpart b' g := Subtype.ext (hd₂.trans (d_eq b' g).symm)
  have ey₁ : y₁ = ypart b g := Subtype.ext (hy₁.trans (y_eq b g).symm)
  have ey₂ : y₂ = ypart b' g := Subtype.ext (hy₂.trans (y_eq b' g).symm)
  have ex₁ : x₁ = xpart b g := Subtype.ext (hx₁.trans (x_eq b g).symm)
  have ex₂ : x₂ = xpart b' g := Subtype.ext (hx₂.trans (x_eq b' g).symm)
  have eu : u = imul d₁ y₁ := Subtype.ext hu
  have ev : v = imul d₂ y₂ := Subtype.ext hv
  have e₁ : b = imul u x₁ := by rw [eu, ed₁, ey₁, ex₁, separation]
  have e₂ : b' = imul v x₂ := by rw [ev, ed₂, ey₂, ex₂, separation]
  have sum₁ (P) : ν P b = ν P u + ν P x₁ := by
    exact (congrArg (ν P) e₁).trans (val_mul P u x₁)
  have sum₂ (P) : ν P b' = ν P v + ν P x₂ := by
    exact (congrArg (ν P) e₂).trans (val_mul P v x₂)
  have vX₁ (P) : ν P x₁ = (if ν P b = 1 ∧ ¬g.val ≤ P then 1 else 0) := congrArg (ν P) ex₁ |>.trans (val_x b g P)
  have vX₂ (P) : ν P x₂ = (if ν P b' = 1 ∧ ¬g.val ≤ P then 1 else 0) := congrArg (ν P) ex₂ |>.trans (val_x b' g P)
  have vY₁ (P) : ν P y₁ = (if 2 ≤ ν P b ∧ ¬g.val ≤ P then ν P b else 0) := congrArg (ν P) ey₁ |>.trans (val_y b g P)
  have vY₂ (P) : ν P y₂ = (if 2 ≤ ν P b' ∧ ¬g.val ≤ P then ν P b' else 0) := congrArg (ν P) ey₂ |>.trans (val_y b' g P)
  have vG (P) : ν P g = min (min 1 (ν P b)) (min 1 (ν P b')) := by
    change V P g = _
    rw [hg', val_g]
  have shared (P) (h₁ : 0 < ν P b) (h₂ : 0 < ν P b') : g.val ≤ P := by
    rw [divides_prime (prime_of_val_ne_zero h₁.ne')]
    change 1 ≤ ν P g
    rw [vG]
    omega
  have good_le (a B : NonzeroIdeal) (hB : IsGood S B.val) (h : B.val ≤ a.val) :
      IsGood S a.val := fun P hP hl => hB P hP (h.trans hl)
  have Pu : b.val ≤ u.val := by rw [e₁]; exact Ideal.mul_le_left
  have Pv : b'.val ≤ v.val := by rw [e₂]; exact Ideal.mul_le_left
  have Px₁ : b.val ≤ x₁.val := by rw [e₁]; exact Ideal.mul_le_right
  have Px₂ : b'.val ≤ x₂.val := by rw [e₂]; exact Ideal.mul_le_right
  have Y₁supp (P) (h : 0 < ν P y₁) : 0 < ν P b ∧ ¬g.val ≤ P := by
    rw [vY₁] at h
    split at h
    · rename_i hh
      exact ⟨h, hh.2⟩
    · omega
  have Y₂supp (P) (h : 0 < ν P y₂) : 0 < ν P b' ∧ ¬g.val ≤ P := by
    rw [vY₂] at h
    split at h
    · rename_i hh
      exact ⟨h, hh.2⟩
    · omega
  have X₁supp (P) (h : 0 < ν P x₁) : ν P b = 1 ∧ ¬g.val ≤ P := by
    rw [vX₁] at h
    split at h
    · assumption
    · omega
  have X₂supp (P) (h : 0 < ν P x₂) : ν P b' = 1 ∧ ¬g.val ≤ P := by
    rw [vX₂] at h
    split at h
    · assumption
    · omega
  have only₁ (P) (h : 0 < ν P x₁) : ν P u = 0 ∧ ν P b' = 0 := by
    obtain ⟨hn, hg⟩ := X₁supp P h
    have hzero : ν P b' = 0 := Nat.eq_zero_of_not_pos (fun hp => hg (shared P (by omega) hp))
    exact ⟨by have := sum₁ P; omega, hzero⟩
  have only₂ (P) (h : 0 < ν P x₂) : ν P v = 0 ∧ ν P b = 0 := by
    obtain ⟨hn, hg⟩ := X₂supp P h
    have hzero : ν P b = 0 := Nat.eq_zero_of_not_pos (fun hp => hg (shared P hp (by omega)))
    exact ⟨by have := sum₂ P; omega, hzero⟩
  refine ⟨congrArg Subtype.val e₁, congrArg Subtype.val e₂, good_le u b hb Pu,
    good_le v b' hb' Pv, fun P => Nat.lt_of_le_of_lt (le_iff_val.mp Pu P) (hbf P),
    fun P => Nat.lt_of_le_of_lt (le_iff_val.mp Pv P) (hbf' P),
    good_le x₁ b hb Px₁, good_le x₂ b' hb' Px₂,
    fun P => by rw [vX₁]; split <;> decide,
    fun P => by rw [vX₂]; split <;> decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact sup_eq_top_of_no_common _ _ (fun P h₁ h₂ =>
      (Y₁supp P h₁).2 (shared P (Y₁supp P h₁).1 (Y₂supp P h₂).1))
  · exact sup_eq_top_of_no_common _ _ (fun P h₁ h₂ =>
      (Nat.ne_of_gt (Y₂supp P h₂).1) (only₁ P h₁).2)
  · exact sup_eq_top_of_no_common _ _ (fun P h₂ h₁ =>
      (Nat.ne_of_gt (Y₁supp P h₁).1) (only₂ P h₂).2)
  · exact sup_eq_top_of_no_common _ _ (fun P hx hu => hu.ne' (only₁ P hx).1)
  · exact sup_eq_top_of_no_common _ _ (fun P hx hv => by have := sum₂ P; have := (only₁ P hx).2; omega)
  · exact sup_eq_top_of_no_common _ _ (fun P hx hu => by have := sum₁ P; have := (only₂ P hx).2; omega)
  · exact sup_eq_top_of_no_common _ _ (fun P hx hv => hv.ne' (only₂ P hx).1)
  · exact sup_eq_top_of_no_common _ _ (fun P hx hy => by have := sum₂ P; have := (only₁ P hx).2; omega)
  · rw [← differing_eq, top_iff_valuations_zero, top_iff_valuations_zero,
      top_iff_valuations_zero, top_iff_valuations_zero, top_iff_valuations_zero]
    constructor
    · intro he
      refine ⟨fun P => by change V P (commonKind b b' False) = 0; simp [val_kind, he], ?_, ?_, ?_, ?_⟩
      · intro P
        exact Nat.eq_zero_of_not_pos (fun h =>
          (Y₁supp P h).2 (shared P (Y₁supp P h).1 (he ▸ (Y₁supp P h).1)))
      · intro P
        exact Nat.eq_zero_of_not_pos (fun h =>
          (Y₂supp P h).2 (shared P (he.symm ▸ (Y₂supp P h).1) (Y₂supp P h).1))
      · intro P
        exact Nat.eq_zero_of_not_pos (fun h => by
          have := (X₁supp P h).1
          have := (only₁ P h).2
          rw [he] at ‹ν P b = 1›
          omega)
      · intro P
        exact Nat.eq_zero_of_not_pos (fun h => by
          have := (X₂supp P h).1
          have := (only₂ P h).2
          rw [← he] at ‹ν P b' = 1›
          omega)
    · rintro ⟨hd, hy₁, hy₂, hx₁, hx₂⟩
      apply val_ext
      intro P
      have hdiff : V P (commonKind b b' False) = 0 := hd P
      rw [val_kind] at hdiff
      simp only [V, iff_false] at hdiff
      change ν P b = ν P b' 
      by_contra hn
      have one_zero : ν P b = 0 ∨ ν P b' = 0 := by
        by_contra! hp
        simp [hp.1, hp.2, hn] at hdiff
      have no₁ (hz : ν P b' = 0) : ν P b = 0 := by
        by_contra hne
        have hng : ¬g.val ≤ P := by
          rw [divides_prime (prime_of_val_ne_zero hne)]
          change ¬1 ≤ ν P g
          rw [vG, hz]
          simp
        have hx := (vX₁ P).symm.trans (hx₁ P)
        have hy := (vY₁ P).symm.trans (hy₁ P)
        by_cases h : ν P b = 1
        · simp [h, hng] at hx
        · have h₂ : 2 ≤ ν P b := by omega
          simp [h₂, hng, hne] at hy
      have no₂ (hz : ν P b = 0) : ν P b' = 0 := by
        by_contra hne
        have hng : ¬g.val ≤ P := by
          rw [divides_prime (prime_of_val_ne_zero hne)]
          change ¬1 ≤ ν P g
          rw [vG, hz]
          simp
        have hx := (vX₂ P).symm.trans (hx₂ P)
        have hy := (vY₂ P).symm.trans (hy₂ P)
        by_cases h : ν P b' = 1
        · simp [h, hng] at hx
        · have h₂ : 2 ≤ ν P b' := by omega
          simp [h₂, hng, hne] at hy
      exact hn (one_zero.elim (fun h => h.trans (no₂ h).symm) (fun h => (no₁ h).trans h.symm))

theorem common_phase_bound : Spec.commonPhaseBound := by
  intro c₀ e f hf h
  simp only [commonPhase, norm_mul, norm_star, SexticMixedGauss.gauss_norm _ _ hf, one_mul]
  have hn := char_norm_le (quotient_character hf)
  exact (mul_le_mul (hn _) (hn _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

theorem common_radical : Spec.commonRadicalStatement := by
  intro u v x y b b' hxs hys hxu hxv hyu hyv hb hb'
  have b_eq : b = imul u x := Subtype.ext hb
  have b'_eq : b' = imul v y := Subtype.ext hb'
  have vb (P) : ν P b = ν P u + ν P x :=
    (congrArg (ν P) b_eq).trans (val_mul P u x)
  have vb' (P) : ν P b' = ν P v + ν P y :=
    (congrArg (ν P) b'_eq).trans (val_mul P v y)
  have supports (P) : (ν P x = 0 ∨ ν P u = 0) ∧ (ν P x = 0 ∨ ν P v = 0) ∧
      (ν P y = 0 ∨ ν P u = 0) ∧ (ν P y = 0 ∨ ν P v = 0) :=
    ⟨coprime_valuations hxu P, coprime_valuations hxv P,
      coprime_valuations hyu P, coprime_valuations hyv P⟩
  have vg (B C : NonzeroIdeal) (P : Ideal Integer) :
      ν P (gpart B C) = min (min 1 (ν P B)) (min 1 (ν P C)) := val_g B C P
  constructor
  · rw [← g_eq, ← g_eq]
    constructor
    · intro hg
      have he : gpart b b' = gpart u v := Subtype.ext hg
      apply sup_eq_top_of_no_common
      intro P hx hy
      have hh := congrArg (ν P) he
      rw [vg, vg, vb, vb'] at hh
      obtain ⟨h₁, h₂, _, _⟩ := supports P
      omega
    · intro hxy
      apply congrArg Subtype.val
      apply val_ext
      intro P
      change ν P (gpart b b') = ν P (gpart u v)
      rw [vg, vg, vb, vb']
      obtain ⟨h₁, h₂, h₃, h₄⟩ := supports P
      have := coprime_valuations hxy P
      omega
  · intro hxy
    constructor
    · intro hbEq
      have hh (P) : ν P u + ν P x = ν P v + ν P y := by
        rw [← vb, ← vb', hbEq]
      have hzero (P) : ν P x = 0 ∧ ν P y = 0 := by
        obtain ⟨h₁, h₂, h₃, h₄⟩ := supports P
        have := coprime_valuations hxy P
        have := hh P
        omega
      exact ⟨val_ext (fun P => by
          change ν P u = ν P v
          simpa [(hzero P).1, (hzero P).2] using hh P),
        (top_iff_valuations_zero x).mpr fun P => (hzero P).1,
        (top_iff_valuations_zero y).mpr fun P => (hzero P).2⟩
    · rintro ⟨he, hx, hy⟩
      apply Subtype.ext
      rw [hb, hb', he, hx, hy]

end

end OrdinaryV89.SexticSeparatePhases
