import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticPoissonPair
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticMixedGauss
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticIdealSizes
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Rows
import Batteries.Tactic.OpenPrivate

namespace OrdinaryV89.SexticPoissonPair

open LocalUniformity.Eisenstein
open SexticSieveSymbols.Spec (HasPrimitiveCharacter)
open scoped BigOperators
open Spec Classical

noncomputable section

set_option linter.style.haveILetI false

open private lattice_transform finiteTransform mobius_inclusion finite_divisors
  integralNorm_mul integralNorm_generator idealNorm_pos
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Pair
open private quotient_unit from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCoeff
open private principal_mem from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Eis
open private primes prime_of_mem mem_primes primeMask mask_eq radical_inf val_le_iff val_mask maskExponent valuation_count ext_val
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticSieveSymbols

private theorem unit_iff_sup (I : NonzeroIdeal) (a : Integer) :
    IsUnit (Ideal.Quotient.mk I.val a) ↔ principal a ⊔ I.val = ⊤ := by
  rw [sup_comm]
  refine ⟨?_, quotient_unit I a⟩
  intro hu
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective v
  rw [← map_mul, ← map_one (Ideal.Quotient.mk I.val)] at hv
  have h₁ : 1 - a * b ∈ I.val := Ideal.Quotient.eq.mp hv.symm
  have h₂ : a * b ∈ principal a := (principal_mem _ _).mpr ⟨b, rfl⟩
  exact (Ideal.eq_top_iff_one _).mpr
    (Submodule.mem_sup.mpr ⟨_, h₁, _, h₂, sub_add_cancel _ _⟩)

private theorem matching_exists (b b' : NonzeroIdeal) :
    ∃ M : NonzeroIdeal, M.val = SexticSieveDefs.Spec.matchingRadicalValue b b' := by
  classical
  let p (P : Ideal Integer) := 0 < idealValuation P b ∧ idealValuation P b = idealValuation P b'
  exact ⟨primeMask (primes b) (fun _ => prime_of_mem) p,
    mask_eq (fun P h => (mem_primes b P).mpr h.1)⟩

private theorem character_norm_le (I : NonzeroIdeal) (χ : MulChar (Integer ⧸ I.val) ℂ)
    (x : Integer ⧸ I.val) : ‖χ x‖ ≤ 1 := by
  classical
  letI := Symbols.finite_residue I
  letI := Fintype.ofFinite (Integer ⧸ I.val)ˣ
  by_cases h : IsUnit x
  · obtain ⟨u, rfl⟩ := h
    exact (Complex.norm_eq_one_of_mem_rootsOfUnity (χ.apply_mem_rootsOfUnity u)).le
  · simp [χ.map_nonunit h]

private theorem poissoned_character (I : NonzeroIdeal) (χ : Integer → ℂ)
    (hχ : HasPrimitiveCharacter I.val χ) (hI : I.val ≠ ⊤)
    (f : SchwartzMap ℂ ℂ) (W : ℝ → ℂ)
    (hW : ∀ z, f z = W (normSquared z)) (T : ℝ) (hT : 0 < T) :
    (∑' n : Integer, χ n * W (PairSpec.integralNorm n / T)) =
      ((T : ℂ) / (Real.sqrt (idealNorm I : ℝ) : ℂ)) *
        SexticMixedGauss.Spec.gaussValue I χ * dualRows f ((idealNorm I : ℝ) / T) χ := by
  classical
  have hfreq := SexticMixedGauss.gauss_frequency I χ hχ
  obtain ⟨F, hF, _⟩ := hχ
  have hzero : χ 0 = 0 := by
    rw [← hF, map_zero]
    letI : Nontrivial (Integer ⧸ I.val) := Ideal.Quotient.nontrivial_iff.mpr hI
    exact F.map_nonunit not_isUnit_zero
  have hn := idealNorm_pos I
  have hs : (Real.sqrt (idealNorm I : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hn).ne'
  have hsq : (Real.sqrt (idealNorm I : ℝ) : ℂ) ^ 2 = (idealNorm I : ℂ) := by
    exact_mod_cast Real.sq_sqrt hn.le
  have hraw (h : Integer) : finiteTransform I F h =
      (Real.sqrt (idealNorm I : ℝ) : ℂ) * (star (χ h) * SexticMixedGauss.Spec.gaussValue I χ) := by
    have he := hfreq h
    unfold SexticMixedGauss.Spec.normalizedTransformValue at he
    simp only [← hF, Ideal.Quotient.mk_out] at he
    change (Real.sqrt (idealNorm I : ℝ) : ℂ)⁻¹ * finiteTransform I F h = _ at he
    simpa only [hF] using (inv_mul_eq_iff_eq_mul₀ hs).mp he
  simp_rw [← hF] -- apply Poisson summation before absorbing the Gauss factor
  rw [lattice_transform I f W hW F T hT]
  simp_rw [hraw]
  have hd (h : Integer) : T * PairSpec.integralNorm h / (idealNorm I : ℝ) =
      normSquared (embedding h) / ((idealNorm I : ℝ) / T) := by
    unfold PairSpec.integralNorm
    field_simp
  simp_rw [hd, show ∀ a b c d : ℂ, a * (b * c) * d = (a * c) * (b * d) by
    intro a b c d; ring, tsum_mul_left]
  have hrestrict :
      (∑' h : Integer, star (χ h) *
        RadialSpec.profile (fourier f) (normSquared (embedding h) / ((idealNorm I : ℝ) / T))) =
      dualRows f ((idealNorm I : ℝ) / T) χ := by
    unfold dualRows
    let a (h : Integer) := star (χ h) *
      RadialSpec.profile (fourier f) (normSquared (embedding h) / ((idealNorm I : ℝ) / T))
    calc
      _ = ∑' h, Set.indicator {h : Integer | h ≠ 0} a h := by
        apply tsum_congr
        intro h
        by_cases hh : h = 0 <;> simp [a, Set.indicator, hh, hzero]
      _ = _ := (tsum_subtype {h : Integer | h ≠ 0} a).symm
  rw [hrestrict, ← mul_assoc, ← mul_assoc]
  congr 2
  push_cast
  rw [← hsq]
  field_simp

private theorem pair_formula_of_character {M I b b' : NonzeroIdeal} (χ : Integer → ℂ)
    (hχ : HasPrimitiveCharacter I.val χ) (hI : I.val ≠ ⊤)
    (hpoint : ∀ x : Integer, sexticSymbol b x * star (sexticSymbol b' x) =
      (if IsUnit (Ideal.Quotient.mk M.val x) then 1 else 0) * χ x)
    (Φ : ℝ → ℝ) (f : SchwartzMap ℂ ℂ) (CΦ : ℝ)
    (hΦ : SexticIdeals.Spec.majorantValue Φ f CΦ) (A : ℝ) (hA : 1 ≤ A) :
    pairSum Φ A b b' =
      ∑ᶠ e : {e : NonzeroIdeal // M.val ≤ e.val}, divisorTerm f A I e.val χ := by
  classical
  obtain ⟨F, hF, hprim⟩ := hχ
  have hχ : HasPrimitiveCharacter I.val χ := ⟨F, hF, hprim⟩
  let W : ℝ → ℂ := fun s => (Φ s : ℂ)
  let G (a : Integer) := χ a * W (PairSpec.integralNorm a / A)
  obtain ⟨_, _, hsum⟩ := SexticIdealSizes.radial_sum Φ f CΦ hΦ
  have hG : Summable (fun a => ‖G a‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (hsum A hA).1
    intro a
    have hp : 0 ≤ Φ (PairSpec.integralNorm a / A) :=
      hΦ.2.2.1 _ (Set.mem_Ici.mpr (by unfold PairSpec.integralNorm normSquared; positivity))
    simp only [G, W, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp]
    exact mul_le_of_le_one_left hp (by rw [← hF]; exact character_norm_le I F _)
  have heq (a : Integer) : sexticSymbol b a * star (sexticSymbol b' a) *
      (Φ (normSquared (embedding a) / A) : ℂ) =
      if principal a ⊔ M.val = ⊤ then G a else 0 := by
    rw [hpoint]
    by_cases hh : principal a ⊔ M.val = ⊤
    · rw [ite_eq_left hh, ite_eq_left ((unit_iff_sup M a).mpr hh), one_mul]
      rfl
    · rw [ite_eq_right hh, ite_eq_right (fun hu => hh ((unit_iff_sup M a).mp hu)), zero_mul, zero_mul]
  unfold pairSum
  simp_rw [heq]
  rw [mobius_inclusion M G hG]
  let H (e : NonzeroIdeal) := (idealMobius e : ℂ) * ∑' n : Integer, G (normalizedGenerator e * n)
  have hsub : (∑ᶠ e : NonzeroIdeal, if M.val ≤ e.val then H e else 0) =
      ∑ᶠ e : {e : NonzeroIdeal // M.val ≤ e.val}, H e.val := by
    have hf := finite_divisors M
    haveI : Finite {e : NonzeroIdeal // M.val ≤ e.val} := hf
    have hs : (Function.support (fun e : NonzeroIdeal =>
        if M.val ≤ e.val then H e else 0)).Finite := hf.subset (by
      intro e h
      by_contra he
      exact h (ite_eq_right he))
    have hs' : (Function.support (fun e : {e : NonzeroIdeal // M.val ≤ e.val} =>
        H e.val)).Finite := Set.toFinite _
    rw [← tsum_eq_finsum (L := SummationFilter.unconditional NonzeroIdeal) hs,
      ← tsum_eq_finsum (L := SummationFilter.unconditional {e : NonzeroIdeal // M.val ≤ e.val}) hs']
    exact (tsum_subtype {e : NonzeroIdeal | M.val ≤ e.val} H).symm
  rw [hsub]
  apply finsum_congr
  rintro ⟨e, he⟩
  dsimp only [H, Subtype.coe_mk]
  have hN := idealNorm_pos e
  have hA' : 0 < A := by linarith
  let T := A / (idealNorm e : ℝ)
  have hT : 0 < T := div_pos hA' hN
  have hmul (a n : Integer) : χ (a * n) = χ a * χ n := by
    simp only [← hF, map_mul]
  have hGmul (n : Integer) : G (normalizedGenerator e * n) =
      χ (normalizedGenerator e) * (χ n * W (PairSpec.integralNorm n / T)) := by
    dsimp only [G]
    rw [hmul, integralNorm_mul, integralNorm_generator, mul_assoc]
    congr 2
    dsimp [T]
    simp only [div_div_eq_mul_div]
    ring
  simp_rw [hGmul, tsum_mul_left, poissoned_character I χ hχ hI f W hΦ.2.2.2.2.1 T hT]
  have hscale : (idealNorm I : ℝ) / T = (idealNorm I : ℝ) * idealNorm e / A := by
    dsimp [T]
    rw [div_div_eq_mul_div]
  rw [hscale]
  unfold divisorTerm
  dsimp [T]
  push_cast
  ring

theorem poisson_formula : Spec.formula := by
  classical
  intro moduli S hS b b' hb hb' hf hf' hne
  obtain ⟨d, hd, hc, _, hp, hnt, hpair⟩ :=
    SexticSieveSymbols.column_product moduli S b b' hS hb hb' hf hf'
  obtain ⟨M, hM⟩ := matching_exists b b'
  let I : NonzeroIdeal := ⟨SexticSieveDefs.Spec.conductorValue b b', by
    rw [hc, SexticSieveDefs.Spec.radicalValue]
    intro h
    have hl : d.val ≤ idealRadical d := by
      rw [radical_inf]
      exact le_iInf fun P => le_iInf fun hP => (val_le_iff d
        (prime_of_mem hP)).mp ((mem_primes d P).mp hP)
    exact d.property (le_bot_iff.mp (hl.trans_eq h))⟩
  have hI : I.val ≠ ⊤ := (hnt hne).1
  have hzero : sexticSymbol d 0 = 0 := by
    obtain ⟨F, hF, _⟩ := hp
    change ∀ x, F (Ideal.Quotient.mk I.val x) = sexticSymbol d x at hF
    rw [← hF, map_zero]
    letI : Nontrivial (Integer ⧸ I.val) := Ideal.Quotient.nontrivial_iff.mpr hI
    exact F.map_nonunit not_isUnit_zero
  refine ⟨M, I, d, hM, rfl, hd, SexticMixedGauss.gauss_norm I _ hp, ?_, ?_⟩
  · rw [SexticMixedGauss.gauss_frequency I _ hp, hzero, star_zero, zero_mul]
  · apply pair_formula_of_character (I := I) (M := M) _ hp hI
    let P (J : Ideal Integer) : Prop := ∀ x : Integer,
      sexticSymbol b x * star (sexticSymbol b' x) =
        (if IsUnit (Ideal.Quotient.mk J x) then 1 else 0) * sexticSymbol d x
    exact (congrArg P hM).mpr hpair

private def support_embedding {T : ℝ} (hT : 0 < T)
    {Φ f CΦ} (hΦ : SexticIdeals.Spec.majorantValue Φ f CΦ) (χ : Integer → ℂ) :
    dualSupport f T χ ↪ SexticIdealSizes.Spec.elementsUpTo (CΦ * T) :=
  ⟨fun h => ⟨h.val.val, h.val.property, by
      have hn : normSquared (embedding h.val.val) / T ∈ Set.Ici (0 : ℝ) := by
        apply Set.mem_Ici.mpr
        unfold normSquared
        positivity
      have hs : normSquared (embedding h.val.val) / T ∈
          tsupport (RadialSpec.profile (fourier f)) :=
        subset_tsupport _ (right_ne_zero_of_mul h.property)
      exact (div_le_iff₀ hT).mp (hΦ.2.2.2.2.2 ⟨hn, hs⟩).2⟩,
    fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun y : SexticIdealSizes.Spec.elementsUpTo (CΦ * T) => y.val) h))⟩

theorem dual_count : Spec.dualCount := by
  intro Φ f CΦ hΦ
  obtain ⟨hfin, hempty, K, hK, hcount⟩ := SexticIdealSizes.element_count
  refine ⟨K * CΦ, mul_pos hK hΦ.1, ?_⟩
  intro T χ hT
  let e := support_embedding hT hΦ χ
  haveI : Finite (SexticIdealSizes.Spec.elementsUpTo (CΦ * T)) := (hfin (CΦ * T)).1
  haveI : Finite (dualSupport f T χ) := Finite.of_injective e e.injective
  refine ⟨Set.toFinite _, ?_, ?_⟩
  · have hcard := Nat.card_le_card_of_injective e e.injective
    calc
      _ ≤ (Nat.card (SexticIdealSizes.Spec.elementsUpTo (CΦ * T)) : ℝ) := by exact_mod_cast hcard
      _ ≤ _ := by rw [mul_assoc]; exact hcount _ (mul_nonneg hΦ.1.le hT.le)
  · intro ht
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro h hh
    have ha : h.val ∈ SexticIdealSizes.Spec.elementsUpTo (CΦ * T) := (e ⟨h, hh⟩).property
    rw [hempty _ ht] at ha
    exact ha

open private divisors mem_divisors divisors_card divisor_norm_le mobius_norm
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Rows
open private mulIdeal idealNorm_mul
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZQuadratic

private theorem dual_rows_bound {Φ f CΦ} (hΦ : SexticIdeals.Spec.majorantValue Φ f CΦ) :
    ∃ L : ℝ, 0 < L ∧ ∀ (T : ℝ) (χ : Integer → ℂ), 0 < T →
      (∀ x, ‖χ x‖ ≤ 1) → ‖dualRows f T χ‖ ≤ L * T := by
  classical
  obtain ⟨K, hK, hc⟩ := dual_count Φ f CΦ hΦ
  obtain ⟨g, hg, _, _⟩ := Radial.transform (fun s => (Φ s : ℂ)) f hΦ.2.2.2.2.1
  let D := (SchwartzMap.seminorm ℝ 0 0) g
  have hD : 0 ≤ D := apply_nonneg _ _
  refine ⟨(D + 1) * K, mul_pos (by linarith) hK, ?_⟩
  intro T χ hT hχ
  obtain ⟨hf, hcard, _⟩ := hc T χ hT
  let s := hf.toFinset
  let a (h : {h : Integer // h ≠ 0}) :=
    star (χ h.val) * RadialSpec.profile (fourier f) (normSquared (embedding h.val) / T)
  have hsum : ‖∑ h ∈ s, a h‖ ≤ ∑ h ∈ s, ‖a h‖ := norm_sum_le _ _
  unfold dualRows
  change ‖∑' h, a h‖ ≤ _
  rw [tsum_eq_sum (s := s) (fun h hh => by
    by_contra hne
    exact hh (hf.mem_toFinset.mpr hne))]
  refine hsum.trans ?_
  calc
    _ ≤ ∑ _h ∈ s, (D + 1) := by
      apply Finset.sum_le_sum
      intro h _
      rw [show ‖a h‖ = ‖χ h.val‖ *
          ‖g (Real.sqrt (normSquared (embedding h.val) / T) : ℂ)‖ by
        simp only [a, norm_mul, norm_star, RadialSpec.profile, hg]]
      have hh := SchwartzMap.norm_le_seminorm ℝ g
        (Real.sqrt (normSquared (embedding h.val) / T) : ℂ)
      exact (mul_le_mul (hχ _) hh (norm_nonneg _) zero_le_one).trans (by dsimp [D]; linarith)
    _ = (D + 1) * (Nat.card (dualSupport f T χ) : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm, Nat.card_coe_set_eq,
        Set.ncard_eq_toFinset_card _ hf]
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hcard (by linarith)

set_option maxHeartbeats 500000 in
theorem pair_bound : Spec.pairBound := by
  classical
  intro moduli S hS Φ f CΦ hΦ
  obtain ⟨L, hL, hrows⟩ := dual_rows_bound hΦ
  refine ⟨L, hL, ?_⟩
  intro b b' M I hb hb' hf hf' hne hM hI A hA
  obtain ⟨M', I', d, hM', hI', hd, hg, _, hformula⟩ :=
    poisson_formula moduli S hS b b' hb hb' hf hf' hne
  have hm : M' = M := Subtype.ext (hM'.trans hM.symm)
  have hi : I' = I := Subtype.ext (hI'.trans hI.symm)
  subst M'
  subst I'
  have hχ (x : Integer) : ‖sexticSymbol d x‖ ≤ 1 := by
    obtain ⟨d', hd', hc', _, hp, _, _⟩ :=
      SexticSieveSymbols.column_product moduli S b b' hS hb hb' hf hf'
    have he : d' = d := ext_val (fun P => (hd' P).trans (hd P).symm)
    subst d'
    have hp' : HasPrimitiveCharacter I.val (sexticSymbol d) := hI.symm ▸ hp
    obtain ⟨F, hF, _⟩ := hp'
    rw [← hF]
    exact character_norm_le I F _
  rw [hformula Φ f CΦ hΦ A hA]
  haveI : Finite {e : NonzeroIdeal // M.val ≤ e.val} := finite_divisors M
  letI := Fintype.ofFinite {e : NonzeroIdeal // M.val ≤ e.val}
  have hcard : Fintype.card {e : NonzeroIdeal // M.val ≤ e.val} = idealDivisorCount M := by
    let E : {e : NonzeroIdeal // M.val ≤ e.val} ≃ (divisors M : Type) :=
      Equiv.subtypeEquivRight (fun _ => mem_divisors.symm)
    rw [Fintype.card_congr E, Fintype.card_coe, divisors_card]
  have hAp : 0 < A := by linarith
  have hCp := idealNorm_pos I
  have hs := Real.sqrt_pos.2 hCp
  have he (e : NonzeroIdeal) : ‖divisorTerm f A I e (sexticSymbol d)‖ ≤
      L * Real.sqrt (idealNorm I : ℝ) := by
    have hN := idealNorm_pos e
    have hT := div_pos (mul_pos hCp hN) hAp
    have hrows' := hrows _ _ hT hχ
    unfold divisorTerm
    simp only [norm_mul, norm_div, hg, mul_one, Complex.norm_real, Complex.norm_natCast,
      Real.norm_eq_abs, abs_of_pos hAp, abs_of_pos hs]
    have hpre : ‖(idealMobius e : ℂ)‖ * A * ‖sexticSymbol d (normalizedGenerator e)‖ ≤ A :=
      (mul_le_of_le_one_right (by positivity) (hχ _)).trans
        (mul_le_of_le_one_left hAp.le (mobius_norm e))
    calc
      _ ≤ (A / ((idealNorm e : ℝ) * Real.sqrt (idealNorm I : ℝ))) *
          (L * ((idealNorm I : ℝ) * idealNorm e / A)) :=
        mul_le_mul (div_le_div_of_nonneg_right hpre (by positivity)) hrows'
          (norm_nonneg _) (by positivity)
      _ = _ := by
        field_simp
        nlinarith [Real.sq_sqrt hCp.le]
  rw [finsum_eq_sum_of_fintype]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _e : {e : NonzeroIdeal // M.val ≤ e.val}, L * Real.sqrt (idealNorm I : ℝ) :=
      Finset.sum_le_sum fun e _ => he e.val
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]; ring

private theorem matching_contains_column (b b' M : NonzeroIdeal)
    (hM : M.val = SexticSieveDefs.Spec.matchingRadicalValue b b') : b.val ≤ M.val := by
  classical
  let p (P : Ideal Integer) := 0 < idealValuation P b ∧ idealValuation P b = idealValuation P b'
  let M' := primeMask (primes b) (fun _ => prime_of_mem) p
  have hm' : M'.val = M.val :=
    (mask_eq (fun P h => (mem_primes b P).mpr (show p P from h).1)).trans hM.symm
  have hm : M' = M := Subtype.ext hm'
  rw [← Ideal.dvd_iff_le, UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
    M.property b.property, Multiset.le_iff_count]
  intro P
  rw [← valuation_count, ← valuation_count, ← hm, val_mask (fun Q h => (mem_primes b Q).mpr h.1)]
  unfold maskExponent
  split <;> omega

private theorem conductor_norm_le {b b' I d : NonzeroIdeal}
    (hc : I.val = SexticSieveDefs.Spec.radicalValue d)
    (hd : ∀ P, idealValuation P d = SexticSieveSymbols.Spec.differenceExponent P b b') :
    (idealNorm I : ℝ) ≤ (idealNorm b : ℝ) * idealNorm b' := by
  have hl : (mulIdeal b b').val ≤ I.val := by
    rw [hc, SexticSieveDefs.Spec.radicalValue, radical_inf]
    refine le_iInf fun P => le_iInf fun hP => ?_
    have hn := (mem_primes d P).mp hP
    have hp := val_le_iff b (prime_of_mem hP)
    have hp' := val_le_iff b' (prime_of_mem hP)
    rw [hd] at hn
    unfold SexticSieveSymbols.Spec.differenceExponent at hn
    by_cases h : 0 < idealValuation P b
    · exact Ideal.mul_le_left.trans (hp.mp h)
    · have h' : 0 < idealValuation P b' := by
        by_contra hh
        simp [Nat.eq_zero_of_not_pos h, Nat.eq_zero_of_not_pos hh] at hn
      exact Ideal.mul_le_right.trans (hp'.mp h')
  simpa only [idealNorm_mul, Nat.cast_mul] using divisor_norm_le hl

theorem sieve_pair_bound : Spec.sievePairBound := by
  intro moduli S hS Φ f CΦ hΦ ε hε
  obtain ⟨K, hK, hbnd⟩ := pair_bound moduli S hS Φ f CΦ hΦ
  obtain ⟨D, hD, hdiv⟩ := SexticIdealSizes.divisor_power_bound 1 ε (by norm_num) hε
  refine ⟨K * D, mul_pos hK hD, ?_⟩
  intro A B hA hB b b' hne
  have hne' : b.val ≠ b'.val := fun h => hne (Subtype.ext h)
  obtain ⟨M, hM⟩ := matching_exists b.val b'.val
  obtain ⟨d, hd, hc, _, _, _, _⟩ := SexticSieveSymbols.column_product moduli S b.val b'.val
    hS b.property.1 b'.property.1 b.property.2.1 b'.property.2.1
  let I : NonzeroIdeal := ⟨SexticSieveDefs.Spec.conductorValue b.val b'.val, by
    rw [hc, SexticSieveDefs.Spec.radicalValue]
    intro h
    have hl : d.val ≤ idealRadical d := by
      rw [radical_inf]
      exact le_iInf fun P => le_iInf fun hP => (val_le_iff d
        (prime_of_mem hP)).mp ((mem_primes d P).mp hP)
    exact d.property (le_bot_iff.mp (hl.trans_eq h))⟩
  have hnc := conductor_norm_le (I := I) hc hd
  have hnm := (divisor_norm_le (matching_contains_column b.val b'.val M hM)).trans b.property.2.2
  have hs : Real.sqrt (idealNorm I : ℝ) ≤ B := by
    refine (Real.sqrt_le_iff).mpr ⟨by linarith, hnc.trans ?_⟩
    simpa only [pow_two] using mul_le_mul b.property.2.2 b'.property.2.2
      (Nat.cast_nonneg _) (by linarith)
  have hτ : (idealDivisorCount M : ℝ) ≤ D * (2 * A * B) ^ ε := by
    have ht := hdiv M
    rw [Real.rpow_one] at ht
    refine ht.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (hnm.trans ?_)
      hε.le) hD.le)
    exact le_mul_of_one_le_left (by linarith) (by linarith)
  refine (hbnd b b' M I b.property.1 b'.property.1 b.property.2.1 b'.property.2.1
    hne' hM rfl A hA).trans ?_
  rw [mul_assoc K D]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hτ hK.le) hs (Real.sqrt_nonneg _) (by positivity)

end

end OrdinaryV89.SexticPoissonPair
