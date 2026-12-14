import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Pair
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCoeff
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZPoisson
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZRadial
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZFixed
namespace LocalUniformity.Eisenstein.Pair

open CoeffSpec FixedSpec PairSpec Classical
open scoped BigOperators

attribute [local instance] Ideal.Quotient.field
set_option linter.style.haveILetI false

noncomputable section

open private generator_spec generator_embedding_ne_zero phaseChar phase_add
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSymbols
open private principal_mem principal_nonzero from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Eis
open private good_of_le good_prime_six quotient_unit sextic_prime_apply sextic_power_mul sextic_one
  sextic_pow_six sum_representative_crt generator_mk_zero squarefree_step
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCoeff
open private nonzeroIdeals_induction from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Recip
open private mulIdeal idealNorm_mul from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZQuadratic

private theorem not_six_mem {m : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    {I P : NonzeroIdeal} (hI : Good m S I) (hP : P.val.IsPrime)
    (hIP : I.val ≤ P.val) : (6 : Integer) ∉ P.val :=
  good_prime_six (good_of_le hI hIP) hP

private theorem symbol_zero {m : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    {I : NonzeroIdeal} (hI : Good m S I) (j : ℤ) :
    residueSymbolPower 6 I j 0 = if I.val = ⊤ then 1 else 0 := by
  classical
  split_ifs with h
  · exact Symbols.symbol_unit_denominator 6 I j 0 h
  · apply (Symbols.symbol_nonunit 6 I j 0 (Or.inr (Or.inr rfl))
      (fun P hP hIP => not_six_mem hI hP hIP)).mpr
    letI : Nontrivial (Integer ⧸ I.val) := Ideal.Quotient.nontrivial_iff.mpr h
    simpa only [map_zero] using
      (not_isUnit_zero : ¬ IsUnit (0 : Integer ⧸ I.val))

theorem zero_frequency_conditional : zeroFrequencyStatement := by
  classical
  intro m S b c hb hc forward
  rw [pairing, symbol_zero hb, symbol_zero hc]
  by_cases h₁ : b.val = ⊤ <;> by_cases h₂ : c.val = ⊤ <;> simp [h₁, h₂]

private theorem phaseAt_eq {m : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    {M : NonzeroIdeal} {hm : M.val ≤ principal 3} (hS : ValidExclusions m S)
    (hM : AdmissibleModulus m S M)
    (hr : representativesStatement) (hp : phasesStatement) :
    ∃ G : PrimaryResidues M hm → ℂ,
      (∀ I v, IsGood S I.val → Represents I v → G v = GValue I) ∧
      (∀ v, phaseAt S v = G v) ∧
      ∀ (b c : NonzeroIdeal) (v u : PrimaryResidues M hm),
        IsGood S b.val → IsGood S c.val → Represents b v → Represents c u →
        G (v / u) = GValue b * star (GValue c) *
          QuadraticSpec.reciprocityValue (normalizedGenerator c) (normalizedGenerator c) *
          QuadraticSpec.reciprocityValue (normalizedGenerator b) (normalizedGenerator c) := by
  obtain ⟨G, R, hG, hR, _, _, _, _, _, _, hdiv⟩ := hp m S M hm hS hM
  refine ⟨G, hG, ?_, ?_⟩
  · intro v
    have hex := (hr m S M hm hS hM).2.2 v
    exact (hG _ v (Classical.epsilon_spec hex).1 (Classical.epsilon_spec hex).2).symm
  · intro b c v u hb hc hv hu
    rw [hdiv, hG b v hb hv, hG c u hc hu, hR c c u u hc hc hu hu,
      hR b c v u hb hc hv hu]

private theorem integralNorm_generator (I : NonzeroIdeal) :
    integralNorm (normalizedGenerator I) = (idealNorm I : ℝ) := by
  have hn := (principal_nonzero _).mp ((generator_spec I).symm ▸ I.property)
  simpa [integralNorm, idealNorm, generator_spec] using (Eis.norm_index _ hn).symm

private theorem idealNorm_pos (I : NonzeroIdeal) : 0 < (idealNorm I : ℝ) := by
  rw [← integralNorm_generator, integralNorm, normSquared]
  exact pow_pos (norm_pos_iff.mpr (generator_embedding_ne_zero I)) _

private theorem sextic_inv {m : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    (I : NonzeroIdeal) (hI : Good m S I) (a : Integer) :
    residueSymbolPower 6 I (-1) a = star (sexticSymbol I a) := by
  by_cases hu : IsUnit (Ideal.Quotient.mk I.val a)
  · change residueSymbolPower 6 I (-1) a = star (residueSymbolPower 6 I 1 a)
    rw [Symbols.symbol_power_of_unit 6 I (-1) a hu, zpow_neg_one]
    have hn : ‖sexticSymbol I a‖ = 1 := by
      apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by decide : (6 : ℕ) ≠ 0)).mp
      rw [← norm_pow, sextic_pow_six hI a hu, norm_one]
    change (sexticSymbol I a)⁻¹ = star (sexticSymbol I a)
    rw [Complex.inv_def, ← Complex.sq_norm, hn]
    simp

  · have hz (j : ℤ) := (Symbols.symbol_nonunit 6 I j a (Or.inr (Or.inr rfl))
        (fun P hp hi => not_six_mem hI hp hi)).mpr hu
    change residueSymbolPower 6 I (-1) a = star (residueSymbolPower 6 I 1 a)
    rw [hz, hz, star_zero]


private def symbolQ (I : NonzeroIdeal) (j : ℤ) (x : Integer ⧸ I.val) : ℂ :=
  residueSymbolPower 6 I j (Quotient.out x)

private theorem symbolQ_mk (I : NonzeroIdeal) (j : ℤ) (a : Integer) :
    symbolQ I j (Ideal.Quotient.mk I.val a) = residueSymbolPower 6 I j a :=
  Symbols.symbol_mk_eq 6 I j _ _ (Ideal.Quotient.mk_out _)

private def finiteTransform (I : NonzeroIdeal) (F : (Integer ⧸ I.val) → ℂ)
    (h : Integer) : ℂ :=
  ∑ᶠ x, F x * residuePhase I (x * Ideal.Quotient.mk I.val h)

private theorem finiteTransform_one (I : NonzeroIdeal) (j : ℤ) :
    finiteTransform I (symbolQ I j) 1 =
      (Real.sqrt (idealNorm I : ℝ) : ℂ) * normalizedGaussSum I j := by
  have hn : (Real.sqrt (idealNorm I : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (idealNorm_pos I)).ne'
  simp [finiteTransform, symbolQ, normalizedGaussSum, hn]

private theorem phase_crt (B C K : NonzeroIdeal) (hK : K.val = B.val * C.val)
    (x : Integer ⧸ B.val) (y : Integer ⧸ C.val) (h : Integer) :
    residuePhase K (Ideal.Quotient.mk K.val
      (normalizedGenerator C * Quotient.out x + normalizedGenerator B * Quotient.out y) *
      Ideal.Quotient.mk K.val h) =
      residuePhase B (x * Ideal.Quotient.mk B.val h) *
        residuePhase C (y * Ideal.Quotient.mk C.val h) := by
  have hx : x * Ideal.Quotient.mk B.val h =
      Ideal.Quotient.mk B.val (Quotient.out x * h) := by
    rw [map_mul, Ideal.Quotient.mk_out]
  have hy : y * Ideal.Quotient.mk C.val h =
      Ideal.Quotient.mk C.val (Quotient.out y * h) := by
    rw [map_mul, Ideal.Quotient.mk_out]
  rw [hx, hy, ← map_mul, Symbols.residue_phase_mk, Symbols.residue_phase_mk,
    Symbols.residue_phase_mk, Eis.normalized_generator_mul B C K hK]
  simp only [map_mul, map_add]
  rw [add_mul, add_div, phase_add]
  congr 1 <;> field_simp [generator_embedding_ne_zero B, generator_embedding_ne_zero C]

private theorem finiteTransform_crt (B C K : NonzeroIdeal) (hBC : Coprime B C)
    (hK : K.val = B.val * C.val) (F : (Integer ⧸ K.val) → ℂ)
    (FB : (Integer ⧸ B.val) → ℂ) (FC : (Integer ⧸ C.val) → ℂ) (t : ℂ)
    (hF : ∀ x y, F (Ideal.Quotient.mk K.val
      (normalizedGenerator C * Quotient.out x + normalizedGenerator B * Quotient.out y)) =
        t * (FB x * FC y)) (h : Integer) :
    finiteTransform K F h = t * (finiteTransform B FB h * finiteTransform C FC h) := by
  classical
  letI := Symbols.finite_residue B
  letI := Symbols.finite_residue C
  letI := Symbols.finite_residue K
  letI := Fintype.ofFinite (Integer ⧸ B.val)
  letI := Fintype.ofFinite (Integer ⧸ C.val)
  letI := Fintype.ofFinite (Integer ⧸ K.val)
  let e := Equiv.ofBijective _ (sum_representative_crt B C K hBC hK)
  simp only [finiteTransform, finsum_eq_sum_of_fintype]
  rw [← e.sum_comp (fun x => F x * residuePhase K (x * Ideal.Quotient.mk K.val h))]
  calc
    _ = ∑ p : (Integer ⧸ B.val) × (Integer ⧸ C.val),
          t * ((FB p.1 * residuePhase B (p.1 * Ideal.Quotient.mk B.val h)) *
            (FC p.2 * residuePhase C (p.2 * Ideal.Quotient.mk C.val h))) := by
      apply Finset.sum_congr rfl
      rintro ⟨x, y⟩ -
      dsimp [e]
      rw [hF, phase_crt B C K hK]
      ring
    _ = _ := by
      rw [← Finset.mul_sum, Fintype.sum_prod_type]
      congr 1
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul]

private theorem finiteTransform_symbols {m : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    {B C K : NonzeroIdeal} (hB : Good m S B) (hC : Good m S C) (hBC : Coprime B C)
    (hK : K.val = B.val * C.val) (j l : ℤ) (h : Integer) :
    finiteTransform K
      (fun x => symbolQ B j (Ideal.Quotient.factor (hK.symm ▸ Ideal.mul_le_left) x) *
        symbolQ C l (Ideal.Quotient.factor (hK.symm ▸ Ideal.mul_le_right) x)) h =
      (residueSymbolPower 6 B j (normalizedGenerator C) *
        residueSymbolPower 6 C l (normalizedGenerator B)) *
        (finiteTransform B (symbolQ B j) h * finiteTransform C (symbolQ C l) h) := by
  apply finiteTransform_crt B C K hBC hK
  intro x y
  simp only [Ideal.Quotient.factor_mk, map_add, map_mul, generator_mk_zero,
    zero_mul, add_zero, zero_add, Ideal.Quotient.mk_out]
  have hb := symbolQ_mk B j (normalizedGenerator C * Quotient.out x)
  have hc := symbolQ_mk C l (normalizedGenerator B * Quotient.out y)
  rw [map_mul, Ideal.Quotient.mk_out] at hb hc
  rw [hb, hc, sextic_power_mul B hB, sextic_power_mul C hC]
  unfold symbolQ
  ring


private theorem finiteTransform_prime {m : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    (P : NonzeroIdeal) (hP : P.val.IsPrime) (hg : Good m S P)
    (forward : Bool) (h : Integer) :
    finiteTransform P (symbolQ P (exponent forward)) h =
      residueSymbolPower 6 P (exponent (!forward)) h *
        finiteTransform P (symbolQ P (exponent forward)) 1 := by
  classical
  letI := (Residue.prime_residue P hP).1
  letI := Symbols.finite_residue P
  letI := Fintype.ofFinite (Integer ⧸ P.val)
  obtain ⟨A, hA, horder⟩ := Symbols.residue_symbol_order 6 P (Or.inr (Or.inr rfl)) hP
    (good_prime_six hg hP)
  let j := exponent forward
  let D := A ^ j
  have hD : D ≠ 1 := by
    have hA1 : A ≠ 1 := by
      intro he
      rw [he, orderOf_one] at horder
      omega
    cases forward <;> simpa [D, j, exponent] using hA1
  have hj : exponent (!forward) = -j := by cases forward <;> decide
  have hQ (x : Integer ⧸ P.val) : symbolQ P j x = D x := by
    unfold symbolQ D
    rw [sextic_prime_apply P hP A hA, Ideal.Quotient.mk_out]
  have hbase : finiteTransform P (symbolQ P j) 1 = gaussSum D (phaseChar P) := by
    simp only [finiteTransform, finsum_eq_sum_of_fintype, map_one, mul_one, hQ, gaussSum]
    rfl
  have hval : residueSymbolPower 6 P (exponent (!forward)) h =
      D⁻¹ (Ideal.Quotient.mk P.val h) := by
    rw [hj, sextic_prime_apply P hP A hA, zpow_neg]
  change finiteTransform P (symbolQ P j) h = _ * finiteTransform P (symbolQ P j) 1
  rw [hbase, hval]
  by_cases hh : Ideal.Quotient.mk P.val h = 0
  · simp only [finiteTransform, finsum_eq_sum_of_fintype, hQ, hh,
      mul_zero, MulChar.map_zero, zero_mul]
    change (∑ x, D x * phaseChar P 0) = 0
    simp only [AddChar.map_zero_eq_one, mul_one]
    exact MulChar.sum_eq_zero_of_ne_one hD
  · let u : (Integer ⧸ P.val)ˣ := Units.mk0 _ hh
    have he := gaussSum_mulShift_eq D (phaseChar P) u
    simp only [gaussSum, AddChar.mulShift_apply] at he
    simp only [finiteTransform, finsum_eq_sum_of_fintype, hQ]
    change (∑ x, D x * phaseChar P (x * Ideal.Quotient.mk P.val h)) = _
    rw [gaussSum]
    convert he using 1
    apply Finset.sum_congr rfl
    intro x _
    change D x * phaseChar P (x * Ideal.Quotient.mk P.val h) =
      D x * phaseChar P (Ideal.Quotient.mk P.val h * x)
    rw [mul_comm x]
    rfl

private theorem finiteTransform_twist {m : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    (I : NonzeroIdeal) (hg : Good m S I) (hs : Squarefree I)
    (forward : Bool) (h : Integer) :
    finiteTransform I (symbolQ I (exponent forward)) h =
      residueSymbolPower 6 I (exponent (!forward)) h *
        finiteTransform I (symbolQ I (exponent forward)) 1 := by
  classical
  let j := exponent forward
  let l := exponent (!forward)
  change finiteTransform I (symbolQ I j) h =
    residueSymbolPower 6 I l h * finiteTransform I (symbolQ I j) 1
  revert hg hs
  refine nonzeroIdeals_induction (fun I => Good m S I → Squarefree I →
    finiteTransform I (symbolQ I j) h =
      residueSymbolPower 6 I l h * finiteTransform I (symbolQ I j) 1) I ?_ ?_
  · intro I hI _ _
    have hsub : Subsingleton (Integer ⧸ I.val) :=
      (Ideal.Quotient.subsingleton_iff).mpr hI
    rw [Symbols.symbol_unit_denominator 6 I l h hI, one_mul]
    unfold finiteTransform
    congr 1
    funext x
    rw [show Ideal.Quotient.mk I.val h = Ideal.Quotient.mk I.val 1 from Subsingleton.elim _ _]
  · intro P J K hP hK ih hgood hs
    obtain ⟨_, hJs, hPJ⟩ := squarefree_step hP hK hs
    have hPg := good_of_le hgood (hK.symm ▸ Ideal.mul_le_left)
    have hJg := good_of_le hgood (hK.symm ▸ Ideal.mul_le_right)
    have hsplit : symbolQ K j = fun x =>
        symbolQ P j (Ideal.Quotient.factor (hK.symm ▸ Ideal.mul_le_left) x) *
        symbolQ J j (Ideal.Quotient.factor (hK.symm ▸ Ideal.mul_le_right) x) := by
      funext x
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      simp only [Ideal.Quotient.factor_mk, symbolQ_mk]
      exact Symbols.symbol_mul_denominator 6 j P J K a hK
    rw [hsplit, finiteTransform_symbols hPg hJg hPJ hK, finiteTransform_symbols hPg hJg hPJ hK,
      finiteTransform_prime P hP hPg forward h, ih hJg hJs,
      Symbols.symbol_mul_denominator 6 l P J K h hK]
    ring


private theorem gauss_neg {m : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    (I : NonzeroIdeal) (hI : Good m S I) :
    normalizedGaussSum I (-1) =
      sexticSymbol I (-1) * star (normalizedGaussSum I 1) := by
  classical
  let := Symbols.finite_residue I
  let := Fintype.ofFinite (Integer ⧸ I.val)
  have hneg (x : Integer ⧸ I.val) : symbolQ I (-1) (-x) =
      sexticSymbol I (-1) * star (symbolQ I 1 x) := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_neg, symbolQ_mk, symbolQ_mk, ← neg_one_mul a,
      sextic_power_mul I hI, sextic_inv I hI, sextic_inv I hI]
    have hs : star (sexticSymbol I (-1)) = sexticSymbol I (-1) := by
      have hu := quotient_unit I (-1) (by simp [principal])
      have he := sextic_power_mul I hI 1 (-1) (-1)
      rw [neg_mul_neg, one_mul, sextic_one I hI 1] at he
      change 1 = sexticSymbol I (-1) * sexticSymbol I (-1) at he
      rw [← sextic_inv I hI, Symbols.symbol_power_of_unit 6 I (-1) (-1) hu, zpow_neg_one]
      exact inv_eq_of_mul_eq_one_right he.symm
    rw [hs]
    rfl
  unfold normalizedGaussSum
  simp only [finsum_eq_sum_of_fintype]
  change _ * (∑ x, symbolQ I (-1) x * phaseChar I x) =
    _ * star (_ * (∑ x, symbolQ I 1 x * phaseChar I x))
  rw [← Equiv.sum_comp (Equiv.neg (Integer ⧸ I.val))
    (fun x => symbolQ I (-1) x * phaseChar I x)]
  simp only [Equiv.neg_apply, hneg, AddChar.map_neg_eq_conj, mul_assoc, ← Finset.mul_sum,
    star_mul, star_inv₀, Complex.star_def, Complex.conj_ofReal, map_sum, map_mul]
  ring

private theorem cross_pairing {m : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    {B C : NonzeroIdeal} (hB : Good m S B) (hC : Good m S C) (hBC : Coprime B C)
    (forward : Bool) :
    residueSymbolPower 6 B (exponent forward) (normalizedGenerator C) *
        residueSymbolPower 6 C (exponent (!forward)) (normalizedGenerator B) =
      QuadraticSpec.reciprocityValue (normalizedGenerator B) (normalizedGenerator C) := by
  let b := normalizedGenerator B
  let c := normalizedGenerator C
  let R := QuadraticSpec.reciprocityValue b c
  have huB := quotient_unit B c (by rwa [show principal c = C.val from generator_spec C])
  have huC := quotient_unit C b
    (by rwa [show principal b = B.val from generator_spec B, sup_comm])
  have he := ZCoeff.sextic_reciprocity m S B C hB hC hBC
  cases forward
  · change residueSymbolPower 6 B (-1) c * sexticSymbol C b = R
    rw [Symbols.symbol_power_of_unit 6 B (-1) c huB, zpow_neg_one, ← div_eq_inv_mul]
    have hOpp := ZCoeff.sextic_reciprocity m S C B hC hB (by simpa [Coprime, sup_comm] using hBC)
    change sexticSymbol C (normalizedGenerator B) / sexticSymbol B (normalizedGenerator C) = R
    rw [hOpp]
    change QuadraticSpec.reciprocityValue c b = QuadraticSpec.reciprocityValue b c
    unfold QuadraticSpec.reciprocityValue
    rw [mul_comm c b, mul_comm (QuadraticSpec.gammaValue c)]
  · change sexticSymbol B c * residueSymbolPower 6 C (-1) b = R
    rw [Symbols.symbol_power_of_unit 6 C (-1) b huC, zpow_neg_one, ← div_eq_mul_inv]
    exact he

private theorem reverse_coefficient {m : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    {I : NonzeroIdeal} (hI : Good m S I) (hs : Squarefree I) :
    (idealMobius I : ℂ) * star (normalizedGaussSum I 1) = aValue I * star (GValue I) := by
  have ha : aValue I * star (aValue I) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, ← Complex.sq_norm, ZCoeff.a_norm m S I hI hs]
    norm_num
  have hm : (idealMobius I : ℂ) * (idealMobius I : ℂ) = 1 := by
    rw [idealMobius, ite_eq_left (show ∀ P, idealValuation P I ≤ 1 from hs), Int.cast_pow, Int.cast_neg, Int.cast_one, ← pow_two, ← pow_mul]
    rw [Nat.mul_comm, pow_mul]
    norm_num
  have h := congrArg star (ZCoeff.a_gauss m S I hI hs)
  simp only [star_mul, star_intCast] at h
  calc
    _ = (aValue I * (idealMobius I : ℂ)) *
        (star (aValue I) * star (normalizedGaussSum I 1)) := by
      rw [show (aValue I * (idealMobius I : ℂ)) *
        (star (aValue I) * star (normalizedGaussSum I 1)) =
        (aValue I * star (aValue I)) *
          ((idealMobius I : ℂ) * star (normalizedGaussSum I 1)) by ring, ha, one_mul]
    _ = _ := by rw [mul_comm (star (aValue I)), h]; linear_combination (aValue I * star (GValue I)) * hm


private theorem representative_add_mul (I : NonzeroIdeal)
    (x : Integer ⧸ I.val) (n : Integer) :
    Ideal.Quotient.mk I.val (Quotient.out x + normalizedGenerator I * n) = x := by
  simp [generator_mk_zero]

private def residueClassEquiv (I : NonzeroIdeal) : ((Integer ⧸ I.val) × Integer) ≃ Integer :=
  Equiv.ofBijective (fun p => Quotient.out p.1 + normalizedGenerator I * p.2) (by
    constructor
    · rintro ⟨x, n⟩ ⟨y, k⟩ h
      have hxy : x = y := by
        simpa only [representative_add_mul] using congrArg (Ideal.Quotient.mk I.val) h
      subst y
      congr 1
      apply mul_left_cancel₀ ((principal_nonzero _).mp ((generator_spec I).symm ▸ I.property))
      exact add_left_cancel h
    · intro a
      let x := Ideal.Quotient.mk I.val a
      have hx : a - Quotient.out x ∈ I.val :=
        (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp (Ideal.Quotient.mk_out x).symm
      obtain ⟨n, hn⟩ := (principal_mem _ _).mp (show a - Quotient.out x ∈ principal (normalizedGenerator I) from (generator_spec I).ge hx)
      exact ⟨(x, n), by dsimp; rw [← hn, add_sub_cancel]⟩)

private theorem tsum_residue_classes (I : NonzeroIdeal) (F : Integer → ℂ)
    (hF : ∀ x : Integer ⧸ I.val, Summable (fun n : Integer =>
      ‖F (Quotient.out x + normalizedGenerator I * n)‖)) :
    Summable (fun a => ‖F a‖) ∧
      (∑' a, F a) = ∑ᶠ x : Integer ⧸ I.val,
        ∑' n : Integer, F (Quotient.out x + normalizedGenerator I * n) := by
  let := Symbols.finite_residue I
  let := Fintype.ofFinite (Integer ⧸ I.val)
  let E := residueClassEquiv I
  have hp : Summable (fun p : (Integer ⧸ I.val) × Integer => ‖F (E p)‖) := by
    rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
    exact ⟨hF, Summable.of_finite⟩
  refine ⟨E.summable_iff.mp hp, ?_⟩
  rw [← E.tsum_eq F, hp.of_norm.tsum_prod, finsum_eq_sum_of_fintype, tsum_fintype]
  rfl

private theorem phase_term {I : NonzeroIdeal} (x : Integer ⧸ I.val) (h : Integer) :
    phase (embedding (Quotient.out x) * ((embedding (normalizedGenerator I))⁻¹ * embedding h)) =
      residuePhase I (x * Ideal.Quotient.mk I.val h) := by
  have he : x * Ideal.Quotient.mk I.val h =
      Ideal.Quotient.mk I.val (Quotient.out x * h) := by rw [map_mul, Ideal.Quotient.mk_out]
  rw [he, Symbols.residue_phase_mk, map_mul, div_eq_mul_inv]
  congr 1
  ring

private theorem lattice_transform (I : NonzeroIdeal) (f : SchwartzMap ℂ ℂ)
    (W : ℝ → ℂ) (hW : ∀ z, f z = W (normSquared z))
    (F : (Integer ⧸ I.val) → ℂ) (T : ℝ) (hT : 0 < T) :
    (∑' a : Integer, F (Ideal.Quotient.mk I.val a) * W (integralNorm a / T)) =
      ((T / (idealNorm I : ℝ) : ℝ) : ℂ) *
        ∑' h : Integer, finiteTransform I F h *
          RadialSpec.profile (fourier f) (T * integralNorm h / idealNorm I) := by
  classical
  let := Symbols.finite_residue I
  let := Fintype.ofFinite (Integer ⧸ I.val)
  let g := embedding (normalizedGenerator I)
  let r := Real.sqrt T⁻¹
  have hg : g ≠ 0 := generator_embedding_ne_zero I
  have hr : 0 < r := Real.sqrt_pos.2 (inv_pos.2 hT)
  have hr2 : r ^ 2 = T⁻¹ := Real.sq_sqrt (inv_nonneg.2 hT.le)
  have hnorm : normSquared g = (idealNorm I : ℝ) := integralNorm_generator I
  have hnr (s : ℝ) (z : ℂ) : normSquared (s • z) = s ^ 2 * normSquared z := by
    simp [normSquared, mul_pow, Real.norm_eq_abs, sq_abs]
  have hnInv : r⁻¹ ^ 2 = T := by rw [inv_pow, hr2, inv_inv]
  have hs (a : Integer) : W (integralNorm a / T) = f (r • embedding a) := by
    rw [hW, hnr, hr2, integralNorm]
    congr 1
    ring
  obtain ⟨_, _, hrad, _⟩ := Radial.transform W f hW
  have hd (h : Integer) : fourier f (r⁻¹ • (g⁻¹ * embedding h)) =
      RadialSpec.profile (fourier f) (T * integralNorm h / idealNorm I) := by
    rw [hrad, hnr, hnInv]
    have hv : normSquared (g⁻¹ * embedding h) = integralNorm h / idealNorm I := by
      simp only [integralNorm, normSquared, norm_mul, norm_inv, mul_pow, inv_pow]
      rw [← show ‖g‖ ^ 2 = (idealNorm I : ℝ) from hnorm]
      ring
    rw [hv]
    congr 1
    ring
  let A (h : Integer) := RadialSpec.profile (fourier f) (T * integralNorm h / idealNorm I)
  have hp (x : Integer ⧸ I.val) := Poisson.dilatedClass g hg f (embedding (Quotient.out x)) r hr
  have hl (x : Integer ⧸ I.val) (n : Integer) :
      W (integralNorm (Quotient.out x + normalizedGenerator I * n) / T) =
        f (r • (embedding (Quotient.out x) + g * embedding n)) := by
    rw [hs, map_add, map_mul]
  have hright (x : Integer ⧸ I.val) :
      Summable (fun h : Integer =>
        (F x * residuePhase I (x * Ideal.Quotient.mk I.val h)) * A h) := by
    have hsum := ((hp x).2.1).of_norm.mul_left (F x)
    convert hsum using 1
    funext h
    dsimp only [A]
    rw [← hd]
    change F x * residuePhase I (x * Ideal.Quotient.mk I.val h) * _ =
      F x * (_ * phase (embedding (Quotient.out x) *
        ((embedding (normalizedGenerator I))⁻¹ * embedding h)))
    rw [phase_term]
    ring
  have hpre : (normSquared g * r ^ 2)⁻¹ = T / (idealNorm I : ℝ) := by
    rw [hnorm, hr2, mul_inv, inv_inv]
    ring
  have hclass (x : Integer ⧸ I.val) :
      (∑' n : Integer, F (Ideal.Quotient.mk I.val
        (Quotient.out x + normalizedGenerator I * n)) *
        W (integralNorm (Quotient.out x + normalizedGenerator I * n) / T)) =
        ((T / (idealNorm I : ℝ) : ℝ) : ℂ) *
          ∑' h : Integer, F x * residuePhase I (x * Ideal.Quotient.mk I.val h) * A h := by
    simp only [representative_add_mul, hl]
    rw [tsum_mul_left, (hp x).2.2, hpre, Complex.real_smul, ← mul_left_comm, ← tsum_mul_left]
    congr 1
    apply tsum_congr
    intro h
    dsimp only [A]
    rw [← hd]
    have he : phase (embedding (Quotient.out x) * (g⁻¹ * embedding h)) =
        residuePhase I (x * Ideal.Quotient.mk I.val h) := phase_term x h
    rw [he]
    ring
  rw [(tsum_residue_classes I _ (fun x => by
    simp only [representative_add_mul, hl, norm_mul]
    exact (hp x).1.mul_left _)).2]
  simp only [hclass, finsum_eq_sum_of_fintype, ← Finset.mul_sum]
  congr 1
  rw [← Summable.tsum_finsetSum (fun x (_ : x ∈ (Finset.univ : Finset (Integer ⧸ I.val))) => by
    exact hright x)]
  apply tsum_congr
  intro h
  simp only [finiteTransform, finsum_eq_sum_of_fintype, Finset.sum_mul, A]


private theorem finite_divisors (C : NonzeroIdeal) :
    {e : NonzeroIdeal | C.val ≤ e.val}.Finite := by
  let := Symbols.finite_residue C
  let f := Ideal.Quotient.mk C.val
  letI : Finite {e : NonzeroIdeal | C.val ≤ e.val} :=
    Finite.of_injective (fun e : {e : NonzeroIdeal | C.val ≤ e.val} =>
      (Ideal.map f e.val.val : Set (Integer ⧸ C.val))) (by
      intro a b h
      have he : Ideal.map f a.val.val = Ideal.map f b.val.val := SetLike.coe_injective h
      have hc : Ideal.comap f (⊥ : Ideal (Integer ⧸ C.val)) = C.val := by
        ext x
        exact Ideal.Quotient.eq_zero_iff_mem
      have hh := congrArg (Ideal.comap f) he
      rw [Ideal.comap_map_of_surjective f Ideal.Quotient.mk_surjective,
        Ideal.comap_map_of_surjective f Ideal.Quotient.mk_surjective, hc,
        sup_eq_left.mpr a.property, sup_eq_left.mpr b.property] at hh
      exact Subtype.ext (Subtype.ext hh))
  exact Set.toFinite _

private def multipleEquiv (e : NonzeroIdeal) : Integer ≃ {a : Integer | a ∈ e.val} :=
  Equiv.ofBijective (fun n => ⟨normalizedGenerator e * n,
    (generator_spec e).le ((principal_mem _ _).2 ⟨n, rfl⟩)⟩) (by
    constructor
    · intro a b h
      exact mul_left_cancel₀ ((principal_nonzero _).mp ((generator_spec e).symm ▸ e.property))
        (congrArg Subtype.val h)
    · intro a
      obtain ⟨n, hn⟩ := (principal_mem _ _).mp ((generator_spec e).ge a.property)
      exact ⟨n, Subtype.ext hn.symm⟩)

private theorem mobius_inclusion (C : NonzeroIdeal) (F : Integer → ℂ)
    (hF : Summable (fun a => ‖F a‖)) :
    (∑' a : Integer, if principal a ⊔ C.val = ⊤ then F a else 0) =
      ∑ᶠ e : NonzeroIdeal, if C.val ≤ e.val then
        (idealMobius e : ℂ) * ∑' n : Integer, F (normalizedGenerator e * n) else 0 := by
  classical
  let D := (finite_divisors C).toFinset
  have hD (e : NonzeroIdeal) : e ∈ D ↔ C.val ≤ e.val := Set.Finite.mem_toFinset _
  have hdiv (a : Integer) :
      (∑ e ∈ D, if a ∈ e.val then (idealMobius e : ℂ) else 0) =
        if principal a ⊔ C.val = ⊤ then 1 else 0 := by
    let I : NonzeroIdeal := ⟨principal a ⊔ C.val,
      fun h => C.property (le_bot_iff.mp (by
        have hh : C.val ≤ principal a ⊔ C.val := le_sup_right
        rwa [h] at hh))⟩
    have he (e : NonzeroIdeal) : I.val ≤ e.val ↔ a ∈ e.val ∧ C.val ≤ e.val := by
      change principal a ⊔ C.val ≤ e.val ↔ _
      rw [sup_le_iff, principal, Ideal.span_singleton_le_iff_mem]
    have hh := Eis.mobius_divisor_sum I
    rw [finsum_eq_sum_of_support_subset (s := D) _ (by
      intro e he'
      change e ∈ D
      rw [hD]
      by_contra hn
      exact he' (ite_eq_right (fun h => hn ((he e).mp h).2)))] at hh
    have hc := congrArg (Int.castRingHom ℂ) hh
    rw [map_sum] at hc
    have hcast (e : NonzeroIdeal) :
        (Int.castRingHom ℂ) (if I.val ≤ e.val then idealMobius e else 0) =
          if I.val ≤ e.val then (idealMobius e : ℂ) else 0 := by
      by_cases h : I.val ≤ e.val <;> simp [h]
    have htop : (Int.castRingHom ℂ) (if I.val = ⊤ then 1 else 0) =
        if principal a ⊔ C.val = ⊤ then 1 else 0 := by
      change (Int.castRingHom ℂ) (if I.val = ⊤ then 1 else 0) = if I.val = ⊤ then 1 else 0
      split <;> simp_all
    simp only [hcast, htop] at hc
    calc
      _ = ∑ e ∈ D, if I.val ≤ e.val then (idealMobius e : ℂ) else 0 := by
        apply Finset.sum_congr rfl
        intro e hm
        have hi : I.val ≤ e.val ↔ a ∈ e.val := (he e).trans (and_iff_left ((hD e).mp hm))
        simp only [hi]
      _ = _ := hc
  have hpoint (a : Integer) :
      (if principal a ⊔ C.val = ⊤ then F a else 0) =
        ∑ e ∈ D, (idealMobius e : ℂ) * ({x : Integer | x ∈ e.val}.indicator F a) := by
    calc
      _ = (if principal a ⊔ C.val = ⊤ then 1 else 0) * F a := by split <;> simp_all
      _ = _ := by
        rw [← hdiv, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro e _
        by_cases h : a ∈ e.val <;> simp [Set.indicator, h]
  simp_rw [hpoint]
  rw [Summable.tsum_finsetSum (fun e (_ : e ∈ D) =>
    (hF.of_norm.indicator {x : Integer | x ∈ e.val}).mul_left (idealMobius e : ℂ))]
  rw [finsum_eq_sum_of_support_subset (s := D) _ (by
    intro e he
    change e ∈ D
    rw [hD]
    by_contra hn
    exact he (ite_eq_right hn))]
  apply Finset.sum_congr rfl
  intro e he
  rw [ite_eq_left ((hD e).mp he), tsum_mul_left, ← tsum_subtype, ← (multipleEquiv e).tsum_eq]
  rfl

private theorem pairing_mul {m : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    {b c : NonzeroIdeal} (hb : Good m S b) (hc : Good m S c) (j : ℤ) (a k : Integer) :
    pairing b c j (a * k) = pairing b c j a * pairing b c j k := by
  simp only [pairing, sextic_power_mul b hb, sextic_power_mul c hc, star_mul]
  ring

private theorem integralNorm_mul (a b : Integer) :
    integralNorm (a * b) = integralNorm a * integralNorm b := by
  simp [integralNorm, normSquared, mul_pow]

private theorem pairing_inclusion {m : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    {b c : NonzeroIdeal} (hb : Good m S b) (hc : Good m S c) (C : NonzeroIdeal) (j : ℤ)
    (f : SchwartzMap ℂ ℂ) (W : ℝ → ℂ) (hW : ∀ z, f z = W (normSquared z))
    (H : ℝ) (hH : 0 < H) :
    (∑' a : Integer, if principal a ⊔ C.val = ⊤ then
      pairing b c j a * W (integralNorm a / H) else 0) =
      ∑ᶠ e : NonzeroIdeal, if C.val ≤ e.val then
        (idealMobius e : ℂ) * pairing b c j (normalizedGenerator e) *
          ∑' n : Integer, pairing b c j n * W (integralNorm n / (H / idealNorm e)) else 0 := by
  classical
  let K : NonzeroIdeal := ⟨b.val * c.val, mul_ne_zero b.property c.property⟩
  let r := Real.sqrt H⁻¹
  have hnorm (a : Integer) : W (integralNorm a / H) = f (r • embedding a) := by
    have hr2 : r ^ 2 = H⁻¹ := Real.sq_sqrt (inv_nonneg.2 hH.le)
    rw [hW]
    have hsn : normSquared (r • embedding a) = r ^ 2 * integralNorm a := by
      simp [normSquared, integralNorm, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [hsn, hr2]
    congr 1
    ring
  have hp (x : Integer ⧸ K.val) (n : Integer) (I : NonzeroIdeal) (hI : K.val ≤ I.val) :
      Ideal.Quotient.mk I.val (Quotient.out x + normalizedGenerator K * n) =
        Ideal.Quotient.mk I.val (Quotient.out x) := by
    calc
      _ = Ideal.Quotient.factor hI (Ideal.Quotient.mk K.val
          (Quotient.out x + normalizedGenerator K * n)) := by rw [Ideal.Quotient.factor_mk]
      _ = Ideal.Quotient.factor hI x := by rw [representative_add_mul]
      _ = _ := (congrArg (Ideal.Quotient.factor hI) (Ideal.Quotient.mk_out x)).symm.trans
        (Ideal.Quotient.factor_mk hI _)
  have hF : Summable fun a : Integer => ‖pairing b c j a * W (integralNorm a / H)‖ := by
    apply (tsum_residue_classes K _ _).1
    intro x
    have hsum := (Poisson.dilatedClass _ (generator_embedding_ne_zero K) f
      (embedding (Quotient.out x)) r (Real.sqrt_pos.2 (inv_pos.2 hH))).1
    simp only [pairing, hnorm, map_add, map_mul, norm_mul]
    simp_rw [Symbols.symbol_mk_eq 6 b j _ _ (hp x _ b Ideal.mul_le_left),
      Symbols.symbol_mk_eq 6 c j _ _ (hp x _ c Ideal.mul_le_right)]
    exact hsum.mul_left _
  rw [mobius_inclusion C _ hF]
  apply finsum_congr
  intro e
  by_cases he : C.val ≤ e.val
  · simp only [he, ite_true, pairing_mul hb hc, integralNorm_mul, integralNorm_generator, mul_assoc]
    rw [tsum_mul_left]
    have hscale (n : Integer) :
        (idealNorm e : ℝ) * integralNorm n / H = integralNorm n / (H / idealNorm e) := by
      rw [div_div_eq_mul_div, mul_comm (idealNorm e : ℝ)]
    simp_rw [hscale]
  · simp [he]

private theorem pairing_as_symbols {m : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    {b c : NonzeroIdeal} (hc : Good m S c) (forward : Bool) (a : Integer) :
    pairing b c (exponent forward) a =
      residueSymbolPower 6 b (exponent forward) a *
        residueSymbolPower 6 c (exponent (!forward)) a := by
  have hi := sextic_inv c hc a
  cases forward
  · simp only [pairing, exponent, Bool.not_false, Bool.false_eq_true, ite_true, ite_false]
    rw [hi, star_star]
    rfl
  · simp only [pairing, exponent, Bool.not_true, Bool.false_eq_true, ite_true, ite_false]
    rw [hi]
    rfl

private def gaussFactor (b c : NonzeroIdeal) (forward : Bool) : ℂ :=
  QuadraticSpec.reciprocityValue (normalizedGenerator b) (normalizedGenerator c) *
    normalizedGaussSum b (exponent forward) * normalizedGaussSum c (exponent (!forward))

private theorem pairing_lattice {m : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    {b c : NonzeroIdeal} (hb : Good m S b) (hc : Good m S c) (hbc : Coprime b c)
    (hsb : Squarefree b) (hsc : Squarefree c) (forward : Bool)
    (f : SchwartzMap ℂ ℂ) (W : ℝ → ℂ) (hW : ∀ z, f z = W (normSquared z))
    (T : ℝ) (hT : 0 < T) :
    let B : ℝ := (idealNorm b : ℝ) * (idealNorm c : ℝ)
    (∑' k : Integer, pairing b c (exponent forward) k * W (integralNorm k / T)) =
      ((T / Real.sqrt B : ℝ) : ℂ) * gaussFactor b c forward *
        ∑' h : Integer, pairing b c (exponent (!forward)) h *
          RadialSpec.profile (fourier f) (T * integralNorm h / B) := by
  dsimp only
  let K := mulIdeal b c
  have hK : K.val = b.val * c.val := rfl
  let F (x : Integer ⧸ K.val) :=
    symbolQ b (exponent forward) (Ideal.Quotient.factor (hK.symm ▸ Ideal.mul_le_left) x) *
    symbolQ c (exponent (!forward)) (Ideal.Quotient.factor (hK.symm ▸ Ideal.mul_le_right) x)
  have hF (x : Integer) : F (Ideal.Quotient.mk K.val x) = pairing b c (exponent forward) x := by
    simp only [F, Ideal.Quotient.factor_mk, symbolQ_mk, pairing_as_symbols hc]
  have hn : (idealNorm K : ℝ) = (idealNorm b : ℝ) * (idealNorm c : ℝ) := by
    exact_mod_cast idealNorm_mul b c
  have hfin (h : Integer) : finiteTransform K F h =
      (Real.sqrt (idealNorm K : ℝ) : ℂ) * gaussFactor b c forward *
        pairing b c (exponent (!forward)) h := by
    unfold F gaussFactor
    rw [finiteTransform_symbols hb hc hbc hK, cross_pairing hb hc hbc,
      finiteTransform_twist b hb hsb forward, finiteTransform_twist c hc hsc (!forward),
      Bool.not_not, finiteTransform_one, finiteTransform_one, pairing_as_symbols hc,
      Bool.not_not, hn, Real.sqrt_mul (Nat.cast_nonneg _), Complex.ofReal_mul]
    ring
  have he := lattice_transform K f W hW F T hT
  simp only [hF, hfin, hn] at he
  rw [he]
  let B : ℝ := (idealNorm b : ℝ) * (idealNorm c : ℝ)
  let Q (h : Integer) := pairing b c (exponent (!forward)) h *
    RadialSpec.profile (fourier f) (T * integralNorm h / B)
  simp_rw [mul_assoc (↑(Real.sqrt ((idealNorm b : ℝ) * (idealNorm c : ℝ))) *
    gaussFactor b c forward)]
  change (↑(T / B) : ℂ) *
      (∑' h, (↑(Real.sqrt B) * gaussFactor b c forward) * Q h) =
    (↑(T / Real.sqrt B) : ℂ) * gaussFactor b c forward * ∑' h, Q h
  rw [tsum_mul_left, ← mul_assoc, ← mul_assoc]
  have hB : 0 < B := mul_pos (idealNorm_pos b) (idealNorm_pos c)
  have hscale : (↑(T / B) : ℂ) * (Real.sqrt B : ℂ) = (↑(T / Real.sqrt B) : ℂ) := by
    push_cast
    have hs : (Real.sqrt B : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hB).ne'
    have he : (Real.sqrt B : ℂ) ^ 2 = (B : ℂ) := by exact_mod_cast Real.sq_sqrt hB.le
    field_simp [hs, show (B : ℂ) ≠ 0 by exact_mod_cast hB.ne']
    linear_combination (T : ℂ) * he
  rw [hscale]

private theorem coefficient_interchange {m : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    {b c : NonzeroIdeal} (hb : Good m S b) (hc : Good m S c)
    (hsb : Squarefree b) (hsc : Squarefree c)
    {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    (hM : AdmissibleModulus m S M)
    (hr : representativesStatement) (hp : phasesStatement)
    (v u : PrimaryResidues M hm) (hv : Represents b v) (hu : Represents c u)
    (forward : Bool) :
    coefficient forward b * star (coefficient forward c) * gaussFactor b c forward =
      coefficient (!forward) b * star (coefficient (!forward) c) *
        phaseAt S (if forward then v / u else u / v) := by
  obtain ⟨G, _, hphase, hdiv⟩ := phaseAt_eq hb.1 hM hr hp
  have hsym : QuadraticSpec.reciprocityValue (normalizedGenerator c) (normalizedGenerator b) =
      QuadraticSpec.reciprocityValue (normalizedGenerator b) (normalizedGenerator c) := by
    unfold QuadraticSpec.reciprocityValue
    rw [mul_comm (normalizedGenerator c), mul_comm (QuadraticSpec.gammaValue (normalizedGenerator c))]
  cases forward
  · simp only [coefficient, gaussFactor, exponent, Bool.not_false, Bool.false_eq_true, ite_true, ite_false,
      star_intCast]
    rw [hphase, hdiv c b u v hc.2 hb.2 hu hv, hsym, gauss_neg b hb, ZCoeff.sextic_neg_one m S b hb]
    calc
      _ = ((idealMobius b : ℂ) * star (normalizedGaussSum b 1)) *
          star ((idealMobius c : ℂ) * star (normalizedGaussSum c 1)) *
          (QuadraticSpec.reciprocityValue (normalizedGenerator b) (normalizedGenerator b) *
            QuadraticSpec.reciprocityValue (normalizedGenerator b) (normalizedGenerator c)) := by
        simp only [star_mul, star_star, star_intCast]
        ring
      _ = _ := by
        rw [reverse_coefficient hb hsb, reverse_coefficient hc hsc]
        simp only [star_mul, star_star]
        ring
  · simp only [coefficient, gaussFactor, exponent, Bool.not_true, Bool.false_eq_true, ite_true, ite_false,
      star_intCast]
    rw [hphase, hdiv b c v u hb.2 hc.2 hv hu, gauss_neg c hc, ZCoeff.sextic_neg_one m S c hc]
    calc
      _ = (aValue b * normalizedGaussSum b 1) *
          star (aValue c * normalizedGaussSum c 1) *
          (QuadraticSpec.reciprocityValue (normalizedGenerator c) (normalizedGenerator c) *
            QuadraticSpec.reciprocityValue (normalizedGenerator b) (normalizedGenerator c)) := by
        simp only [star_mul]
        ring
      _ = _ := by
        rw [ZCoeff.a_gauss m S b hb hsb, ZCoeff.a_gauss m S c hc hsc]
        simp only [star_mul, star_intCast]
        ring

theorem interchange_conditional (hr : representativesStatement) (hp : phasesStatement) :
    pairStatement := by
  classical
  intro m S b c C hb hc _ hsb hsc hbc _ _ M hm hM v u hv hu forward H hH Φ f hΦ
  dsimp only
  rw [pairing_inclusion hb hc C _ f Φ hΦ H hH]
  let B : ℝ := (idealNorm b : ℝ) * (idealNorm c : ℝ)
  let t := (↑(H / Real.sqrt B) : ℂ)
  let A := coefficient forward b * star (coefficient forward c)
  let A' := coefficient (!forward) b * star (coefficient (!forward) c) *
    phaseAt S (if forward then v / u else u / v)
  let D (e : NonzeroIdeal) := ∑' h : Integer, pairing b c (exponent (!forward)) h *
    RadialSpec.profile (fourier f) (H * integralNorm h / (B * idealNorm e))
  have hA := coefficient_interchange hb hc hsb hsc hM hr hp v u hv hu forward
  change A * gaussFactor b c forward = A' at hA
  have hconst : t * coefficient (!forward) b * star (coefficient (!forward) c) *
      phaseAt S (if forward then v / u else u / v) = A * (t * gaussFactor b c forward) := by
    calc
      _ = t * A' := by dsimp only [A']; ring
      _ = _ := by rw [← hA]; ring
  change A * _ = (t * coefficient (!forward) b * star (coefficient (!forward) c) *
    phaseAt S (if forward then v / u else u / v)) * _
  rw [hconst, mul_assoc (A : ℂ)]
  congr 1
  rw [mul_finsum]
  apply finsum_congr
  intro e
  by_cases he : C.val ≤ e.val
  · simp only [he, ite_true]
    have hepos := idealNorm_pos e
    have hl := pairing_lattice hb hc hbc hsb hsc forward f Φ hΦ
      (H / idealNorm e) (div_pos hH hepos)
    change _ = ((H / (idealNorm e : ℝ) / Real.sqrt B : ℝ) : ℂ) *
      gaussFactor b c forward * (∑' h : Integer, pairing b c (exponent (!forward)) h *
        RadialSpec.profile (fourier f) (H / (idealNorm e : ℝ) * integralNorm h / B)) at hl
    rw [hl]
    have hscale (h : Integer) :
        H / (idealNorm e : ℝ) * integralNorm h / B = H * integralNorm h / (B * idealNorm e) := by
      ring
    simp_rw [hscale]
    change _ = t * gaussFactor b c forward *
      ((idealMobius e : ℂ) / (idealNorm e : ℂ) *
        pairing b c (exponent forward) (normalizedGenerator e) * D e)
    simp only [Complex.ofReal_div, Complex.ofReal_natCast, t, D]
    ring
  · simp [he]

end

end LocalUniformity.Eisenstein.Pair

theorem _root_.«LocalUniformity».«Eisenstein».«Pair».«interchange» : _root_.«LocalUniformity».«Eisenstein».«PairSpec».«pairStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«Pair».«interchange_conditional» (@_root_.«LocalUniformity».«Eisenstein».«ZFixed».«representatives») (@_root_.«LocalUniformity».«Eisenstein».«ZFixed».«phases»)
theorem _root_.«LocalUniformity».«Eisenstein».«Pair».«zero_frequency» : _root_.«LocalUniformity».«Eisenstein».«PairSpec».«zeroFrequencyStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«Pair».«zero_frequency_conditional»
