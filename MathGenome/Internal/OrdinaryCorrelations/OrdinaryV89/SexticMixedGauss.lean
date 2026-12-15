import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticMixedGauss
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticSieveSymbols
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Pair
import Mathlib.RingTheory.Ideal.Colon

namespace OrdinaryV89.SexticMixedGauss

open LocalUniformity.Eisenstein
open scoped BigOperators ComplexConjugate

noncomputable section

open private finiteTransform finiteTransform_crt
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Pair
open private generator_mk_zero from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCoeff
open private mulIdeal idealNorm_mul from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZQuadratic
open private phaseChar generator_spec generator_embedding_ne_zero
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSymbols

def normalizedTransform : Spec.normalizedTransformType := Spec.normalizedTransformValue

def gauss : Spec.gaussType := Spec.gaussValue

private abbrev Residues (I : NonzeroIdeal) := Integer ⧸ I.val

private theorem transform_eq (I : NonzeroIdeal) {f : Integer → ℂ}
    (A : MulChar (Residues I) ℂ)
    (hA : ∀ x, A (Ideal.Quotient.mk I.val x) = f x) (h : Integer) :
    Spec.normalizedTransformValue I f h =
      (Real.sqrt (idealNorm I : ℝ) : ℂ)⁻¹ * finiteTransform I A h := by
  have hrep (x : Residues I) : f (Quotient.out x) = A x := by
    rw [← hA, Ideal.Quotient.mk_out]
  simp only [Spec.normalizedTransformValue, finiteTransform, hrep]

theorem gauss_crt : Spec.crtStatement := by
  classical
  rintro B C K f g hBC hK ⟨A, hA⟩ ⟨D, hD⟩ h
  rw [transform_eq B A hA, transform_eq C D hD]
  let t := f (normalizedGenerator C) * g (normalizedGenerator B)
  let F : Residues K → ℂ := fun x => f (Quotient.out x) * g (Quotient.out x)
  change _ * finiteTransform K F h = t * (_ * _)
  have hF (x : Residues B) (y : Residues C) :
      F (Ideal.Quotient.mk K.val
        (normalizedGenerator C * Quotient.out x + normalizedGenerator B * Quotient.out y)) =
        t * (A x * D y) := by
    let r := normalizedGenerator C * Quotient.out x + normalizedGenerator B * Quotient.out y
    have hb : Ideal.Quotient.mk B.val (Quotient.out (Ideal.Quotient.mk K.val r)) =
        Ideal.Quotient.mk B.val r := by
      simpa only [Ideal.Quotient.factor_mk] using congrArg
        (Ideal.Quotient.factor (show K.val ≤ B.val from hK.symm ▸ Ideal.mul_le_left))
        (Ideal.Quotient.mk_out (Ideal.Quotient.mk K.val r))
    have hc : Ideal.Quotient.mk C.val (Quotient.out (Ideal.Quotient.mk K.val r)) =
        Ideal.Quotient.mk C.val r := by
      simpa only [Ideal.Quotient.factor_mk] using congrArg
        (Ideal.Quotient.factor (show K.val ≤ C.val from hK.symm ▸ Ideal.mul_le_right))
        (Ideal.Quotient.mk_out (Ideal.Quotient.mk K.val r))
    change f (Quotient.out (Ideal.Quotient.mk K.val r)) * g (Quotient.out _) = _
    rw [← hA, ← hD, hb, hc]
    dsimp only [r, t]
    simp only [map_add, map_mul, generator_mk_zero, zero_mul, add_zero, zero_add,
      Ideal.Quotient.mk_out, hA, hD]
    ring
  have hn : idealNorm K = idealNorm B * idealNorm C := by
    have he : K = mulIdeal B C := Subtype.ext hK
    rw [he, idealNorm_mul]
  rw [finiteTransform_crt B C K hBC hK F A D t hF, hn, Nat.cast_mul,
    Real.sqrt_mul (Nat.cast_nonneg _), Complex.ofReal_mul, mul_inv]
  ring

private def rawTransform (I : NonzeroIdeal) [Fintype (Residues I)]
    (A : MulChar (Residues I) ℂ) (v : Residues I) : ℂ :=
  gaussSum A ((phaseChar I).mulShift v)

private theorem residue_frequency (I : NonzeroIdeal) [Finite (Residues I)]
    [Fintype (Residues I)] (f : Integer → ℂ) (A : MulChar (Residues I) ℂ)
    (hA : ∀ x, A (Ideal.Quotient.mk I.val x) = f x)
    (hp : ∀ J : Ideal Integer, I.val < J → ∃ x : Integer,
      IsUnit (Ideal.Quotient.mk I.val x) ∧ Ideal.Quotient.mk J x = 1 ∧ f x ≠ 1)
    (v : Residues I) : rawTransform I A v = star (A v) * rawTransform I A 1 := by
  classical
  by_cases hv : IsUnit v
  · obtain ⟨u, rfl⟩ := hv
    simpa [rawTransform, MulChar.star_apply'] using gaussSum_mulShift_eq A (phaseChar I) u
  obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective v
  let m := Ideal.Quotient.mk I.val
  let J := I.val.colon ({h} : Set Integer)
  -- Multiplication by a nonunit on a finite ring has a nonzero kernel.
  have hJ : I.val < J := by
    refine lt_of_le_of_ne ?_ ?_
    · intro a ha
      exact Submodule.mem_colon_singleton.mpr (by
        simpa only [smul_eq_mul, mul_comm] using I.val.mul_mem_left h ha)
    intro he
    apply hv
    rw [IsUnit.isUnit_iff_mulLeft_bijective, ← Finite.injective_iff_bijective]
    intro a b hab
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
    rw [he]
    apply Submodule.mem_colon_singleton.mpr
    rw [smul_eq_mul, ← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_sub, sub_mul, sub_eq_zero]
    simpa only [mul_comm] using hab
  -- The conductor condition supplies a unit fixing the frequency and acting nontrivially.
  obtain ⟨x, hx, hxJ, hxA⟩ := hp J hJ
  obtain ⟨u, hu⟩ := hx
  have hfixed : m h * (u : Residues I) = m h := by
    rw [hu, ← sub_eq_zero, ← mul_sub_one]
    change m h * (m x - 1) = 0
    rw [← map_one m, ← map_sub, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, mul_comm]
    exact Submodule.mem_colon_singleton.mp ((Ideal.Quotient.mk_eq_one_iff_sub_mem x).mp hxJ)
  have hne : A (u : Residues I) ≠ 1 := by
    rwa [hu, hA]
  have hsum : A (u : Residues I) * rawTransform I A (m h) = rawTransform I A (m h) := by
    unfold rawTransform
    have e := gaussSum_mulShift A ((phaseChar I).mulShift (m h)) u
    have hshift : ((phaseChar I).mulShift (m h)).mulShift ↑u = (phaseChar I).mulShift (m h) := by
      ext a
      simp only [AddChar.mulShift_apply, ← mul_assoc, hfixed]
    rwa [hshift] at e
  rw [A.map_nonunit hv, star_zero, zero_mul]
  exact (mul_eq_zero.mp (show (A (u : Residues I) - 1) * rawTransform I A (m h) = 0 by
    rw [sub_mul, one_mul, hsum, sub_self])).resolve_left (sub_ne_zero.mpr hne)

private theorem finiteTransform_eq (I : NonzeroIdeal) [Fintype (Residues I)]
    (A : MulChar (Residues I) ℂ) (h : Integer) :
    finiteTransform I A h = rawTransform I A (Ideal.Quotient.mk I.val h) := by
  simp only [finiteTransform, finsum_eq_sum_of_fintype, rawTransform, gaussSum,
    AddChar.mulShift_apply, mul_comm (Ideal.Quotient.mk I.val h)]
  rfl

theorem gauss_frequency : Spec.frequencyStatement := by
  intro I f hp h
  obtain ⟨A, hA, hp⟩ := hp
  let := Symbols.finite_residue I
  let := Fintype.ofFinite (Residues I)
  unfold Spec.gaussValue
  rw [transform_eq I A hA, transform_eq I A hA, finiteTransform_eq, finiteTransform_eq,
    map_one, residue_frequency I f A hA hp, hA]
  ring

private theorem phase_primitive (I : NonzeroIdeal) : (phaseChar I).IsPrimitive := by
  intro v hv he
  obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective v
  have hall : ∀ w ∈ lattice, phase (embedding h / embedding (normalizedGenerator I) * w) = 1 := by
    rintro w ⟨x, rfl⟩
    have e := DFunLike.congr_fun he (Ideal.Quotient.mk I.val x)
    simp only [AddChar.mulShift_apply, AddChar.one_apply, ← map_mul] at e
    change residuePhase I (Ideal.Quotient.mk I.val (h * x)) = 1 at e
    rw [Symbols.residue_phase_mk, map_mul] at e
    simpa only [div_mul_eq_mul_div] using e
  obtain ⟨x, hx⟩ := (phase_dual _).mp hall
  have hh : h = x * normalizedGenerator I := by
    apply embedding_injective
    rw [map_mul, hx, div_mul_cancel₀ _ (generator_embedding_ne_zero I)]
  apply hv
  rw [Ideal.Quotient.eq_zero_iff_mem, ← generator_spec I, hh]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

private theorem raw_norm (I : NonzeroIdeal) [Fintype (Residues I)]
    (A : MulChar (Residues I) ℂ)
    (hA : ∀ v, rawTransform I A v = star (A v) * rawTransform I A 1) :
    ‖rawTransform I A 1‖ = Real.sqrt (idealNorm I : ℝ) := by
  classical
  let ψ := phaseChar I
  let τ := rawTransform I A 1
  -- Fourier inversion at the residue 1 evaluates the same sum as both the
  -- squared Gauss modulus and the cardinality of the quotient.
  have hs : (∑ v : Residues I, rawTransform I A v * ψ (-v)) = τ * conj τ := by
    have hc : (∑ v : Residues I, star (A v) * ψ (-v)) = conj τ := by
      dsimp [τ, rawTransform, ψ, gaussSum]
      simp only [one_mul, map_sum, map_mul, AddChar.map_neg_eq_conj]
    rw [← hc, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    rw [hA]
    change (star (A v) * τ) * ψ (-v) = _
    ring
  have ho (x : Residues I) :
      (∑ v : Residues I, ψ (v * (x - 1))) =
        if x = 1 then (idealNorm I : ℂ) else 0 := by
    by_cases hx : x = 1
    · simp [hx, idealNorm, Nat.card_eq_fintype_card]
    · have hn := phase_primitive I (sub_ne_zero.mpr hx)
      simpa only [ite_eq_right hx, AddChar.mulShift_apply, mul_comm (x - 1)] using
        AddChar.sum_eq_zero_of_ne_one hn
  have ht : (∑ v : Residues I, rawTransform I A v * ψ (-v)) = (idealNorm I : ℂ) := by
    simp only [rawTransform, gaussSum, AddChar.mulShift_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    calc
      _ = ∑ x : Residues I, A x * ∑ v : Residues I, ψ (v * (x - 1)) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v _
        change A x * phaseChar I (v * x) * phaseChar I (-v) = _
        rw [mul_assoc, ← AddChar.map_add_eq_mul, mul_sub, mul_one, sub_eq_add_neg]
      _ = _ := by
        simp_rw [ho, mul_ite, mul_zero]
        simp
  have he : ‖τ‖ ^ 2 = (idealNorm I : ℝ) := by
    have h := hs.symm.trans ht
    rw [Complex.mul_conj'] at h
    exact_mod_cast h
  exact ((Real.sqrt_eq_iff_eq_sq (Nat.cast_nonneg _) (norm_nonneg τ)).2 he.symm).symm

theorem gauss_norm : Spec.normStatement := by
  intro I f hp
  obtain ⟨A, hA, hp⟩ := hp
  let := Symbols.finite_residue I
  let := Fintype.ofFinite (Residues I)
  have hn : 0 < (idealNorm I : ℝ) := by
    simp only [idealNorm, Nat.card_eq_fintype_card, Nat.cast_pos]
    exact Fintype.card_pos
  unfold Spec.gaussValue
  rw [transform_eq I A hA, finiteTransform_eq, map_one, norm_mul, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    raw_norm I A (residue_frequency I f A hA hp)]
  exact inv_mul_cancel₀ (Real.sqrt_pos.2 hn).ne'

theorem gauss_unit : Spec.unitStatement := by
  intro I hI h
  let : Subsingleton (Residues I) := Ideal.Quotient.subsingleton_iff.mpr hI
  let := Fintype.ofSubsingleton (0 : Residues I)
  have hphase (x : Residues I) : residuePhase I x = 1 := by
    rw [Subsingleton.elim x (0 : Residues I)]
    exact (phaseChar I).map_zero_eq_one
  simp [Spec.normalizedTransformValue, finsum_eq_sum_of_fintype, hphase, idealNorm,
    Nat.card_eq_fintype_card, Fintype.card_ofSubsingleton]

theorem mixed_gauss : Spec.mixedStatement := by
  intro moduli S d I hS hd hfree hI
  have hp : SexticSieveSymbols.Spec.HasPrimitiveCharacter I.val (sexticSymbol d) := by
    rw [hI]
    exact SexticSieveSymbols.primitive_column moduli S d hS hd hfree
  exact ⟨gauss_norm I _ hp, gauss_frequency I _ hp⟩

end

end OrdinaryV89.SexticMixedGauss
