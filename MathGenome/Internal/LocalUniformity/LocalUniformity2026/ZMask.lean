import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZMask
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZFixed
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCompleted
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Theta
open scoped BigOperators
open Classical

namespace LocalUniformity.Eisenstein.ZMask

open ZMaskSpec CompletedSpec Hyperbolic

noncomputable section

set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

open private phaseChar phaseChar_primitive prime_gauss_eq phase_add norm_phase
  generator_spec generator_embedding_ne_zero from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSymbols

def fourier_conditional : fourierType := ZMaskSpec.fourier
def localFourier_conditional : localFourierType := ZMaskSpec.localFourier
def shift_conditional : shiftType := @ZMaskSpec.shift
def shiftWeight_conditional : shiftWeightType := @ZMaskSpec.shiftWeight
def weightedTheta_conditional : weightedThetaType := @ZMaskSpec.weightedTheta

theorem moving_primes_finite_conditional : movingPrimesFiniteStatement := by
  intro S w hw
  let W := elementIdeal w hw
  letI := (Eis.prime_ideal_factorization W).1.fintype
  have hmem (P : movingPrimes S w) : P.val.val ∈ Function.support
      (fun P : Ideal Integer => idealValuation P W) := by
    apply Function.mem_support.mpr
    apply Nat.ne_of_gt
    exact (Eis.valuation_le_iff P.val.val W P.property.1 P.val.property 1).mpr
      (by rw [pow_one]; exact (Ideal.span_singleton_le_iff_mem P.val.val).mpr P.property.2.2)
  refine Finite.of_injective (fun (P : movingPrimes S w) => (⟨P.val.val, hmem P⟩ : Function.support (fun P => idealValuation P W))) ?_
  intro P Q h
  exact Subtype.ext (Subtype.ext (congrArg (fun T : Function.support (fun P => idealValuation P W) => T.val) h))

theorem fourier_bound_conditional : fourierBoundStatement := by
  intro I φ hφ v
  letI := Symbols.finite_residue I
  letI := Fintype.ofFinite (Integer ⧸ I.val)
  rw [ZMaskSpec.fourier, finsum_eq_sum_of_fintype, norm_mul, norm_inv]
  have hn : 0 < (idealNorm I : ℝ) := by
    exact_mod_cast (Nat.card_pos (α := Integer ⧸ I.val))
  rw [Complex.norm_natCast, ← div_eq_inv_mul, div_le_iff₀ hn, one_mul]
  calc
    ‖∑ x : Integer ⧸ I.val, φ x * residuePhase I (-(v * x))‖ ≤
        ∑ x : Integer ⧸ I.val, ‖φ x * residuePhase I (-(v * x))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _x : Integer ⧸ I.val, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro x _
      simpa only [norm_mul, show ‖residuePhase I (-(v * x))‖ = 1 from norm_phase _, mul_one]
        using hφ x
    _ = (idealNorm I : ℝ) := by simp [idealNorm, Nat.card_eq_fintype_card]

attribute [local instance] Ideal.Quotient.field

private theorem localWeight_eq_pow (P : NonzeroIdeal) [P.val.IsMaximal]
    (A : MulChar (Integer ⧸ P.val) ℂ) (hA : ∀ a, A a = residueSymbol 6 P a)
    (j : Fin 6) (x : Integer ⧸ P.val) :
    localWeight P j x = (A ^ j.val) x := by
  by_cases hx : x = 0
  · simp [localWeight, hx, MulChar.map_zero]
  · rw [localWeight, ite_eq_right hx, ← hA, show (A ^ j.val) x = A x ^ j.val from A.pow_apply_coe j.val (Units.mk0 x hx)]

private theorem localFourier_gauss (P : NonzeroIdeal) [Fintype (Integer ⧸ P.val)]
    [P.val.IsMaximal] (A : MulChar (Integer ⧸ P.val) ℂ)
    (hA : ∀ a, A a = residueSymbol 6 P a) (j : Fin 6) (v : Integer ⧸ P.val) :
    localFourier P j v = (idealNorm P : ℂ)⁻¹ *
      gaussSum (A ^ j.val) ((phaseChar P).mulShift (-v)) := by
  simp only [localFourier, ZMaskSpec.fourier, finsum_eq_sum_of_fintype, gaussSum,
    localWeight_eq_pow P A hA, AddChar.mulShift_apply, neg_mul]
  rfl

theorem local_fourier_conditional : localFourierStatement := by
  intro P hP h6 j
  letI := (Residue.prime_residue P hP).1
  letI := (Residue.prime_residue P hP).2.1
  letI := Fintype.ofFinite (Integer ⧸ P.val)
  obtain ⟨A, hA, hord⟩ := Symbols.residue_symbol_order 6 P (Or.inr (Or.inr rfl)) hP h6
  have hprim := phaseChar_primitive P hP
  have hpos : 0 < (idealNorm P : ℝ) := by
    exact_mod_cast (Nat.card_pos (α := Integer ⧸ P.val))
  have hq : (idealNorm P : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hzero : (phaseChar P).mulShift 0 = 1 := by ext x; simp
  constructor
  · rintro rfl v
    rw [localFourier_gauss P A hA, show (0 : Fin 6).val = 0 from rfl, pow_zero]
    split_ifs with hv
    · rw [hv, neg_zero, hzero, gaussSum_one_one]
      rw [Nat.card_units, ← idealNorm, Nat.cast_sub (show 1 ≤ idealNorm P from Nat.card_pos)]
      field_simp
      norm_cast
    · rw [gaussSum_one_left, mul_neg_one]
      exact hprim (neg_ne_zero.mpr hv)
  · intro hj
    have hnon : A ^ j.val ≠ 1 := by
      intro h
      have hdiv := orderOf_dvd_of_pow_eq_one h
      rw [hord] at hdiv
      exact hj (Fin.ext ((Nat.eq_zero_of_dvd_of_lt hdiv j.isLt)))
    refine ⟨?_, ?_⟩
    · rw [localFourier_gauss P A hA, neg_zero, hzero, gaussSum_one_right hnon, mul_zero]
    · let ψ := (phaseChar P).mulShift (-1)
      let τ := gaussSum (A ^ j.val) ψ
      let s := Real.sqrt (idealNorm P : ℝ)
      have hs : 0 < s := Real.sqrt_pos.2 hpos
      have hτ : ‖τ‖ ^ 2 = (idealNorm P : ℝ) := by
        have hshift := gaussSum_mulShift_eq (A ^ j.val) (phaseChar P)
          (-1 : (Integer ⧸ P.val)ˣ)
        change τ = _ at hshift
        rw [hshift, norm_mul]
        have hnorm : ‖((A ^ j.val)⁻¹) (-1 : Integer ⧸ P.val)‖ = 1 := by
          apply Complex.norm_eq_one_of_pow_eq_one (n := 2) _ (by decide)
          rw [← map_pow, neg_one_sq, map_one]
        rw [show ((-1 : (Integer ⧸ P.val)ˣ) : Integer ⧸ P.val) = -1 from rfl,
          hnorm, one_mul, ← prime_gauss_eq]
        exact Symbols.prime_gauss_norm P hP _ hnon
      have hτs : ‖τ‖ = s := by
        have ht : s ^ 2 = (idealNorm P : ℝ) := Real.sq_sqrt hpos.le
        nlinarith [norm_nonneg τ]
      refine ⟨τ / (s : ℂ), ?_, ?_⟩
      · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hs.le, hτs, div_self hs.ne']
      · intro v hv
        let u := Units.mk0 v hv
        have hshift : (phaseChar P).mulShift (-v) = ψ.mulShift u := by
          ext x
          simp [ψ, u, AddChar.mulShift_apply, neg_mul]
        rw [localFourier_gauss P A hA, hshift, gaussSum_mulShift_eq,
          MulChar.inv_apply_eq_inv, localWeight_eq_pow P A hA]
        change _ * (_ * τ) = _
        have hs2 : (s : ℂ) ^ 2 = (idealNorm P : ℂ) := by
          exact_mod_cast Real.sq_sqrt hpos.le
        rw [← hs2]
        rw [Ring.inverse_eq_inv, ← inv_pow, pow_two, div_eq_mul_inv]
        change (s : ℂ)⁻¹ * (s : ℂ)⁻¹ * (((A ^ j.val) v)⁻¹ * τ) =
          τ * (s : ℂ)⁻¹ * (s : ℂ)⁻¹ * ((A ^ j.val) v)⁻¹
        ring


open private good_prime_six from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCoeff

private theorem base_not_mem {S : Set (Ideal Integer)} {moduli : Finset (Ideal Integer)}
    (hs : ValidExclusions moduli S) {h₀ : Integer} (hh : admissibleBase h₀)
    {P : NonzeroIdeal} (hp : P.val.IsPrime) (hPS : P.val ∉ S) : h₀ ∉ P.val := by
  rintro he
  obtain ⟨⟨u, m, rfl⟩, _⟩ := hh
  rcases hp.mem_or_mem he with h | h
  · exact hp.ne_top (Ideal.eq_top_of_isUnit_mem P.val h u.isUnit)
  · have ht : ramifiedInteger ∈ P.val := by
      by_cases hm : m = 0
      · exact False.elim (hp.ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa [hm] using h)))
      · exact hp.mem_of_pow_mem m h
    have h3 : (3 : Integer) ∈ P.val := by
      have h := P.val.pow_mem_of_mem ht 2 (by decide)
      rw [Eis.ramified_prime.2.2.1] at h
      simpa using P.val.neg_mem h
    exact hPS (hs.2.2.2 P.val P.property hp (Or.inr (Or.inl h3)))

private theorem moving_good {S : Set (Ideal Integer)} {w : Integer}
    (hs : ∀ Q ∈ S, Q.IsPrime) (P : movingPrimes S w) : IsGood S P.val.val := by
  intro Q hQS hle
  have hm := (Residue.prime_residue P.val P.property.1).1
  exact P.property.2.1 (hm.eq_of_le (hs Q hQS).ne_top hle ▸ hQS)

theorem selection_conditional : selectionStatement := by
  intro moduli S D ξ ξ₀ k f hw h₀ L φ hh hF hmask I
  let W := elementIdeal _ hw
  let w := rowElement k f
  let g := normalizedGenerator I.val
  letI := moving_primes_finite_conditional S w hw
  letI := Fintype.ofFinite (movingPrimes S w)
  rw [multiplier, hmask.1 I, hF I]
  have hcancel :
      fixedPhase (S := S) (w := w) W h₀ *
        movingWeight (S := S) (w := w) W (h₀ * g) =
        movingWeight (S := S) (w := w) W g := by
    simp only [fixedPhase, movingWeight, finprod_eq_prod_of_fintype, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro P _
    letI := (Residue.prime_residue P.val P.property.1).1
    obtain ⟨A, hA, _⟩ := Symbols.residue_symbol_order 6 P.val (Or.inr (Or.inr rfl))
      P.property.1 (good_prime_six ⟨D.valid, moving_good (fun Q hQ => (D.valid.2.2.1 Q hQ).2) P⟩ P.property.1)
    simp only [localWeight_eq_pow _ _ hA, map_mul]
    have hu : IsUnit (Ideal.Quotient.mk P.val.val h₀) :=
      isUnit_iff_ne_zero.mpr (fun h => base_not_mem D.valid hh P.property.1
        P.property.2.1 (Ideal.Quotient.eq_zero_iff_mem.mp h))
    rw [← mul_assoc, inv_mul_cancel₀ ((hu.map (A ^ (exponent P.val W).val)).ne_zero), one_mul]
  change _ * _ * fixedPhase (S := S) (w := w) W h₀ *
    movingWeight (S := S) (w := w) W (h₀ * g) = _
  rw [mul_assoc (_ * _), hcancel]
  ring

private theorem phase_mulShift_nontrivial (F : NonzeroIdeal)
    (a : Integer ⧸ F.val) (ha : a ≠ 0) : (phaseChar F).mulShift a ≠ 1 := by
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
  intro he
  have hdual : ∀ z ∈ lattice,
      phase (embedding b / embedding (normalizedGenerator F) * z) = 1 := by
    rintro z ⟨c, rfl⟩
    have h := DFunLike.congr_fun he (Ideal.Quotient.mk F.val c)
    simp only [AddChar.mulShift_apply, AddChar.one_apply, ← map_mul] at h
    change residuePhase F (Ideal.Quotient.mk F.val (b * c)) = 1 at h
    rw [Symbols.residue_phase_mk, map_mul] at h
    simpa only [div_mul_eq_mul_div] using h
  obtain ⟨c, hc⟩ := (phase_dual _).mp hdual
  have hb : b = c * normalizedGenerator F := by
    apply embedding_injective
    rw [map_mul, hc, div_mul_cancel₀ _ (generator_embedding_ne_zero F)]
  apply ha
  rw [Ideal.Quotient.eq_zero_iff_mem, ← generator_spec F, hb]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

private theorem fourier_inversion (F : NonzeroIdeal) [Fintype (Integer ⧸ F.val)]
    (φ : Integer ⧸ F.val → ℂ) (a : Integer ⧸ F.val) :
    φ a = ∑ v : Integer ⧸ F.val, ZMaskSpec.fourier F φ v * residuePhase F (v * a) := by
  have ho (x : Integer ⧸ F.val) : (∑ v : Integer ⧸ F.val, residuePhase F (v * (a - x))) =
      if x = a then (idealNorm F : ℂ) else 0 := by
    by_cases h : x = a
    · subst x
      simp [idealNorm, Nat.card_eq_fintype_card, show residuePhase F 0 = 1 from (phaseChar F).map_zero_eq_one]
    · rw [ite_eq_right h]
      have hn := phase_mulShift_nontrivial F (a - x) (sub_ne_zero.mpr (Ne.symm h))
      simpa only [AddChar.mulShift_apply, mul_comm (a - x), show ∀ y, phaseChar F y =
        residuePhase F y from fun _ => rfl] using AddChar.sum_eq_zero_of_ne_one hn
  have hm (v x : Integer ⧸ F.val) :
      residuePhase F (-(v * x)) * residuePhase F (v * a) = residuePhase F (v * (a - x)) := by
    change phaseChar F _ * phaseChar F _ = phaseChar F _
    rw [← AddChar.map_add_eq_mul, mul_sub, sub_eq_neg_add]
  have hq : (idealNorm F : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := Integer ⧸ F.val)).ne'
  symm
  unfold ZMaskSpec.fourier
  simp only [finsum_eq_sum_of_fintype]
  simp_rw [mul_assoc, Finset.sum_mul, ← Finset.mul_sum _ _ ((idealNorm F : ℂ)⁻¹)]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, hm, ← Finset.mul_sum, ho, mul_ite, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  field_simp

private theorem translation_phase (F : NonzeroIdeal) (v : Integer ⧸ F.val) (h : Integer) :
    phase (embedding h * (embedding (Quotient.out v) / embedding (normalizedGenerator F))) =
      residuePhase F (v * Ideal.Quotient.mk F.val h) := by
  conv_rhs => rw [← Ideal.Quotient.mk_out v, ← map_mul, Symbols.residue_phase_mk, map_mul]
  congr 1
  ring

theorem multiplier_inversion_conditional : multiplierInversionStatement := by
  intro F W S w hw φ h
  letI := moving_primes_finite_conditional S w hw
  letI := Fintype.ofFinite (movingPrimes S w)
  letI := Symbols.finite_residue F
  letI := Fintype.ofFinite (Integer ⧸ F.val)
  letI (P : movingPrimes S w) := Symbols.finite_residue P.val
  letI (P : movingPrimes S w) := Fintype.ofFinite (Integer ⧸ P.val.val)
  have he (ℓ : shiftIndices F S w) : ZFourierSpec.characterAt h (shift ℓ) =
      residuePhase F (ℓ.1 * Ideal.Quotient.mk F.val h) *
        ∏ P : movingPrimes S w, residuePhase P.val (ℓ.2 P * Ideal.Quotient.mk P.val.val h) := by
    unfold ZFourierSpec.characterAt shift
    rw [finsum_eq_sum_of_fintype, mul_add, phase_add, translation_phase, Finset.mul_sum]
    congr 1
    -- Additivity turns the sum of shifts into the product of local phases.
    have hh (t : Finset (movingPrimes S w)) :
        phase (∑ P ∈ t, embedding h *
          (embedding (Quotient.out (ℓ.2 P)) / embedding (normalizedGenerator P.val))) =
        ∏ P ∈ t, residuePhase P.val (ℓ.2 P * Ideal.Quotient.mk P.val.val h) := by
      induction t using Finset.induction_on with
      | empty => simp [phase, trace, additivePhase]
      | insert P t hP ih =>
        rw [Finset.sum_insert hP, Finset.prod_insert hP, phase_add, translation_phase, ih]
    simpa using hh Finset.univ
  let f₀ := fun v : Integer ⧸ F.val =>
    ZMaskSpec.fourier F φ v * residuePhase F (v * Ideal.Quotient.mk F.val h)
  let g := fun (P : movingPrimes S w) (v : Integer ⧸ P.val.val) =>
    localFourier P.val (exponent P.val W) v * residuePhase P.val (v * Ideal.Quotient.mk P.val.val h)
  have hprod :
      (∑ ℓ : shiftIndices F S w, f₀ ℓ.1 * ∏ P, g P (ℓ.2 P)) =
        (∑ v, f₀ v) * ∏ P, ∑ v, g P v := by
    rw [Fintype.sum_prod_type]
    simp only
    simp_rw [← Finset.mul_sum]
    rw [Fintype.prod_sum, Finset.sum_mul]
  have hsum (ℓ : shiftIndices F S w) :
      shiftWeight W φ ℓ * ZFourierSpec.characterAt h (shift ℓ) =
        f₀ ℓ.1 * ∏ P, g P (ℓ.2 P) := by
    rw [he, shiftWeight, finprod_eq_prod_of_fintype, mul_mul_mul_comm, Finset.prod_mul_distrib]
  rw [finsum_eq_sum_of_fintype]
  simp_rw [hsum]
  rw [hprod, ← fourier_inversion F]
  unfold FourierMultiplier movingWeight
  rw [finprod_eq_prod_of_fintype]
  congr 1
  apply Finset.prod_congr rfl
  intro P _
  exact fourier_inversion P.val _ _


open private idealMul idealMul_good idealMul_rep from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZFixed
open private good_sup quotient_unit square_cube sextic_pow_six good_generator_ne_zero
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCoeff

private def goodMul {moduli S} (D : ResidueData moduli S) (I J : GoodIdeal S) : GoodIdeal S :=
  ⟨idealMul I.val J.val, idealMul_good (fun P hP => (D.valid.2.2.1 P hP).2) I.property J.property⟩

private theorem psi_mul {moduli S} (D : ResidueData moduli S) (ξ : primaryCharacter D)
    (k : NonzeroElement) (f I J : GoodIdeal S) :
    psiValue D ξ k f (goodMul D I J) = psiValue D ξ k f I * psiValue D ξ k f J := by
  obtain ⟨v, hv⟩ := (ZFixed.representatives moduli S D.modulus D.three_dvd D.valid D.admissible).2.1
      I.val I.property
  obtain ⟨u, hu⟩ := (ZFixed.representatives moduli S D.modulus D.three_dvd D.valid D.admissible).2.1
      J.val J.property
  rw [ZCompleted.psiValue_of_represents D ξ k f _ (v * u) (idealMul_rep hv hu),
    ZCompleted.psiValue_of_represents D ξ k f I v hv, ZCompleted.psiValue_of_represents D ξ k f J u hu]
  change ξ (Additive.ofMul v + Additive.ofMul u) * _ = _
  rw [ξ.map_add_eq_mul]
  unfold sexticSymbol
  rw [Symbols.symbol_mul_denominator 6 1 I.val J.val (goodMul D I J).val _ rfl]
  ring

private theorem base_supported {moduli S} (D : ResidueData moduli S)
    {h₀ : Integer} (hh : admissibleBase h₀) : FixedSpec.Supported S h₀ := by
  refine ⟨hh.2, fun P hp he => ?_⟩
  by_cases h : P = ⊥
  · exact False.elim (hh.2 (by simpa [h] using he))
  · by_contra hPS
    exact base_not_mem D.valid hh (P := ⟨P, h⟩) hp hPS he

private theorem base_unit_at_good {moduli S} (D : ResidueData moduli S)
    {h₀ : Integer} (hh : admissibleBase h₀) (I : GoodIdeal S) :
    IsUnit (Ideal.Quotient.mk I.val.val h₀) := by
  apply quotient_unit I.val
  by_contra hn
  obtain ⟨P, hP, hp⟩ := Ideal.exists_le_maximal _ hn
  exact I.property P ((base_supported D hh).2 P hP.isPrime
    (hp ((show principal h₀ ≤ I.val.val ⊔ principal h₀ from le_sup_right)
      (Ideal.mem_span_singleton_self h₀)))) (le_sup_left.trans hp)

private theorem cubic_base_cube {moduli S} (D : ResidueData moduli S)
    {h₀ : Integer} (hh : admissibleBase h₀) (I : GoodIdeal S) :
    cubicSymbol I.val h₀ ^ 3 = 1 := by
  have hg : CoeffSpec.Good moduli S I.val := ⟨D.valid, I.property⟩
  have hu := base_unit_at_good D hh I
  rw [← (square_cube I.val hg h₀ hu).1, ← pow_mul]
  exact sextic_pow_six hg _ hu

theorem signal_at_conditional : signalAtStatement := by
  intro h₀ hh hsignal
  intro moduli S D ξ ξ₀ k f hw L φ hf hmask N B
  dsimp only
  let B₂ := goodMul D B B
  let B₃ := goodMul D B₂ B
  let I := goodMul D N.val B₃
  have hg (J K : GoodIdeal S) :
      normalizedGenerator (goodMul D J K).val =
        normalizedGenerator J.val * normalizedGenerator K.val :=
    Eis.normalized_generator_mul J.val K.val _ rfl
  have hI : normalizedGenerator I.val =
      normalizedGenerator N.val.val * normalizedGenerator B.val ^ 3 := by
    dsimp only [I, B₃, B₂]
    simp only [hg]
    ring
  have hsel := selection_conditional D ξ ξ₀ k f hw h₀ L φ hh hf hmask I
  rw [hI, ← mul_assoc] at hsel
  have hpsi : psiValue D ξ k f I =
    psiValue D ξ k f N.val * psiValue D ξ k f B ^ 3 := by
    simp only [I, B₃, B₂, psi_mul]
    ring
  have hc (J K : GoodIdeal S) :
      cubicSymbol (goodMul D J K).val h₀ = cubicSymbol J.val h₀ * cubicSymbol K.val h₀ :=
    Symbols.symbol_mul_denominator 3 1 J.val K.val _ h₀ rfl
  have hcI : cubicSymbol I.val h₀ = cubicSymbol N.val.val h₀ := by
    simp only [I, B₂, B₃, hc]
    rw [show cubicSymbol B.val h₀ * cubicSymbol B.val h₀ * cubicSymbol B.val h₀ =
      cubicSymbol B.val h₀ ^ 3 by ring, cubic_base_cube D hh B, mul_one]
  have hcn : cubicSymbol N.val.val h₀ ≠ 0 := by
    intro h
    have hc := cubic_base_cube D hh N.val
    simp [h] at hc
  rw [hsignal moduli S N.val.val B.val ⟨D.valid, N.val.property⟩ N.property ⟨D.valid, B.property⟩,
    hsel, hpsi, hcI]
  field_simp

theorem signal_conditional (hTheta : ThetaSpec.constructionStatement) : signalStatement := by
  obtain ⟨u, m, hnz, _, _, hsignal, _⟩ := hTheta
  let h₀ := (u : Integer) * ramifiedInteger ^ m
  have hh : admissibleBase h₀ := ⟨⟨u, m, rfl⟩, hnz⟩
  exact ⟨h₀, hh, signal_at_conditional h₀ hh hsignal⟩

private theorem mode_shift (p : Coordinates) (z : ℂ) (h : Integer) :
    ThetaSpec.infinityMode h (CuspSpec.coordinatesAt (horizontal p + z) (p 2)) =
      ZFourierSpec.characterAt h z * ThetaSpec.infinityMode h p := by
  have hh (w : ℂ) (y : ℝ) : horizontal (CuspSpec.coordinatesAt w y) = w := by
    apply Complex.ext <;> rfl
  unfold ThetaSpec.infinityMode
  change _ * _ * ZFourierSpec.characterAt h
    (horizontal (CuspSpec.coordinatesAt (horizontal p + z) (p 2))) = _
  rw [hh, show CuspSpec.coordinatesAt (horizontal p + z) (p 2) 2 = p 2 from rfl]
  simp only [ZFourierSpec.characterAt, mul_add, phase_add]
  ring

theorem translated_theta_conditional : translatedThetaStatement := by
  intro F W S w hw φ θ c d hθ p hp
  letI := moving_primes_finite_conditional S w hw
  letI := Fintype.ofFinite (movingPrimes S w)
  letI := Symbols.finite_residue F
  letI := Fintype.ofFinite (Integer ⧸ F.val)
  letI (P : movingPrimes S w) := Symbols.finite_residue P.val
  letI (P : movingPrimes S w) := Fintype.ofFinite (Integer ⧸ P.val.val)
  let wt := shiftWeight (F := F) (S := S) (w := w) W φ
  let pℓ (ℓ : shiftIndices F S w) := CuspSpec.coordinatesAt (horizontal p + shift ℓ) (p 2)
  have hℓ (ℓ : shiftIndices F S w) : pℓ ℓ ∈ upper := hp
  have hts (ℓ : shiftIndices F S w) : Summable (fun h : ZTranslatesSpec.NonzeroIndex =>
      wt ℓ * (d h.val * ThetaSpec.infinityMode h.val (pℓ ℓ))) :=
    ((hθ _ (hℓ ℓ)).1).mul_left _
  have hinv h := multiplier_inversion_conditional F W (S := S) hw φ h
  simp only [finsum_eq_sum_of_fintype] at hinv
  have hz : FourierMultiplier (S := S) (w := w) W φ 0 = ∑ ℓ, wt ℓ := by
    simpa [wt, ZFourierSpec.characterAt, phase, trace, additivePhase] using hinv 0
  rw [weightedTheta, finsum_eq_sum_of_fintype]
  change (∑ ℓ, wt ℓ * θ (pℓ ℓ)) = _
  simp_rw [fun ℓ => (hθ (pℓ ℓ) (hℓ ℓ)).2, mul_add, ← tsum_mul_left]
  rw [Finset.sum_add_distrib, ← Summable.tsum_finsetSum (fun ℓ _ => hts ℓ)]
  congr 1
  · simp_rw [show ∀ ℓ, pℓ ℓ 2 = p 2 from fun _ => rfl]
    rw [← Finset.sum_mul, ← hz, mul_assoc]
  · apply tsum_congr
    intro h
    rw [hinv h.val, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro ℓ _
    rw [mode_shift]
    ring

open private primary_mk quotient_congr from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZFixed
open private principal_mul principal_mem from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Eis

theorem mask_conditional : maskStatement := by
  intro moduli S D h₀ hh
  let M := normalizedGenerator D.modulus
  let J := elementIdeal (h₀ * M) (mul_ne_zero hh.2 (good_generator_ne_zero _))
  let L := normalizedGenerator J
  have hL : L ≠ 0 := good_generator_ne_zero J
  have hspan : principal L = principal h₀ * D.modulus.val := by
    rw [generator_spec J]
    change principal (h₀ * M) = _
    rw [principal_mul, generator_spec D.modulus]
  have hJ : elementIdeal L hL = J := Subtype.ext (generator_spec J)
  have hs : FixedSpec.Supported S L := by
    refine ⟨hL, fun P hp h => ?_⟩
    have he : principal h₀ * D.modulus.val ≤ P := hspan ▸ (Ideal.span_singleton_le_iff_mem P).mpr h
    exact (hp.mul_le.mp he).elim
      (fun hhP => (base_supported D hh).2 P hp (hhP (Ideal.mem_span_singleton_self _)))
      (D.admissible.2.2.2.2 P hp)
  have hR : KubSpec.level ∣ L := by
    have he : principal L ≤ principal KubSpec.level := by
      rw [hspan, KubSpec.level, show (4 : ℕ) = 2 * 2 by decide, pow_mul, Eis.ramified_prime.2.2.1,
        show (-3 : Integer) ^ 2 = 9 by decide]
      exact Ideal.mul_le_right.trans D.admissible.2.1
    exact Ideal.span_singleton_le_span_singleton.mp he
  refine ⟨L, hL, hs, hR, congrArg normalizedGenerator hJ, ?_⟩
  intro ξ₀ k f hw
  let w := rowElement k f
  let W := elementIdeal w hw
  let mk := Ideal.Quotient.mk (principal L)
  let dmk := Ideal.Quotient.mk D.modulus.val
  let χ := fun I : GoodIdeal S => characterValue D ξ₀ I * cubicSymbol I.val h₀
  obtain ⟨η, hη⟩ := ZFixed.characters moduli S D.modulus D.three_dvd D.valid D.admissible
    h₀ (base_supported D hh)
  have hval (I : GoodIdeal S) :
      ∃ v : FixedSpec.PrimaryResidues D.modulus D.three_dvd,
        FixedSpec.Represents I.val v ∧ χ I = ξ₀ (Additive.ofMul v) * η (Additive.ofMul v) ^ 2 := by
    obtain ⟨v, hv⟩ := (ZFixed.representatives moduli S D.modulus D.three_dvd D.valid D.admissible).2.1
      I.val I.property
    refine ⟨v, hv, ?_⟩
    have he : Classical.epsilon (FixedSpec.Represents I.val) = v := by
      have hh' := Classical.epsilon_spec ⟨v, hv⟩
      exact Subtype.ext (Units.ext (hh'.symm.trans hv))
    unfold χ characterValue
    rw [he, hη I.val v I.property hv,
      (square_cube I.val ⟨D.valid, I.property⟩ h₀ (base_unit_at_good D hh I)).1]
  have hcancel (x y : Integer) (he : mk (h₀ * x) = mk y) :
      ∃ t : Integer, y = h₀ * t ∧ dmk t = dmk x := by
    have hmem := (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp he.symm
    have heq : principal L = principal (h₀ * M) := generator_spec J
    rw [heq, principal_mem] at hmem
    obtain ⟨b, hb⟩ := hmem
    refine ⟨x + M * b, ?_, ?_⟩
    · calc
        y = (y - h₀ * x) + h₀ * x := (sub_add_cancel _ _).symm
        _ = h₀ * (x + M * b) := by rw [hb]; ring
    · have hm : dmk M = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
        (generator_spec D.modulus ▸ Ideal.mem_span_singleton_self M)
      simp only [map_add, map_mul, hm, zero_mul, add_zero]
  have hgood (I : GoodIdeal S) (t : Integer) (he : dmk t = dmk (normalizedGenerator I.val)) :
      ∃ J : GoodIdeal S, normalizedGenerator J.val = t := by
    have hg : IsGood S (principal t) := by
      intro P hPS htp
      have heP := quotient_congr (D.admissible.2.2.1 P hPS) he
      have htP := htp (Ideal.mem_span_singleton_self t)
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr htP] at heP
      exact I.property P hPS (by
        rw [← generator_spec I.val]
        exact (Ideal.span_singleton_le_iff_mem P).mpr
          (Ideal.Quotient.eq_zero_iff_mem.mp heP.symm))
    have ht0 : t ≠ 0 := by
      intro ht
      have h3 := quotient_congr D.three_dvd he
      have hp := primary_mk.mp (Eis.normalized_generator_primary I.val
        (good_sup ⟨D.valid, I.property⟩ 3 (Or.inr rfl)))
      rw [ht, map_zero, hp] at h3
      have hram : principal 3 ≤ principal ramifiedInteger := by
        apply (Ideal.span_singleton_le_iff_mem _).mpr
        have h := (principal ramifiedInteger).pow_mem_of_mem
          (Ideal.mem_span_singleton_self ramifiedInteger) 2 (by decide)
        rw [Eis.ramified_prime.2.2.1] at h
        simpa using (principal ramifiedInteger).neg_mem h
      have hb := congrArg (Ideal.Quotient.factor hram) h3
      rw [map_zero, map_one] at hb
      exact Eis.ramified_prime.2.2.2.2.1.ne_top
        ((Ideal.eq_top_iff_one _).mpr (Ideal.Quotient.eq_zero_iff_mem.mp hb.symm))
    let T := elementIdeal t ht0
    have ht : IsPrimary t := by
      apply primary_mk.mpr
      exact (quotient_congr D.three_dvd he).trans
        (primary_mk.mp (Eis.normalized_generator_primary I.val
          (good_sup ⟨D.valid, I.property⟩ 3 (Or.inr rfl))))
    exact ⟨⟨T, hg⟩, ((Eis.normalized_generator_spec T).2 t
      ⟨rfl, 0, t, ht, by simp⟩).symm⟩
  have hχeq (I J : GoodIdeal S) (he : dmk (normalizedGenerator I.val) =
      dmk (normalizedGenerator J.val)) : χ I = χ J := by
    obtain ⟨v, hv, hv'⟩ := hval I
    obtain ⟨u, hu, hu'⟩ := hval J
    have heq : v = u := Subtype.ext (Units.ext (hv.symm.trans (he.trans hu)))
    rw [hv', hu', heq]
  have hn (I : GoodIdeal S) : ‖χ I‖ = 1 := by
    letI : Finite (Additive (FixedSpec.PrimaryResidues D.modulus D.three_dvd)) :=
      (ZFixed.representatives moduli S D.modulus D.three_dvd D.valid D.admissible).1
    obtain ⟨v, hv, hve⟩ := hval I
    rw [hve, norm_mul, norm_pow, FiniteFourier.unitary ξ₀ (Additive.ofMul v), FiniteFourier.unitary η (Additive.ofMul v), one_pow, one_mul]
  letI := moving_primes_finite_conditional S w hw
  letI := Fintype.ofFinite (movingPrimes S w)
  have hfixed : ‖fixedPhase (S := S) (w := w) W h₀‖ = 1 := by
    simp only [fixedPhase, finprod_eq_prod_of_fintype, norm_prod]
    apply Finset.prod_eq_one
    intro P _
    letI := (Residue.prime_residue P.val P.property.1).1
    obtain ⟨A, hA, horder⟩ := Symbols.residue_symbol_order 6 P.val (Or.inr (Or.inr rfl))
      P.property.1 (good_prime_six ⟨D.valid, moving_good (fun Q hQ => (D.valid.2.2.1 Q hQ).2) P⟩
        P.property.1)
    let x := Ideal.Quotient.mk P.val.val h₀
    have hu : IsUnit x := isUnit_iff_ne_zero.mpr (fun he =>
      base_not_mem D.valid hh P.property.1 P.property.2.1 (Ideal.Quotient.eq_zero_iff_mem.mp he))
    have hA6 : A ^ 6 = 1 := horder ▸ pow_orderOf_eq_one A
    have hx6 : A x ^ 6 = 1 := by
      rw [← show (A ^ 6) x = A x ^ 6 from A.pow_apply_coe 6 hu.unit, hA6]
      exact MulChar.one_apply hu
    rw [norm_inv, localWeight, ite_eq_right hu.ne_zero, norm_pow,
      ← hA, Complex.norm_eq_one_of_pow_eq_one hx6 (by decide), one_pow, inv_one]
  let φ := fun a : Integer ⧸ principal L =>
    if he : ∃ I : GoodIdeal S, mk (h₀ * normalizedGenerator I.val) = a then
      χ he.choose * fixedPhase (S := S) (w := w) W h₀
    else 0
  refine ⟨φ, ?_, ?_, ?_⟩
  · intro I
    have he : ∃ J : GoodIdeal S, mk (h₀ * normalizedGenerator J.val) =
      mk (h₀ * normalizedGenerator I.val) := ⟨I, rfl⟩
    unfold φ
    rw [dite_eq_left he]
    have heq := hcancel (normalizedGenerator he.choose.val)
      (h₀ * normalizedGenerator I.val) he.choose_spec
    obtain ⟨t, ht, hte⟩ := heq
    have hti : normalizedGenerator I.val = t := mul_left_cancel₀ hh.2 ht
    exact congrArg (fun z : ℂ => z * fixedPhase (S := S) (w := w) W h₀)
      (hχeq he.choose I (hte.symm.trans (congrArg dmk hti).symm))
  · intro y hy
    unfold φ
    apply dite_eq_right
    rintro ⟨I, hI⟩
    obtain ⟨t, ht, he⟩ := hcancel _ _ hI
    obtain ⟨J, hJ⟩ := hgood I t he
    exact hy ⟨J, by rwa [hJ]⟩
  · intro a
    unfold φ
    split
    · rw [norm_mul, hn, hfixed, mul_one]
    · simp


open private nonzeroIdeals_induction from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Recip
open private unitIdeal sextic_power_mul from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCoeff
open private valuation_count val_pos_iff val_pos_prime
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSymbols

private theorem split_ideal {moduli S} (D : ResidueData moduli S) (W : NonzeroIdeal) :
    ∃ A G : NonzeroIdeal, W.val = A.val * G.val ∧ IsGood S G.val ∧
      ∀ Q : Ideal Integer, Q.IsPrime → A.val ≤ Q → Q ∈ S := by
  induction W using nonzeroIdeals_induction with
  | unit J hJ =>
    refine ⟨unitIdeal, unitIdeal, ?_, ?_, ?_⟩
    · simp [hJ, unitIdeal]
    · exact fun Q hQ h => (D.valid.2.2.1 Q hQ).2.ne_top (top_le_iff.mp h)
    · exact fun Q hQ h => (hQ.ne_top (top_le_iff.mp h)).elim
  | step P J K hp he ih =>
    obtain ⟨A, G, hAG, hg, ha⟩ := ih
    by_cases hPS : P.val ∈ S
    · refine ⟨idealMul P A, G, ?_, hg, ?_⟩
      · rw [he, hAG]
        exact (mul_assoc _ _ _).symm
      · intro Q hQ hle
        rcases hQ.mul_le.mp hle with hPQ | hAQ
        · exact ((Residue.prime_residue P hp).1.eq_of_le hQ.ne_top hPQ) ▸ hPS
        · exact ha Q hQ hAQ
    · refine ⟨A, idealMul P G, ?_, ?_, ha⟩
      · rw [he, hAG]
        change P.val * (A.val * G.val) = A.val * (P.val * G.val)
        ac_rfl
      · apply idealMul_good (fun Q hQ => (D.valid.2.2.1 Q hQ).2) _ hg
        intro Q hQ hPQ
        exact hPS (((Residue.prime_residue P hp).1.eq_of_le
          (D.valid.2.2.1 Q hQ).2.ne_top hPQ).symm ▸ hQ)

private theorem factor_of_good_eq_moving {moduli S} (D : ResidueData moduli S)
    {w : Integer} (hw : w ≠ 0) (A G : NonzeroIdeal)
    (he : (elementIdeal w hw).val = A.val * G.val) (hg : IsGood S G.val)
    (ha : ∀ Q : Ideal Integer, Q.IsPrime → A.val ≤ Q → Q ∈ S) (x : Integer) :
    sexticSymbol G x = movingWeight (S := S) (w := w) (elementIdeal w hw) x := by
  let W := elementIdeal w hw
  let T : Set NonzeroIdeal := {P | P.val.IsPrime ∧ P.val ∉ S ∧ w ∈ P.val}
  let z := fun P : NonzeroIdeal => localSymbolPower 6 P 1 x ^ idealValuation P.val G
  have hs : Function.mulSupport z ⊆ T := by
    intro P hP
    have hv : idealValuation P.val G ≠ 0 := by
      intro h
      apply hP
      simp [z, h]
    have hp := val_pos_prime P G (Nat.pos_of_ne_zero hv)
    have hPG := (val_pos_iff P G hp).mp (Nat.pos_of_ne_zero hv)
    exact ⟨hp, fun hPS => hg _ hPS hPG, (Ideal.span_singleton_le_iff_mem _).mp
      (show W.val ≤ P.val by rw [he]; exact Ideal.mul_le_right.trans hPG)⟩
  have hrestrict : (∏ᶠ P, z P) = ∏ᶠ P : T, z P.val := by
    rw [finprod_set_coe_eq_finprod_mem, finprod_mem_def]
    apply finprod_congr
    intro P
    by_cases hp : P ∈ T
    · simp [Set.mulIndicator_of_mem hp]
    · have hz : z P = 1 := by
        by_contra h
        exact hp (hs h)
      simp [Set.mulIndicator_of_notMem hp, hz]
  change (∏ᶠ P, z P) = _
  rw [hrestrict]
  unfold movingWeight
  apply finprod_congr
  intro P
  have hp := P.property.1
  have hvA : idealValuation P.val.val A = 0 := by
    by_contra h
    exact P.property.2.1 (ha _ hp ((val_pos_iff P.val A hp).mp (Nat.pos_of_ne_zero h)))
  have hv : idealValuation P.val.val W = idealValuation P.val.val G := by
    rw [valuation_count, he, UniqueFactorizationMonoid.normalizedFactors_mul A.property G.property,
      Multiset.count_add, ← valuation_count, ← valuation_count, hvA, zero_add]
  have hpw : 0 < idealValuation P.val.val W := (val_pos_iff P.val W hp).mpr
    ((Ideal.span_singleton_le_iff_mem _).mpr P.property.2.2)
  letI := (Residue.prime_residue P.val hp).1
  obtain ⟨C, hC, ho⟩ := Symbols.residue_symbol_order 6 P.val (Or.inr (Or.inr rfl)) hp
    (good_prime_six ⟨D.valid, moving_good (fun Q hQ => (D.valid.2.2.1 Q hQ).2) P⟩ hp)
  by_cases hx : Ideal.Quotient.mk P.val.val x = 0
  · have hx' := Ideal.Quotient.eq_zero_iff_mem.mp hx
    simp [z, localSymbolPower, hx', localWeight, hx, ← hv, hpw.ne']
  · have hx' : x ∉ P.val.val := fun he => hx (Ideal.Quotient.eq_zero_iff_mem.mpr he)
    let hu := Units.mk0 (Ideal.Quotient.mk P.val.val x) hx
    have h6 : C ^ 6 = 1 := ho ▸ pow_orderOf_eq_one C
    have hpow : (C (Ideal.Quotient.mk P.val.val x)) ^ 6 = 1 := by
      rw [← show (C ^ 6) (Ideal.Quotient.mk P.val.val x) =
        (C (Ideal.Quotient.mk P.val.val x)) ^ 6 from by simpa only [hu, Units.val_mk0] using C.pow_apply_coe 6 hu, h6]
      exact MulChar.one_apply hu.isUnit
    dsimp only [z, exponent]
    rw [localSymbolPower, ite_eq_right hx', localWeight, ite_eq_right hx, zpow_one, ← hC, ← hv]
    conv_lhs => rw [← Nat.mod_add_div (idealValuation P.val.val W) 6, pow_add,
      pow_mul, hpow, one_pow, mul_one]

private theorem sextic_reciprocity_with_zeros {moduli S} (D : ResidueData moduli S)
    (I G : GoodIdeal S) :
    sexticSymbol I.val (normalizedGenerator G.val) =
      QuadraticSpec.reciprocityValue (normalizedGenerator I.val) (normalizedGenerator G.val) *
        sexticSymbol G.val (normalizedGenerator I.val) := by
  have hs (J : GoodIdeal S) :
      ∀ P : NonzeroIdeal, P.val.IsPrime → J.val.val ≤ P.val → (6 : Integer) ∉ P.val := by
    intro P hp hJP
    exact good_prime_six ⟨D.valid, fun Q hQS hPQ => J.property Q hQS (hJP.trans hPQ)⟩ hp
  by_cases he : CoeffSpec.Coprime I.val G.val
  · have hu := quotient_unit G.val _ (by rw [generator_spec, sup_comm]; exact he)
    have hn : sexticSymbol G.val (normalizedGenerator I.val) ≠ 0 := fun hz =>
      (Symbols.symbol_nonunit 6 _ 1 _ (Or.inr (Or.inr rfl)) (hs G)).mp hz hu
    exact (div_eq_iff hn).mp (ZCoeff.sextic_reciprocity moduli S I.val G.val
      ⟨D.valid, I.property⟩ ⟨D.valid, G.property⟩ he)
  · obtain ⟨P, hp, hle⟩ := Ideal.exists_le_maximal _ he
    have hz (J K : GoodIdeal S) (hj : J.val.val ≤ P) (hk : K.val.val ≤ P) :
        sexticSymbol J.val (normalizedGenerator K.val) = 0 := by
      apply (Symbols.symbol_nonunit 6 _ 1 _ (Or.inr (Or.inr rfl)) (hs J)).mpr
      intro hu
      have hd := hu.map (Ideal.Quotient.factor hj).toMonoidHom
      letI := hp
      have hmem : normalizedGenerator K.val ∈ P :=
        hk (generator_spec K.val ▸ Ideal.mem_span_singleton_self _)
      simp [Ideal.Quotient.eq_zero_iff_mem.mpr hmem] at hd
    rw [hz I G (le_sup_left.trans hle) (le_sup_right.trans hle),
      hz G I (le_sup_right.trans hle) (le_sup_left.trans hle), mul_zero]

theorem factorization_conditional : factorizationStatement := by
  intro moduli S D ξ k f
  let w := rowElement k f
  have hw : w ≠ 0 := mul_ne_zero k.property (pow_ne_zero _ (good_generator_ne_zero _))
  let W := elementIdeal w hw
  refine ⟨hw, moving_primes_finite_conditional S w hw, ?_⟩
  obtain ⟨A, G, hAG, hg, ha⟩ := split_ideal D W
  have he : principal (normalizedGenerator W) = principal w := generator_spec W
  obtain ⟨u, hu⟩ := associated_of_dvd_dvd
    (Ideal.span_singleton_le_span_singleton.mp he.ge)
    (Ideal.span_singleton_le_span_singleton.mp he.le)
  let w₀ := normalizedGenerator A * (u : Integer)
  have hw₀ : FixedSpec.Supported S w₀ := by
    refine ⟨mul_ne_zero (good_generator_ne_zero A) u.ne_zero, fun P hp h => ?_⟩
    rcases hp.mem_or_mem h with h | h
    · exact ha P hp (by rw [← generator_spec A]; exact (Ideal.span_singleton_le_iff_mem _).mpr h)
    · exact (hp.ne_top (P.eq_top_of_isUnit_mem h u.isUnit)).elim
  have hwg : w = w₀ * normalizedGenerator G := by
    rw [← hu, Eis.normalized_generator_mul A G W hAG]
    unfold w₀
    ring
  obtain ⟨η, hη⟩ := ZFixed.characters moduli S D.modulus D.three_dvd D.valid D.admissible w₀ hw₀
  obtain ⟨_, R, _, hR, _, _, hsign, hbil, _⟩ :=
    ZFixed.phases moduli S D.modulus D.three_dvd D.valid D.admissible
  obtain ⟨g, hg'⟩ := (ZFixed.representatives moduli S D.modulus D.three_dvd D.valid D.admissible).2.1 G hg
  let ψ : primaryCharacter D :=
    { toFun := fun v => R v.toMul g
      map_zero_eq_one' := by
        change R 1 g = 1
        have h := (hbil 1 1 g).1
        rw [one_mul] at h
        have hn : R 1 g ≠ 0 := by
          have hh := (hsign 1 g).1
          simp at hh
          rcases hh with h | h <;> simp [h]
        exact mul_left_cancel₀ hn (by simpa only [mul_one] using h.symm)
      map_add_eq_mul' := fun a b => (hbil a.toMul b.toMul g).1 }
  refine ⟨ξ * η * ψ, ?_⟩
  intro I
  obtain ⟨v, hv⟩ := (ZFixed.representatives moduli S D.modulus D.three_dvd D.valid D.admissible).2.1
    I.val I.property
  have hv' : Classical.epsilon (FixedSpec.Represents I.val) = v :=
    Subtype.ext (Units.ext ((Classical.epsilon_spec ⟨v, hv⟩).symm.trans hv))
  rw [ZCompleted.psiValue_of_represents D ξ k f I v hv]
  change ξ (Additive.ofMul v) * sexticSymbol I.val w = _
  rw [hwg]
  change ξ (Additive.ofMul v) * residueSymbolPower 6 I.val 1 (w₀ * normalizedGenerator G) = _
  rw [sextic_power_mul I.val ⟨D.valid, I.property⟩, ← show
    sexticSymbol I.val w₀ = residueSymbolPower 6 I.val 1 w₀ from rfl,
    ← show sexticSymbol I.val (normalizedGenerator G) = residueSymbolPower 6 I.val 1
      (normalizedGenerator G) from rfl, ← hη I.val v I.property hv]
  rw [sextic_reciprocity_with_zeros D I ⟨G, hg⟩, ← hR I.val G v g I.property hg hv hg',
    factor_of_good_eq_moving D hw A G hAG hg ha]
  unfold characterValue
  rw [hv']
  change ξ (Additive.ofMul v) * (η (Additive.ofMul v) * (R v g * _)) =
    (ξ (Additive.ofMul v) * η (Additive.ofMul v) * R v g) * _
  ring

end
end LocalUniformity.Eisenstein.ZMask

theorem _root_.«LocalUniformity».«Eisenstein».«ZMask».«factorization» : _root_.«LocalUniformity».«Eisenstein».«ZMaskSpec».«factorizationStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZMask».«factorization_conditional»
noncomputable def _root_.«LocalUniformity».«Eisenstein».«ZMask».«fourier» : _root_.«LocalUniformity».«Eisenstein».«ZMaskSpec».«fourierType» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZMask».«fourier_conditional»
theorem _root_.«LocalUniformity».«Eisenstein».«ZMask».«fourier_bound» : _root_.«LocalUniformity».«Eisenstein».«ZMaskSpec».«fourierBoundStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZMask».«fourier_bound_conditional»
noncomputable def _root_.«LocalUniformity».«Eisenstein».«ZMask».«localFourier» : _root_.«LocalUniformity».«Eisenstein».«ZMaskSpec».«localFourierType» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZMask».«localFourier_conditional»
theorem _root_.«LocalUniformity».«Eisenstein».«ZMask».«local_fourier» : _root_.«LocalUniformity».«Eisenstein».«ZMaskSpec».«localFourierStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZMask».«local_fourier_conditional»
theorem _root_.«LocalUniformity».«Eisenstein».«ZMask».«mask» : _root_.«LocalUniformity».«Eisenstein».«ZMaskSpec».«maskStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZMask».«mask_conditional»
theorem _root_.«LocalUniformity».«Eisenstein».«ZMask».«moving_primes_finite» : _root_.«LocalUniformity».«Eisenstein».«ZMaskSpec».«movingPrimesFiniteStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZMask».«moving_primes_finite_conditional»
theorem _root_.«LocalUniformity».«Eisenstein».«ZMask».«multiplier_inversion» : _root_.«LocalUniformity».«Eisenstein».«ZMaskSpec».«multiplierInversionStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZMask».«multiplier_inversion_conditional»
theorem _root_.«LocalUniformity».«Eisenstein».«ZMask».«selection» : _root_.«LocalUniformity».«Eisenstein».«ZMaskSpec».«selectionStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZMask».«selection_conditional»
noncomputable def _root_.«LocalUniformity».«Eisenstein».«ZMask».«shift» : _root_.«LocalUniformity».«Eisenstein».«ZMaskSpec».«shiftType» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZMask».«shift_conditional»
noncomputable def _root_.«LocalUniformity».«Eisenstein».«ZMask».«shiftWeight» : _root_.«LocalUniformity».«Eisenstein».«ZMaskSpec».«shiftWeightType» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZMask».«shiftWeight_conditional»
theorem _root_.«LocalUniformity».«Eisenstein».«ZMask».«signal» : _root_.«LocalUniformity».«Eisenstein».«ZMaskSpec».«signalStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZMask».«signal_conditional» (@_root_.«LocalUniformity».«Eisenstein».«Theta».«construction»)
theorem _root_.«LocalUniformity».«Eisenstein».«ZMask».«signal_at» : _root_.«LocalUniformity».«Eisenstein».«ZMaskSpec».«signalAtStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZMask».«signal_at_conditional»
theorem _root_.«LocalUniformity».«Eisenstein».«ZMask».«translated_theta» : _root_.«LocalUniformity».«Eisenstein».«ZMaskSpec».«translatedThetaStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZMask».«translated_theta_conditional»
noncomputable def _root_.«LocalUniformity».«Eisenstein».«ZMask».«weightedTheta» : _root_.«LocalUniformity».«Eisenstein».«ZMaskSpec».«weightedThetaType» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZMask».«weightedTheta_conditional»
