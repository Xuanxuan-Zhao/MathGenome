import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticReflectedBlocks
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticSingleRow
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticPowerfulRows
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZExtract
import Batteries.Tactic.OpenPrivate

namespace OrdinaryV89.SexticReflectedBlocks

open LocalUniformity LocalUniformity.Eisenstein
open CompletedSpec ReflectSpec ZMaskSpec ZLocalReflectionSpec ZMellinSpec
open ZTranslatesSpec (NonzeroIndex CoefficientBound)
open ZExtractSpec (DualIndex dualNorm dualWeight)
open scoped BigOperators
open Classical

noncomputable section

open private six_not_mem quadratic_local generator_prod primeProduct primeProduct_val
  primeProduct_norm norm_generator norm_pos valuation_ext valuation_add valuation_power
  prime_le_iff idealMul idealPow blockPrimes mem_blockPrimes card_blockPrimes
  partial_norm_factorization sqrt_norm_generator fixedModulus_ne_zero
  sum_extend_mul norm_ideal_mul sPrimes sPart sPart_mem extract_shape chooseShape
  fixedArgumentFactor fixedArgumentFactor_pos
  reflectedBase cuspPeriodNorm unit_norm SupportedShape.u SupportedShape.l SupportedShape.n
  SupportedShape.b SupportedShape.hn SupportedShape.hsq SupportedShape.hb SupportedShape.hb0
  SupportedShape.eq_index tsum_partition sharp_inv_bound dualWeight_over_norm_summable
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZExtract

open private principal_mul principal_pow from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Eis

open private norm_phase from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSymbols

open private val_ne_zero_prime from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticPowerfulRows

/-- The forced active primes carry the quadratic character, including its
zero values. A residual exponent includes the contribution from the fixed
exponent-one factor. -/
theorem active : Spec.activeStatement := by
  classical
  intro moduli S D h₀ L A I u t d m hI hsplit s
  obtain ⟨_, _, hmsq, hmGood, _, _, _, _, _⟩ :=
    SexticPowerfulRows.split_properties S A.f.val A.k I (u,t,d,m) D.valid.2.2.1 hI hsplit
  change CoeffSpec.Squarefree m at hmsq
  change IsGood S m.val at hmGood
  let W := elementIdeal (rowElement A.k A.f) A.hw
  have hW : W.val = (idealMul I (idealPow A.f.val 4)).val := by
    change principal (A.k.val * normalizedGenerator A.f.val ^ 4) = _
    rw [principal_mul, ← hI, principal_pow, (Eis.normalized_generator_spec A.f.val).1.1]
    rfl
  have hv (P : NonzeroIdeal) :
      idealValuation P.val W = idealValuation P.val I + 4 * idealValuation P.val A.f.val := by
    rw [valuation_add _ _ _ _ hW, valuation_power _ _ (idealPow _ _) _ rfl]
  let U := blockPrimes S m
  let E := (activeIdeals s).filter fun P => P ∉ U
  have hU (P : NonzeroIdeal) : P ∈ U ↔ P.val.IsPrime ∧ m.val ≤ P.val := by
    rw [mem_blockPrimes]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, fun hs => hmGood _ hs h.2, h.2⟩⟩
  have hOne (P : NonzeroIdeal) (hP : P ∈ U) : idealValuation P.val W = 1 := by
    obtain ⟨hp, hm⟩ := (hU P).mp hP
    have hmpos := (prime_le_iff hp P.property m).mp hm
    have hsplitP := (hsplit.2 P.val).2.2
    change idealValuation P.val m =
      (if idealValuation P.val I = 1 ∧ ¬ (P.val ∈ S ∨ A.f.val.val ≤ P.val)
        then 1 else 0) at hsplitP
    split at hsplitP
    next hh =>
      have hf : idealValuation P.val A.f.val = 0 :=
        Nat.eq_zero_of_not_pos (fun h => hh.2 (Or.inr ((prime_le_iff hp P.property _).mpr h)))
      simp [hv, hh.1, hf]
    next => omega
  have h1 (P : NonzeroIdeal) (hP : P ∈ U) : exponent P W = 1 :=
    Fin.ext (by change idealValuation P.val W % 6 = 1; rw [hOne P hP])
  have hsub : U ⊆ activeIdeals s := by
    intro P hP
    have hp := (hU P).mp hP
    have hle := (prime_le_iff hp.1 P.property W).mpr (by rw [hOne P hP]; decide)
    let Q : Moving A :=
      ⟨P, hp.1, fun hs => hmGood _ hs hp.2, (Ideal.span_singleton_le_iff_mem _).mp hle⟩
    apply Finset.mem_map_of_mem _ (a := Q)
    by_contra h
    exact (by decide : (1 : Fin 6) ≠ 0) ((h1 P hP).symm.trans (s.property Q h))
  have hE (P : NonzeroIdeal) (hP : P ∈ E) :
      P.val.IsPrime ∧ P.val ∉ S ∧ t.val * A.f.val.val ≤ P.val ∧
        (exponent P W).val = (idealValuation P.val t + idealValuation P.val d + 4 * idealValuation P.val A.f.val) % 6 := by
    obtain ⟨ha, hn⟩ := Finset.mem_filter.mp hP
    obtain ⟨Q, _, hQP⟩ := Finset.mem_map.mp ha
    subst P
    obtain ⟨hp, hs, hw⟩ := Q.property
    have hi := (hsplit.2 Q.val.val).1
    have hd := (hsplit.2 Q.val.val).2.2
    change idealValuation Q.val.val t =
      (if 2 ≤ idealValuation Q.val.val I then idealValuation Q.val.val I else 0) at hi
    have hz : idealValuation Q.val.val I = idealValuation Q.val.val t ∨ A.f.val.val ≤ Q.val.val := by
      by_cases he : idealValuation Q.val.val I = 1
      · right
        by_contra hf
        have hmp : idealValuation Q.val.val m = 1 := by simpa [he, hs, hf] using hd
        exact hn ((hU Q.val).mpr ⟨hp, (prime_le_iff hp Q.val.property m).mpr (by omega)⟩)
      · left
        split at hi <;> omega
    have hpos := (prime_le_iff hp Q.val.property W).mp
      ((Ideal.span_singleton_le_iff_mem _).mpr hw)
    have hvQ := hv Q.val
    have hfV : A.f.val.val ≤ Q.val.val ↔ 0 < idealValuation Q.val.val A.f.val :=
      prime_le_iff hp Q.val.property _
    refine ⟨hp, hs, hp.mul_le.mpr ?_, ?_⟩
    · by_cases hf : A.f.val.val ≤ Q.val.val
      · exact Or.inr hf
      · exact Or.inl ((prime_le_iff hp Q.val.property t).mpr (by
          have ht := hz.resolve_right hf
          have hn := mt hfV.mpr hf
          omega))
    · change idealValuation Q.val.val W % 6 =
        (idealValuation Q.val.val t + idealValuation Q.val.val d +
          4 * idealValuation Q.val.val A.f.val) % 6
      have hd' := (hsplit.2 Q.val.val).2.1
      rw [hvQ]
      by_cases he : idealValuation Q.val.val I = 1
      · have hf : A.f.val.val ≤ Q.val.val := hz.resolve_left (by simp [he] at hi ⊢; omega)
        simp [he, hf, hi] at hd' ⊢
        omega
      · simp [he] at hd'
        have ht : idealValuation Q.val.val I = idealValuation Q.val.val t := by
          split at hi <;> omega
        rw [hd', add_zero, ← ht]
  have hdis : Disjoint U E :=
    Finset.disjoint_left.mpr fun _ hu he => (Finset.mem_filter.mp he).2 hu
  have hUnion : activeIdeals s = U ∪ E := by
    ext P
    simp only [Finset.mem_union, E, Finset.mem_filter]
    exact ⟨fun h => or_iff_not_imp_left.mpr fun hn => ⟨h, hn⟩,
      fun h => h.elim (hsub ·) And.left⟩
  have hprod : primeProduct U = m := by
    apply Subtype.ext
    apply valuation_ext
    intro P
    rw [primeProduct_val U (fun Q hQ => ((hU Q).mp hQ).1)]
    split
    · rename_i h
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_map.mp h
      exact le_antisymm ((prime_le_iff ((hU Q).mp hQ).1 Q.property m).mp ((hU Q).mp hQ).2) (hmsq _)
    · rename_i hn
      by_contra h
      obtain ⟨hp, hp0⟩ := val_ne_zero_prime (Ne.symm h)
      let Q : NonzeroIdeal := ⟨P, hp0⟩
      have hm := (prime_le_iff hp hp0 m).mpr (Nat.pos_of_ne_zero (Ne.symm h))
      exact hn (Finset.mem_map_of_mem _ ((hU Q).mpr ⟨hp, hm⟩))
  refine ⟨U, E, hU, hdis, hUnion, h1, hE, ?_, ?_⟩
  · rw [hUnion, activeProduct, Finset.prod_union hdis]
    change activeProduct U * activeProduct E = _
    rw [← generator_prod U]
    exact congrArg (fun I => normalizedGenerator I * activeProduct E) hprod
  · intro h
    rw [← (Symbols.symbol_good_powers _ _ _ D.valid hmGood h).2, residueSymbolPower,
      finprod_eq_prod_of_mulSupport_subset _ (s := U)]
    · apply Finset.prod_congr rfl
      intro P hp
      obtain ⟨hprime, hle⟩ := (hU P).mp hp
      have hval := le_antisymm (hmsq P.val) ((prime_le_iff hprime P.property m).mp hle)
      rw [hval, pow_one]
      exact quadratic_local P hprime (six_not_mem D P hprime (fun hs => hmGood _ hs hle)) h
    · intro P hp
      have hv : idealValuation P.val m ≠ 0 := by
        intro hz
        exact hp (by simp [hz])
      exact (hU P).mpr ⟨(val_ne_zero_prime hv).1,
        (prime_le_iff (val_ne_zero_prime hv).1 P.property m).mpr (Nat.pos_of_ne_zero hv)⟩

theorem local_bound : Spec.localBoundStatement := by
  classical
  intro P hp h6 h
  let x := Ideal.Quotient.mk P.val h
  have hx : x = 0 ↔ h ∈ P.val := Ideal.Quotient.eq_zero_iff_mem
  have hq : (1 : ℝ) ≤ idealNorm P := by
    exact_mod_cast (show 1 ≤ idealNorm P by have := norm_pos P; exact_mod_cast this)
  have hs : 1 ≤ Real.sqrt (idealNorm P : ℝ) := Real.one_le_sqrt.mpr hq
  have hs0 : 0 < Real.sqrt (idealNorm P : ℝ) := zero_lt_one.trans_le hs
  refine ⟨?_, ?_, ?_⟩
  · simp [localFactor, ← hx, x]
  · change localFactor P 0 x = _
    simp only [localFactor, show (0 : Fin 6) ≠ 4 by decide, ite_false, ite_true]
    change (Real.sqrt (idealNorm P : ℝ) : ℂ)⁻¹ * (localWeight P 2 x)⁻¹ = _
    by_cases he : x = 0
    · simp [localWeight, he, localSymbolPower, hx.mp he]
    · simp [localWeight, he, localSymbolPower, mt hx.mpr he, x, zpow_neg]
  · intro j
    change ‖localFactor P j x‖ ≤ _
    by_cases hj : j = 4
    · subst j
      unfold localFactor
      rw [ite_eq_left (show (4 : Fin 6) = 4 from rfl)]
      simp only [_root_.norm_mul, norm_inv, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hs0]
      by_cases he : x = 0
      · rw [ite_eq_left he]
        rw [show (-1 + (idealNorm P : ℂ)) = ((-1 + (idealNorm P : ℝ) : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
        rw [inv_mul_eq_div, div_le_iff₀ hs0, ← pow_two, Real.sq_sqrt (by positivity)]
        linarith
      · simp only [ite_eq_right he, add_zero, norm_neg, norm_one, mul_one]
        exact (inv_le_one_of_one_le₀ hs).trans hs
    · refine (ZExtract.local_non_four_bound P hp h6 j hj x).trans ?_
      split
      · rw [one_div]
        exact (inv_le_one_of_one_le₀ hs).trans hs
      · exact hs

private def fixedExponent (t d f P : NonzeroIdeal) : Fin 6 :=
  ⟨(idealValuation P.val t + idealValuation P.val d + 4 * idealValuation P.val f) % 6,
    Nat.mod_lt _ (by decide)⟩

private theorem split_active_coefficient {moduli S} {D : ResidueData moduli S} {h₀ L}
    (A : Row D h₀ L) (I : NonzeroIdeal) (u : Integerˣ) (t d m : NonzeroIdeal)
    (hI : I.val = principal A.k.val)
    (h : SexticPowerfulRows.Spec.RowSplit S A.f.val I A.k.val (u,t,d,m)) :
    ∃ E : AllowedSubset A ↪ ↥(blockPrimes S (idealMul t A.f.val)).powerset,
      ∀ s,
        activeProduct (activeIdeals s) = normalizedGenerator m * activeProduct (E s).val ∧
        ∀ (a β : Integer → ℂ) x,
          dualCoefficient s a β x =
            (a x * angular (cuspFrequency x) * β x *
              ∏ P ∈ (E s).val, localFactor P (fixedExponent t d A.f.val P)
                (Ideal.Quotient.mk P.val x)) * quadraticSymbol m x := by
  classical
  choose U E hU hDis hUnion hOne hE hProd hQ using active A I u t d m hI h
  have he (s : AllowedSubset A) : E s ∈ (blockPrimes S (idealMul t A.f.val)).powerset := by
    apply Finset.mem_powerset.mpr
    intro P hp
    exact mem_blockPrimes.mpr ⟨(hE s P hp).1, (hE s P hp).2.1, (hE s P hp).2.2.1⟩
  refine ⟨⟨fun s => ⟨E s, he s⟩, ?_⟩, ?_⟩
  · intro s s' hh
    have heq : U s = U s' := Finset.ext fun P => (hU s P).trans (hU s' P).symm
    apply Subtype.ext
    apply Finset.map_injective (f := (⟨Subtype.val, Subtype.val_injective⟩ : Moving A ↪ NonzeroIdeal))
    change activeIdeals s = activeIdeals s'
    have heq' : E s = E s' := congrArg Subtype.val hh
    rw [hUnion s, hUnion s', heq, heq']
  · intro s
    refine ⟨hProd s, fun a β x => ?_⟩
    let w (P : NonzeroIdeal) :=
      localFactor P (exponent P (elementIdeal _ A.hw)) (Ideal.Quotient.mk P.val x)
    have hm : ∏ P ∈ U s, w P = quadraticSymbol m x := by
      rw [← hQ s x]
      exact Finset.prod_congr rfl fun P hp => by dsimp [w]; rw [hOne s P hp]
    have hr : ∏ P ∈ E s, w P =
        ∏ P ∈ E s, localFactor P (fixedExponent t d A.f.val P) (Ideal.Quotient.mk P.val x) := by
      exact Finset.prod_congr rfl fun P hp => by
        dsimp [w]
        rw [show exponent P (elementIdeal _ A.hw) = fixedExponent t d A.f.val P from
          Fin.ext (hE s P hp).2.2.2]
    unfold dualCoefficient
    change _ * (∏ P ∈ s.val, w P.val) = _
    have hw : (∏ P ∈ s.val, w P.val) = ∏ P ∈ activeIdeals s, w P :=
      (Finset.prod_map s.val (⟨Subtype.val, Subtype.val_injective⟩ : Moving A ↪ NonzeroIdeal) w).symm
    change _ = (a x * angular (cuspFrequency x) * β x *
      ∏ P ∈ E s, localFactor P (fixedExponent t d A.f.val P)
        (Ideal.Quotient.mk P.val x)) * quadraticSymbol m x
    rw [hw, hUnion s, Finset.prod_union (hDis s), hm, hr]
    ac_rfl

private theorem active_norm_sq (t f : NonzeroIdeal) (ht : SexticPowerfulRows.Spec.Powerful t)
    (E : Finset NonzeroIdeal) (hE : ∀ P ∈ E, P.val.IsPrime ∧ t.val * f.val ≤ P.val) :
    (idealNorm (primeProduct E) : ℝ) ^ 2 ≤ (idealNorm f : ℝ) ^ 2 * idealNorm t := by
  rw [primeProduct_norm, ← Finset.prod_pow]
  calc
    _ ≤ ∏ P ∈ E, (idealNorm P : ℝ) ^ (2 * idealValuation P.val f + idealValuation P.val t) := by
      apply Finset.prod_le_prod₀ (fun P _ => by positivity)
      intro P hp
      obtain ⟨hprime, hle⟩ := hE P hp
      have hq : (1 : ℝ) ≤ idealNorm P := by
        have hpos := norm_pos P
        exact_mod_cast (show 0 < idealNorm P by exact_mod_cast hpos)
      apply pow_le_pow_right₀ hq
      rcases hprime.mul_le.mp hle with hf | hf
      · have hp' := (prime_le_iff hprime P.property t).mp hf
        have ht' := ht P.val
        omega
      · have hp' := (prime_le_iff hprime P.property f).mp hf
        omega
    _ = (∏ P ∈ E, (idealNorm P : ℝ) ^ idealValuation P.val f) ^ 2 *
        ∏ P ∈ E, (idealNorm P : ℝ) ^ idealValuation P.val t := by
      simp_rw [pow_add, mul_comm 2, pow_mul, Finset.prod_mul_distrib, Finset.prod_pow]
    _ ≤ _ := by
      gcongr
      · exact partial_norm_factorization f E fun P hp => (hE P hp).1
      · exact partial_norm_factorization t E fun P hp => (hE P hp).1

private abbrev Supported := {h : NonzeroIndex // ZRecursionSpec.IsSupportedIndex h.val}

private abbrev ExcludedPart {moduli S} (D : ResidueData moduli S) := ↥(sPrimes D).powerset

private def excludedPart {moduli S} (D : ResidueData moduli S) (h : Supported) :
    ExcludedPart D :=
  ⟨sPart D h, Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩

private def frequency {S} (e : NonzeroIdeal) (z : DualIndex S) : Integer :=
  (z.unit : Integer) * ramifiedInteger ^ z.ramification *
    (normalizedGenerator e * normalizedGenerator z.n.val.val) * normalizedGenerator z.b ^ 3

private theorem frequency_choice {moduli S} (D : ResidueData moduli S) (h : Supported) :
    ∃ z : DualIndex S, z.unit = (SupportedShape.u (chooseShape h)) ∧
      z.ramification = (SupportedShape.l (chooseShape h)) ∧
      (SupportedShape.n (chooseShape h)) = normalizedGenerator (primeProduct (excludedPart D h).val) *
        normalizedGenerator z.n.val.val ∧
      (SupportedShape.b (chooseShape h)) = normalizedGenerator z.b := by
  obtain ⟨z, hu, hl, hn, hb⟩ := extract_shape D h.val (chooseShape h) ∅ ∅ (sPart D h)
    (by simp) (by simp) (sPart_mem D h)
  have hgen : normalizedGenerator (primeProduct ∅) = 1 := by
    change normalizedGenerator (⟨∏ P ∈ (∅ : Finset NonzeroIdeal), P.val, _⟩ : NonzeroIdeal) = _
    rw [generator_prod]
    simp [activeProduct]
  exact ⟨z, hu, hl, by simpa only [excludedPart, Finset.empty_union] using hn,
    by simpa only [hgen, one_mul] using hb⟩

private def dualIndex {moduli S} (D : ResidueData moduli S) (h : Supported) : DualIndex S :=
  (frequency_choice D h).choose

private theorem frequency_index {moduli S} (D : ResidueData moduli S)
    (h : Supported) : frequency (primeProduct (excludedPart D h).val) (dualIndex D h) = h.val.val := by
  obtain ⟨hu, hl, hn, hb⟩ := (frequency_choice D h).choose_spec
  rw [frequency, dualIndex, hu, hl, ← hn, ← hb, ← (SupportedShape.eq_index (chooseShape h))]

private theorem frequency_injective {moduli S} (D : ResidueData moduli S) (e : ExcludedPart D) :
    Function.Injective (fun h : {h : Supported // excludedPart D h = e} => dualIndex D h.val) := by
  intro h h' hh
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  have he := frequency_index D h.val
  have he' := frequency_index D h'.val
  change dualIndex D h.val = dualIndex D h'.val at hh
  rw [h.property, hh] at he
  rw [h'.property] at he'
  exact he.symm.trans he'

/-- Extend by zero off the image of the reindexing within the fixed
excluded part. The reconstructed frequency is a left inverse on this image. -/
private def coefficient {moduli S} (D : ResidueData moduli S) (t d f : NonzeroIdeal)
    (E : Finset NonzeroIdeal) (a β : Integer → ℂ) (e : ExcludedPart D) : DualIndex S → ℂ :=
  Function.extend (fun h : {h : Supported // excludedPart D h = e} => dualIndex D h.val)
    (fun h =>
      let x := h.val.val.val
      reflectedBase a β x * ∏ P ∈ E,
        localFactor P (fixedExponent t d f P) (Ideal.Quotient.mk P.val x)) 0

private theorem coefficient_bound {moduli S} (D : ResidueData moduli S) (t d f : NonzeroIdeal)
    (E : Finset NonzeroIdeal) (hE : ∀ P ∈ E, P.val.IsPrime ∧ P.val ∉ S)
    (a β : Integer → ℂ) (A : ℝ) (hA : 0 ≤ A) (ha : CoefficientBound A a)
    (hβ : ∀ h, ‖β h‖ ≤ 1) (e : ExcludedPart D) (z : DualIndex S) :
    ‖coefficient D t d f E a β e z‖ ≤
      (cuspPeriodNorm * A) * Real.sqrt (idealNorm (primeProduct E) : ℝ) * dualWeight z := by
  classical
  have hcusp : 0 ≤ cuspPeriodNorm := norm_nonneg _
  let re (h : {h : Supported // excludedPart D h = e}) := dualIndex D h.val
  by_cases hz : z ∈ Set.range re
  · obtain ⟨h, rfl⟩ := hz
    let x := h.val.val.val
    let sh := chooseShape h.val
    have re_inj : Function.Injective re := frequency_injective D e
    rw [coefficient, re_inj.extend_apply]
    have hp : ‖∏ P ∈ E, localFactor P (fixedExponent t d f P) (Ideal.Quotient.mk P.val x)‖ ≤
        Real.sqrt (idealNorm (primeProduct E) : ℝ) := by
      rw [norm_prod, primeProduct_norm, Real.sqrt_prod E (fun _ _ => by positivity)]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun P hp =>
        (local_bound P (hE P hp).1 (six_not_mem D P (hE P hp).1 (hE P hp).2) x).2.2 _
    have hbase : ‖reflectedBase a β x‖ ≤
        ‖a x‖ / Real.sqrt (normSquared (cuspFrequency x)) := by
      unfold reflectedBase
      simp only [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      gcongr
      calc
        _ ≤ ‖a x‖ * ‖angular (cuspFrequency x)‖ :=
          mul_le_of_le_one_right (by positivity) (hβ x)
        _ ≤ _ := mul_le_of_le_one_right (norm_nonneg _) (by
          unfold angular
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          exact div_self_le_one _)
    have hC := ZExtract.cusp_coefficient_weight A a ha (SupportedShape.u sh)
      (SupportedShape.l sh) (SupportedShape.n sh) (SupportedShape.b sh)
      (SupportedShape.hn sh) (SupportedShape.hsq sh) (SupportedShape.hb sh) (SupportedShape.hb0 sh)
    have hC' : ‖a x‖ / Real.sqrt (normSquared (cuspFrequency x)) ≤
        (cuspPeriodNorm * A) * dualWeight (re h) := by
      have he : x = (SupportedShape.u sh : Integer) * ramifiedInteger ^ SupportedShape.l sh *
          SupportedShape.n sh * SupportedShape.b sh ^ 3 := SupportedShape.eq_index sh
      rw [he]
      obtain ⟨hu, hl, hn, hb⟩ := (frequency_choice D h.val).choose_spec
      refine hC.trans ?_
      change _ ≤ (cuspPeriodNorm * A) * dualWeight (dualIndex D h.val)
      unfold dualWeight
      change (dualIndex D h.val).ramification = SupportedShape.l sh at hl
      change SupportedShape.n sh = normalizedGenerator (primeProduct (excludedPart D h.val).val) *
        normalizedGenerator (dualIndex D h.val).n.val.val at hn
      change SupportedShape.b sh = normalizedGenerator (dualIndex D h.val).b at hb
      rw [hl, hn, hb, map_mul embedding,
        _root_.norm_mul (embedding (normalizedGenerator (primeProduct (excludedPart D h.val).val))),
        ← sqrt_norm_generator (dualIndex D h.val).b, Real.sq_sqrt (by positivity),
        ← sqrt_norm_generator (dualIndex D h.val).n.val.val]
      change (cuspPeriodNorm * A) * _ ≤ _
      have hne := norm_pos (primeProduct (excludedPart D h.val).val)
      have hone : (1 : ℝ) ≤ ‖embedding (normalizedGenerator (primeProduct (excludedPart D h.val).val))‖ := by
        rw [← sqrt_norm_generator]
        have hp : 0 < idealNorm (primeProduct (excludedPart D h.val).val) := by exact_mod_cast hne
        exact Real.one_le_sqrt.mpr (by exact_mod_cast hp)
      have hnpos := norm_pos (dualIndex D h.val).n.val.val
      have hbpos := norm_pos (dualIndex D h.val).b
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hcusp hA)
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (Real.sqrt_nonneg _) hone) hbpos.le
    change ‖reflectedBase a β x * _‖ ≤ _
    rw [_root_.norm_mul]
    have hw : 0 ≤ dualWeight (re h) := by unfold dualWeight; positivity
    exact (mul_le_mul (hbase.trans hC') hp (norm_nonneg _) (by positivity)).trans_eq (by ring)
  · rw [coefficient, Function.extend_apply' _ _ _ hz, Pi.zero_apply, norm_zero]
    unfold dualWeight
    positivity


private theorem q_mul (x y : Integer) :
    normSquared (embedding (x * y)) = normSquared (embedding x) * normSquared (embedding y) := by
  simp [normSquared, mul_pow]

private theorem q_pow (x : Integer) (n : ℕ) :
    normSquared (embedding (x ^ n)) = normSquared (embedding x) ^ n := by
  simp [normSquared, pow_right_comm]

theorem denominator_bound : Spec.denominatorStatement := by
  intro L cF hL hdiv t f m E ht hE M Y hM hBand hY
  dsimp only
  have hQE : normSquared (embedding (activeProduct E)) = (idealNorm (primeProduct E) : ℝ) := by
    rw [← generator_prod E, ← norm_generator]
    rfl
  have hqL : normSquared (embedding cF) ≤ normSquared (embedding L) := by
    obtain ⟨b, hb⟩ := hdiv
    have hb0 : b ≠ 0 := fun hz => hL (by simp [hb, hz])
    rw [hb, q_mul]
    apply le_mul_of_one_le_right (by unfold normSquared; positivity)
    rw [← Eis.norm_index b hb0]
    have hpos := norm_pos (elementIdeal b hb0)
    change 1 ≤ (idealNorm (elementIdeal b hb0) : ℝ)
    exact_mod_cast (show 0 < idealNorm (elementIdeal b hb0) by exact_mod_cast hpos)
  have hE2 := active_norm_sq t f ht E hE
  rw [hQE, q_mul, q_mul, hQE, ← norm_generator]
  refine ⟨le_of_sq_le_sq ?_ (by positivity), by ring, ?_⟩
  · simpa only [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ idealNorm t)] using hE2
  · apply div_le_div_of_nonneg_right _ hY.le
    rw [mul_pow, mul_pow]
    have hm : (idealNorm m : ℝ) ^ 2 ≤ 4 * M ^ 2 := by
      convert pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ idealNorm m) hBand.2.le 2 using 1
      ring
    have hqF : 0 ≤ normSquared (embedding cF) := by unfold normSquared; positivity
    calc
      _ ≤ normSquared (embedding L) ^ 2 * ((4 * M ^ 2) * ((idealNorm f : ℝ) ^ 2 * idealNorm t)) :=
        mul_le_mul (pow_le_pow_left₀ hqF hqL 2)
          (mul_le_mul hm hE2 (by positivity) (by positivity)) (by positivity) (sq_nonneg _)
      _ = _ := by ring

private def scaleFactor (h₀ cF : Integer) (E : Finset NonzeroIdeal) (e : NonzeroIdeal) : ℝ :=
  (fixedArgumentFactor h₀ cF)⁻¹ * (idealNorm (primeProduct E) : ℝ) ^ 2 / idealNorm e

private theorem test_argument_eq {S} (h₀ cF : Integer) (hh : h₀ ≠ 0) (hc : cF ≠ 0)
    (m : NonzeroIdeal) (E : Finset NonzeroIdeal) (e : NonzeroIdeal) (z : DualIndex S) (Y : ℝ) :
    testArgument h₀ (cF * (normalizedGenerator m * activeProduct E)) (frequency e z) Y =
      dualNorm z * Y / (scaleFactor h₀ cF E e * (idealNorm m : ℝ) ^ 2) := by
  have hq := fixedArgumentFactor_pos h₀ cF hh hc
  have hm := norm_pos m
  have he := norm_pos e
  have hr := norm_pos (primeProduct E)
  have hn : normSquared (cuspFrequency (frequency e z)) =
      dualNorm z * (idealNorm e : ℝ) / cuspPeriodNorm ^ 2 := by
    change ‖embedding (frequency e z) / (lambda * embedding KubSpec.level)‖ ^ 2 = _
    rw [norm_div, div_pow]
    change normSquared (embedding (frequency e z)) / _ = _
    unfold frequency dualNorm
    simp only [q_mul, q_pow, unit_norm, one_mul, Eis.ramified_prime.2.2.2.1, ← norm_generator]
    unfold cuspPeriodNorm
    ring
  unfold testArgument scaleFactor
  rw [hn, q_mul, q_mul, ← norm_generator m, ← generator_prod E]
  change _ / (normSquared (embedding cF) * ((idealNorm m : ℝ) *
    normSquared (embedding (normalizedGenerator (primeProduct E))))) ^ 2 = _
  rw [← norm_generator (primeProduct E)]
  unfold fixedArgumentFactor at hq ⊢
  field_simp


private theorem reindex_series {moduli S} (D : ResidueData moduli S)
    (t d f m : NonzeroIdeal) (E : Finset NonzeroIdeal) (a β : Integer → ℂ)
    (A : ℝ) (ha : CoefficientBound A a)
    (h₀ cF : Integer) (hh : h₀ ≠ 0) (hc : cF ≠ 0)
    (B : CompactRatios) (V : Test B) (Y : PositiveScale)
    (hs : Summable (fun h : NonzeroIndex =>
      (reflectedBase a β h.val * ∏ P ∈ E,
        localFactor P (fixedExponent t d f P) (Ideal.Quotient.mk P.val h.val)) *
      quadraticSymbol m h.val *
        ZGammaSpec.sharp V.val
          (testArgument h₀ (cF * (normalizedGenerator m * activeProduct E)) h.val Y.val))) :
    (∑' h : NonzeroIndex,
      (reflectedBase a β h.val * ∏ P ∈ E,
        localFactor P (fixedExponent t d f P) (Ideal.Quotient.mk P.val h.val)) *
      quadraticSymbol m h.val *
        ZGammaSpec.sharp V.val
          (testArgument h₀ (cF * (normalizedGenerator m * activeProduct E)) h.val Y.val)) =
      ∑ e : ExcludedPart D, ∑' z : DualIndex S, coefficient D t d f E a β e z *
        quadraticSymbol m (frequency (primeProduct e.val) z) *
        ZGammaSpec.sharp V.val (dualNorm z * Y.val /
          (scaleFactor h₀ cF E (primeProduct e.val) * (idealNorm m : ℝ) ^ 2)) := by
  classical
  let old (h : NonzeroIndex) :=
    (reflectedBase a β h.val * ∏ P ∈ E,
      localFactor P (fixedExponent t d f P) (Ideal.Quotient.mk P.val h.val)) *
      quadraticSymbol m h.val *
        ZGammaSpec.sharp V.val (testArgument h₀ (cF * (normalizedGenerator m * activeProduct E)) h.val Y.val)
  change (∑' h, old h) = _
  have hrestrict : (∑' h, old h) = ∑' h : Supported, old h.val := by
    symm
    apply tsum_subtype_eq_of_support_subset
    intro h hn
    by_contra hx
    exact hn (by simp [old, reflectedBase, ha.1 h.val h.property hx])
  have hsa : Summable (fun h : Supported => old h.val) := hs.subtype _
  rw [hrestrict, tsum_partition _ hsa (excludedPart D)]
  apply Finset.sum_congr rfl
  intro e _
  let re (h : {h : Supported // excludedPart D h = e}) := dualIndex D h.val
  have hi : Function.Injective re := frequency_injective D e
  rw [← tsum_extend_zero hi (fun h => old h.val.val)]
  apply tsum_congr
  intro z
  by_cases hz : z ∈ Set.range re
  · obtain ⟨h, rfl⟩ := hz
    rw [hi.extend_apply, coefficient, hi.extend_apply]
    have he := frequency_index D h.val
    rw [h.property] at he
    change frequency (primeProduct e.val) (re h) = h.val.val.val at he
    rw [← test_argument_eq h₀ cF hh hc, he]
  · rw [Function.extend_apply' _ _ _ hz, coefficient, Function.extend_apply' _ _ _ hz]
    simp

private theorem series_summable {moduli S} (D : ResidueData moduli S)
    (m : GoodIdeal S) (e : NonzeroIdeal) (a : DualIndex S → ℂ) (K Y : ℝ)
    (hK : 0 ≤ K) (hY : 0 < Y) (ha : ∀ z, ‖a z‖ ≤ K * dualWeight z)
    (B : CompactRatios) (V : Test B) :
    Summable (fun z => a z * quadraticSymbol m.val (frequency e z) *
      ZGammaSpec.sharp V.val (dualNorm z / Y)) := by
  obtain ⟨C, hC, htest⟩ := sharp_inv_bound B V
  apply ((dualWeight_over_norm_summable S).mul_left (K * C * Y)).of_norm_bounded
  intro z
  have hz : 0 < dualNorm z := by
    unfold dualNorm
    have := norm_pos z.n.val.val
    have := norm_pos z.b
    positivity
  rw [_root_.norm_mul, _root_.norm_mul]
  refine (mul_le_mul ((mul_le_of_le_one_right (norm_nonneg _) (ZExtract.quadratic_norm_le_one D m _)).trans
    (ha z)) (htest _ (div_pos hz hY)) (norm_nonneg _) (by unfold dualWeight; positivity)).trans_eq ?_
  field_simp



set_option maxHeartbeats 800000 in
/-- The only row-dependent data in a given reflected class are the scalar,
the quadratic character, and the moving norm in the test. -/
theorem blocks : Spec.blocksStatement := by
  classical
  intro moduli S D₀ ξ ratios hUpper ε hε
  obtain ⟨h₀, θ, hθ, hreflection⟩ := SexticSingleRow.reflection
  obtain ⟨L, hL, _, _, _, hlFinite, C₀, G, B₀, aF, cF, g₀, tF, d₀, hC₀, hcF, href, hrow⟩ :=
    hreflection D₀
  have hh₀ := hθ.1.2
  let LIdx := Integer ⧸ principal L
  let Residue := Integer ⧸ principal (fixedModulus L ^ 2)
  let : Finite LIdx := hlFinite
  let : Finite Residue := Symbols.finite_residue (elementIdeal _ (fixedModulus_ne_zero L hL))
  let : Fintype LIdx := Fintype.ofFinite _
  let : Fintype Residue := Fintype.ofFinite _
  let Ref := LIdx × Residue
  let refCoeff (i : Ref) := d₀ (g₀ i.1 i.2)
  let β (i : Ref) := fixedAdditiveFactor (cF i.1) (tF i.1 i.2)
  have hcoeff (i : Ref) : ∃ A : ℝ, 0 ≤ A ∧ CoefficientBound A (refCoeff i) := by
    obtain ⟨A, _, hA, hd, _, _⟩ := (href i.1 i.2).2.2
    exact ⟨A, hA, hd⟩
  choose A hA hd using hcoeff
  have hβ (i : Ref) (h : Integer) : ‖β i h‖ ≤ 1 := by
    change ‖phase _‖ ≤ 1
    rw [norm_phase]
  let Cc : ℝ := 1 + ∑ i : Ref, cuspPeriodNorm * A i
  have hc_le (i : Ref) : cuspPeriodNorm * A i ≤ Cc := by
    have hh := Finset.single_le_sum (s := Finset.univ) (f := fun j : Ref => cuspPeriodNorm * A j)
      (fun j _ => mul_nonneg (norm_nonneg _) (hA j)) (Finset.mem_univ i)
    dsimp [Cc]
    linarith
  have hCc : 0 < Cc := by
    dsimp [Cc]
    have := Finset.sum_nonneg (s := Finset.univ) (f := fun i : Ref => cuspPeriodNorm * A i)
      (fun i _ => mul_nonneg (norm_nonneg _) (hA i))
    linarith
  let K (ℓ : LIdx) := (fixedArgumentFactor h₀ (cF ℓ))⁻¹
  have hK (ℓ : LIdx) : 0 < K ℓ := inv_pos.mpr (fixedArgumentFactor_pos h₀ _ hh₀ (hcF ℓ).1)
  let Ck : ℝ := 1 + ∑ ℓ : LIdx, K ℓ
  have hk_le (ℓ : LIdx) : K ℓ ≤ Ck := by
    have hh := Finset.single_le_sum (s := Finset.univ) (f := K)
      (fun j _ => (hK j).le) (Finset.mem_univ ℓ)
    dsimp [Ck]
    linarith
  have hCk : 0 < Ck := by
    dsimp [Ck]
    have := Finset.sum_nonneg (s := Finset.univ) (fun i (_ : i ∈ Finset.univ) => (hK i).le)
    linarith
  obtain ⟨Cτ, hCτ, hτ⟩ := SexticIdealSizes.divisor_power_bound 2 (ε / 2) (by norm_num) (by positivity)
  let Cp : ℝ := max 1 (2 * ratios.upper)
  let Ct : ℝ := max 1 (2 * ratios.upper * hUpper)
  let Cn : ℝ := Fintype.card Ref * Fintype.card (ExcludedPart D₀) * Cτ * Ct ^ (ε / 2)
  let C := 1 + C₀ + Cc * Cp + Ck * Cp ^ 2 + Cn
  have hCp : 1 ≤ Cp := le_max_left _ _
  have hCt : 1 ≤ Ct := le_max_left _ _
  have hCn : 0 ≤ Cn := by positivity
  have hC : 0 < C := by unfold C; positivity
  have hCp0 : 0 ≤ Cp := by linarith
  have hCcCp : 0 ≤ Cc * Cp := mul_nonneg hCc.le hCp0
  have hCkCp : 0 ≤ Ck * Cp ^ 2 := mul_nonneg hCk.le (sq_nonneg _)
  have hCscalar : C₀ ≤ C := by unfold C; linarith
  have hCC : Cc * Cp ≤ C := by unfold C; linarith
  have hCK : Ck * Cp ^ 2 ≤ C := by unfold C; linarith
  have hCN : Cn ≤ C := by unfold C; linarith
  refine ⟨C, hC, ?_⟩
  intro f D R F H hr _ hsmallF u t d J M hJ hM hMH ht
  let f₀ := f.val.val
  let I := idealMul t f₀
  let Rows := Spec.BlockRows (S := S) f₀ u t d H M
  let Residual := ↥(blockPrimes S I).powerset
  let Label := (LIdx × Residue × Residual) × ExcludedPart D₀
  let E (i : Label) := i.1.2.2.val
  let e (i : Label) := primeProduct i.2.val
  let ref (i : Label) : Ref :=
    (i.1.1, i.1.2.1 * Ideal.Quotient.mk (principal (fixedModulus L ^ 2)) (activeProduct (E i)))
  let a (i : Label) := coefficient D₀ t d f₀ (E i) (refCoeff (ref i)) (β (ref i)) i.2
  let κ (i : Label) := scaleFactor h₀ (cF i.1.1) (E i) (e i)
  have hE (i : Label) (P : NonzeroIdeal) (hp : P ∈ E i) :
      P.val.IsPrime ∧ P.val ∉ S ∧ t.val * f₀.val ≤ P.val :=
    mem_blockPrimes.mp (Finset.mem_powerset.mp i.1.2.2.property hp)
  have hF : (idealNorm f₀ : ℝ) ≤ ratios.upper * F := hr.2.2.2.2.1
  have htJ : (idealNorm t : ℝ) ≤ 2 * J := le_of_lt ht.2.2
  have hF1 : 1 ≤ F := hr.2.2.1
  have hnorm (i : Label) : (idealNorm (primeProduct (E i)) : ℝ) ^ 2 ≤ Cp ^ 2 * F ^ 2 * J := by
    refine (active_norm_sq t f₀ ht.1 (E i) (fun P hp => ⟨(hE i P hp).1, (hE i P hp).2.2⟩)).trans ?_
    have h1 := mul_le_mul (pow_le_pow_left₀ (by positivity) hF 2) htJ
      (by positivity) (by positivity)
    have h2 : 2 * ratios.upper ^ 2 ≤ Cp ^ 2 := by
      have hu : 0 < ratios.upper := ratios.lower_pos.trans_le ratios.lower_le_upper
      have hh := pow_le_pow_left₀ (show 0 ≤ 2 * ratios.upper by positivity) (le_max_right 1 _) 2
      nlinarith
    calc
      _ ≤ (ratios.upper * F) ^ 2 * (2 * J) := h1
      _ = (2 * ratios.upper ^ 2) * F ^ 2 * J := by ring
      _ ≤ _ := by gcongr
  have hkpos (i : Label) : 0 < κ i := by
    have he := norm_pos (e i)
    have hp := norm_pos (primeProduct (E i))
    have hki := hK i.1.1
    change 0 < K i.1.1 * (idealNorm (primeProduct (E i)) : ℝ) ^ 2 / idealNorm (e i)
    positivity
  have hk (i : Label) : κ i ≤ C * F ^ 2 * J := by
    have he : (1 : ℝ) ≤ idealNorm (e i) := by
      have hp := norm_pos (e i)
      exact_mod_cast (show 0 < idealNorm (e i) by exact_mod_cast hp)
    calc
      κ i ≤ K i.1.1 * (idealNorm (primeProduct (E i)) : ℝ) ^ 2 :=
        div_le_self (by have := hK i.1.1; positivity) he
      _ ≤ Ck * (Cp ^ 2 * F ^ 2 * J) :=
        mul_le_mul (hk_le _) (hnorm i) (by positivity) hCk.le
      _ = (Ck * Cp ^ 2) * F ^ 2 * J := by ring
      _ ≤ _ := by gcongr
  have ha (i : Label) (z : DualIndex S) :
      ‖a i z‖ ≤ C * Real.sqrt (F * Real.sqrt J) * dualWeight z := by
    have hq : (idealNorm (primeProduct (E i)) : ℝ) ≤ Cp * (F * Real.sqrt J) := by
      apply le_of_sq_le_sq _ (by positivity)
      convert hnorm i using 1
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
      ring
    have hR : Real.sqrt (idealNorm (primeProduct (E i)) : ℝ) ≤ Cp * Real.sqrt (F * Real.sqrt J) := by
      calc
        _ ≤ Real.sqrt (Cp * (F * Real.sqrt J)) := Real.sqrt_le_sqrt hq
        _ = Real.sqrt Cp * Real.sqrt (F * Real.sqrt J) := Real.sqrt_mul (by positivity) _
        _ ≤ _ := mul_le_mul_of_nonneg_right (Real.sqrt_le_self_iff.mpr (Or.inr hCp)) (Real.sqrt_nonneg _)
    have hw : 0 ≤ dualWeight z := by unfold dualWeight; positivity
    calc
      _ ≤ (cuspPeriodNorm * A (ref i)) * Real.sqrt (idealNorm (primeProduct (E i)) : ℝ) *
            dualWeight z :=
        coefficient_bound D₀ t d f₀ (E i) (fun P hp => ⟨(hE i P hp).1, (hE i P hp).2.1⟩)
          _ _ _ (hA _) (hd _) (hβ _) _ z
      _ ≤ Cc * (Cp * Real.sqrt (F * Real.sqrt J)) * dualWeight z :=
        mul_le_mul_of_nonneg_right (mul_le_mul (hc_le _) hR (Real.sqrt_nonneg _) hCc.le) hw
      _ = (Cc * Cp) * Real.sqrt (F * Real.sqrt J) * dualWeight z := by ring
      _ ≤ _ := by gcongr
  have heSupport (i : Label) : CoeffSpec.Squarefree (e i) ∧
      ∀ P, idealValuation P (e i) ≠ 0 → P ∈ S := by
    have hmem (P : NonzeroIdeal) (hp : P ∈ i.2.val) :=
      (Finset.mem_powerset.mp i.2.property hp)
    have hex (P : NonzeroIdeal) (hp : P ∈ i.2.val) : P.val ∈ S := by
      have hh := hmem P hp
      simpa only [sPrimes, Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_ofPred_eq] using hh
    have hprime (P : NonzeroIdeal) (hp : P ∈ i.2.val) := (D₀.valid.2.2.1 P.val (hex P hp)).2
    constructor
    · intro P
      rw [primeProduct_val _ hprime]
      split <;> decide
    · intro P
      rw [primeProduct_val _ hprime]
      split
      · rename_i h
        obtain ⟨Q, hQ, rfl⟩ := Finset.mem_map.mp h
        exact fun _ => hex Q hQ
      · simp
  have hD : 0 ≤ D := by linarith [hr.1]
  have hU : 0 < hUpper := hr.2.2.2.2.2.1
  have hUpperRatio : 0 < ratios.upper := ratios.lower_pos.trans_le ratios.lower_le_upper
  have hcount : (Fintype.card Label : ℝ) ≤ C * D ^ ε := by
    have hcard : (Fintype.card Residual : ℝ) ≤ (idealDivisorCount I : ℝ) ^ 2 := by
      have hh : Fintype.card Residual = 2 ^ (blockPrimes S I).card := by
        simp [Residual, Finset.card_powerset]
      have hb : 2 ^ (blockPrimes S I).card ≤ 4 ^ (blockPrimes S I).card :=
        Nat.pow_le_pow_left (by decide) _
      exact_mod_cast (hh.le.trans (hb.trans (card_blockPrimes S I)))
    have hJH : J ≤ H := by have := (le_div_iff₀ (zero_lt_one.trans_le hJ)).mp hMH; nlinarith
    have hHD : H ≤ hUpper * D := by
      refine hr.2.2.2.2.2.2.2.trans ?_
      exact mul_le_mul_of_nonneg_left (div_le_self hD (by nlinarith [hr.2.1])) hU.le
    have hFD : F ≤ D :=
      hsmallF.le.trans (Real.rpow_le_self_of_one_le (by linarith [hr.1]) (by norm_num))
    have hId : (idealNorm I : ℝ) ≤ Ct * D ^ 2 := by
      rw [norm_ideal_mul]
      calc
        _ ≤ (2 * J) * (ratios.upper * F) := mul_le_mul htJ hF (by positivity) (by positivity)
        _ ≤ (2 * (hUpper * D)) * (ratios.upper * D) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hJH.trans hHD) (by norm_num))
            (mul_le_mul_of_nonneg_left hFD hUpperRatio.le) (by positivity) (by positivity)
        _ = (2 * ratios.upper * hUpper) * D ^ 2 := by ring
        _ ≤ _ := by gcongr; exact le_max_right _ _
    have hPower : (idealDivisorCount I : ℝ) ^ 2 ≤ Cτ * (Ct ^ (ε / 2) * D ^ ε) := by
      have hD : 0 ≤ D := by linarith [hr.1]
      have hh := hτ I
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hh
      refine hh.trans ?_
      have hpow : (D ^ (2 : ℕ)) ^ (ε / 2) = D ^ ε := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hD]
        congr 1
        push_cast
        ring
      rw [← hpow, ← Real.mul_rpow (by positivity : 0 ≤ Ct) (by positivity : 0 ≤ D ^ (2 : ℕ))]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hId (by positivity)) hCτ.le
    calc
      _ = (Fintype.card Ref * Fintype.card (ExcludedPart D₀) : ℝ) * Fintype.card Residual := by
        simp only [Label, Ref, Fintype.card_prod, Nat.cast_mul]
        ring
      _ ≤ (Fintype.card Ref * Fintype.card (ExcludedPart D₀) : ℝ) *
          (Cτ * (Ct ^ (ε / 2) * D ^ ε)) := by gcongr; exact hcard.trans hPower
      _ = Cn * D ^ ε := by unfold Cn; ring
      _ ≤ _ := by gcongr

  have hrow' (p : Rows) := hrow ξ f.val p.val.1.val
  choose row hrowK hrowF hrowXi hFin scal hscal hconv hformula using hrow'
  have hsplit (p : Rows) : SexticPowerfulRows.Spec.RowSplit S (row p).f.val
      (elementIdeal _ (row p).k.property) (row p).k.val (u,t,d,p.val.2) := by
    rw [hrowK p, hrowF p]
    exact p.property.1
  have hsplit' (p : Rows) := split_active_coefficient (row p) _ u t d p.val.2 rfl (hsplit p)
  have hex (p : Rows) :
      ∃ emb : AllowedSubset (row p) ↪ Residual, ∀ s,
        activeProduct (activeIdeals s) = normalizedGenerator p.val.2 * activeProduct (emb s).val ∧
        ∀ (a β : Integer → ℂ) x,
          dualCoefficient s a β x =
            (a x * angular (cuspFrequency x) * β x *
              ∏ P ∈ (emb s).val, localFactor P (fixedExponent t d f₀ P)
                (Ideal.Quotient.mk P.val x)) * quadraticSymbol p.val.2 x := by
    let P (f' : NonzeroIdeal) :=
      ∃ emb : AllowedSubset (row p) ↪ ↥(blockPrimes S (idealMul t f')).powerset, ∀ s,
        activeProduct (activeIdeals s) = normalizedGenerator p.val.2 * activeProduct (emb s).val ∧
        ∀ (a β : Integer → ℂ) x,
          dualCoefficient s a β x =
            (a x * angular (cuspFrequency x) * β x *
              ∏ Q ∈ (emb s).val, localFactor Q (fixedExponent t d f' Q)
                (Ideal.Quotient.mk Q.val x)) * quadraticSymbol p.val.2 x
    exact (congrArg P (congrArg Subtype.val (hrowF p))).mp (hsplit' p)
  choose em heq using hex
  let ρ (p : Rows) : Residue := Ideal.Quotient.mk _ (normalizedGenerator p.val.2)
  let Src (p : Rows) := LIdx × AllowedSubset (row p) × ExcludedPart D₀
  let embed (p : Rows) : Src p ↪ Label :=
    ⟨fun i => ((i.1, ρ p, em p i.2.1), i.2.2), by
      intro i j hij
      have h1 := congrArg (fun l : Label => l.1.1) hij
      have h2 := (em p).injective (congrArg (fun l : Label => l.1.2.2) hij)
      have h3 := congrArg (fun l : Label => l.2) hij
      exact Prod.ext h1 (Prod.ext h2 h3)⟩
  let s (i : Label) (p : Rows) := Function.extend (embed p)
    (fun j => scal p j.1 j.2.1) 0 i
  have hs (i : Label) (p : Rows) : ‖s i p‖ ≤ C := by
    by_cases hi : i ∈ Set.range (embed p)
    · obtain ⟨j, rfl⟩ := hi
      exact ((embed p).injective.extend_apply (fun j => scal p j.1 j.2.1) 0 j ▸
        (hscal p j.1 j.2.1)).trans hCscalar
    · simpa [s, Function.extend_apply' _ _ _ hi] using hC.le
  let en : Label ≃ Fin (Fintype.card Label) := Fintype.equivFin _
  refine ⟨_, e ∘ en.symm, κ ∘ en.symm, a ∘ en.symm, s ∘ en.symm, hcount,
    fun i => ⟨(heSupport _).1, (heSupport _).2, hkpos _, hk _, ha _⟩, fun i => hs _, ?_⟩
  intro p B V Y
  let m := p.val.2
  let mGood : GoodIdeal S := ⟨m, (SexticPowerfulRows.split_properties S f₀ p.val.1.val
    (elementIdeal _ p.val.1.val.property) (u,t,d,m) D₀.valid.2.2.1 rfl p.property.1).2.2.2.1⟩
  let term (i : Label) (z : DualIndex S) :=
    a i z * quadraticSymbol m (frequency (e i) z) *
      ZGammaSpec.sharp V.val (dualNorm z * Y.val / (κ i * (idealNorm m : ℝ) ^ 2))
  change (∀ j, Summable (term (en.symm j))) ∧
    SexticRows.Spec.tValue D₀ ξ p.val.1.val f.val V Y =
      ∑ j, s (en.symm j) p * ∑' z, term (en.symm j) z
  constructor
  · intro j
    let i := en.symm j
    have hnp := norm_pos m
    have hY := Y.property
    have hk' := hkpos i
    have hh := series_summable D₀ mGood (e i) (a i) (C * Real.sqrt (F * Real.sqrt J))
      (κ i * (idealNorm m : ℝ) ^ 2 / Y.val) (by positivity) (by positivity) (ha i) B V
    unfold term
    simpa only [div_div_eq_mul_div] using hh
  rw [← en.sum_comp]
  simp only [Equiv.symm_apply_apply]
  change _ = ∑ i : Label, s i p * ∑' z, term i z
  let : Finite (AllowedSubset (row p)) := hFin p
  let : Fintype (AllowedSubset (row p)) := Fintype.ofFinite _
  rw [← sum_extend_mul (embed p) (fun j => scal p j.1 j.2.1) (fun i => ∑' z, term i z)]
  refine ((hformula p B V Y).2).trans ?_
  simp only [finsum_eq_sum_of_fintype, Src, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro ℓ _
  apply Finset.sum_congr rfl
  intro v _
  let E₀ := (em p v).val
  let r : Residue := Ideal.Quotient.mk _ (activeProduct (activeIdeals v))
  have hrho : r = ρ p * Ideal.Quotient.mk _ (activeProduct E₀) := by
    change Ideal.Quotient.mk _ (activeProduct (activeIdeals v)) = _
    rw [(heq p v).1, map_mul]
  let a₀ := refCoeff (ℓ, r)
  let β₀ := β (ℓ, r)
  have hterm (x : NonzeroIndex) :
      dualCoefficient v a₀ β₀ x.val *
        ZGammaSpec.sharp V.val (testArgument h₀ (denominator (cF ℓ) (activeIdeals v)) x.val Y.val) /
          (Real.sqrt (normSquared (cuspFrequency x.val)) : ℂ) =
        (reflectedBase a₀ β₀ x.val * ∏ P ∈ E₀,
          localFactor P (fixedExponent t d f₀ P) (Ideal.Quotient.mk P.val x.val)) *
        quadraticSymbol m x.val *
          ZGammaSpec.sharp V.val
            (testArgument h₀ (cF ℓ * (normalizedGenerator m * activeProduct E₀)) x.val Y.val) := by
    rw [(heq p v).2, denominator, (heq p v).1, reflectedBase]
    ring
  change scal p ℓ v * (∑' x : NonzeroIndex, dualCoefficient v a₀ β₀ x.val *
        ZGammaSpec.sharp V.val (testArgument h₀ (denominator (cF ℓ) (activeIdeals v)) x.val Y.val) /
          (Real.sqrt (normSquared (cuspFrequency x.val)) : ℂ)) = _
  simp_rw [hterm]
  rw [reindex_series D₀ t d f₀ m E₀ a₀ β₀ _ (hd (ℓ,r)) h₀ (cF ℓ) hh₀ (hcF ℓ).1
    B V Y (by simp_rw [← hterm]; exact (hformula p B V Y).1 ℓ v), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  let r' : Residue := ρ p * Ideal.Quotient.mk _ (activeProduct E₀)
  change _ = scal p ℓ v *
    ∑' z : DualIndex S, coefficient D₀ t d f₀ E₀ (refCoeff (ℓ,r')) (β (ℓ,r')) x z *
      quadraticSymbol m (frequency (primeProduct x.val) z) *
      ZGammaSpec.sharp V.val (dualNorm z * Y.val /
        (scaleFactor h₀ (cF ℓ) E₀ (primeProduct x.val) * (idealNorm m : ℝ) ^ 2))
  have heq' : r' = r := hrho.symm
  rw [heq']


end
end OrdinaryV89.SexticReflectedBlocks
