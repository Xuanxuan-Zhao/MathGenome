import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZExtract
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSymbols
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Recip
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCoeff
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZZeta
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Reflect
open scoped BigOperators

namespace LocalUniformity.Eisenstein.ZExtract

open CompletedSpec ReflectSpec ZMaskSpec ZExtractSpec
open UniqueFactorizationMonoid

noncomputable section

private theorem local_cost (a : LocalChoice) (q : ℝ) (hq : 1 ≤ q) (t g : ℕ)
    (hs : t + g ≠ 0)
    (ha : a.allowed ⟨(t + 4 * g) % 6, Nat.mod_lt _ (by decide)⟩) :
    0 ≤ a.weightSq q ∧ a.weightSq q ≤ 1 ∧
      0 ≤ a.weightSq q * a.scale q ∧ a.weightSq q * a.scale q ≤ q ^ (2 * t + g) := by
  have qpos : 0 < q := by linarith
  have hi : 1 / q ≤ 1 := (div_le_iff₀ qpos).mpr (by simpa)
  have ht : 1 ≤ 2 * t + g := by omega
  have hqpow : q ≤ q ^ (2 * t + g) := by
    simpa only [pow_one] using pow_le_pow_right₀ hq ht
  have hmul : 1 / q * q ^ 2 = q := by field_simp
  have hi0 : 0 ≤ 1 / q := by positivity
  cases a
  · have ht2 : 2 ≤ 2 * t + g := by
      by_contra! he
      have ht0 : t = 0 := by omega
      have hg1 : g = 1 := by omega
      subst t
      subst g
      exact ha.2 rfl
    simpa [LocalChoice.weightSq, LocalChoice.scale, sq_nonneg] using
      pow_le_pow_right₀ hq ht2
  · change 0 ≤ 1 / q ∧ 1 / q ≤ 1 ∧ 0 ≤ 1 / q * q ^ 2 ∧ 1 / q * q ^ 2 ≤ _
    rw [hmul]
    exact ⟨hi0, hi, qpos.le, hqpow⟩
  · change 0 ≤ 1 / q ∧ 1 / q ≤ 1 ∧ 0 ≤ 1 / q * q ^ 2 ∧ 1 / q * q ^ 2 ≤ _
    rw [hmul]
    exact ⟨hi0, hi, qpos.le, hqpow⟩
  · simpa [LocalChoice.weightSq, LocalChoice.scale, qpos.le] using hqpow
  · simp only [LocalChoice.weightSq, LocalChoice.scale]
    refine ⟨hi0, hi, mul_nonneg hi0 hi0, le_trans ?_ hqpow⟩
    exact (mul_le_mul_of_nonneg_right hi hi0).trans (by simpa using hi.trans hq)

theorem scale_conditional : scaleStatement := by
  classical
  intro F t g a hF
  have h P (hP : P ∈ F) := local_cost (a P) (idealNorm P)
    (by exact_mod_cast (hF P hP).2.1) (idealValuation P.val t) (idealValuation P.val g)
    (hF P hP).2.2.1 (hF P hP).2.2.2
  constructor
  · simpa only [Finset.prod_const_one] using
      Finset.prod_le_prod₀ (fun P hP => (h P hP).1) (fun P hP => (h P hP).2.1)
  · rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun P hP => (h P hP).2.2.1)
      (fun P hP => (h P hP).2.2.2)

open private principal_nonzero principal_mul principal_pow norm_one_iff_unit
  valuation_eq_count from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Eis

private theorem valuation_count (P : Ideal Integer) (I : NonzeroIdeal) :
    idealValuation P I = (normalizedFactors I.val).count P :=
  valuation_eq_count P I

private theorem generator_ideal (I : NonzeroIdeal) :
    principal (normalizedGenerator I) = I.val :=
  (Eis.normalized_generator_spec I).1.1

private theorem generator_ne_zero (I : NonzeroIdeal) : normalizedGenerator I ≠ 0 :=
  (principal_nonzero _).mp ((generator_ideal I).symm ▸ I.property)

private theorem norm_generator (I : NonzeroIdeal) :
    (idealNorm I : ℝ) = normSquared (embedding (normalizedGenerator I)) := by
  have h := Eis.norm_index _ (generator_ne_zero I)
  rw [generator_ideal I] at h
  exact h

private theorem norm_pos (I : NonzeroIdeal) : 0 < (idealNorm I : ℝ) := by
  rw [norm_generator]
  exact pow_pos (norm_pos_iff.mpr fun h =>
    generator_ne_zero I (embedding_injective (h.trans (map_zero embedding).symm))) 2

private theorem norm_mul (x y : Integer) :
    normSquared (embedding (x * y)) =
      normSquared (embedding x) * normSquared (embedding y) := by
  simp [normSquared, mul_pow]

private theorem norm_pow (x : Integer) (n : ℕ) :
    normSquared (embedding (x ^ n)) = normSquared (embedding x) ^ n := by
  simp [normSquared, pow_right_comm]

private theorem unit_norm (u : Integerˣ) : normSquared (embedding (u : Integer)) = 1 := by
  rw [(embedding_norm _).1, (norm_one_iff_unit _).mpr u.isUnit]
  norm_num

private theorem valuation_add (P : Ideal Integer) (I J K : NonzeroIdeal) (h : K.val = I.val * J.val) :
    idealValuation P K = idealValuation P I + idealValuation P J := by
  simp only [valuation_count, h, normalizedFactors_mul I.property J.property,
    Multiset.count_add]

private theorem valuation_power (P : Ideal Integer) (I K : NonzeroIdeal) (n : ℕ) (h : K.val = I.val ^ n) :
    idealValuation P K = n * idealValuation P I := by
  simp [valuation_count, h, normalizedFactors_pow, Multiset.count_nsmul]

private theorem prime_le_iff {P : Ideal Integer} (hP : P.IsPrime) (hP0 : P ≠ ⊥)
    (I : NonzeroIdeal) : I.val ≤ P ↔ 0 < idealValuation P I := by
  change I.val ≤ P ↔ 1 ≤ idealValuation P I
  simpa using (Eis.valuation_le_iff P I hP hP0 1).symm

private theorem coprime_of_no_common_prime (I J : NonzeroIdeal)
    (h : ∀ P : NonzeroIdeal, P.val.IsPrime → I.val ≤ P.val → ¬ J.val ≤ P.val) :
    CoeffSpec.Coprime I J := by
  by_contra he
  obtain ⟨P, hmax, hle⟩ := Ideal.exists_le_maximal _ he
  have hIP : I.val ≤ P := le_sup_left.trans hle
  have hn : P ≠ ⊥ := fun hp => I.property (le_bot_iff.mp (hp ▸ hIP))
  exact h ⟨P, hn⟩ hmax.isPrime hIP (le_sup_right.trans hle)

private def idealMul (I J : NonzeroIdeal) : NonzeroIdeal :=
  ⟨I.val * J.val, mul_ne_zero I.property J.property⟩

private def idealPow (I : NonzeroIdeal) (n : ℕ) : NonzeroIdeal :=
  ⟨I.val ^ n, pow_ne_zero n I.property⟩

private theorem valuation_ext (I J : NonzeroIdeal)
    (h : ∀ P : Ideal Integer, idealValuation P I = idealValuation P J) : I.val = J.val := by
  rw [← (Eis.prime_ideal_factorization I).2, ← (Eis.prime_ideal_factorization J).2]
  simp only [h]

private def fromPowers (F : Finset (Ideal Integer)) (n : Ideal Integer → ℕ)
    (hF : ∀ P ∈ F, P ≠ 0) : NonzeroIdeal :=
  ⟨∏ P ∈ F, P ^ n P, Finset.prod_ne_zero_iff.mpr (fun P hP => pow_ne_zero _ (hF P hP))⟩

private theorem factors_fromPowers (F : Finset (Ideal Integer)) (n : Ideal Integer → ℕ)
    (hF : ∀ P ∈ F, Prime P) :
    normalizedFactors (fromPowers F n (fun P hP => (hF P hP).ne_zero)).val =
      ∑ P ∈ F, n P • ({P} : Multiset (Ideal Integer)) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa only [fromPowers, Finset.prod_empty, Finset.sum_empty] using
      (normalizedFactors_one (α := Ideal Integer))
  | insert Q F hQ ih =>
    have hq := hF Q (Finset.mem_insert_self ..)
    have hf P (hP : P ∈ F) := hF P (Finset.mem_insert_of_mem hP)
    simp only [fromPowers, Finset.prod_insert hQ, Finset.sum_insert hQ]
    rw [normalizedFactors_mul (pow_ne_zero _ hq.ne_zero)
      (Finset.prod_ne_zero_iff.mpr (fun P hP => pow_ne_zero _ (hf P hP).ne_zero))]
    rw [hq.irreducible.normalizedFactors_pow, normalize_eq]
    rw [← Multiset.nsmul_singleton]
    exact congrArg (fun z => n Q • ({Q} : Multiset (Ideal Integer)) + z) (ih hf)

private theorem valuation_fromPowers (F : Finset (Ideal Integer))
    (n : Ideal Integer → ℕ) (hF : ∀ P ∈ F, Prime P) (P : Ideal Integer) :
    idealValuation P (fromPowers F n (fun Q hQ => (hF Q hQ).ne_zero)) =
      if P ∈ F then n P else 0 := by
  classical
  rw [valuation_count, factors_fromPowers F n hF]
  simp only [Multiset.count_sum', Multiset.count_nsmul, Multiset.count_singleton]
  simp [mul_ite]

private theorem split_of_generators {S : Set (Ideal Integer)}
    {k : NonzeroElement} {f : GoodIdeal S} (hw : rowElement k f ≠ 0)
    (a : Split S k f) (P : Ideal Integer) :
    idealValuation P (elementIdeal (rowElement k f) hw) =
      idealValuation P a.t + idealValuation P a.m.val.val +
        2 * idealValuation P a.v + 4 * idealValuation P f.val := by
  have hu : principal (a.u : Integer) = 1 := by
    rw [Ideal.one_eq_top]
    exact Ideal.span_singleton_eq_top.mpr a.u.isUnit
  have hW : (elementIdeal (rowElement k f) hw).val =
      (idealMul (idealMul (idealMul a.t a.m.val.val) (idealPow a.v 2))
        (idealPow f.val 4)).val := by
    change principal (rowElement k f) = _
    rw [rowElement, a.row_eq, principal_mul, principal_pow, principal_mul, principal_mul,
      principal_mul, hu, one_mul, principal_pow, generator_ideal, generator_ideal,
      generator_ideal, generator_ideal]
    rfl
  rw [valuation_add _ _ _ _ hW,
    valuation_add P _ _ (idealMul _ _) rfl, valuation_add P _ _ (idealMul _ _) rfl,
    valuation_power P _ (idealPow _ _) _ rfl, valuation_power P _ (idealPow _ _) _ rfl]

private theorem split_exponent {S : Set (Ideal Integer)}
    {k : NonzeroElement} {f : GoodIdeal S} (hw : rowElement k f ≠ 0)
    (a : Split S k f) (P : Ideal Integer) :
    idealValuation P (elementIdeal (rowElement k f) hw) % 6 =
      (idealValuation P a.t + idealValuation P a.m.val.val +
        4 * idealValuation P a.g) % 6 := by
  have hg : idealValuation P a.g = idealValuation P f.val + 2 * idealValuation P a.v := by
    rw [valuation_add _ _ (idealPow a.v 2) _ a.g_eq,
      valuation_power _ _ (idealPow _ _) _ rfl]
  rw [split_of_generators hw a P, hg]
  omega

theorem split_conditional : splitStatement := by
  classical
  intro moduli S D k f hw H hH
  let K := elementIdeal k.val k.property
  let F := (normalizedFactors K.val).toFinset
  have hF (P : Ideal Integer) (hP : P ∈ F) : Prime P :=
    prime_of_normalized_factor P (Multiset.mem_toFinset.mp hP)
  let v := fromPowers F (fun P => idealValuation P K / 2) (fun P hP => (hF P hP).ne_zero)
  let g := idealMul f.val (idealPow v 2)
  let bad (P : Ideal Integer) : Prop := P ∈ S ∨ g.val ≤ P
  let nt (P : Ideal Integer) := if bad P then idealValuation P K % 2 else 0
  let nm (P : Ideal Integer) := if bad P then 0 else idealValuation P K % 2
  let t := fromPowers F nt (fun P hP => (hF P hP).ne_zero)
  let m := fromPowers F nm (fun P hP => (hF P hP).ne_zero)
  have hout (P : Ideal Integer) (hP : P ∉ F) : idealValuation P K = 0 := by
    rw [valuation_count]
    exact Multiset.count_eq_zero_of_notMem (fun hh => hP (Multiset.mem_toFinset.mpr hh))
  have ht (P : Ideal Integer) : idealValuation P t = nt P := by
    rw [valuation_fromPowers F nt hF]
    by_cases hP : P ∈ F
    · simp [hP]
    · simp [nt, hP, hout P hP]
  have hm (P : Ideal Integer) : idealValuation P m = nm P := by
    rw [valuation_fromPowers F nm hF]
    by_cases hP : P ∈ F
    · simp [hP]
    · simp [nm, hP, hout P hP]
  have hv (P : Ideal Integer) : idealValuation P v = idealValuation P K / 2 := by
    rw [valuation_fromPowers F _ hF]
    by_cases hP : P ∈ F
    · simp [hP]
    · simp [hP, hout P hP]
  have hts : CoeffSpec.Squarefree t := by
    intro P
    rw [ht]
    dsimp [nt]
    split <;> omega
  have hms : CoeffSpec.Squarefree m := by
    intro P
    rw [hm]
    dsimp [nm]
    split <;> omega
  have hmg : IsGood S m.val := by
    intro P hPS hle
    obtain ⟨hP0, hP⟩ := D.valid.2.2.1 P hPS
    have hp := (prime_le_iff hP hP0 m).mp hle
    rw [hm] at hp
    simp [nm, show bad P from Or.inl hPS] at hp
  have htc : CoeffSpec.Coprime t m := by
    apply coprime_of_no_common_prime
    intro P hP htP hmP
    have htp := (prime_le_iff hP P.property t).mp htP
    have hmp := (prime_le_iff hP P.property m).mp hmP
    rw [ht] at htp
    rw [hm] at hmp
    by_cases h : bad P.val <;> simp [nt, nm, h] at htp hmp
  have hmc : CoeffSpec.Coprime m g := by
    apply coprime_of_no_common_prime
    intro P hP hmP hgP
    have hmp := (prime_le_iff hP P.property m).mp hmP
    rw [hm] at hmp
    simp [nm, show bad P.val from Or.inr hgP] at hmp
  have htsupp (P : NonzeroIdeal) (hP : P.val.IsPrime) (hle : t.val ≤ P.val) :
      bad P.val := by
    have hp := (prime_le_iff hP P.property t).mp hle
    rw [ht] at hp
    by_contra hh
    simp [nt, hh] at hp
  have hK : K.val = (idealMul (idealMul t m) (idealPow v 2)).val := by
    apply valuation_ext
    intro P
    rw [valuation_add P _ _ (idealMul _ _) rfl, valuation_add P _ _ (idealMul _ _) rfl,
      valuation_power P _ (idealPow _ _) _ rfl, ht, hm, hv]
    by_cases hb : bad P <;> simp [nt, nm, hb] <;> omega
  have ha : Associated (normalizedGenerator t * normalizedGenerator m *
      normalizedGenerator v ^ 2) k.val := by
    apply Ideal.span_singleton_eq_span_singleton.mp
    change principal _ = principal _
    rw [principal_mul, principal_mul, principal_pow, generator_ideal, generator_ideal,
      generator_ideal]
    exact hK.symm
  obtain ⟨u, hu⟩ := ha
  let a : Split S k f :=
    ⟨u, v, t, ⟨⟨m, hmg⟩, hms⟩, g, rfl, hts, htc, hmc, htsupp,
      by rw [← hu]; ring⟩
  refine ⟨a, ?_, fun P _ _ => split_exponent hw a P.val⟩
  change (idealNorm m : ℝ) ≤ H / ((idealNorm v : ℝ) ^ 2 * idealNorm t)
  apply (le_div_iff₀ (mul_pos (pow_pos (norm_pos v) _) (norm_pos t))).mpr
  rw [← hu] at hH
  rw [norm_mul, norm_mul, norm_mul, norm_pow, unit_norm, mul_one,
    ← norm_generator t, ← norm_generator m, ← norm_generator v] at hH
  convert hH using 1
  ring

open private val_pos_prime from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSymbols

private theorem six_not_mem {moduli S} (D : ResidueData moduli S)
    (P : NonzeroIdeal) (hP : P.val.IsPrime) (hPS : P.val ∉ S) : (6 : Integer) ∉ P.val := by
  intro h
  rw [show (6 : Integer) = 2 * 3 by decide] at h
  exact hPS (D.valid.2.2.2 _ P.property hP
    ((hP.mem_or_mem h).elim Or.inl (Or.inr ∘ Or.inl)))

private theorem quadratic_local (P : NonzeroIdeal) (hP : P.val.IsPrime)
    (h6 : (6 : Integer) ∉ P.val) (h : Integer) :
    ZLocalReflectionSpec.localFactor P 1 (Ideal.Quotient.mk P.val h) =
      localSymbolPower 6 P 3 h := by
  classical
  let x := Ideal.Quotient.mk P.val h
  have hx : x = 0 ↔ h ∈ P.val := Ideal.Quotient.eq_zero_iff_mem
  simp only [ZLocalReflectionSpec.localFactor, show (1 : Fin 6) ≠ 4 by decide,
    show (1 : Fin 6) ≠ 0 by decide, ite_false, one_mul]
  change (localWeight P (1 + 2) x)⁻¹ = _
  by_cases hz : x = 0
  · simp [localWeight, hz, localSymbolPower, hx.mp hz]
  have hh : h ∉ P.val := fun he => hz (hx.mpr he)
  have hroot := ((Symbols.residue_root 6 P (Or.inr (Or.inr rfl)) hP h6).2 x hz _).mpr rfl
  have hpow : residueSymbol 6 P x ^ 6 = 1 := by
    rw [residueSymbol, ← map_pow, hroot.1, map_one]
  change (localWeight P (1 + 2) x)⁻¹ =
    if h ∈ P.val then 0 else residueSymbol 6 P x ^ (3 : ℤ)
  simp only [ite_eq_right hh, localWeight, ite_eq_right hz, show (1 + 2 : Fin 6).val = 3 by decide,
    show (3 : ℤ) = (3 : ℕ) by norm_num, zpow_natCast]
  apply inv_eq_of_mul_eq_one_left
  rw [← pow_add]
  exact hpow

private theorem generator_prod (F : Finset NonzeroIdeal) :
    normalizedGenerator (⟨∏ P ∈ F, P.val,
      Finset.prod_ne_zero_iff.mpr (fun P _ => P.property)⟩ : NonzeroIdeal) =
      ZLocalReflectionSpec.activeProduct F := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    simp only [ZLocalReflectionSpec.activeProduct, Finset.prod_empty]
    symm
    apply (Eis.normalized_generator_spec _).2
    exact ⟨by simp [principal, Ideal.one_eq_top], 0, 1, by simp [IsPrimary], by simp⟩
  | insert P F hP ih =>
    unfold ZLocalReflectionSpec.activeProduct
    rw [Finset.prod_insert hP (f := normalizedGenerator)]
    rw [Eis.normalized_generator_mul P
      ⟨∏ Q ∈ F, Q.val, Finset.prod_ne_zero_iff.mpr (fun Q _ => Q.property)⟩ _
      (Finset.prod_insert hP ..)]
    rw [ih]
    rfl

theorem active_conditional : activeStatement := by
  classical
  intro moduli S D h₀ L A a s
  let F := (activeIdeals s).filter (fun P => a.m.val.val.val ≤ P.val)
  let F₀ := (activeIdeals s).filter (fun P => ¬ a.m.val.val.val ≤ P.val)
  have hActive (P : NonzeroIdeal) (hP : P ∈ activeIdeals s) :
      P.val.IsPrime ∧ P.val ∉ S ∧ rowElement A.k A.f ∈ P.val := by
    obtain ⟨Q, _, rfl⟩ := Finset.mem_map.mp hP
    exact Q.property
  have hzero (P : NonzeroIdeal) (hP : P.val.IsPrime) (I : NonzeroIdeal)
      (h : ¬ I.val ≤ P.val) : idealValuation P.val I = 0 :=
    Nat.eq_zero_of_not_pos (fun hpos => h ((prime_le_iff hP P.property I).mpr hpos))
  have hM (P : NonzeroIdeal) (hP : P.val.IsPrime) (hm : a.m.val.val.val ≤ P.val) :
      idealValuation P.val a.m.val.val = 1 :=
    le_antisymm (a.m.property P.val) ((prime_le_iff hP P.property _).mp hm)
  have he1 (P : NonzeroIdeal) (hP : P.val.IsPrime) (hm : a.m.val.val.val ≤ P.val) :
      exponent P (elementIdeal _ A.hw) = 1 := by
    have ht : ¬ a.t.val ≤ P.val := by
      intro ht
      apply hP.ne_top
      exact top_le_iff.mp (a.coprime ▸ sup_le ht hm)
    have hg : ¬ a.g.val ≤ P.val := by
      intro hg
      apply hP.ne_top
      exact top_le_iff.mp (a.coprime_g ▸ sup_le hm hg)
    apply Fin.ext
    change idealValuation P.val (elementIdeal _ A.hw) % 6 = 1
    rw [split_exponent A.hw a, hzero P hP _ ht, hzero P hP _ hg, hM P hP hm]
  have hFm (P : NonzeroIdeal) : P ∈ F ↔ P.val.IsPrime ∧ a.m.val.val.val ≤ P.val := by
    constructor
    · intro hP
      obtain ⟨ha, hm⟩ := Finset.mem_filter.mp hP
      exact ⟨(hActive P ha).1, hm⟩
    · rintro ⟨hP, hm⟩
      have he := he1 P hP hm
      have hw : rowElement A.k A.f ∈ P.val := by
        have hv : 0 < idealValuation P.val (elementIdeal _ A.hw) := by
          by_contra hn
          have hv0 := Nat.eq_zero_of_not_pos hn
          have ev := congrArg Fin.val he
          change idealValuation P.val (elementIdeal _ A.hw) % 6 = 1 at ev
          simp [hv0] at ev
        have hle := (prime_le_iff hP P.property _).mpr hv
        exact hle (Ideal.mem_span_singleton_self _)
      let Q : Moving A := ⟨P, hP, fun hS => a.m.val.property P.val hS hm, hw⟩
      have hQs : Q ∈ s.val := by
        by_contra hne
        have h := s.property Q hne
        change exponent P (elementIdeal _ A.hw) = 0 at h
        rw [he] at h
        exact (by decide : (1 : Fin 6) ≠ 0) h
      exact Finset.mem_filter.mpr ⟨Finset.mem_map_of_mem _ hQs, hm⟩
  have hdis : Disjoint F F₀ := Finset.disjoint_filter_filter_not _ _ _
  have hUnion : activeIdeals s = F ∪ F₀ := (Finset.filter_union_filter_not_eq _ _).symm
  have hF₀ (P : NonzeroIdeal) (hPF : P ∈ F₀) :
      P.val.IsPrime ∧ P.val ∉ S ∧ a.t.val * a.g.val ≤ P.val ∧
        (exponent P (elementIdeal _ A.hw)).val =
          (idealValuation P.val a.t + 4 * idealValuation P.val a.g) % 6 := by
    obtain ⟨ha, hm⟩ := Finset.mem_filter.mp hPF
    obtain ⟨hP, hS, hW⟩ := hActive P ha
    have hmv := hzero P hP _ hm
    refine ⟨hP, hS, ?_, ?_⟩
    · by_contra htg
      have hn := mt hP.mul_le.mpr htg
      have htv := hzero P hP _ (fun h => hn (Or.inl h))
      have hgv := hzero P hP _ (fun h => hn (Or.inr h))
      have hg : idealValuation P.val a.g =
          idealValuation P.val A.f.val + 2 * idealValuation P.val a.v := by
        rw [valuation_add _ _ (idealPow a.v 2) _ a.g_eq, valuation_power _ _ (idealPow _ _) _ rfl]
      have hWv := (prime_le_iff hP P.property (elementIdeal _ A.hw)).mp
        ((Ideal.span_singleton_le_iff_mem P.val).mpr hW)
      rw [split_of_generators A.hw a, htv, hmv] at hWv
      omega
    · change idealValuation P.val (elementIdeal _ A.hw) % 6 = _
      rw [split_exponent A.hw a, hmv, add_zero]
  let K : NonzeroIdeal := ⟨∏ P ∈ F, P.val,
      Finset.prod_ne_zero_iff.mpr (fun P _ => P.property)⟩
  have hK : K = a.m.val.val := by
    let e : NonzeroIdeal ↪ Ideal Integer := ⟨Subtype.val, Subtype.val_injective⟩
    let F' := F.map e
    have hF' (P : Ideal Integer) (hP : P ∈ F') : Prime P := by
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_map.mp hP
      exact Ideal.prime_of_isPrime Q.property ((hFm Q).mp hQ).1
    have hK' : K = fromPowers F' (fun _ => 1) (fun P hP => (hF' P hP).ne_zero) := by
      apply Subtype.ext
      change _ = ∏ P ∈ F', P ^ (1 : ℕ)
      simp [F', Finset.prod_map, e, K]
    apply Subtype.ext
    apply valuation_ext
    intro P
    rw [hK', valuation_fromPowers F' _ hF']
    by_cases hp : 0 < idealValuation P a.m.val.val
    · have hn : P ≠ ⊥ := by
        intro he
        subst P
        simp [idealValuation] at hp
      let Q : NonzeroIdeal := ⟨P, hn⟩
      have hQp := val_pos_prime Q a.m.val.val hp
      have hQle := (prime_le_iff hQp hn _).mpr hp
      have hQ := (hFm Q).mpr ⟨hQp, hQle⟩
      have hmem : P ∈ F' := Finset.mem_map_of_mem e hQ
      rw [ite_eq_left hmem, hM Q hQp hQle]
    · have hv := Nat.eq_zero_of_not_pos hp
      have hnot : P ∉ F' := by
        intro h
        obtain ⟨Q, hQ, rfl⟩ := Finset.mem_map.mp h
        obtain ⟨hQp, hQle⟩ := (hFm Q).mp hQ
        exact hp ((prime_le_iff hQp Q.property _).mp hQle)
      simp [hnot, hv]
  refine ⟨F, F₀, hFm, hdis, hUnion, fun P hP => he1 P ((hFm P).mp hP).1
    ((hFm P).mp hP).2, hF₀, ?_, ?_⟩
  · rw [hUnion, ZLocalReflectionSpec.activeProduct, Finset.prod_union hdis]
    change ZLocalReflectionSpec.activeProduct F * _ = _
    rw [← generator_prod F]
    change normalizedGenerator K * _ = _
    rw [hK]
    rfl
  · intro h
    rw [← (Symbols.symbol_good_powers _ _ _ D.valid a.m.val.property h).2,
      residueSymbolPower, finprod_eq_prod_of_mulSupport_subset _ (s := F)]
    · apply Finset.prod_congr rfl
      intro P hp
      have ⟨hp', hm⟩ := (hFm P).mp hp
      rw [hM P hp' hm, pow_one]
      exact quadratic_local P hp' (six_not_mem D P hp' (fun hS => a.m.val.property _ hS hm)) h
    · intro P hP
      have hp : 0 < idealValuation P.val a.m.val.val := by
        by_contra hn
        have hv := Nat.eq_zero_of_not_pos hn
        exact hP (by simp [hv])
      have hp' := val_pos_prime P a.m.val.val hp
      exact (hFm P).mpr ⟨hp', (prime_le_iff hp' P.property _).mpr hp⟩

/-- At a fixed bad prime there are at most four labels, counting an inactive
prime and the three possible terms of a fourth-exponent factor. -/
theorem divisor_class_bound (I : NonzeroIdeal) (F : Finset (Ideal Integer))
    (hF : ∀ P ∈ F, P.IsPrime ∧ P ≠ ⊥ ∧ I.val ≤ P) :
    4 ^ F.card ≤ idealDivisorCount I ^ 2 := by
  classical
  let T := (Eis.prime_ideal_factorization I).1.toFinset
  have hT P : P ∈ T ↔ 0 < idealValuation P I := by
    simp [T, Function.support, Nat.pos_iff_ne_zero]
  have hFT : F ⊆ T := fun P hP =>
    (hT P).mpr ((prime_le_iff (hF P hP).1 (hF P hP).2.1 I).mp (hF P hP).2.2)
  have hprod : idealDivisorCount I = ∏ P ∈ T, (idealValuation P I + 1) := by
    unfold idealDivisorCount
    apply finprod_eq_prod_of_mulSupport_subset
    intro P hp
    apply (hT P).mpr
    by_contra! he
    exact hp (by simp [Nat.eq_zero_of_le_zero he])
  have hle : 2 ^ F.card ≤ idealDivisorCount I := by
    rw [hprod]
    calc
      2 ^ F.card = ∏ _P ∈ F, (2 : ℕ) := by simp
      _ ≤ ∏ P ∈ F, (idealValuation P I + 1) :=
        Finset.prod_le_prod fun P hP => by have := (hT P).mp (hFT hP); omega
      _ ≤ ∏ P ∈ T, (idealValuation P I + 1) :=
        Finset.prod_le_prod_of_subset_of_one_le hFT (fun _ _ _ => by omega)
  calc
    4 ^ F.card = (2 ^ F.card) ^ 2 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; rfl
    _ ≤ idealDivisorCount I ^ 2 := Nat.pow_le_pow_left hle _

open Classical in
/-- The two divisibility branches of a fourth-exponent factor are disjoint
even when the squarefree part and the cube part share primes. -/
theorem local_four_split (P : NonzeroIdeal) (hP : P.val.IsPrime)
    (u n b : Integer) (hu : u ∉ P.val) :
    ZLocalReflectionSpec.localFactor P 4 (Ideal.Quotient.mk P.val (u * n * b ^ 3)) =
      - (Real.sqrt (idealNorm P : ℝ) : ℂ)⁻¹ +
        (Real.sqrt (idealNorm P : ℝ) : ℂ) *
          ((if n ∈ P.val then 1 else 0) +
           (if n ∉ P.val ∧ b ∈ P.val then 1 else 0)) := by
  classical
  have he : u * n * b ^ 3 ∈ P.val ↔ n ∈ P.val ∨ b ∈ P.val := by
    rw [hP.mul_mem_iff_mem_or_mem, hP.mul_mem_iff_mem_or_mem]
    simp [hu, hP.pow_mem_iff_mem 3 (by decide)]
  have hsq : (Real.sqrt (idealNorm P : ℝ) : ℂ) ^ 2 = (idealNorm P : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_natCast]
  have hs : (Real.sqrt (idealNorm P : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (norm_pos P)).ne'
  simp only [ZLocalReflectionSpec.localFactor, ite_true,
    Ideal.Quotient.eq_zero_iff_mem, he, ← hsq]
  by_cases hn : n ∈ P.val <;> by_cases hb : b ∈ P.val <;>
    simp [hn, hb] <;> field_simp [hs]

private theorem embedded_norm_ne_zero {x : Integer} (hx : x ≠ 0) : ‖embedding x‖ ≠ 0 := by
  rw [norm_ne_zero_iff]
  exact fun H => hx (embedding_injective (H.trans (map_zero embedding).symm))

/-- The only fixed norm from changing to cusp frequency is that of lambda R. -/
theorem cusp_coefficient_weight (C : ℝ) (d : Integer → ℂ)
    (hd : ZTranslatesSpec.CoefficientBound C d)
    (u : Integerˣ) (l : ℕ) (n b : Integer)
    (hn : IsPrimary n) (hs : Squarefree n) (hb : IsPrimary b) (hb0 : b ≠ 0) :
    let h := (u : Integer) * ramifiedInteger ^ l * n * b ^ 3
    ‖d h‖ / Real.sqrt (normSquared (ZMellinSpec.cuspFrequency h)) ≤
      (‖lambda * embedding KubSpec.level‖ * C) *
        ((3 : ℝ) ^ (-(l : ℝ) / 3) / (‖embedding n‖ * ‖embedding b‖ ^ 2)) := by
  dsimp only
  have h3 : 0 < (3 : ℝ) := by norm_num
  have hram : ‖embedding ramifiedInteger‖ = Real.sqrt 3 := by
    rw [← Eis.ramified_prime.2.2.2.1]
    exact (Real.sqrt_sq (norm_nonneg _)).symm
  have hu : ‖embedding (u : Integer)‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg (embedding (u : Integer)))]
    exact (congrArg Real.sqrt (unit_norm u)).trans Real.sqrt_one
  have hh : ‖embedding ((u : Integer) * ramifiedInteger ^ l * n * b ^ 3)‖ =
      (3 : ℝ) ^ ((l : ℝ) / 2) * ‖embedding n‖ * ‖embedding b‖ ^ 3 := by
    rw [map_mul, map_mul, map_mul, map_pow, map_pow, _root_.norm_mul, _root_.norm_mul, _root_.norm_mul,
      _root_.norm_pow, _root_.norm_pow, hu, one_mul, hram, Real.sqrt_eq_rpow,
      ← Real.rpow_mul_natCast h3.le]
    congr 3
    ring
  let K := ‖lambda * embedding KubSpec.level‖
  have hn0 : ‖embedding n‖ ≠ 0 := embedded_norm_ne_zero hs.ne_zero
  have hbn : ‖embedding b‖ ≠ 0 := embedded_norm_ne_zero hb0
  have hr : (3 : ℝ) ^ ((l : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos h3 _).ne'
  simp only [normSquared, Real.sqrt_sq (norm_nonneg _), ZMellinSpec.cuspFrequency]
  rw [norm_div]
  rw [hh, div_div_eq_mul_div]
  change ‖d _‖ * K / _ ≤ _
  calc
    _ ≤ (C * (3 : ℝ) ^ ((l : ℝ) / 6) * ‖embedding b‖) * K /
          ((3 : ℝ) ^ ((l : ℝ) / 2) * ‖embedding n‖ * ‖embedding b‖ ^ 3) := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hd.2 u l n b hn hs hb) (norm_nonneg _)) (by positivity)
    _ = _ := by
      rw [show -(l : ℝ) / 3 = (l : ℝ) / 6 - (l : ℝ) / 2 by ring, Real.rpow_sub h3]
      change _ = (K * C) * _
      field_simp

open Classical in
/-- Each fourth-exponent branch is dominated by twice the original factor.
This allows the split of the already absolutely convergent reflected series. -/
theorem local_four_dominated (P : NonzeroIdeal) (hq : 2 ≤ idealNorm P)
    (x : Integer ⧸ P.val) :
    let r := (Real.sqrt (idealNorm P : ℝ) : ℂ)
    ‖-r⁻¹‖ ≤ ‖ZLocalReflectionSpec.localFactor P 4 x‖ ∧
      ‖if x = 0 then r else 0‖ ≤ 2 * ‖ZLocalReflectionSpec.localFactor P 4 x‖ := by
  have hq' : (2 : ℝ) ≤ idealNorm P := by exact_mod_cast hq
  have hr : 0 < Real.sqrt (idealNorm P : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hs : Real.sqrt (idealNorm P : ℝ) ^ 2 = idealNorm P := Real.sq_sqrt (by positivity)
  dsimp only
  by_cases hx : x = 0
  · rw [ite_eq_left hx]
    simp only [ZLocalReflectionSpec.localFactor, ite_true, hx, norm_neg, norm_inv,
      _root_.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    rw [show (-1 + (idealNorm P : ℂ)) = ((-1 + (idealNorm P : ℝ) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ -1 + (idealNorm P : ℝ))]
    constructor
    · exact le_mul_of_one_le_right (inv_nonneg.mpr hr.le) (by linarith)
    · rw [inv_mul_eq_div, ← mul_div_assoc]
      apply (le_div_iff₀ hr).mpr
      rw [← pow_two, hs]
      linarith
  · simp [ZLocalReflectionSpec.localFactor, hx]

/-- The scale and squared weight can be read directly from the factors before
and after the extraction of a prime. -/
theorem local_rescaling (a : LocalChoice) (q : ℝ) (hq : 0 < q) :
    let root := Real.sqrt q
    let numerator := match a with
      | .nonprincipal => 1
      | .zeroExponent | .constantFour => 1 / root
      | .extractN | .extractB => root
    let denominator := match a with
      | .extractN => root
      | .extractB => q
      | _ => 1
    let argumentFactor := match a with
      | .extractN => q
      | .extractB => q ^ 3
      | _ => 1
    a.weightSq q = (numerator / denominator) ^ 2 ∧
      a.scale q = q ^ 2 / argumentFactor := by
  have hs := Real.sq_sqrt hq.le
  have hr := (Real.sqrt_pos.mpr hq).ne'
  cases a <;> simp only [LocalChoice.weightSq, LocalChoice.scale, div_one, one_pow]
  · trivial
  · simp [hs]
  · simp [hs]
  · simp [hr]
    field_simp
  · rw [div_pow, hs]
    constructor <;> field_simp

open private finite_symbol_support from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSymbols

private theorem two_not_mem {moduli S} (D : ResidueData moduli S)
    (I : GoodIdeal S) (P : NonzeroIdeal) (hP : 0 < idealValuation P.val I.val) :
    (2 : Integer) ∉ P.val := by
  have hp := val_pos_prime P I.val hP
  exact fun h => I.property _ (D.valid.2.2.2 _ P.property hp (Or.inl h))
    ((prime_le_iff hp P.property I.val).mpr hP)

private theorem quadratic_local_on_residue (P : NonzeroIdeal) (x : Integer) :
    localSymbolPower 2 P 1 x = residueSymbol 2 P (Ideal.Quotient.mk P.val x) := by
  by_cases h : x ∈ P.val
  · rw [localSymbolPower, ite_eq_left h, Ideal.Quotient.eq_zero_iff_mem.mpr h]
    simp [residueSymbol, residueRoot]
  · simp [localSymbolPower, h]

theorem quadratic_mul {moduli S} (D : ResidueData moduli S) (I : GoodIdeal S)
    (x y : Integer) : quadraticSymbol I.val (x * y) =
      quadraticSymbol I.val x * quadraticSymbol I.val y := by
  unfold quadraticSymbol residueSymbolPower
  rw [← finprod_mul_distrib (finite_symbol_support 2 I.val 1 x)
    (finite_symbol_support 2 I.val 1 y)]
  apply finprod_congr
  intro P
  by_cases hp : 0 < idealValuation P.val I.val
  · obtain ⟨χ, hχ, _⟩ := Symbols.residue_symbol_order 2 P (Or.inl rfl)
      (val_pos_prime P I.val hp) (two_not_mem D I P hp)
    simp only [quadratic_local_on_residue, ← hχ, map_mul, mul_pow]
  · simp [Nat.eq_zero_of_not_pos hp]

private theorem quadratic_local_values (P : NonzeroIdeal) (hp : P.val.IsPrime)
    (h2 : (2 : Integer) ∉ P.val) (x : Integer) :
    let z := localSymbolPower 2 P 1 x
    z ^ 3 = z ∧ ‖z‖ ≤ 1 := by
  dsimp only
  rw [quadratic_local_on_residue]
  let a := Ideal.Quotient.mk P.val x
  change (residueSymbol 2 P a) ^ 3 = residueSymbol 2 P a ∧ ‖residueSymbol 2 P a‖ ≤ 1
  by_cases ha : a = 0
  · simp [ha, residueSymbol, residueRoot]
  have hr := ((Symbols.residue_root 2 P (Or.inl rfl) hp h2).2 a ha _).mpr rfl
  have hs : (residueSymbol 2 P a) ^ 2 = 1 := by
    rw [residueSymbol, ← map_pow, hr.1, map_one]
  have hn := congrArg (fun z : ℂ => ‖z‖) hs
  rw [_root_.norm_pow, norm_one] at hn
  refine ⟨?_, by nlinarith [norm_nonneg (residueSymbol 2 P a)]⟩
  rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ, hs, one_mul]

theorem quadratic_cube {moduli S} (D : ResidueData moduli S) (I : GoodIdeal S)
    (x : Integer) : quadraticSymbol I.val (x ^ 3) = quadraticSymbol I.val x := by
  unfold quadraticSymbol residueSymbolPower
  apply finprod_congr
  intro P
  by_cases hp : 0 < idealValuation P.val I.val
  · have hP := val_pos_prime P I.val hp
    have h2 := two_not_mem D I P hp
    obtain ⟨χ, hχ, _⟩ := Symbols.residue_symbol_order 2 P (Or.inl rfl) hP h2
    have he := (quadratic_local_values P hP h2 x).1
    simp only [quadratic_local_on_residue, ← hχ, map_pow] at he ⊢
    rw [he]
  · simp [Nat.eq_zero_of_not_pos hp]

theorem quadratic_norm_le_one {moduli S} (D : ResidueData moduli S) (I : GoodIdeal S)
    (x : Integer) : ‖quadraticSymbol I.val x‖ ≤ 1 := by
  classical
  unfold quadraticSymbol residueSymbolPower
  let f := fun P : NonzeroIdeal => localSymbolPower 2 P 1 x ^ idealValuation P.val I.val
  have hf := finite_symbol_support 2 I.val 1 x
  let F := hf.toFinset
  change ‖∏ᶠ P, f P‖ ≤ 1
  rw [finprod_eq_prod_of_mulSupport_toFinset_subset f hf (s := F) (by rfl)]
  rw [Complex.norm_prod]
  have h P (_ : P ∈ F) : ‖f P‖ ≤ 1 := by
    by_cases hp : 0 < idealValuation P.val I.val
    · rw [show f P = _ from rfl, _root_.norm_pow]
      exact pow_le_one₀ (norm_nonneg _)
        (quadratic_local_values P (val_pos_prime P I.val hp) (two_not_mem D I P hp) x).2
    · simp [f, Nat.eq_zero_of_not_pos hp]
  simpa only [Finset.prod_const_one] using Finset.prod_le_prod₀ (fun P _ => norm_nonneg (f P)) h

/-- Factoring the fixed extracted part into the row scalar preserves its
bound, including when the quadratic symbol vanishes. -/
theorem extract_quadratic {moduli S} (D : ResidueData moduli S) (I : GoodIdeal S)
    (fixed n b : Integer) :
    quadraticSymbol I.val (fixed * n * b ^ 3) =
      quadraticSymbol I.val fixed * quadraticSymbol I.val n * quadraticSymbol I.val b ∧
    ‖quadraticSymbol I.val fixed‖ ≤ 1 := by
  rw [quadratic_mul D I _ (b ^ 3), quadratic_mul D I fixed n, quadratic_cube D I]
  exact ⟨rfl, quadratic_norm_le_one D I fixed⟩

theorem local_non_four_bound (P : NonzeroIdeal) (hP : P.val.IsPrime)
    (h6 : (6 : Integer) ∉ P.val) (j : Fin 6) (hj : j ≠ 4) (x : Integer ⧸ P.val) :
    ‖ZLocalReflectionSpec.localFactor P j x‖ ≤
      if j = 0 then 1 / Real.sqrt (idealNorm P : ℝ) else 1 := by
  have h : ‖(localWeight P (j + 2) x)⁻¹‖ ≤ 1 := by
    by_cases hx : x = 0
    · simp [hx, localWeight]
    · have hr := ((Symbols.residue_root 6 P (Or.inr (Or.inr rfl)) hP h6).2 x hx _).mpr rfl
      have hnorm : ‖residueSymbol 6 P x‖ = 1 := by
        apply le_antisymm
        · have he : ‖residueSymbol 6 P x‖ ^ 6 = 1 := by
            rw [← _root_.norm_pow, residueSymbol, ← map_pow, hr.1, map_one, norm_one]
          by_contra! hn
          exact (ne_of_gt (one_lt_pow₀ hn (by decide))) he
        · have he : ‖residueSymbol 6 P x‖ ^ 6 = 1 := by
            rw [← _root_.norm_pow, residueSymbol, ← map_pow, hr.1, map_one, norm_one]
          by_contra! hn
          exact (ne_of_lt (pow_lt_one₀ (norm_nonneg _) hn (by decide))) he
      simp [localWeight, hx, hnorm]
  simp only [ZLocalReflectionSpec.localFactor, ite_eq_right hj, _root_.norm_mul]
  split
  · simpa [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), one_div] using
      mul_le_mul_of_nonneg_left h
        (norm_nonneg ((Real.sqrt (idealNorm P : ℝ) : ℂ)⁻¹))
  · simpa using h

/-- The argument retains its row dependence solely through the square of the
ratio of the moving norm to the centre of the dyadic band. -/
theorem band_argument (qFixed qM qH scale H₁ X : ℝ)
    (qF : 0 < qFixed) (qP : 0 < qM) (hscale : 0 < scale)
    (hH₁ : 0 < H₁) (hX : 0 < X) :
    qFixed * qH * X / (qM ^ 2 * scale) =
      qH / (((H₁ ^ 2 * scale / qFixed) / X) * (qM / H₁) ^ 2) := by
  field_simp

/-- Separate the part of a reflected row carried by m from the fixed
local factors carried by the active subset over tg. -/
theorem dual_coefficient_split {moduli S} {D : ResidueData moduli S} {h₀ L}
    (A : Row D h₀ L) (a : Split S A.k A.f) (s : AllowedSubset A)
    (d β : Integer → ℂ) :
    ∃ F₀ : Finset NonzeroIdeal,
      (∀ P ∈ F₀, P.val.IsPrime ∧ P.val ∉ S ∧ a.t.val * a.g.val ≤ P.val) ∧
      ZLocalReflectionSpec.activeProduct (activeIdeals s) =
        normalizedGenerator a.m.val.val * ZLocalReflectionSpec.activeProduct F₀ ∧
      ∀ h : Integer,
        dualCoefficient s d β h =
          (d h * angular (ZMellinSpec.cuspFrequency h) * β h *
            ∏ P ∈ F₀, ZLocalReflectionSpec.localFactor P
              ⟨(idealValuation P.val a.t + 4 * idealValuation P.val a.g) % 6,
                Nat.mod_lt _ (by decide)⟩ (Ideal.Quotient.mk P.val h)) *
                quadraticSymbol a.m.val.val h := by
  classical
  obtain ⟨F, F₀, _, hd, hU, h1, h₀', hprod, hQ⟩ := active_conditional A a s
  refine ⟨F₀, fun P hP => ⟨(h₀' P hP).1, (h₀' P hP).2.1, (h₀' P hP).2.2.1⟩, hprod,
    fun h => ?_⟩
  let localTerm (P : NonzeroIdeal) :=
    ZLocalReflectionSpec.localFactor P (exponent P (elementIdeal _ A.hw))
      (Ideal.Quotient.mk P.val h)
  have hf : (∏ P ∈ s.val, localTerm P.val) = ∏ P ∈ activeIdeals s, localTerm P := by
    exact (Finset.prod_map s.val
      (⟨Subtype.val, Subtype.val_injective⟩ : Moving A ↪ NonzeroIdeal) localTerm).symm
  have hf1 : ∏ P ∈ F, localTerm P = quadraticSymbol a.m.val.val h := by
    rw [← hQ h]
    exact Finset.prod_congr rfl fun P hP => by dsimp [localTerm]; rw [h1 P hP]
  have hf0 : ∏ P ∈ F₀, localTerm P =
      ∏ P ∈ F₀, ZLocalReflectionSpec.localFactor P
              ⟨(idealValuation P.val a.t + 4 * idealValuation P.val a.g) % 6,
                Nat.mod_lt _ (by decide)⟩ (Ideal.Quotient.mk P.val h) := by
    refine Finset.prod_congr rfl fun P hP => ?_
    have he : exponent P (elementIdeal _ A.hw) =
        ⟨(idealValuation P.val a.t + 4 * idealValuation P.val a.g) % 6,
          Nat.mod_lt _ (by decide)⟩ :=
      Fin.ext (h₀' P hP).2.2.2
    dsimp [localTerm]
    rw [he]
  unfold dualCoefficient
  change _ * (∏ P ∈ s.val, localTerm P.val) = _
  rw [hf, hU, Finset.prod_union hd, hf1, hf0]
  ac_rfl

private theorem norm_ideal_mul (I J : NonzeroIdeal) :
    (idealNorm (idealMul I J) : ℝ) = (idealNorm I : ℝ) * idealNorm J := by
  rw [norm_generator, norm_generator I, norm_generator J,
    Eis.normalized_generator_mul I J _ rfl, norm_mul]

private theorem norm_ideal_pow (I : NonzeroIdeal) (n : ℕ) :
    (idealNorm (idealPow I n) : ℝ) = (idealNorm I : ℝ) ^ n := by
  have h : normalizedGenerator (idealPow I n) = normalizedGenerator I ^ n := by
    induction n with
    | zero =>
      rw [pow_zero]
      symm
      apply (Eis.normalized_generator_spec _).2
      exact ⟨by simp [principal, idealPow, Ideal.one_eq_top], 0, 1, by simp [IsPrimary], by simp⟩
    | succ n ih =>
      rw [Eis.normalized_generator_mul (idealPow I n) I _ (pow_succ _ _), ih, pow_succ]
  rw [norm_generator, norm_generator I, h, norm_pow]

private theorem norm_monotone_of_valuations (I J : NonzeroIdeal)
    (h : ∀ P : Ideal Integer, idealValuation P I ≤ idealValuation P J) :
    idealNorm I ≤ idealNorm J := by
  have hd : I.val ∣ J.val := by
    rw [dvd_iff_normalizedFactors_le_normalizedFactors I.property J.property, Multiset.le_iff_count]
    intro P
    rw [← valuation_count, ← valuation_count]
    exact h P
  obtain ⟨K, hK⟩ := hd
  have hk0 : K ≠ 0 := fun hk => J.property (by simp [hK, hk])
  have he : J = idealMul I ⟨K, hk0⟩ := Subtype.ext hK
  have hn : 1 ≤ (idealNorm (⟨K, hk0⟩ : NonzeroIdeal) : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt (by exact_mod_cast (norm_pos ⟨K, hk0⟩)))
  exact_mod_cast (show (idealNorm I : ℝ) ≤ idealNorm J by
    rw [he, norm_ideal_mul]
    exact le_mul_of_one_le_right (by positivity) hn)

private theorem partial_norm_factorization (I : NonzeroIdeal) (F : Finset NonzeroIdeal)
    (hF : ∀ P ∈ F, P.val.IsPrime) :
    (∏ P ∈ F, (idealNorm P : ℝ) ^ idealValuation P.val I) ≤ idealNorm I := by
  classical
  let e : NonzeroIdeal ↪ Ideal Integer := ⟨Subtype.val, Subtype.val_injective⟩
  let F' := F.map e
  have hp (P : Ideal Integer) (h : P ∈ F') : Prime P := by
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_map.mp h
    exact Ideal.prime_of_isPrime Q.property (hF Q hQ)
  let K := fromPowers F' (fun P => idealValuation P I) (fun P h => (hp P h).ne_zero)
  let prodIdeal (U : Finset NonzeroIdeal) : NonzeroIdeal :=
    ⟨∏ P ∈ U, P.val ^ idealValuation P.val I,
      Finset.prod_ne_zero_iff.mpr (fun P _ => pow_ne_zero _ P.property)⟩
  have he : K = prodIdeal F := by
    apply Subtype.ext
    change (∏ P ∈ F', P ^ idealValuation P I) = _
    rw [Finset.prod_map]
    rfl
  have hprod (U : Finset NonzeroIdeal) :
      (idealNorm (prodIdeal U) : ℝ) = ∏ P ∈ U, (idealNorm P : ℝ) ^ idealValuation P.val I := by
    induction U using Finset.induction_on with
    | empty =>
      have hh : prodIdeal ∅ = idealPow I 0 := by
        apply Subtype.ext
        simp [prodIdeal, idealPow]
      rw [hh, norm_ideal_pow, pow_zero, Finset.prod_empty]
    | insert P U hP ih =>
      have hh : prodIdeal (insert P U) =
          idealMul (idealPow P (idealValuation P.val I)) (prodIdeal U) := by
        apply Subtype.ext
        exact Finset.prod_insert hP
      rw [hh, norm_ideal_mul, norm_ideal_pow, ih, Finset.prod_insert hP]
  rw [← hprod, ← he]
  exact_mod_cast norm_monotone_of_valuations K I (fun P => by
    change idealValuation P (fromPowers F' _ _) ≤ _
    rw [valuation_fromPowers F' _ hp]
    split <;> omega)

/-- The finite product of all local costs is paid by the norms of the fixed
ideals t and g, uniformly in the moving row. -/
theorem scale_budget (F : Finset NonzeroIdeal) (t g : NonzeroIdeal)
    (a : NonzeroIdeal → LocalChoice)
    (h : ∀ P ∈ F, P.val.IsPrime ∧
      1 ≤ idealNorm P ∧
      idealValuation P.val t + idealValuation P.val g ≠ 0 ∧
      (a P).allowed (⟨(idealValuation P.val t + 4 * idealValuation P.val g) % 6,
        Nat.mod_lt _ (by decide)⟩ : Fin 6)) :
    (∏ P ∈ F, (a P).weightSq (idealNorm P)) *
      (∏ P ∈ F, (a P).scale (idealNorm P)) ≤ (idealNorm t : ℝ) ^ 2 * idealNorm g := by
  refine (scale_conditional F t g a h).2.trans ?_
  calc
    _ = ∏ P ∈ F, (idealNorm P : ℝ) ^ idealValuation P.val (idealMul (idealPow t 2) g) := by
      apply Finset.prod_congr rfl
      intro P _
      rw [valuation_add P.val (idealPow t 2) g (idealMul (idealPow t 2) g) rfl,
        valuation_power P.val t (idealPow t 2) 2 rfl]
    _ ≤ (idealNorm (idealMul (idealPow t 2) g) : ℝ) :=
      partial_norm_factorization _ _ (fun P hP => (h P hP).1)
    _ = _ := by rw [norm_ideal_mul, norm_ideal_pow]

/-- Reindex a branch on which each old index has a reconstructible new index.
Zero extension keeps the new coefficient defined uniformly on the full
index type even when some tuples do not satisfy the branch conditions. -/
theorem reindex_branch {ι κ : Type*} (P : Set ι) (f : ι → ℂ)
    (hf : Summable f) (hz : ∀ x ∉ P, f x = 0)
    (reindex : P → κ) (reconstruct : κ → ι)
    (hinv : ∀ x : P, reconstruct (reindex x) = x.val) :
    let g := Function.extend reindex (fun x : P => f x.val) 0
    Summable g ∧ (∑' x, f x) = ∑' z, g z := by
  have hi : Function.Injective reindex := fun x y h =>
    Subtype.ext ((hinv x).symm.trans ((congrArg reconstruct h).trans (hinv y)))
  dsimp only
  refine ⟨(summable_extend_zero hi).mpr (hf.subtype P), ?_⟩
  rw [tsum_extend_zero hi]
  symm
  apply tsum_subtype_eq_of_support_subset
  exact fun x hx => by_contra fun hpx => hx (hz x hpx)

/-- A fixed factor can be pulled through zero extension of the coefficient.
On the branch the factor is evaluated on the actual reconstructed index. -/
theorem extend_branch_mul {ι κ : Type*} (reindex : ι → κ)
    (hi : Function.Injective reindex) (c : ι → ℂ) (w : κ → ℂ) (z : κ) :
    Function.extend reindex (fun x => c x * w (reindex x)) 0 z =
      Function.extend reindex c 0 z * w z := by
  by_cases hz : z ∈ Set.range reindex
  · obtain ⟨x, rfl⟩ := hz
    rw [hi.extend_apply, hi.extend_apply]
  · simp only [Function.extend_apply' _ _ z hz, Pi.zero_apply, zero_mul]

open private coprime_three_of_primary from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Recip

/-- Removing a factor from a primary index uses the primary generators of
both ideals, so it introduces no undetermined unit. -/
theorem extract_primary_factor (x : Integer) (hx : x ≠ 0) (hprimary : IsPrimary x)
    (A : NonzeroIdeal) (hA : principal x ≤ A.val) :
    ∃ B : NonzeroIdeal, IsPrimary (normalizedGenerator B) ∧
      x = normalizedGenerator A * normalizedGenerator B ∧
      ∀ P : Ideal Integer, idealValuation P (elementIdeal x hx) =
        idealValuation P A + idealValuation P B := by
  let I := elementIdeal x hx
  have hc := coprime_three_of_primary (I := I) rfl hprimary
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr hA
  have hJ0 : J ≠ 0 := by
    intro h0
    apply I.property
    change principal x = ⊥
    simpa [h0] using hJ
  let B : NonzeroIdeal := ⟨J, hJ0⟩
  have hBJ : I.val ≤ B.val := by change principal x ≤ J; rw [hJ]; exact Ideal.mul_le_right
  have hBc : B.val ⊔ principal 3 = ⊤ := top_le_iff.mp
    (hc ▸ sup_le_sup hBJ (le_refl (principal 3)))
  have hI : x = normalizedGenerator I :=
    (Eis.primary_generator I hc).unique ⟨rfl, hprimary⟩
      ⟨generator_ideal I, Eis.normalized_generator_primary I hc⟩
  exact ⟨B, Eis.normalized_generator_primary B hBc,
    hI.trans (Eis.normalized_generator_mul A B I hJ),
    fun P => valuation_add P A B I hJ⟩

theorem squarefree_index_valuations (n : Integer) (hn : Squarefree n) :
    CoeffSpec.Squarefree (elementIdeal n hn.ne_zero) := by
  have h : Squarefree (principal n) := Ideal.squarefree_span_singleton.mpr hn
  have hnodup : (normalizedFactors (principal n)).Nodup :=
    (squarefree_iff_nodup_normalizedFactors (principal_nonzero n |>.mpr hn.ne_zero)).mp h
  classical
  intro P
  rw [valuation_count]
  exact Multiset.nodup_iff_count_le_one.mp hnodup P

open Classical in
/-- Extract a prescribed set of squarefree divisors and the full S-part of
a primary squarefree index. The remaining ideal is good. -/
theorem extract_n {moduli S} (D : ResidueData moduli S)
    (n : Integer) (hn : IsPrimary n) (hs : Squarefree n)
    (F : Finset (Ideal Integer)) :
    ∃ (E : NonzeroIdeal) (N : SquarefreeGoodIdeal S),
      n = normalizedGenerator E * normalizedGenerator N.val.val ∧
      (∀ P : Ideal Integer, idealValuation P E =
        if P ∈ F ∨ P ∈ S then idealValuation P (elementIdeal n hs.ne_zero) else 0) := by
  classical
  let I := elementIdeal n hs.ne_zero
  let U := (normalizedFactors I.val).toFinset
  let T := U.filter (fun P => P ∈ F ∨ P ∈ S)
  have hTp (P : Ideal Integer) (hP : P ∈ T) : Prime P :=
    prime_of_normalized_factor P (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hP).1)
  let E := fromPowers T (fun P => idealValuation P I) (fun P hP => (hTp P hP).ne_zero)
  have he (P : Ideal Integer) :
      idealValuation P E = if P ∈ F ∨ P ∈ S then idealValuation P I else 0 := by
    change idealValuation P (fromPowers T _ _) = _
    rw [valuation_fromPowers T _ hTp]
    by_cases hP : P ∈ U
    · simp [T, hP]
    · have hz : idealValuation P I = 0 := by
        rw [valuation_count]
        exact Multiset.count_eq_zero_of_notMem fun hh => hP (Multiset.mem_toFinset.mpr hh)
      simp [hz]
  have heI : principal n ≤ E.val := by
    change I.val ≤ E.val
    rw [← Ideal.dvd_iff_le,
      dvd_iff_normalizedFactors_le_normalizedFactors E.property I.property,
      Multiset.le_iff_count]
    intro P
    rw [← valuation_count, ← valuation_count, he]
    split <;> omega
  obtain ⟨N, _, hEq, hv⟩ := extract_primary_factor n hs.ne_zero hn E heI
  have hg : IsGood S N.val := by
    intro P hPS hPN
    have hprime := D.valid.2.2.1 P hPS
    have hPos := (prime_le_iff hprime.2 hprime.1 N).mp hPN
    have h := hv P
    change idealValuation P I = idealValuation P E + idealValuation P N at h
    rw [he, ite_eq_left (Or.inr hPS)] at h
    omega
  have hsq : CoeffSpec.Squarefree N := by
    intro P
    have h := hv P
    have hh := squarefree_index_valuations n hs P
    change idealValuation P I ≤ 1 at hh
    change idealValuation P I = idealValuation P E + idealValuation P N at h
    change idealValuation P N ≤ 1
    omega
  exact ⟨E, ⟨⟨N, hg⟩, hsq⟩, hEq, he⟩

/-- From the starting scale of the band, account for the fixed frequency
factor and the norm of the S-part removed from the squarefree variable. -/
theorem band_scale_budget (F : Finset NonzeroIdeal) (t g : NonzeroIdeal)
    (a : NonzeroIdeal → LocalChoice)
    (h : ∀ P ∈ F, P.val.IsPrime ∧
      1 ≤ idealNorm P ∧
      idealValuation P.val t + idealValuation P.val g ≠ 0 ∧
      (a P).allowed (⟨(idealValuation P.val t + 4 * idealValuation P.val g) % 6,
        Nat.mod_lt _ (by decide)⟩ : Fin 6))
    (H₀ H₁ X κ qS : ℝ) (hH₁ : 0 < H₁) (hH : H₁ ≤ H₀)
    (hX : 0 < X) (hκ : 0 < κ) (hqS : 1 ≤ qS) :
    let a₀ := Real.sqrt ((∏ P ∈ F, (a P).weightSq (idealNorm P)) / qS)
    let Y := κ * (H₁ ^ 2 / X) * (∏ P ∈ F, (a P).scale (idealNorm P)) / qS
    0 ≤ a₀ ∧ a₀ ≤ 1 ∧ 0 < Y ∧
      a₀ ^ 2 * Y ≤ κ * (H₀ ^ 2 / X) * (idealNorm t : ℝ) ^ 2 * idealNorm g := by
  let W := ∏ P ∈ F, (a P).weightSq (idealNorm P)
  let T := ∏ P ∈ F, (a P).scale (idealNorm P)
  have hW : 0 ≤ W := Finset.prod_nonneg (fun P _ => by cases a P <;>
    simp [LocalChoice.weightSq])
  have hT : 0 < T := by
    apply Finset.prod_pos
    intro P _
    have hpos := norm_pos P
    cases a P <;> dsimp only [LocalChoice.scale] <;> positivity
  have hq : 0 < qS := by linarith
  have hw : W ≤ 1 := (scale_conditional F t g a h).1
  have ht : W * T ≤ (idealNorm t : ℝ) ^ 2 * idealNorm g := scale_budget F t g a h
  have hband : H₁ ^ 2 / X ≤ H₀ ^ 2 / X :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ hH₁.le hH _) hX.le
  have ha : W / qS ≤ W := (div_le_self hW hqS)
  have hy : κ * (H₁ ^ 2 / X) * T / qS ≤ κ * (H₁ ^ 2 / X) * T :=
    div_le_self (by positivity) hqS
  change 0 ≤ Real.sqrt (W / qS) ∧ Real.sqrt (W / qS) ≤ 1 ∧
    0 < κ * (H₁ ^ 2 / X) * T / qS ∧ _ ≤ _
  refine ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr (ha.trans hw), by positivity, ?_⟩
  rw [Real.sq_sqrt (by positivity : 0 ≤ W / qS)]
  calc
    _ ≤ W * (κ * (H₁ ^ 2 / X) * T) := mul_le_mul ha hy (by positivity) hW
    _ = κ * (H₁ ^ 2 / X) * (W * T) := by ring
    _ ≤ κ * (H₀ ^ 2 / X) * ((idealNorm t : ℝ) ^ 2 * idealNorm g) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hband hκ.le) ht
        (mul_nonneg hW hT.le) (by positivity)
    _ = _ := by ring

open Classical in
/-- Extract exactly one copy of each prescribed prime from the cube part.
The source case condition on n is used by the branch indicator, so the
remaining cube part has no coprimality requirement. -/
theorem extract_b (b : Integer) (hb : IsPrimary b) (hb0 : b ≠ 0)
    (F : Finset (Ideal Integer)) (hF : ∀ P ∈ F, P.IsPrime ∧ P ≠ ⊥ ∧ b ∈ P) :
    ∃ (E B : NonzeroIdeal),
      b = normalizedGenerator E * normalizedGenerator B ∧
      IsPrimary (normalizedGenerator B) ∧
      (∀ P : Ideal Integer, idealValuation P E = if P ∈ F then 1 else 0) := by
  classical
  let I := elementIdeal b hb0
  have hp P (hP : P ∈ F) : Prime P := Ideal.prime_of_isPrime (hF P hP).2.1 (hF P hP).1
  let E := fromPowers F (fun _ => 1) (fun P hP => (hp P hP).ne_zero)
  have hval := valuation_fromPowers F (fun _ => 1) hp
  have hdiv : principal b ≤ E.val := by
    change I.val ≤ E.val
    rw [← Ideal.dvd_iff_le,
      dvd_iff_normalizedFactors_le_normalizedFactors E.property I.property,
      Multiset.le_iff_count]
    intro P
    rw [← valuation_count, ← valuation_count, hval]
    split
    · rename_i hP
      have ⟨hprime, hne, hmem⟩ := hF P hP
      exact (prime_le_iff hprime hne I).mp ((Ideal.span_singleton_le_iff_mem P).mpr hmem)
    · exact Nat.zero_le _
  obtain ⟨B, hBp, hEq, _⟩ := extract_primary_factor b hb0 hb E hdiv
  exact ⟨E, B, hEq, hBp, hval⟩

/-- Expand finitely many local factors inside an absolutely convergent series.
The comparison constants are used only for summability. -/
theorem expand_local_series {ι κ : Type*} [Fintype κ] [DecidableEq κ] {d : ℕ}
    (f : ι → ℂ) (B : κ → ι → ℂ) (piece : κ → Fin d → ι → ℂ)
    (hexpand : ∀ p h, B p h = ∑ j, piece p j h)
    (hbound : ∀ p j h, ‖piece p j h‖ ≤ 2 * ‖B p h‖)
    (hs : Summable (fun h => f h * ∏ p, B p h)) :
    let term := fun (j : κ → Fin d) h => f h * ∏ p, piece p (j p) h
    (∀ j, Summable (term j)) ∧
      (∑' h, f h * ∏ p, B p h) = ∑ j : κ → Fin d, ∑' h, term j h := by
  classical
  dsimp only
  let term (j : κ → Fin d) (h : ι) := f h * ∏ p, piece p (j p) h
  have hj (j : κ → Fin d) : Summable (term j) := by
    apply (hs.norm.mul_left ((2 : ℝ) ^ Fintype.card κ)).of_norm_bounded
    intro h
    have hb : (∏ p, ‖piece p (j p) h‖) ≤
        (2 : ℝ) ^ Fintype.card κ * ∏ p, ‖B p h‖ := by
      have hc : (∏ _p : κ, (2 : ℝ)) = (2 : ℝ) ^ Fintype.card κ := by simp
      rw [← hc, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀ (fun p _ => norm_nonneg _) (fun p _ => hbound p (j p) h)
    change ‖term j h‖ ≤ _ * ‖f h * ∏ p, B p h‖
    simp only [term, _root_.norm_mul, Complex.norm_prod]
    calc
      _ ≤ ‖f h‖ * ((2 : ℝ) ^ Fintype.card κ * ∏ p, ‖B p h‖) :=
        mul_le_mul_of_nonneg_left hb (norm_nonneg _)
      _ = _ := by ring
  refine ⟨hj, ?_⟩
  calc
    (∑' h, f h * ∏ p, B p h) = ∑' h, ∑ j : κ → Fin d, term j h := by
      apply tsum_congr
      intro h
      simp only [hexpand, Fintype.prod_sum, Finset.mul_sum, term]
    _ = ∑ j : κ → Fin d, ∑' h, term j h :=
      Summable.tsum_finsetSum (fun j _ => hj j)


open ZLocalReflectionSpec (activeProduct localFactor fixedModulus fixedAdditiveFactor denominator)
open ZMellinSpec (cuspFrequency infinityFrequency)
open ZTranslatesSpec (NonzeroIndex CoefficientBound)
open private norm_phase from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSymbols

private def primeProduct (F : Finset NonzeroIdeal) : NonzeroIdeal :=
  ⟨∏ P ∈ F, P.val, Finset.prod_ne_zero_iff.mpr fun P _ => P.property⟩

private theorem primeProduct_norm (F : Finset NonzeroIdeal) :
    (idealNorm (primeProduct F) : ℝ) = ∏ P ∈ F, (idealNorm P : ℝ) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    rw [norm_generator, show normalizedGenerator (primeProduct ∅) =
      activeProduct ∅ from generator_prod ∅]
    simp [activeProduct, normSquared]
  | insert P F hP ih =>
    have he : primeProduct (insert P F) = idealMul P (primeProduct F) :=
      Subtype.ext (Finset.prod_insert hP)
    rw [he, norm_ideal_mul, ih, Finset.prod_insert hP]

private theorem primeProduct_val (F : Finset NonzeroIdeal) (pF : ∀ P ∈ F, P.val.IsPrime)
    (P : Ideal Integer) :
    idealValuation P (primeProduct F) =
      if P ∈ F.map ⟨Subtype.val, Subtype.val_injective⟩ then 1 else 0 := by
  classical
  let e : NonzeroIdeal ↪ Ideal Integer := ⟨Subtype.val, Subtype.val_injective⟩
  have hp (Q : Ideal Integer) (hQ : Q ∈ F.map e) : Prime Q := by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hQ
    exact Ideal.prime_of_isPrime q.property (pF q hq)
  have he : primeProduct F = fromPowers (F.map e) (fun _ => 1) (fun Q hQ => (hp Q hQ).ne_zero) := by
    apply Subtype.ext
    simp [primeProduct, fromPowers, Finset.prod_map, e]
  rw [he, valuation_fromPowers _ _ hp]

private theorem sqrt_norm_generator (I : NonzeroIdeal) :
    Real.sqrt (idealNorm I : ℝ) = ‖embedding (normalizedGenerator I)‖ := by
  rw [norm_generator, normSquared, Real.sqrt_sq (norm_nonneg _)]

private structure SupportedShape (h : NonzeroIndex) where
  u : Integerˣ
  l : ℕ
  n : Integer
  b : Integer
  hn : IsPrimary n
  hsq : Squarefree n
  hb : IsPrimary b
  hb0 : b ≠ 0
  eq_index : h.val = (u : Integer) * ramifiedInteger ^ l * n * b ^ 3

private abbrev SupportedFrequency := {h : NonzeroIndex // ZRecursionSpec.IsSupportedIndex h.val}

private def chooseShape (h : SupportedFrequency) : SupportedShape h.val :=
  Classical.choice (by
    obtain ⟨u, l, n, b, hn, hsq, hb, he⟩ := h.property
    refine ⟨⟨u, l, n, b, hn, hsq, hb, ?_, he⟩⟩
    intro hb0
    exact h.val.property (by simp [he, hb0]))

private theorem extract_shape {moduli S} (D : ResidueData moduli S) (h : NonzeroIndex)
    (s : SupportedShape h) (FN FB FS : Finset NonzeroIdeal)
    (hn : ∀ P ∈ FN, P.val.IsPrime ∧ s.n ∈ P.val)
    (hb : ∀ P ∈ FB, P.val.IsPrime ∧ s.b ∈ P.val)
    (hS : ∀ P : NonzeroIdeal, P ∈ FS ↔ P.val.IsPrime ∧ P.val ∈ S ∧ s.n ∈ P.val) :
    ∃ z : DualIndex S, z.unit = s.u ∧ z.ramification = s.l ∧
      s.n = normalizedGenerator (primeProduct (FN ∪ FS)) * normalizedGenerator z.n.val.val ∧
      s.b = normalizedGenerator (primeProduct FB) * normalizedGenerator z.b := by
  classical
  let e : NonzeroIdeal ↪ Ideal Integer := ⟨Subtype.val, Subtype.val_injective⟩
  have hp (P : NonzeroIdeal) (hP : P ∈ FN ∪ FS) : P.val.IsPrime := by
    rcases Finset.mem_union.mp hP with hP | hP
    · exact (hn P hP).1
    · exact ((hS P).mp hP).1
  obtain ⟨E, N, hNE, hEval⟩ := extract_n D s.n s.hn s.hsq (FN.map e)
  obtain ⟨G, B, hBG, hBp, hGval⟩ := extract_b s.b s.hb s.hb0 (FB.map e) (by
    intro P hP
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_map.mp hP
    exact ⟨(hb Q hQ).1, Q.property, (hb Q hQ).2⟩)
  have he : E = primeProduct (FN ∪ FS) := by
    apply Subtype.ext
    apply valuation_ext
    intro P
    rw [hEval, primeProduct_val _ hp]
    let I := elementIdeal s.n s.hsq.ne_zero
    change (if P ∈ FN.map e ∨ P ∈ S then idealValuation P I else 0) =
      (if P ∈ (FN ∪ FS).map e then 1 else 0)
    by_cases hP : P ∈ (FN ∪ FS).map e
    · obtain ⟨Q, hQ, rfl⟩ := Finset.mem_map.mp hP
      have hPr := hp Q hQ
      have hmem : s.n ∈ Q.val := by
        rcases Finset.mem_union.mp hQ with hQ | hQ
        · exact (hn Q hQ).2
        · exact ((hS Q).mp hQ).2.2
      have hv : idealValuation Q.val I = 1 :=
        le_antisymm (squarefree_index_valuations s.n s.hsq Q.val)
          ((prime_le_iff hPr Q.property I).mp ((Ideal.span_singleton_le_iff_mem Q.val).mpr hmem))
      have hc : Q.val ∈ FN.map e ∨ Q.val ∈ S := by
        rcases Finset.mem_union.mp hQ with hQ | hQ
        · exact Or.inl (Finset.mem_map_of_mem e hQ)
        · exact Or.inr ((hS Q).mp hQ).2.1
      change (if e Q ∈ FN.map e ∨ e Q ∈ S then idealValuation (e Q) I else 0) =
        (if e Q ∈ (FN ∪ FS).map e then 1 else 0)
      change e Q ∈ FN.map e ∨ e Q ∈ S at hc
      change idealValuation (e Q) I = 1 at hv
      rw [ite_eq_left hc, ite_eq_left hP, hv]
    · rw [if_neg hP]
      split
      · rename_i hc
        rcases hc with ha | ha
        · exact False.elim (hP (Finset.map_subset_map.mpr Finset.subset_union_left ha))
        have hPr := D.valid.2.2.1 P ha
        have hz : ¬ 0 < idealValuation P I := by
          intro hv
          let Q : NonzeroIdeal := ⟨P, hPr.1⟩
          have hmem : s.n ∈ P :=
            (Ideal.span_singleton_le_iff_mem P).mp ((prime_le_iff hPr.2 hPr.1 I).mpr hv)
          have hQ : Q ∈ FS := (hS Q).mpr ⟨hPr.2, ha, hmem⟩
          exact hP (Finset.mem_map_of_mem e (Finset.mem_union_right _ hQ))
        omega
      · rfl
  have hg : G = primeProduct FB := by
    apply Subtype.ext
    apply valuation_ext
    intro P
    rw [hGval, primeProduct_val FB (fun Q hQ => (hb Q hQ).1)]
  exact ⟨⟨s.u, s.l, N, B, hBp⟩, rfl, rfl, he ▸ hNE, hg ▸ hBG⟩


private def cuspPeriodNorm : ℝ := ‖lambda * embedding KubSpec.level‖

private def fixedArgumentFactor (h₀ cF : Integer) : ℝ :=
  ((2 * Real.pi) ^ 4 * normSquared (infinityFrequency h₀)) /
    (cuspPeriodNorm ^ 2 * normSquared (embedding cF) ^ 2)

private theorem fixedArgumentFactor_pos (h₀ cF : Integer) (hh : h₀ ≠ 0) (hc : cF ≠ 0) :
    0 < fixedArgumentFactor h₀ cF := by
  have hr : ramifiedInteger ≠ 0 := by
    intro hz
    have h := Eis.ramified_prime.2.2.2.1
    simp [hz, normSquared] at h
  have hLambda : lambda ≠ 0 := by
    rw [← Eis.ramified_prime.2.1]
    exact norm_ne_zero_iff.mp (embedded_norm_ne_zero hr)
  have hR : embedding KubSpec.level ≠ 0 := norm_ne_zero_iff.mp
    (embedded_norm_ne_zero (pow_ne_zero 4 hr))
  have hh' := norm_pos_iff.mpr (div_ne_zero (norm_ne_zero_iff.mp (embedded_norm_ne_zero hh)) hLambda)
  have hc' := norm_pos_iff.mpr (norm_ne_zero_iff.mp (embedded_norm_ne_zero hc))
  have hperiod := norm_pos_iff.mpr (mul_ne_zero hLambda hR)
  have hp := Real.pi_pos
  unfold fixedArgumentFactor cuspPeriodNorm normSquared infinityFrequency
  positivity

private def nExtraction (a : NonzeroIdeal → LocalChoice) (F : Finset NonzeroIdeal) :
    Finset NonzeroIdeal := F.filter fun P => a P = .extractN

private def bExtraction (a : NonzeroIdeal → LocalChoice) (F : Finset NonzeroIdeal) :
    Finset NonzeroIdeal := F.filter fun P => a P = .extractB

private def preExtractionWeight (q : ℝ) : LocalChoice → ℝ
  | .nonprincipal => 1
  | .zeroExponent | .constantFour => 1 / Real.sqrt q
  | .extractN | .extractB => Real.sqrt q

private def branchWeight (F FS : Finset NonzeroIdeal) (a : NonzeroIdeal → LocalChoice) : ℝ :=
  Real.sqrt ((∏ P ∈ F, (a P).weightSq (idealNorm P)) / idealNorm (primeProduct FS))

private def branchScale (F FS : Finset NonzeroIdeal) (a : NonzeroIdeal → LocalChoice)
    (κ H₁ : ℝ) : ℝ :=
  κ * H₁ ^ 2 * (∏ P ∈ F, (a P).scale (idealNorm P)) / idealNorm (primeProduct FS)

private theorem branch_weight_exact (F FS : Finset NonzeroIdeal) (a : NonzeroIdeal → LocalChoice)
    (hdis : Disjoint (nExtraction a F) FS) :
    (∏ P ∈ F, preExtractionWeight (idealNorm P) (a P)) /
        (Real.sqrt (idealNorm (primeProduct (nExtraction a F ∪ FS)) : ℝ) *
          idealNorm (primeProduct (bExtraction a F))) = branchWeight F FS a := by
  classical
  rw [primeProduct_norm, Finset.prod_union hdis, Real.sqrt_mul (by positivity),
    primeProduct_norm, Real.sqrt_prod _ (fun _ _ => by positivity)]
  let wN (P : NonzeroIdeal) := if a P = .extractN then Real.sqrt (idealNorm P : ℝ) else 1
  let wB (P : NonzeroIdeal) := if a P = .extractB then (idealNorm P : ℝ) else 1
  have hN : (∏ P ∈ nExtraction a F, Real.sqrt (idealNorm P : ℝ)) = ∏ P ∈ F, wN P :=
    Finset.prod_filter ..
  have hB : (∏ P ∈ bExtraction a F, (idealNorm P : ℝ)) = ∏ P ∈ F, wB P :=
    Finset.prod_filter ..
  rw [hN, hB]
  have hp (P : NonzeroIdeal) :
      0 ≤ preExtractionWeight (idealNorm P) (a P) / (wN P * wB P) := by
    have hq := norm_pos P
    cases a P <;> simp [preExtractionWeight, wN, wB] <;> positivity
  have he (P : NonzeroIdeal) :
      (preExtractionWeight (idealNorm P) (a P) / (wN P * wB P)) ^ 2 =
        (a P).weightSq (idealNorm P) := by
    have hq := norm_pos P
    have h := (local_rescaling (a P) (idealNorm P) hq).1
    cases ha : a P <;> simpa [ha, preExtractionWeight, wN, wB] using h.symm
  have hR : (∏ P ∈ F, preExtractionWeight (idealNorm P) (a P) / (wN P * wB P)) =
      Real.sqrt (∏ P ∈ F, (a P).weightSq (idealNorm P)) := by
    rw [Real.sqrt_prod _ (fun _ _ => by rw [← he]; positivity)]
    apply Finset.prod_congr rfl
    intro P _
    rw [← he P, Real.sqrt_sq (hp P)]
  unfold branchWeight
  rw [Real.sqrt_div (Finset.prod_nonneg fun P _ => by rw [← he P]; positivity), ← hR,
    Finset.prod_div_distrib, Finset.prod_mul_distrib]
  rw [div_div, mul_right_comm, primeProduct_norm FS]

private theorem branch_scale_exact (F FS : Finset NonzeroIdeal) (a : NonzeroIdeal → LocalChoice)
    (hdis : Disjoint (nExtraction a F) FS) (κ H₁ : ℝ) :
    branchScale F FS a κ H₁ =
      κ * H₁ ^ 2 * normSquared (embedding (activeProduct F)) ^ 2 /
        ((idealNorm (primeProduct (nExtraction a F ∪ FS)) : ℝ) *
          (idealNorm (primeProduct (bExtraction a F)) : ℝ) ^ 3) := by
  classical
  let v (P : NonzeroIdeal) := if a P = .extractN then (idealNorm P : ℝ) else 1
  let w (P : NonzeroIdeal) := if a P = .extractB then (idealNorm P : ℝ) else 1
  have hv : (∏ P ∈ nExtraction a F, (idealNorm P : ℝ)) = ∏ P ∈ F, v P :=
    Finset.prod_filter ..
  have hw : (∏ P ∈ bExtraction a F, (idealNorm P : ℝ)) = ∏ P ∈ F, w P :=
    Finset.prod_filter ..
  have he (P : NonzeroIdeal) :
      (a P).scale (idealNorm P) = (idealNorm P : ℝ) ^ 2 / (v P * w P ^ 3) := by
    have h := (local_rescaling (a P) (idealNorm P) (norm_pos P)).2
    cases ha : a P <;> simpa [ha, v, w] using h
  have hgen : normSquared (embedding (activeProduct F)) = ∏ P ∈ F, (idealNorm P : ℝ) := by
    rw [← generator_prod, ← norm_generator]
    exact primeProduct_norm F
  unfold branchScale
  rw [primeProduct_norm (nExtraction a F ∪ FS), Finset.prod_union hdis, primeProduct_norm (bExtraction a F),
    hv, hw, hgen, Finset.prod_congr rfl (fun P _ => he P), Finset.prod_div_distrib,
    Finset.prod_mul_distrib, ← Finset.prod_pow, ← Finset.prod_pow]
  simp only [mul_div_assoc, div_div]
  rw [mul_right_comm (∏ P ∈ F, v P), primeProduct_norm FS]

private def reconstructed {S} (E B : NonzeroIdeal) (z : DualIndex S) : Integer :=
  (z.unit : Integer) * ramifiedInteger ^ z.ramification *
    (normalizedGenerator E * normalizedGenerator z.n.val.val) *
      (normalizedGenerator B * normalizedGenerator z.b) ^ 3

private theorem reconstructed_argument {S} (h₀ cF : Integer) (hh : h₀ ≠ 0) (hc : cF ≠ 0)
    (m : NonzeroIdeal) (F FS : Finset NonzeroIdeal) (a : NonzeroIdeal → LocalChoice)
    (hdis : Disjoint (nExtraction a F) FS) (H₁ X : ℝ) (hH₁ : 0 < H₁) (hX : 0 < X)
    (z : DualIndex S) :
    testArgument h₀ (cF * (normalizedGenerator m * activeProduct F))
      (reconstructed (primeProduct (nExtraction a F ∪ FS)) (primeProduct (bExtraction a F)) z) X =
      dualNorm z /
        ((branchScale F FS a (fixedArgumentFactor h₀ cF)⁻¹ H₁ / X) * ((idealNorm m : ℝ) / H₁) ^ 2) := by
  have hq := fixedArgumentFactor_pos h₀ cF hh hc
  have hm := norm_pos m
  have he := norm_pos (primeProduct (nExtraction a F ∪ FS))
  have hb := norm_pos (primeProduct (bExtraction a F))
  have hr : 0 < normSquared (embedding (activeProduct F)) := by
    rw [← generator_prod, ← norm_generator]
    exact norm_pos (primeProduct F)
  rw [branch_scale_exact _ _ _ hdis]
  have hn : normSquared (cuspFrequency (reconstructed
      (primeProduct (nExtraction a F ∪ FS)) (primeProduct (bExtraction a F)) z)) =
    dualNorm z *
      ((idealNorm (primeProduct (nExtraction a F ∪ FS)) : ℝ) *
        (idealNorm (primeProduct (bExtraction a F)) : ℝ) ^ 3) / cuspPeriodNorm ^ 2 := by
    change (‖embedding (reconstructed _ _ z) / (lambda * embedding KubSpec.level)‖ ^ 2) = _
    rw [norm_div, div_pow]
    change normSquared (embedding (reconstructed _ _ z)) / _ = _
    unfold reconstructed dualNorm
    simp only [norm_mul, norm_pow, unit_norm, one_mul, Eis.ramified_prime.2.2.2.1, ← norm_generator]
    unfold cuspPeriodNorm
    ring
  unfold testArgument
  rw [hn, norm_mul, norm_mul, ← norm_generator m]
  unfold fixedArgumentFactor at hq ⊢
  field_simp
  <;> ring


private def fixedExponent (t g P : NonzeroIdeal) : Fin 6 :=
  ⟨(idealValuation P.val t + 4 * idealValuation P.val g) % 6, Nat.mod_lt _ (by decide)⟩

private def localCore (t g P : NonzeroIdeal) (a : LocalChoice) (h : Integer) : ℂ :=
  match a with
  | .nonprincipal | .zeroExponent =>
      localFactor P (fixedExponent t g P) (Ideal.Quotient.mk P.val h)
  | .constantFour => - (Real.sqrt (idealNorm P : ℝ) : ℂ)⁻¹
  | .extractN | .extractB => Real.sqrt (idealNorm P : ℝ)

private theorem localCore_bound {moduli S} (D : ResidueData moduli S) (t g P : NonzeroIdeal)
    (hP : P.val.IsPrime) (hPS : P.val ∉ S) (a : LocalChoice)
    (ha : a.allowed (fixedExponent t g P)) (h : Integer) :
    ‖localCore t g P a h‖ ≤ preExtractionWeight (idealNorm P) a := by
  have hb (hj : fixedExponent t g P ≠ 4) :=
    local_non_four_bound P hP (six_not_mem D P hP hPS) _ hj (Ideal.Quotient.mk P.val h)
  cases a
  · simpa [LocalChoice.allowed, localCore, preExtractionWeight, ha.1] using hb ha.2
  · have he : fixedExponent t g P = 0 := ha
    have hf : fixedExponent t g P ≠ 4 := by rw [he]; decide
    simpa [localCore, preExtractionWeight, he] using hb hf
  · simp [localCore, preExtractionWeight, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), one_div]
  · simp [localCore, preExtractionWeight, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  · simp [localCore, preExtractionWeight, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]

private abbrev UnitParity := Integerˣ × Fin 2

private def unitParity {h : NonzeroIndex} (s : SupportedShape h) : UnitParity :=
  (s.u, ⟨s.l % 2, Nat.mod_lt _ (by decide)⟩)

private abbrev FixedBranch (S : Set (Ideal Integer)) (F FS : Finset NonzeroIdeal)
    (a : NonzeroIdeal → LocalChoice) (k : UnitParity) :=
  {h : SupportedFrequency //
    (∀ P ∈ nExtraction a F, (chooseShape h).n ∈ P.val) ∧
    (∀ P ∈ bExtraction a F, (chooseShape h).n ∉ P.val ∧ (chooseShape h).b ∈ P.val) ∧
    (∀ P : NonzeroIdeal, P ∈ FS ↔ P.val.IsPrime ∧ P.val ∈ S ∧ (chooseShape h).n ∈ P.val) ∧
    unitParity (chooseShape h) = k}

private theorem branch_index_exists {moduli S} (D : ResidueData moduli S)
    (F FS : Finset NonzeroIdeal) (a : NonzeroIdeal → LocalChoice) (k : UnitParity)
    (hF : ∀ P ∈ F, P.val.IsPrime) (h : FixedBranch S F FS a k) :
    ∃ z : DualIndex S, z.unit = (chooseShape h.val).u ∧ z.ramification = (chooseShape h.val).l ∧
      (chooseShape h.val).n =
        normalizedGenerator (primeProduct (nExtraction a F ∪ FS)) * normalizedGenerator z.n.val.val ∧
      (chooseShape h.val).b =
        normalizedGenerator (primeProduct (bExtraction a F)) * normalizedGenerator z.b := by
  apply extract_shape D _ (chooseShape h.val)
  · exact fun P hP => ⟨hF P (Finset.mem_filter.mp hP).1, h.property.1 P hP⟩
  · exact fun P hP => ⟨hF P (Finset.mem_filter.mp hP).1, (h.property.2.1 P hP).2⟩
  · exact h.property.2.2.1

private def branchIndex {moduli S} (D : ResidueData moduli S)
    (F FS : Finset NonzeroIdeal) (a : NonzeroIdeal → LocalChoice) (k : UnitParity)
    (hF : ∀ P ∈ F, P.val.IsPrime) (h : FixedBranch S F FS a k) : DualIndex S :=
  Classical.choose (branch_index_exists D F FS a k hF h)

private theorem branch_reconstruct {moduli S} (D : ResidueData moduli S)
    (F FS : Finset NonzeroIdeal) (a : NonzeroIdeal → LocalChoice) (k : UnitParity)
    (hF : ∀ P ∈ F, P.val.IsPrime) (h : FixedBranch S F FS a k) :
    reconstructed (primeProduct (nExtraction a F ∪ FS)) (primeProduct (bExtraction a F))
      (branchIndex D F FS a k hF h) = h.val.val.val := by
  obtain ⟨hu, hl, hn, hb⟩ := Classical.choose_spec (branch_index_exists D F FS a k hF h)
  change (branchIndex D F FS a k hF h).unit = _ at hu
  change (branchIndex D F FS a k hF h).ramification = _ at hl
  change (chooseShape h.val).n = _ * normalizedGenerator
    (branchIndex D F FS a k hF h).n.val.val at hn
  change (chooseShape h.val).b = _ * normalizedGenerator (branchIndex D F FS a k hF h).b at hb
  rw [reconstructed, hu, hl, ← hn, ← hb]
  exact (chooseShape h.val).eq_index.symm

private def reflectedBase (d β : Integer → ℂ) (h : Integer) : ℂ :=
  d h * angular (cuspFrequency h) * β h / (Real.sqrt (normSquared (cuspFrequency h)) : ℂ)

private def rawBranchCoefficient (t g : NonzeroIdeal) (F : Finset NonzeroIdeal)
    (a : NonzeroIdeal → LocalChoice) (d β : Integer → ℂ) (h : Integer) : ℂ :=
  reflectedBase d β h * ∏ P ∈ F, localCore t g P (a P) h

private def branchCoefficient {moduli S} (D : ResidueData moduli S) (t g : NonzeroIdeal)
    (F FS : Finset NonzeroIdeal) (a : NonzeroIdeal → LocalChoice) (k : UnitParity)
    (hF : ∀ P ∈ F, P.val.IsPrime) (d β : Integer → ℂ) : DualIndex S → ℂ :=
  Function.extend (branchIndex D F FS a k hF)
    (fun h => rawBranchCoefficient t g F a d β h.val.val.val) 0

private theorem branchCoefficient_bound {moduli S} (D : ResidueData moduli S) (t g : NonzeroIdeal)
    (F FS : Finset NonzeroIdeal) (a : NonzeroIdeal → LocalChoice) (k : UnitParity)
    (hF : ∀ P ∈ F, P.val.IsPrime) (hFS : ∀ P ∈ F, P.val ∉ S)
    (ha : ∀ P ∈ F, (a P).allowed (fixedExponent t g P))
    (hdis : Disjoint (nExtraction a F) FS) (C : ℝ) (hC : 0 ≤ C)
    (d β : Integer → ℂ) (hd : CoefficientBound C d) (hβ : ∀ h, ‖β h‖ ≤ 1)
    (z : DualIndex S) :
    ‖branchCoefficient D t g F FS a k hF d β z‖ ≤
      (cuspPeriodNorm * C) * branchWeight F FS a * dualWeight z := by
  classical
  let ix := branchIndex D F FS a k hF
  have hi : Function.Injective ix := by
    intro h h' he
    have hh := congrArg (reconstructed (primeProduct (nExtraction a F ∪ FS))
      (primeProduct (bExtraction a F))) he
    change reconstructed _ _ (branchIndex D F FS a k hF h) =
      reconstructed _ _ (branchIndex D F FS a k hF h') at hh
    rw [branch_reconstruct, branch_reconstruct] at hh
    exact Subtype.ext (Subtype.ext (Subtype.ext hh))
  change ‖Function.extend ix _ 0 z‖ ≤ _
  by_cases hz : z ∈ Set.range ix
  · obtain ⟨h, rfl⟩ := hz
    rw [hi.extend_apply]
    let sh := chooseShape h.val
    let z := ix h
    have hz : z.unit = sh.u ∧ z.ramification = sh.l ∧
        sh.n = normalizedGenerator (primeProduct (nExtraction a F ∪ FS)) *
          normalizedGenerator z.n.val.val ∧
        sh.b = normalizedGenerator (primeProduct (bExtraction a F)) *
          normalizedGenerator z.b :=
      Classical.choose_spec (branch_index_exists D F FS a k hF h)
    have hw := cusp_coefficient_weight C d hd sh.u sh.l sh.n sh.b sh.hn sh.hsq sh.hb sh.hb0
    dsimp only at hw
    change ‖d _‖ / Real.sqrt (normSquared (cuspFrequency _)) ≤
      (cuspPeriodNorm * C) * _ at hw
    rw [← sh.eq_index] at hw
    have hang : ‖angular (cuspFrequency h.val.val.val)‖ ≤ 1 := by
      unfold angular
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact div_self_le_one _
    have hbase : ‖reflectedBase d β h.val.val.val‖ ≤
        ‖d h.val.val.val‖ / Real.sqrt (normSquared (cuspFrequency h.val.val.val)) := by
      unfold reflectedBase
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        _root_.norm_mul, _root_.norm_mul]
      exact div_le_div_of_nonneg_right
        (le_trans (mul_le_of_le_one_right (by positivity) (hβ _))
          (mul_le_of_le_one_right (norm_nonneg _) hang)) (Real.sqrt_nonneg _)
    have hp : (∏ P ∈ F, ‖localCore t g P (a P) h.val.val.val‖) ≤
        ∏ P ∈ F, preExtractionWeight (idealNorm P) (a P) :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun P hP =>
        localCore_bound D t g P (hF P hP) (hFS P hP) (a P) (ha P hP) _)
    rw [rawBranchCoefficient, _root_.norm_mul, Complex.norm_prod]
    refine (mul_le_mul hbase hp (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      (by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_right hw (Finset.prod_nonneg fun P _ => by
      cases a P <;> simp [preExtractionWeight])).trans ?_
    change _ ≤ _ * _ * dualWeight z
    rw [hz.2.2.1, hz.2.2.2, map_mul, map_mul, _root_.norm_mul, _root_.norm_mul,
      mul_pow, ← sqrt_norm_generator, ← sqrt_norm_generator,
      ← normSquared, ← normSquared, ← norm_generator, ← norm_generator,
      ← hz.2.1, dualWeight, ← branch_weight_exact _ _ _ hdis]
    ring_nf
    exact le_rfl
  · rw [Function.extend_apply' _ _ z hz, Pi.zero_apply, norm_zero]
    unfold branchWeight dualWeight cuspPeriodNorm
    positivity


open MeasureTheory
open ZGammaSpec (sharp sharpIntegrand)

private theorem sharp_inv_bound (R : CompactRatios) (V : Test R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 0 < x → ‖sharp V x‖ ≤ K / x := by
  let I (x t : ℝ) := sharpIntegrand V x (1 + (t : ℂ) * Complex.I)
  let K : ℝ := (1 / (2 * Real.pi)) * ∫ t : ℝ, ‖I 1 t‖
  refine ⟨K, mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _), ?_⟩
  intro x hx
  have he (t : ℝ) : ‖I x t‖ = ‖I 1 t‖ * x⁻¹ := by
    let s : ℂ := 1 + (t : ℂ) * Complex.I
    have hr : (-s).re = -1 := by simp [s, Complex.mul_re]
    change ‖sharpIntegrand V x s‖ = ‖sharpIntegrand V 1 s‖ * x⁻¹
    rw [sharpIntegrand, sharpIntegrand, _root_.norm_mul, _root_.norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos hx, hr, Real.rpow_neg_one]
    simp
  change ‖(1 / (2 * Real.pi) : ℝ) • (∫ t : ℝ, I x t)‖ ≤ K / x
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 / (2 * Real.pi))]
  calc
    _ ≤ (1 / (2 * Real.pi)) * ∫ t : ℝ, ‖I x t‖ :=
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _ = K / x := by simp_rw [he]; rw [integral_mul_const]; simp [K, div_eq_mul_inv, mul_assoc]

private theorem ideal_inv_rpow_summable (r : ℝ) (hr : 1 < r) :
    Summable (fun I : NonzeroIdeal => (idealNorm I : ℝ) ^ (-r)) := by
  have h := ZZeta.absolute_convergence (fun _ => 1) (r : ℂ) ⟨1, by simp⟩ (by simpa using hr)
  convert h using 1
  funext I
  simp [ZZetaSpec.dirichletTerm, ← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos (norm_pos I)]

private instance : Finite Integerˣ := by
  classical
  let U : Set Integer := {1, -1, integralOmega, -integralOmega,
      integralOmega ^ 2, -(integralOmega ^ 2)}
  let : Finite U := (show Set.Finite U from by simp [U])
  exact Finite.of_injective (fun u : Integerˣ => (⟨u.val,
      (Eis.units_classification u.val).mp u.isUnit⟩ : U))
      (fun u v hu => Units.ext (congrArg Subtype.val hu))

private theorem dualWeight_over_norm_summable (S : Set (Ideal Integer)) :
    Summable (fun z : DualIndex S => dualWeight z / dualNorm z) := by
  classical
  have hs := (((Summable.of_finite : Summable fun _ : Integerˣ => (1 : ℝ)).mul_of_nonneg
      (summable_geometric_of_lt_one (show 0 ≤ (3 : ℝ)⁻¹ by norm_num) (by norm_num))
      (fun _ => zero_le_one) (fun _ => by positivity)).mul_of_nonneg
      ((ideal_inv_rpow_summable (3/2) (by norm_num)).mul_of_nonneg
        (ideal_inv_rpow_summable 4 (by norm_num)) (fun I => by positivity)
        (fun I => by positivity)) (fun _ => by positivity) (fun _ => by positivity))
  let embed (z : DualIndex S) : (Integerˣ × ℕ) × NonzeroIdeal × NonzeroIdeal :=
    ((z.unit, z.ramification), z.n.val.val, z.b)
  have hInj : Function.Injective embed := by
    rintro ⟨u, l, ⟨⟨n, hn⟩, hs⟩, b, hb⟩ ⟨u', l', ⟨⟨n', hn'⟩, hs'⟩, b', hb'⟩ he
    simp [embed] at he
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := he
    rfl
  apply Summable.of_nonneg_of_le (fun z => by unfold dualNorm dualWeight; positivity) _
    (hs.comp_injective hInj)
  intro z
  have hn := norm_pos z.n.val.val
  have hb := norm_pos z.b
  have hl : (3 : ℝ) ^ (-(z.ramification : ℝ) / 3) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num))
  dsimp [embed, Function.comp_def]
  rw [one_mul, inv_pow]
  unfold dualNorm dualWeight
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hl (by positivity))
    (by positivity)).trans_eq ?_
  rw [Real.sqrt_eq_rpow, show -(3 / 2 : ℝ) = -(1 / 2 : ℝ) - 1 by norm_num,
    Real.rpow_sub hn, Real.rpow_neg (by positivity : 0 ≤ (idealNorm z.n.val.val : ℝ)),
    Real.rpow_neg (by positivity : 0 ≤ (idealNorm z.b : ℝ)),
    Real.rpow_one, show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
  simp only [div_eq_mul_inv, mul_inv_rev]
  rw [show (4 : ℕ) = 3 + 1 by decide, pow_succ, mul_inv_rev]
  ring

private theorem branch_series_summable {moduli S} (D : ResidueData moduli S) (m : GoodIdeal S)
    (c : DualIndex S → ℂ) (A Y : ℝ) (hA : 0 ≤ A) (hY : 0 < Y)
    (hc : ∀ z, ‖c z‖ ≤ A * dualWeight z) (R : CompactRatios) (V : Test R) :
    Summable (fun z : DualIndex S => c z * quadraticSymbol m.val (normalizedGenerator z.n.val.val) *
      quadraticSymbol m.val (normalizedGenerator z.b) * sharp V (dualNorm z / Y)) := by
  obtain ⟨K, hK, htest⟩ := sharp_inv_bound R V
  apply ((dualWeight_over_norm_summable S).mul_left (A * K * Y)).of_norm_bounded
  intro z
  have hz : 0 < dualNorm z := by unfold dualNorm; have := norm_pos z.n.val.val; have := norm_pos z.b; positivity
  simp only [_root_.norm_mul]
  have h1 := mul_le_of_le_one_right (norm_nonneg (c z))
    (quadratic_norm_le_one D m (normalizedGenerator z.n.val.val))
  have h2 := mul_le_of_le_one_right (mul_nonneg (norm_nonneg (c z)) (norm_nonneg (quadraticSymbol m.val (normalizedGenerator z.n.val.val))))
    (quadratic_norm_le_one D m (normalizedGenerator z.b))
  refine (mul_le_mul (h2.trans (h1.trans (hc z))) (htest _ (div_pos hz hY))
    (norm_nonneg _) (by unfold dualWeight; positivity)).trans_eq ?_
  field_simp
  <;> ring


open private quotient_unit from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCoeff
open private prime_norm_at_least_two from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCount

private theorem quadratic_power {moduli S} (D : ResidueData moduli S) (m : GoodIdeal S)
    (x : Integer) (l : ℕ) :
    quadraticSymbol m.val (x ^ l) = quadraticSymbol m.val x ^ l := by
  induction l with
  | zero =>
    have h := quadratic_mul D m 1 1
    have hu : quadraticSymbol m.val (1 : Integer) ≠ 0 := by
      apply mt ((Symbols.symbol_nonunit 2 m.val 1 1 (Or.inl rfl) fun P hp hm =>
        two_not_mem D m P ((prime_le_iff hp P.property m.val).mp hm)).mp)
      simpa
    have he : quadraticSymbol m.val 1 = quadraticSymbol m.val 1 * quadraticSymbol m.val 1 := by
      simpa using h
    rw [pow_zero, pow_zero]
    exact mul_left_cancel₀ hu (by simpa using he.symm)
  | succ l ih => rw [pow_succ, quadratic_mul D m, ih, pow_succ]

private theorem quadratic_ramified_parity {moduli S} (D : ResidueData moduli S) (m : GoodIdeal S)
    (l : ℕ) :
    quadraticSymbol m.val (ramifiedInteger ^ l) =
      quadraticSymbol m.val (ramifiedInteger ^ (l % 2)) := by
  have hc : m.val.val ⊔ principal ramifiedInteger = ⊤ := by
    by_contra h
    obtain ⟨P, hp, hle⟩ := Ideal.exists_le_maximal _ h
    have hm : m.val.val ≤ P := le_sup_left.trans hle
    have hp0 : P ≠ ⊥ := fun he => m.val.property (le_bot_iff.mp (he ▸ hm))
    have hLambda : ramifiedInteger ∈ P := le_sup_right.trans hle (Ideal.mem_span_singleton_self _)
    have h3 : (3 : Integer) ∈ P := by
      have h := P.pow_mem_of_mem hLambda 2 (by decide)
      rwa [Eis.ramified_prime.2.2.1, Ideal.neg_mem_iff] at h
    exact m.property P (D.valid.2.2.2 P hp0 hp.isPrime (Or.inr (Or.inl h3))) hm
  have hu : quadraticSymbol m.val ramifiedInteger ≠ 0 :=
    mt ((Symbols.symbol_nonunit 2 m.val 1 ramifiedInteger (Or.inl rfl) fun P hp hm =>
      two_not_mem D m P ((prime_le_iff hp P.property m.val).mp hm)).mp)
      (not_not_intro (quotient_unit _ _ hc))
  have he := quadratic_cube D m ramifiedInteger
  rw [quadratic_power D m] at he
  have hsq : quadraticSymbol m.val ramifiedInteger ^ 2 = 1 := by
    apply mul_right_cancel₀ hu
    simpa [← pow_succ] using he
  rw [quadratic_power D m, quadratic_power D m]
  conv_lhs => rw [← Nat.mod_add_div l 2, pow_add, pow_mul, hsq, one_pow, mul_one]

private def newTerm {S : Set (Ideal Integer)} (m : GoodIdeal S) (c : DualIndex S → ℂ)
    (Y : ℝ) (V : ℝ → ℂ) (z : DualIndex S) : ℂ :=
  c z * quadraticSymbol m.val (normalizedGenerator z.n.val.val) *
    quadraticSymbol m.val (normalizedGenerator z.b) * sharp V (dualNorm z / Y)

private def branchScalar (m : NonzeroIdeal) (F FS : Finset NonzeroIdeal)
    (a : NonzeroIdeal → LocalChoice) (k : UnitParity) : ℂ :=
  quadraticSymbol m (((k.1 : Integer) * ramifiedInteger ^ k.2.val) *
    (normalizedGenerator (primeProduct (nExtraction a F ∪ FS)) *
    normalizedGenerator (primeProduct (bExtraction a F)) ^ 3))

private theorem branch_identity {moduli S} (D : ResidueData moduli S) (m : GoodIdeal S)
    (t g : NonzeroIdeal) (F FS : Finset NonzeroIdeal) (a : NonzeroIdeal → LocalChoice) (k : UnitParity)
    (hF : ∀ P ∈ F, P.val.IsPrime) (hdis : Disjoint (nExtraction a F) FS)
    (h₀ cF : Integer) (hh : h₀ ≠ 0) (hc : cF ≠ 0) (H₁ X : ℝ)
    (hH₁ : 0 < H₁) (hX : 0 < X) (d β : Integer → ℂ) (V : ℝ → ℂ) :
    let c := cF * (normalizedGenerator m.val * activeProduct F)
    let Y := (branchScale F FS a (fixedArgumentFactor h₀ cF)⁻¹ H₁ / X) *
      ((idealNorm m.val : ℝ) / H₁) ^ 2
    (∑' h : FixedBranch S F FS a k,
      rawBranchCoefficient t g F a d β h.val.val.val *
        quadraticSymbol m.val h.val.val.val * sharp V (testArgument h₀ c h.val.val.val X)) =
      branchScalar m.val F FS a k *
        ∑' z, newTerm m (branchCoefficient D t g F FS a k hF d β) Y V z := by
  dsimp only
  let ix := branchIndex D F FS a k hF
  let E := primeProduct (nExtraction a F ∪ FS)
  let B := primeProduct (bExtraction a F)
  let Y := (branchScale F FS a (fixedArgumentFactor h₀ cF)⁻¹ H₁ / X) *
      ((idealNorm m.val : ℝ) / H₁) ^ 2
  let w (z : DualIndex S) := quadraticSymbol m.val (normalizedGenerator z.n.val.val) *
    quadraticSymbol m.val (normalizedGenerator z.b) * sharp V (dualNorm z / Y)
  let b (h : FixedBranch S F FS a k) := rawBranchCoefficient t g F a d β h.val.val.val
  have hr (h : FixedBranch S F FS a k) : reconstructed E B (ix h) = h.val.val.val :=
    branch_reconstruct D F FS a k hF h
  have hi : Function.Injective ix := fun h h' he => Subtype.ext (Subtype.ext (Subtype.ext
    ((hr h).symm.trans ((congrArg (reconstructed E B) he).trans (hr h')))))
  have hpoint (h : FixedBranch S F FS a k) :
      b h * quadraticSymbol m.val h.val.val.val *
        sharp V (testArgument h₀ (cF * (normalizedGenerator m.val * activeProduct F)) h.val.val.val X) =
          branchScalar m.val F FS a k * (b h * w (ix h)) := by
    rw [← hr h, reconstructed_argument h₀ cF hh hc m.val F FS a hdis H₁ X hH₁ hX]
    have he : reconstructed E B (ix h) =
        (( (ix h).unit : Integer) * ramifiedInteger ^ (ix h).ramification *
          (normalizedGenerator E * normalizedGenerator B ^ 3)) *
          normalizedGenerator (ix h).n.val.val * normalizedGenerator (ix h).b ^ 3 := by
      unfold reconstructed
      ring
    have hz := Classical.choose_spec (branch_index_exists D F FS a k hF h)
    have hu : (ix h).unit = k.1 := hz.1.trans (congrArg Prod.fst h.property.2.2.2)
    have hl : (ix h).ramification % 2 = k.2.val :=
      (congrArg (· % 2) hz.2.1).trans (congrArg (fun r : UnitParity => r.2.val) h.property.2.2.2)
    have hχ : quadraticSymbol m.val (reconstructed E B (ix h)) =
        branchScalar m.val F FS a k * quadraticSymbol m.val (normalizedGenerator (ix h).n.val.val) *
          quadraticSymbol m.val (normalizedGenerator (ix h).b) := by
      rw [he, (extract_quadratic D m _ _ _).1]
      unfold branchScalar
      change quadraticSymbol m.val (_ * (normalizedGenerator E * normalizedGenerator B ^ 3)) * _ * _ =
        quadraticSymbol m.val (_ * (normalizedGenerator E * normalizedGenerator B ^ 3)) * _ * _
      rw [quadratic_mul D m, quadratic_mul D m ((k.1 : Integer) * _),
        quadratic_mul D m (( (ix h).unit : Integer)), quadratic_mul D m (k.1 : Integer),
        hu, quadratic_ramified_parity D m (ix h).ramification, hl]
    rw [hχ]
    dsimp [w, Y]
    ring
  change (∑' h, b h * _ * _) = _
  simp_rw [hpoint]
  rw [tsum_mul_left]
  congr 1
  rw [← tsum_extend_zero hi (fun h => b h * w (ix h))]
  apply tsum_congr
  intro z
  rw [extend_branch_mul ix hi b w z]
  simp [newTerm, branchCoefficient, b, ix, w, Y]
  <;> ring


open Classical

private def branchChoice (t g P : NonzeroIdeal) (i : Fin 3) : LocalChoice :=
  if fixedExponent t g P = 4 then
    if i = 0 then .constantFour else if i = 1 then .extractN else .extractB
  else if fixedExponent t g P = 0 then .zeroExponent else .nonprincipal

private theorem branchChoice_allowed (t g P : NonzeroIdeal) (i : Fin 3) :
    (branchChoice t g P i).allowed (fixedExponent t g P) := by
  by_cases h4 : fixedExponent t g P = 4
  · fin_cases i <;> simp [branchChoice, h4, LocalChoice.allowed]
  · by_cases h0 : fixedExponent t g P = 0 <;>
      simp [branchChoice, h4, h0, LocalChoice.allowed]

private def labeledChoice (t g : NonzeroIdeal) (F : Finset NonzeroIdeal) (lab : F → Fin 3)
    (P : NonzeroIdeal) : LocalChoice :=
  if h : P ∈ F then branchChoice t g P (lab ⟨P,h⟩) else .nonprincipal

private def labelValid (t g : NonzeroIdeal) (F : Finset NonzeroIdeal) (lab : F → Fin 3) : Prop :=
  ∀ P : F, fixedExponent t g P.val ≠ 4 → lab P = 0

private def localPiece (t g P : NonzeroIdeal) (i : Fin 3) (h : SupportedFrequency) : ℂ :=
  let a := branchChoice t g P i
  let s := chooseShape h
  if (fixedExponent t g P ≠ 4 → i = 0) ∧
      (a = .extractN → s.n ∈ P.val) ∧ (a = .extractB → s.n ∉ P.val ∧ s.b ∈ P.val)
  then localCore t g P a h.val.val else 0

private theorem ramification_not_mem {moduli S} (D : ResidueData moduli S)
    (P : NonzeroIdeal) (hp : P.val.IsPrime) (hS : P.val ∉ S) (u : Integerˣ) (l : ℕ) :
    (u : Integer) * ramifiedInteger ^ l ∉ P.val := by
  intro hm
  rcases hp.mem_or_mem hm with hu | hl
  · exact hp.ne_top (Ideal.eq_top_of_isUnit_mem _ hu u.isUnit)
  · by_cases hz : l = 0
    · exact hp.ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa [hz] using hl))
    · have he := (hp.pow_mem_iff_mem l (Nat.pos_of_ne_zero hz)).mp hl
      have h3 : (3 : Integer) ∈ P.val := by
        have hx := P.val.pow_mem_of_mem he 2 (by decide)
        rwa [Eis.ramified_prime.2.2.1, Ideal.neg_mem_iff] at hx
      exact hS (D.valid.2.2.2 _ P.property hp (Or.inr (Or.inl h3)))

private theorem localPiece_sum {moduli S} (D : ResidueData moduli S) (t g P : NonzeroIdeal)
    (hp : P.val.IsPrime) (hS : P.val ∉ S) (h : SupportedFrequency) :
    localFactor P (fixedExponent t g P) (Ideal.Quotient.mk P.val h.val.val) =
      ∑ i : Fin 3, localPiece t g P i h := by
  classical
  rw [Fin.sum_univ_three]
  by_cases h4 : fixedExponent t g P = 4
  · have hs := local_four_split P hp _ (chooseShape h).n (chooseShape h).b
      (ramification_not_mem D P hp hS (chooseShape h).u (chooseShape h).l)
    rw [← (chooseShape h).eq_index] at hs
    rw [h4, hs]
    by_cases hn : (chooseShape h).n ∈ P.val <;> by_cases hb : (chooseShape h).b ∈ P.val <;>
      simp [localPiece, branchChoice, h4, localCore, hn, hb, add_assoc]
  · by_cases h0 : fixedExponent t g P = 0 <;>
      simp [localPiece, branchChoice, h4, h0, localCore]

private theorem localPiece_dom {moduli S} (D : ResidueData moduli S) (t g P : NonzeroIdeal)
    (hp : P.val.IsPrime) (hS : P.val ∉ S) (h : SupportedFrequency) (i : Fin 3) :
    ‖localPiece t g P i h‖ ≤
      2 * ‖localFactor P (fixedExponent t g P) (Ideal.Quotient.mk P.val h.val.val)‖ := by
  classical
  by_cases h4 : fixedExponent t g P = 4
  · have hq : 2 ≤ idealNorm P := prime_norm_at_least_two (Ideal.prime_of_isPrime P.property hp)
    have hh := local_four_dominated P hq (Ideal.Quotient.mk P.val h.val.val)
    have hm (hn : (chooseShape h).n ∈ P.val ∨ (chooseShape h).b ∈ P.val) :
        Ideal.Quotient.mk P.val h.val.val = 0 := by
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      rw [(chooseShape h).eq_index]
      rcases hn with hn | hb
      · exact P.val.mul_mem_right _ (P.val.mul_mem_left _ hn)
      · exact P.val.mul_mem_left _ (P.val.pow_mem_of_mem hb 3 (by decide))
    rw [h4]
    fin_cases i
    · change ‖localPiece t g P 0 h‖ ≤ _
      simpa [localPiece, branchChoice, localCore, h4] using
        hh.1.trans (le_mul_of_one_le_left (norm_nonneg _) (by norm_num))
    · change ‖localPiece t g P 1 h‖ ≤ _
      by_cases hn : (chooseShape h).n ∈ P.val
      · simpa [localPiece, branchChoice, localCore, h4, hn, hm (Or.inl hn)] using hh.2
      · simp [localPiece, branchChoice, localCore, h4, hn]
    · change ‖localPiece t g P 2 h‖ ≤ _
      by_cases hd : (chooseShape h).n ∉ P.val ∧ (chooseShape h).b ∈ P.val
      · simpa [localPiece, branchChoice, localCore, h4, hd, hd.1, hd.2, hm (Or.inr hd.2)] using hh.2
      · simp [localPiece, branchChoice, localCore, h4, hd]
  · by_cases h0 : fixedExponent t g P = 0 <;> by_cases hi : i = 0 <;>
      simp [localPiece, branchChoice, h4, h0, hi, localCore] <;>
      exact le_mul_of_one_le_left (norm_nonneg _) (by norm_num)

private def sPrimes {moduli S} (D : ResidueData moduli S) : Finset NonzeroIdeal :=
  ((D.valid.2.1.preimage Subtype.val_injective.injOn : {P : NonzeroIdeal | P.val ∈ S}.Finite)).toFinset

private def sPart {moduli S} (D : ResidueData moduli S) (h : SupportedFrequency) : Finset NonzeroIdeal :=
  (sPrimes D).filter fun P => (chooseShape h).n ∈ P.val

private theorem sPart_mem {moduli S} (D : ResidueData moduli S) (h : SupportedFrequency)
    (P : NonzeroIdeal) :
    P ∈ sPart D h ↔ P.val.IsPrime ∧ P.val ∈ S ∧ (chooseShape h).n ∈ P.val := by
  simp only [sPart, Finset.mem_filter, sPrimes, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
  exact ⟨fun he => ⟨(D.valid.2.2.1 P.val he.1).2, he⟩, And.right⟩

private theorem product_pieces (t g : NonzeroIdeal) (F : Finset NonzeroIdeal)
    (lab : F → Fin 3) (h : SupportedFrequency) :
    (∏ P : F, localPiece t g P.val (lab P) h) =
      if labelValid t g F lab ∧
        (∀ P ∈ nExtraction (labeledChoice t g F lab) F, (chooseShape h).n ∈ P.val) ∧
        (∀ P ∈ bExtraction (labeledChoice t g F lab) F,
          (chooseShape h).n ∉ P.val ∧ (chooseShape h).b ∈ P.val)
      then ∏ P ∈ F, localCore t g P (labeledChoice t g F lab P) h.val.val else 0 := by
  classical
  let s := chooseShape h
  have he : (labelValid t g F lab ∧
        (∀ P ∈ nExtraction (labeledChoice t g F lab) F, s.n ∈ P.val) ∧
        (∀ P ∈ bExtraction (labeledChoice t g F lab) F, s.n ∉ P.val ∧ s.b ∈ P.val)) ↔
      ∀ P : F, (fixedExponent t g P.val ≠ 4 → lab P = 0) ∧
        (branchChoice t g P.val (lab P) = .extractN → s.n ∈ P.val.val) ∧
        (branchChoice t g P.val (lab P) = .extractB → s.n ∉ P.val.val ∧ s.b ∈ P.val.val) := by
    constructor
    · rintro ⟨hV, hn, hb⟩ P
      refine ⟨hV P, fun hN => hn P.val ?_, fun hB => hb P.val ?_⟩
      · exact Finset.mem_filter.mpr ⟨P.property, by simpa only [labeledChoice, dif_pos P.property] using hN⟩
      · exact Finset.mem_filter.mpr ⟨P.property, by simpa only [labeledChoice, dif_pos P.property] using hB⟩
    · intro hh
      refine ⟨fun P => (hh P).1, fun P hP => ?_, fun P hP => ?_⟩
      · obtain ⟨hF, hn⟩ := Finset.mem_filter.mp hP
        exact (hh ⟨P,hF⟩).2.1 (by simpa [labeledChoice, hF] using hn)
      · obtain ⟨hF, hb⟩ := Finset.mem_filter.mp hP
        exact (hh ⟨P,hF⟩).2.2 (by simpa [labeledChoice, hF] using hb)
  rw [ite_congr (propext he) (fun _ => rfl) (fun _ => rfl)]
  split
  · rename_i hall
    rw [← Finset.prod_attach F (fun P => localCore t g P (labeledChoice t g F lab P) h.val.val)]
    exact Finset.prod_congr rfl fun P _ => by
      have hh := hall P
      simp only [localPiece, show (chooseShape h).n = s.n from rfl,
        show (chooseShape h).b = s.b from rfl, ite_eq_left hh, labeledChoice, dif_pos P.property]
  · rename_i hall
    obtain ⟨P, hP⟩ := not_forall.mp hall
    apply Finset.prod_eq_zero (Finset.mem_univ P)
    unfold localPiece
    exact ite_eq_right hP

private noncomputable instance : Fintype Integerˣ := Fintype.ofFinite _

private theorem tsum_partition {ι κ : Type*} [Fintype κ] (f : ι → ℂ)
    (hf : Summable f) (tag : ι → κ) :
    (∑' h, f h) = ∑ j : κ, ∑' h : {h // tag h = j}, f h.val := by
  classical
  let p (j : κ) : Set ι := {h | tag h = j}
  have he : (fun h => f h) = fun h => ∑ j, (p j).indicator f h := by
    funext h
    symm
    rw [Finset.sum_eq_single (tag h)]
    · simp [p]
    · intro j _ hj
      simp [p, Ne.symm hj]
    · simp
  conv_lhs => rw [he]
  rw [Summable.tsum_finsetSum (fun j _ => hf.indicator (p j))]
  exact Finset.sum_congr rfl (fun j _ => (tsum_subtype (p j) f).symm)

private abbrev SSubset {moduli S} (D : ResidueData moduli S) := ↥(sPrimes D).powerset

private def shapeTag {moduli S} (D : ResidueData moduli S)
    (h : SupportedFrequency) : SSubset D × UnitParity :=
  (⟨sPart D h, Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩, unitParity (chooseShape h))

private theorem shapeTag_eq {moduli S} (D : ResidueData moduli S) (h : SupportedFrequency)
    (k : SSubset D × UnitParity) :
    shapeTag D h = k ↔
      (∀ P : NonzeroIdeal, P ∈ k.1.val ↔ P.val.IsPrime ∧ P.val ∈ S ∧ (chooseShape h).n ∈ P.val) ∧
      unitParity (chooseShape h) = k.2 := by
  rw [Prod.ext_iff]
  constructor
  · rintro ⟨he, hk⟩
    have he' : sPart D h = k.1.val := congrArg Subtype.val he
    exact ⟨fun P => he' ▸ sPart_mem D h P, hk⟩
  · rintro ⟨hF, hk⟩
    refine ⟨Subtype.ext (Finset.ext fun P => (sPart_mem D h P).trans (hF P).symm), hk⟩

private theorem extraction_disjoint {moduli S} (D : ResidueData moduli S) (F : Finset NonzeroIdeal)
    (FS : SSubset D) (a : NonzeroIdeal → LocalChoice) (hF : ∀ P ∈ F, P.val ∉ S) :
    Disjoint (nExtraction a F) FS.val := by
  rw [Finset.disjoint_left]
  intro P hP hPS
  apply hF P ((Finset.mem_filter.mp hP).1)
  have h := (Finset.mem_powerset.mp FS.property) hPS
  simpa [sPrimes] using h

private theorem fixed_active_expansion {moduli S} (D : ResidueData moduli S)
    (t g : NonzeroIdeal) (F : Finset NonzeroIdeal)
    (hF : ∀ P ∈ F, P.val.IsPrime) (hFS : ∀ P ∈ F, P.val ∉ S)
    (h₀ cF : Integer) (hh : h₀ ≠ 0) (hc : cF ≠ 0) (H₁ X : ℝ) (hH₁ : 0 < H₁) (hX : 0 < X)
    (C : ℝ) (d β : Integer → ℂ) (hd : CoefficientBound C d)
    (m : GoodIdeal S) (V : ℝ → ℂ)
    (hs : Summable (fun h : NonzeroIndex =>
      reflectedBase d β h.val * quadraticSymbol m.val h.val *
        sharp V (testArgument h₀ (cF * (normalizedGenerator m.val * activeProduct F)) h.val X) *
          ∏ P ∈ F, localFactor P (fixedExponent t g P) (Ideal.Quotient.mk P.val h.val))) :
    let B := fun h : NonzeroIndex =>
      reflectedBase d β h.val * quadraticSymbol m.val h.val *
        sharp V (testArgument h₀ (cF * (normalizedGenerator m.val * activeProduct F)) h.val X)
    (∑' h : NonzeroIndex, B h *
        ∏ P ∈ F, localFactor P (fixedExponent t g P) (Ideal.Quotient.mk P.val h.val)) =
      ∑ lab : F → Fin 3, ∑ k : SSubset D × UnitParity,
        if labelValid t g F lab then
          let a := labeledChoice t g F lab
          let Y := (branchScale F k.1.val a (fixedArgumentFactor h₀ cF)⁻¹ H₁ / X) *
            ((idealNorm m.val : ℝ) / H₁) ^ 2
          branchScalar m.val F k.1.val a k.2 *
            ∑' z, newTerm m (branchCoefficient D t g F k.1.val a k.2 hF d β) Y V z
        else 0 := by
  classical
  dsimp only
  let c := cF * (normalizedGenerator m.val * activeProduct F)
  let B (h : NonzeroIndex) := reflectedBase d β h.val * quadraticSymbol m.val h.val *
    sharp V (testArgument h₀ c h.val X)
  let orig (P : F) (h : SupportedFrequency) :=
    localFactor P.val (fixedExponent t g P.val) (Ideal.Quotient.mk P.val.val h.val.val)
  let src (h : NonzeroIndex) :=
    B h * ∏ P ∈ F, localFactor P (fixedExponent t g P) (Ideal.Quotient.mk P.val h.val)
  have hrestrict : (∑' h : NonzeroIndex, src h) = ∑' h : SupportedFrequency, src h.val := by
    symm
    apply tsum_subtype_eq_of_support_subset
    intro h hh'
    by_contra hn
    exact hh' (show src h = 0 by simp [src, B, reflectedBase, hd.1 _ h.property hn])
  have hf (h : SupportedFrequency) : src h.val = B h.val * ∏ P : F, orig P h := by
    change B h.val * _ = B h.val * _
    apply congrArg (B h.val * ·)
    exact (Finset.prod_attach F (fun P => localFactor P (fixedExponent t g P)
      (Ideal.Quotient.mk P.val h.val.val))).symm
  rw [show (fun h : NonzeroIndex => B h *
      ∏ P ∈ F, localFactor P (fixedExponent t g P) (Ideal.Quotient.mk P.val h.val)) = src from rfl,
    hrestrict]
  simp_rw [hf]
  have hsum := expand_local_series (fun h : SupportedFrequency => B h.val) orig
    (fun P i h => localPiece t g P.val i h)
    (fun P h => localPiece_sum D t g _ (hF _ P.property) (hFS _ P.property) h)
    (fun P i h => localPiece_dom D t g _ (hF _ P.property) (hFS _ P.property) h i)
    (by simp_rw [← hf]; exact hs.subtype {h | ZRecursionSpec.IsSupportedIndex h.val})
  rw [hsum.2]
  apply Finset.sum_congr rfl
  intro lab _
  rw [tsum_partition _ (hsum.1 lab) (shapeTag D)]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hv : labelValid t g F lab
  · rw [if_pos hv]
    let a := labeledChoice t g F lab
    let Good (h : SupportedFrequency) := (∀ P ∈ nExtraction a F, (chooseShape h).n ∈ P.val) ∧
      (∀ P ∈ bExtraction a F, (chooseShape h).n ∉ P.val ∧ (chooseShape h).b ∈ P.val)
    let Old := {h : SupportedFrequency // shapeTag D h = k}
    let f (h : Old) := B h.val.val * ∏ P : F, localPiece t g P.val (lab P) h.val
    have hz (h : Old) (hbad : ¬ Good h.val) : f h = 0 := by
      change _ * (∏ P : F, _) = 0
      rw [product_pieces]
      have he : ¬ (labelValid t g F lab ∧ Good h.val) := fun h => hbad h.2
      rw [if_neg he, mul_zero]
    have heq : (∑' h : Old, f h) = ∑' h : {h : Old // Good h.val}, f h.val := by
      symm
      apply tsum_subtype_eq_of_support_subset
      intro h hh
      by_contra hbad
      exact hh (hz h hbad)
    change (∑' h : Old, f h) = _
    rw [heq]
    let e : {h : Old // Good h.val} ≃ FixedBranch S F k.1.val a k.2 :=
      { toFun := fun h => ⟨h.val.val, h.property.1, h.property.2,
          (shapeTag_eq D h.val.val k).mp h.val.property⟩
        invFun := fun h => ⟨⟨h.val, (shapeTag_eq D h.val k).mpr h.property.2.2⟩,
          h.property.1, h.property.2.1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← e.symm.tsum_eq]
    refine (tsum_congr fun h => ?_).trans
      (branch_identity D m t g F k.1.val a k.2 hF (extraction_disjoint D F k.1 a hFS)
        h₀ cF hh hc H₁ X hH₁ hX d β V)
    change B h.val.val * (∏ P : F, localPiece t g P.val (lab P) h.val) = _
    rw [product_pieces]
    have hg : labelValid t g F lab ∧ Good h.val := ⟨hv, h.property.1, h.property.2.1⟩
    rw [if_pos hg]
    unfold B rawBranchCoefficient
    dsimp [c, a]
    ac_rfl
  · rw [if_neg hv]
    have hz (h : SupportedFrequency) : (∏ P : F, localPiece t g P.val (lab P) h) = 0 := by
      rw [product_pieces]
      exact ite_eq_right (fun he => hv he.1)
    simp_rw [hz, mul_zero, tsum_zero]

private def blockPrimes (S : Set (Ideal Integer)) (I : NonzeroIdeal) : Finset NonzeroIdeal :=
  ((Eis.prime_ideal_factorization I).1.preimage
    (f := (Subtype.val : NonzeroIdeal → Ideal Integer)) Subtype.val_injective.injOn).toFinset.filter
    (fun P => P.val.IsPrime ∧ P.val ∉ S)

private theorem mem_blockPrimes {S} {I : NonzeroIdeal} {P : NonzeroIdeal} :
    P ∈ blockPrimes S I ↔ P.val.IsPrime ∧ P.val ∉ S ∧ I.val ≤ P.val := by
  simp only [blockPrimes, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_preimage,
    Function.mem_support, ← Nat.pos_iff_ne_zero]
  exact ⟨fun h => ⟨h.2.1, h.2.2, (prime_le_iff h.2.1 P.property I).mpr h.1⟩,
    fun h => ⟨(prime_le_iff h.1 P.property I).mp h.2.2, h.1, h.2.1⟩⟩

private theorem card_blockPrimes (S : Set (Ideal Integer)) (I : NonzeroIdeal) :
    4 ^ (blockPrimes S I).card ≤ idealDivisorCount I ^ 2 := by
  let e : NonzeroIdeal ↪ Ideal Integer := ⟨Subtype.val, Subtype.val_injective⟩
  rw [← Finset.card_map e]
  apply divisor_class_bound
  intro P h
  obtain ⟨Q, hQ, rfl⟩ := Finset.mem_map.mp h
  have h := mem_blockPrimes.mp hQ
  exact ⟨h.1, Q.property, h.2.2⟩

private def residualSet {moduli S} {D : ResidueData moduli S} {h₀ L} {A : Row D h₀ L}
    (a : Split S A.k A.f) (s : AllowedSubset A) : Finset NonzeroIdeal :=
  (activeIdeals s).filter fun P => ¬ a.m.val.val.val ≤ P.val

private theorem residualSet_eq {moduli S} {D : ResidueData moduli S} {h₀ L} {A : Row D h₀ L}
    (a : Split S A.k A.f) (s : AllowedSubset A) (F F₀ : Finset NonzeroIdeal)
    (hF : ∀ P, P ∈ F ↔ P.val.IsPrime ∧ a.m.val.val.val ≤ P.val)
    (hd : Disjoint F F₀) (he : activeIdeals s = F ∪ F₀) (hp : ∀ P ∈ F₀, P.val.IsPrime) :
    residualSet a s = F₀ := by
  ext P
  rw [residualSet, Finset.mem_filter, he, Finset.mem_union]
  constructor
  · rintro ⟨h | h, hn⟩
    · exact False.elim (hn ((hF P).mp h).2)
    · exact h
  · intro h
    exact ⟨Or.inr h, fun hm => (Finset.disjoint_left.mp hd) ((hF P).mpr ⟨hp P h, hm⟩) h⟩

private theorem residualSet_properties {moduli S} {D : ResidueData moduli S} {h₀ L} {A : Row D h₀ L}
    (a : Split S A.k A.f) (s : AllowedSubset A) :
    (∀ P ∈ residualSet a s, P.val.IsPrime ∧ P.val ∉ S ∧ a.t.val * a.g.val ≤ P.val) ∧
    activeProduct (activeIdeals s) =
      normalizedGenerator a.m.val.val * activeProduct (residualSet a s) ∧
    ∀ d β h, dualCoefficient s d β h =
      (d h * angular (cuspFrequency h) * β h *
        ∏ P ∈ residualSet a s, localFactor P (fixedExponent a.t a.g P) (Ideal.Quotient.mk P.val h)) *
        quadraticSymbol a.m.val.val h := by
  classical
  obtain ⟨F, F₀, hF, hdis, he, h1, h0, hprod, hQ⟩ := active_conditional A a s
  rw [residualSet_eq a s F F₀ hF hdis he (fun P hP => (h0 P hP).1)]
  refine ⟨fun P hP => ⟨(h0 P hP).1, (h0 P hP).2.1, (h0 P hP).2.2.1⟩, hprod, ?_⟩
  intro d β h
  let localTerm (P : NonzeroIdeal) :=
    localFactor P (exponent P (elementIdeal _ A.hw)) (Ideal.Quotient.mk P.val h)
  have hp : (∏ P ∈ s.val, localTerm P.val) = ∏ P ∈ activeIdeals s, localTerm P :=
    (Finset.prod_map s.val (⟨Subtype.val, Subtype.val_injective⟩ : Moving A ↪ NonzeroIdeal)
      localTerm).symm
  have hf : ∏ P ∈ F, localTerm P = quadraticSymbol a.m.val.val h := by
    rw [← hQ h]
    exact Finset.prod_congr rfl fun P hP => by dsimp [localTerm]; rw [h1 P hP]
  have hf0 : (∏ P ∈ F₀, localTerm P) =
      ∏ P ∈ F₀, localFactor P (fixedExponent a.t a.g P) (Ideal.Quotient.mk P.val h) := by
    refine Finset.prod_congr rfl fun P hP => ?_
    have hv : exponent P (elementIdeal _ A.hw) = fixedExponent a.t a.g P :=
      Fin.ext (h0 P hP).2.2.2
    dsimp [localTerm]
    rw [hv]
  unfold dualCoefficient
  change _ * (∏ P ∈ s.val, localTerm P.val) = _
  rw [hp, he, Finset.prod_union hdis, hf, hf0]
  ac_rfl

private theorem residualSet_injective {moduli S} {D : ResidueData moduli S} {h₀ L}
    {A : Row D h₀ L} (a : Split S A.k A.f) :
    Function.Injective (residualSet a) := by
  intro s s' h
  obtain ⟨F, F₀, hF, hdis, he, _, h0, _, _⟩ := active_conditional A a s
  obtain ⟨F', F₀', hF', hdis', he', _, h0', _, _⟩ := active_conditional A a s'
  have hff : F = F' := Finset.ext fun P => (hF P).trans (hF' P).symm
  rw [residualSet_eq a s F F₀ hF hdis he (fun P hP => (h0 P hP).1),
    residualSet_eq a s' F' F₀' hF' hdis' he' (fun P hP => (h0' P hP).1)] at h
  apply Subtype.ext
  apply Finset.map_injective (f := (⟨Subtype.val, Subtype.val_injective⟩ : Moving A ↪ NonzeroIdeal))
  change activeIdeals s = activeIdeals s'
  rw [he, he', hff, h]

private abbrev FixedLabel (S : Set (Ideal Integer)) (I : NonzeroIdeal) :=
  Σ F : ↥(blockPrimes S I).powerset, F.val → Fin 3

private theorem card_fixedLabel (S : Set (Ideal Integer)) (I : NonzeroIdeal) :
    Fintype.card (FixedLabel S I) ≤ idealDivisorCount I ^ 2 := by
  classical
  let T := blockPrimes S I
  let enc (i : FixedLabel S I) (P : T) : Option (Fin 3) :=
    if hp : P.val ∈ i.1.val then some (i.2 ⟨P.val,hp⟩) else none
  have he : Function.Injective enc := by
    intro i j heq
    have hp (F : ↥T.powerset) : F.val ⊆ T := Finset.mem_powerset.mp F.property
    have hsub (u v : FixedLabel S I) (huv : enc u = enc v) : u.1.val ⊆ v.1.val := by
      intro P hP
      have he := congrFun huv ⟨P, hp u.1 hP⟩
      by_contra hn
      simp [enc, hP, hn] at he
    have hf : i.1 = j.1 := Subtype.ext (Finset.Subset.antisymm (hsub i j heq) (hsub j i heq.symm))
    rcases i with ⟨F,l⟩
    rcases j with ⟨G,l'⟩
    change F = G at hf
    subst G
    congr 1
    funext P
    have he := congrFun heq ⟨P.val, hp F P.property⟩
    simpa [enc, P.property] using he
  refine (Fintype.card_le_of_injective enc he).trans ?_
  simpa [T] using card_blockPrimes S I

private abbrev RefFrequency (L : Integer) := Integer ⧸ principal L
private abbrev RefResidue (L : Integer) := Integer ⧸ principal (fixedModulus L ^ 2)

private theorem fixedModulus_ne_zero (L : Integer) (hL : L ≠ 0) : fixedModulus L ^ 2 ≠ 0 := by
  have hr : ramifiedInteger ≠ 0 := by
    intro hz
    have h := Eis.ramified_prime.2.2.2.1
    simp [hz, normSquared] at h
  exact pow_ne_zero 2 (mul_ne_zero (pow_ne_zero 4 hr) (pow_ne_zero 2 hL))


private abbrev ExtractionClass {moduli S} (D : ResidueData moduli S) (L : Integer) (I : NonzeroIdeal) :=
  (RefFrequency L × RefResidue L) × FixedLabel S I × (SSubset D × UnitParity)

private theorem sum_extend_mul {α β : Type*} [Fintype α] [Fintype β]
    (e : α ↪ β) (s : α → ℂ) (T : β → ℂ) :
    (∑ i, s i * T (e i)) = ∑ j, Function.extend e s 0 j * T j := by
  classical
  let f (j : β) := Function.extend e s 0 j * T j
  calc
    _ = ∑ j ∈ Finset.univ.map e, f j := by
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun i _ => by simp [f, e.injective.extend_apply]
    _ = _ := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      have h : j ∉ Set.range e := by
        simpa [Finset.mem_map, Set.mem_range] using hj
      simp [f, Function.extend_apply' _ _ _ h]

private abbrev reflectResidue {moduli S} {D : ResidueData moduli S} {h₀ L}
    {A : Row D h₀ L} (s : AllowedSubset A) : RefResidue L :=
  Ideal.Quotient.mk _ (activeProduct (activeIdeals s))

private def allowedEmbedding {moduli S} {D : ResidueData moduli S} {h₀ L}
    {A : Row D h₀ L} (a : Split S A.k A.f) (I : NonzeroIdeal)
    (hI : I.val = a.t.val * a.g.val) :
    AllowedSubset A ↪ ↥(blockPrimes S I).powerset :=
  ⟨fun s => ⟨residualSet a s, Finset.mem_powerset.mpr (fun P hP =>
    let h := (residualSet_properties a s).1 P hP
    mem_blockPrimes.mpr ⟨h.1, h.2.1, hI.symm ▸ h.2.2⟩)⟩,
    fun _ _ h => residualSet_injective a (congrArg Subtype.val h)⟩

private abbrev SourceClass {moduli S} {D : ResidueData moduli S} {h₀ L} {A : Row D h₀ L}
    (a : Split S A.k A.f) :=
  RefFrequency L × (Σ s : AllowedSubset A, ↥(residualSet a s) → Fin 3) × (SSubset D × UnitParity)

private def classEmbedding {moduli S} {D : ResidueData moduli S} {h₀ L}
    {A : Row D h₀ L} (a : Split S A.k A.f) (I : NonzeroIdeal)
    (hI : I.val = a.t.val * a.g.val) :
    SourceClass a ↪ ExtractionClass D L I := by
  let q := allowedEmbedding a I hI
  let dep : (Σ s : AllowedSubset A, ↥(residualSet a s) → Fin 3) ↪ FixedLabel S I :=
    ⟨fun s => ⟨q s.1, s.2⟩, by
      rintro ⟨s,i⟩ ⟨s',i'⟩ he
      have hss := q.injective (congrArg Sigma.fst he)
      change s = s' at hss
      subst s'
      have hi : i = i' := eq_of_heq (Sigma.mk.inj he).2
      subst i'
      rfl⟩
  refine ⟨fun i => ((i.1, reflectResidue i.2.1.1), dep i.2.1, i.2.2), ?_⟩
  intro i j he
  exact Prod.ext (congrArg (fun x : ExtractionClass D L I => x.1.1) he) (Prod.ext
    (dep.injective (congrArg (fun x : ExtractionClass D L I => x.2.1) he))
    (congrArg (fun x : ExtractionClass D L I => x.2.2) he))

private theorem fixed_classes_budget {moduli S} (D : ResidueData moduli S) (t g I : NonzeroIdeal)
    (hI : I.val = t.val * g.val) (j : FixedLabel S I) :
    ∀ P ∈ j.1.val, P.val.IsPrime ∧ 1 ≤ idealNorm P ∧
      idealValuation P.val t + idealValuation P.val g ≠ 0 ∧
      (labeledChoice t g j.1.val j.2 P).allowed (fixedExponent t g P) := by
  intro P hp
  have h := mem_blockPrimes.mp (Finset.mem_powerset.mp j.1.property hp)
  refine ⟨h.1, by exact_mod_cast norm_pos P, ?_, ?_⟩
  · have hl : t.val * g.val ≤ P.val := hI ▸ h.2.2
    rcases h.1.mul_le.mp hl with ht | hg
    · have hp0 := (prime_le_iff h.1 P.property t).mp ht
      omega
    · have hp0 := (prime_le_iff h.1 P.property g).mp hg
      omega
  · simpa only [labeledChoice, dif_pos hp] using branchChoice_allowed t g P (j.2 ⟨P,hp⟩)



set_option maxHeartbeats 1000000 in
theorem extraction_conditional (transform : transformStatement) : extractionStatement := by
  classical
  intro h₀ θ hθ moduli S D L hL hLS hLev hGen
  obtain ⟨C₀, G, B, aF, cF, g₀, tF, d, hC₀, hcF, href, hrow⟩ :=
    transform h₀ θ hθ D L hL hLS hLev hGen
  have hh₀ : h₀ ≠ 0 := hθ.1.2
  let : Finite (RefFrequency L) := Symbols.finite_residue (elementIdeal L hL)
  letI : Fintype (RefFrequency L) := Fintype.ofFinite _
  let : Finite (RefResidue L) :=
    Symbols.finite_residue (elementIdeal (fixedModulus L ^ 2) (fixedModulus_ne_zero L hL))
  letI : Fintype (RefResidue L) := Fintype.ofFinite _
  let Ref := RefFrequency L × RefResidue L
  let dRef (i : Ref) := d (g₀ i.1 i.2)
  let beta (i : Ref) := fixedAdditiveFactor (cF i.1) (tF i.1 i.2)
  have hdRef (i : Ref) : ∃ C : ℝ, 0 ≤ C ∧ CoefficientBound C (dRef i) := by
    obtain ⟨C, _, hC, hd, _, _⟩ := (href i.1 i.2).2.2
    exact ⟨C, hC, hd⟩
  choose Dbound hDb hd using hdRef
  have hbeta (i : Ref) (h : Integer) : ‖beta i h‖ ≤ 1 := by
    change ‖phase _‖ ≤ 1
    rw [norm_phase]
  let κ (ℓ : RefFrequency L) := (fixedArgumentFactor h₀ (cF ℓ))⁻¹
  have hκ (ℓ) : 0 < κ ℓ := inv_pos.mpr (fixedArgumentFactor_pos h₀ _ hh₀ (hcF ℓ).1)
  let cCard : ℝ := Fintype.card Ref * Fintype.card (SSubset D × UnitParity)
  let C := (1 : ℝ) + C₀ + cCard + (∑ i : Ref, cuspPeriodNorm * Dbound i) + ∑ ℓ, κ ℓ
  have hS1 : 0 ≤ ∑ i : Ref, cuspPeriodNorm * Dbound i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (hDb i)
  have hS2 : 0 ≤ ∑ ℓ, κ ℓ := Finset.sum_nonneg fun ℓ _ => (hκ ℓ).le
  have hCC : 0 ≤ cCard := by positivity
  have hD (i : Ref) : cuspPeriodNorm * Dbound i ≤ C := by
    have hs : cuspPeriodNorm * Dbound i ≤ ∑ j : Ref, cuspPeriodNorm * Dbound j :=
      Finset.single_le_sum (fun j _ => mul_nonneg (norm_nonneg _) (hDb j)) (Finset.mem_univ i)
    unfold C
    linarith only [hs, hCC, hC₀, hS2]
  have hK (i : RefFrequency L) : κ i ≤ C :=
    (Finset.single_le_sum (fun j _ => (hκ j).le) (Finset.mem_univ i)).trans (by dsimp [C]; linarith)
  have hCpos : 0 < C := by unfold C; linarith
  refine ⟨C, hCpos, ?_⟩
  intro ξ f u v t g I hI H H₁ hH₁ hH
  let H₀ := H / ((idealNorm v : ℝ) ^ 2 * idealNorm t)
  let Rows := RowIndex (h₀ := h₀) (L := L) ξ f u v t g H H₁
  let Label := ExtractionClass D L I
  let F (i : Label) : Finset NonzeroIdeal := i.2.1.1.val
  let lab (i : Label) : F i → Fin 3 := i.2.1.2
  let a (i : Label) := labeledChoice t g (F i) (lab i)
  let FS (i : Label) : SSubset D := i.2.2.1
  let k (i : Label) : UnitParity := i.2.2.2
  have hp (i : Label) (P : NonzeroIdeal) (hP : P ∈ F i) : P.val.IsPrime :=
    (mem_blockPrimes.mp (Finset.mem_powerset.mp i.2.1.1.property hP)).1
  have hPS (i : Label) (P : NonzeroIdeal) (hP : P ∈ F i) : P.val ∉ S :=
    (mem_blockPrimes.mp (Finset.mem_powerset.mp i.2.1.1.property hP)).2.1
  let a₀ (i : Label) := branchWeight (F i) (FS i).val (a i)
  let Y₀ (i : Label) := branchScale (F i) (FS i).val (a i) (κ i.1.1) H₁
  let c (i : Label) := branchCoefficient D t g (F i) (FS i).val (a i) (k i) (hp i)
    (dRef i.1) (beta i.1)
  have hb (i : Label) : 0 ≤ a₀ i ∧ a₀ i ≤ 1 ∧ 0 < Y₀ i ∧
      a₀ i ^ 2 * Y₀ i ≤ C * H₀ ^ 2 * (idealNorm t : ℝ) ^ 2 * idealNorm g ∧
      ∀ z, ‖c i z‖ ≤ C * a₀ i * dualWeight z := by
    have hSNorm : 1 ≤ (idealNorm (primeProduct (FS i).val) : ℝ) := by
      exact_mod_cast (norm_pos (primeProduct (FS i).val))
    have h := band_scale_budget (F i) t g (a i) (fixed_classes_budget D t g I hI i.2.1)
      H₀ H₁ 1 (κ i.1.1) (idealNorm (primeProduct (FS i).val)) hH₁ hH one_pos (hκ _) hSNorm
    have h' : 0 ≤ a₀ i ∧ a₀ i ≤ 1 ∧ 0 < Y₀ i ∧
        a₀ i ^ 2 * Y₀ i ≤ κ i.1.1 * H₀ ^ 2 * (idealNorm t : ℝ) ^ 2 * idealNorm g := by
      simpa only [div_one, a₀, Y₀, branchWeight, branchScale] using h
    refine ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.trans ?_, fun z => ?_⟩
    · gcongr
      exact hK _
    · refine (branchCoefficient_bound D t g _ _ _ _ (hp i) (hPS i)
          (fun P hP => (fixed_classes_budget D t g I hI i.2.1 P hP).2.2.2)
          (extraction_disjoint D _ _ _ (hPS i)) _ (hDb _) _ _ (hd _) (hbeta _) z).trans ?_
      change (cuspPeriodNorm * Dbound i.1) * a₀ i * dualWeight z ≤ _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hD _) h'.1)
        (by unfold dualWeight; positivity)
  let splitRow (A : Rows) : Split S A.val.k A.val.f := Classical.choose A.property.2.2.2
  have hSplit (A : Rows) : (splitRow A).t = t ∧ (splitRow A).g = g :=
    ⟨(Classical.choose_spec A.property.2.2.2).2.2.1,
      (Classical.choose_spec A.property.2.2.2).2.2.2.1⟩
  let emb (A : Rows) : SourceClass (splitRow A) ↪ Label :=
    classEmbedding (splitRow A) I ((hSplit A).1.symm ▸ (hSplit A).2.symm ▸ hI)
  choose scal hscal hConv hEq using hrow
  let coeff (A : Rows) (j : SourceClass (splitRow A)) :=
    let i := emb A j
    if labelValid t g (F i) (lab i) then
      scal A.val j.1 j.2.1.1 * branchScalar (rowM A).val.val (F i) (FS i).val (a i) (k i)
    else 0
  let scalar (i : Label) (A : Rows) := Function.extend (emb A) (coeff A) 0 i
  have hsBound (i : Label) (A : Rows) : ‖scalar i A‖ ≤ C := by
    have hC : C₀ ≤ C := by dsimp [C]; linarith
    unfold scalar
    by_cases h : i ∈ Set.range (emb A)
    · obtain ⟨j, rfl⟩ := h
      rw [(emb A).injective.extend_apply]
      dsimp only [coeff]
      split
      · rw [_root_.norm_mul]
        exact ((mul_le_of_le_one_right (norm_nonneg _) (quadratic_norm_le_one D (rowM A).val _)).trans
          (hscal _ _ _)).trans hC
      · simpa using hC₀.trans hC
    · simpa [Function.extend_apply' _ _ _ h] using hC₀.trans hC
  let e : Label ≃ Fin (Fintype.card Label) := Fintype.equivFin _
  refine ⟨Fintype.card Label, fun i => a₀ (e.symm i), fun i => Y₀ (e.symm i),
    fun i => c (e.symm i), fun i => scalar (e.symm i), ?_, fun i => hb (e.symm i),
    fun i A => hsBound (e.symm i) A, ?_⟩
  · have hcard : (Fintype.card (FixedLabel S I) : ℝ) ≤ (idealDivisorCount I : ℝ) ^ 2 := by
      exact_mod_cast card_fixedLabel S I
    have heCard : (Fintype.card Label : ℝ) =
        cCard * (Fintype.card (FixedLabel S I) : ℝ) := by
      unfold Label ExtractionClass cCard Ref
      simp only [Fintype.card_prod, Nat.cast_mul]
      ring
    rw [heCard]
    exact mul_le_mul (by unfold C; linarith : cCard ≤ C) hcard (by positivity) hCpos.le
  · intro A R V X
    let m := (rowM A).val
    let Y (i : Label) := (Y₀ i / X.val) * ((idealNorm m.val : ℝ) / H₁) ^ 2
    let series (i : Label) := ∑' z, newTerm m (c i) (Y i) V z
    constructor
    · intro j
      change Summable (newTerm m (c (e.symm j)) (Y (e.symm j)) V)
      exact branch_series_summable D m _ _ _ (mul_nonneg hCpos.le (hb _).1)
        (by unfold Y; have := (hb (e.symm j)).2.2.1; have := X.property
            have := norm_pos m.val; positivity)
        ((hb (e.symm j)).2.2.2.2) R V
    change tValue D ξ A.val.k f V X = ∑ j : Fin _, scalar (e.symm j) A * series (e.symm j)
    rw [← e.sum_comp]
    simp only [Equiv.symm_apply_apply]
    change _ = ∑ i : Label, scalar i A * series i
    letI : Finite (AllowedSubset A.val) := Finite.of_injective
      (allowedEmbedding (splitRow A) I ((hSplit A).1.symm ▸ (hSplit A).2.symm ▸ hI))
      (allowedEmbedding (splitRow A) I ((hSplit A).1.symm ▸ (hSplit A).2.symm ▸ hI)).injective
    letI : Fintype (AllowedSubset A.val) := Fintype.ofFinite _
    rw [← sum_extend_mul (emb A) (coeff A) series]
    have hrewrite : tValue D ξ A.val.k f V X = tValue D A.val.ξ A.val.k A.val.f V X :=
      congrArg₂ (fun (η : ResidueCharacter D) (f' : GoodIdeal S) => tValue D η A.val.k f' V X)
        A.property.1.symm A.property.2.1.symm
    rw [hrewrite, (hEq A.val R V X).2]
    simp only [finsum_eq_sum_of_fintype, SourceClass, Fintype.sum_prod_type, Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro ℓ _
    apply Finset.sum_congr rfl
    intro s _
    let F₀ := residualSet (splitRow A) s
    let rho := reflectResidue s
    let i : Ref := (ℓ, rho)
    have hparts := residualSet_properties (splitRow A) s
    have hden : denominator (cF ℓ) (activeIdeals s) =
        cF ℓ * (normalizedGenerator m.val * activeProduct F₀) := by
      rw [denominator, hparts.2.1]
      rfl
    have hdcoef (h : Integer) :
        dualCoefficient s (dRef i) (beta i) h =
          (dRef i h * angular (cuspFrequency h) * beta i h *
            ∏ P ∈ F₀, localFactor P (fixedExponent t g P) (Ideal.Quotient.mk P.val h)) *
            quadraticSymbol m.val h := by
      simpa only [(hSplit A).1, (hSplit A).2, F₀, m, rowM, splitRow] using
        hparts.2.2 (dRef i) (beta i) h
    have ht (h : NonzeroIndex) :
        dualCoefficient s (dRef i) (beta i) h.val *
            sharp V (testArgument h₀ (denominator (cF ℓ) (activeIdeals s)) h.val X.val) /
            (Real.sqrt (normSquared (cuspFrequency h.val)) : ℂ) =
          reflectedBase (dRef i) (beta i) h.val * quadraticSymbol m.val h.val *
            sharp V (testArgument h₀ (cF ℓ * (normalizedGenerator m.val * activeProduct F₀)) h.val X.val) *
              ∏ P ∈ F₀, localFactor P (fixedExponent t g P) (Ideal.Quotient.mk P.val h.val) := by
      rw [hdcoef, hden, reflectedBase]
      ring
    change scal A.val ℓ s * (∑' h : NonzeroIndex,
      dualCoefficient s (dRef i) (beta i) h.val *
        sharp V (testArgument h₀ (denominator (cF ℓ) (activeIdeals s)) h.val X.val) /
          (Real.sqrt (normSquared (cuspFrequency h.val)) : ℂ)) = _
    simp_rw [ht]
    have hsum := fixed_active_expansion D t g F₀ (fun P hP => (hparts.1 P hP).1)
      (fun P hP => (hparts.1 P hP).2.1) h₀ (cF ℓ) hh₀ (hcF ℓ).1 H₁ X.val hH₁ X.property
      (Dbound i) (dRef i) (beta i) (hd i) m V
      (by simp_rw [← ht]; exact (hEq A.val R V X).1 ℓ s)
    rw [hsum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro lab₀ _
    rw [Finset.mul_sum]
    simp only [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro fs₀ _
    apply Finset.sum_congr rfl
    intro u₀ _
    apply Finset.sum_congr rfl
    intro parity₀ _
    let k₀ : SSubset D × UnitParity := (fs₀, u₀, parity₀)
    let j : SourceClass (splitRow A) := (ℓ, ⟨s, lab₀⟩, k₀)
    let b₀ := branchScalar m.val F₀ fs₀.val (labeledChoice t g F₀ lab₀) k₀.2
    let s₀ := series (emb A j)
    change scal A.val ℓ s * (if labelValid t g F₀ lab₀ then b₀ * s₀ else 0) =
      (if labelValid t g F₀ lab₀ then scal A.val ℓ s * b₀ else 0) * s₀
    by_cases hv : labelValid t g F₀ lab₀ <;> simp [hv, mul_assoc]

end
end LocalUniformity.Eisenstein.ZExtract

theorem _root_.«LocalUniformity».«Eisenstein».«ZExtract».«active» : _root_.«LocalUniformity».«Eisenstein».«ZExtractSpec».«activeStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZExtract».«active_conditional»
theorem _root_.«LocalUniformity».«Eisenstein».«ZExtract».«extraction» : _root_.«LocalUniformity».«Eisenstein».«ZExtractSpec».«extractionStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZExtract».«extraction_conditional» (@_root_.«LocalUniformity».«Eisenstein».«Reflect».«transform»)
theorem _root_.«LocalUniformity».«Eisenstein».«ZExtract».«scale» : _root_.«LocalUniformity».«Eisenstein».«ZExtractSpec».«scaleStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZExtract».«scale_conditional»
theorem _root_.«LocalUniformity».«Eisenstein».«ZExtract».«split» : _root_.«LocalUniformity».«Eisenstein».«ZExtractSpec».«splitStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZExtract».«split_conditional»
