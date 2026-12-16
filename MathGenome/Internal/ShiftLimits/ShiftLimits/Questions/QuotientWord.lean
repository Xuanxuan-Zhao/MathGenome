import MathGenome.Internal.ShiftLimits.ShiftLimits.Questions.GrowingTests
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.BitRules
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Questions.QuotientWord
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open MeasureTheory Filter
open scoped ENNReal Nat Topology

namespace ShiftLimits

open QuotientWordSpec

noncomputable section

abbrev quotientLetter := @QuotientWordSpec.quotientLetter
abbrev strippedPart := @QuotientWordSpec.strippedPart
abbrev quotientRevealModulus := @QuotientWordSpec.quotientRevealModulus
abbrev quotientExceptional := @QuotientWordSpec.quotientExceptional
abbrev quotientRevealExponent := @QuotientWordSpec.quotientRevealExponent
abbrev quotientExceptionalCost := @QuotientWordSpec.quotientExceptionalCost

private def residueHom {G H : Type*} [CommGroup G] [Group H]
    (q : ℕ+) (P : (ZMod (q : ℕ))ˣ → G) (f : G →* H)
    (hf : multiplicativityDefect q P ≤ f.ker) : (ZMod (q : ℕ))ˣ →* H := by
  have hm (u v) : f (P (u * v)) = f (P u) * f (P v) := by
    have hk : P u * P v * (P (u * v))⁻¹ ∈ f.ker :=
      hf (Subgroup.subset_closure ⟨u, v, rfl⟩)
    exact (eq_of_mul_inv_eq_one (by simpa only [MonoidHom.mem_ker, map_mul, map_inv] using hk)).symm
  exact { toFun := f ∘ P
          map_one' := by simpa only [Function.comp_apply, one_mul, left_eq_mul] using hm 1 1
          map_mul' := hm }

theorem homomorphicQuotientMinimal : homomorphicQuotientMinimalStatement := by
  intro G H _ _ q P f
  refine ⟨fun hf => ⟨residueHom q P f hf, fun _ => rfl⟩, ?_⟩
  rintro ⟨χ, hχ⟩
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨u, v, rfl⟩
  change f (P u * P v * (P (u * v))⁻¹) = 1
  simp only [map_mul f, map_inv f, ← hχ]
  rw [map_mul, mul_inv_cancel]

private def quotientResidueHom {G : Type*} [CommGroup G] (q : ℕ+)
    (P : (ZMod (q : ℕ))ˣ → G) : (ZMod (q : ℕ))ˣ →* QuotientAlphabet q P :=
  residueHom q P (QuotientGroup.mk' _) (fun g hg => (QuotientGroup.eq_one_iff g).2 hg)

theorem homomorphicQuotient : homomorphicQuotientStatement := by
  intro G _ q P
  exact ⟨quotientResidueHom q P, fun _ => rfl⟩

private theorem strippedCoprime (q : ℕ+) (n : ℕ) : (strippedPart q n).Coprime (q : ℕ) := by
  apply Nat.coprime_prod_left_iff.mpr
  intro p hp
  obtain ⟨hp, hq⟩ := Finset.mem_filter.mp hp
  exact ((Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mpr hq).pow_left _

private theorem quotientLetter_eq {G : Type*} [CommGroup G] (q : ℕ+)
    (P : (ZMod (q : ℕ))ˣ → G) (n : ℕ) :
    quotientLetter q P n =
      quotientResidueHom q P (ZMod.unitOfCoprime (strippedPart q n) (strippedCoprime q n)) := by
  classical
  let s := n.primeFactors.filter (fun p => ¬p ∣ (q : ℕ))
  have hc (p : s) : (p : ℕ).Coprime (q : ℕ) := by
    obtain ⟨hp, hq⟩ := Finset.mem_filter.mp p.property
    exact (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mpr hq
  let u (p : s) := ZMod.unitOfCoprime p (hc p)
  have hu : (∏ p : s, u p ^ n.factorization p) =
      ZMod.unitOfCoprime (strippedPart q n) (strippedCoprime q n) := by
    apply Units.ext
    simp only [Units.coe_prod, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, u]
    unfold strippedPart QuotientWordSpec.strippedPart
    rw [Nat.cast_prod]
    simp only [Nat.cast_pow]
    exact Finset.prod_attach s (fun p : ℕ => (p : ZMod (q : ℕ)) ^ n.factorization p)
  rw [← hu, map_prod]
  simp only [map_pow]
  change QuotientGroup.mk' _ (n.factorization.prod _) = _
  rw [Nat.prod_factorization_eq_prod_primeFactors, map_prod]
  have hf (p : ℕ) (hp : p ∈ n.primeFactors) :
      p ∈ s ↔ p.Coprime (q : ℕ) := by
    simp [s, hp, (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd]
  calc
    _ = ∏ p ∈ s, QuotientGroup.mk' (multiplicativityDefect q P)
        (primeResidueValue q P p ^ n.factorization p) := by
          symm
          apply Finset.prod_subset
          · exact Finset.filter_subset _ _
          · intro p hp hps
            simp [GrowingTestsSpec.primeResidueValue, mt (hf p hp).mpr hps]
    _ = _ := by
      rw [← Finset.prod_attach]
      apply Finset.prod_congr rfl
      intro p _
      simp only [GrowingTestsSpec.primeResidueValue, dite_eq_left (hc p), map_pow]
      rfl

theorem quotientLetterStripped : quotientLetterStrippedStatement := by
  intro G _ q P
  exact ⟨quotientResidueHom q P, fun n _ => strippedCoprime q n, fun _ => rfl,
    fun n _ => quotientLetter_eq q P n⟩

private def removedPart (q : ℕ+) (n : ℕ) : ℕ :=
  ∏ p ∈ (q : ℕ).primeFactors, p ^ n.factorization p

private theorem removed_mul_stripped (q : ℕ+) {n : ℕ} (hn : n ≠ 0) :
    removedPart q n * strippedPart q n = n := by
  classical
  have he : n.primeFactors.filter (fun p => p ∣ (q : ℕ)) =
      (q : ℕ).primeFactors.filter (fun p => p ∈ n.primeFactors) := by
    ext p
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hp, hd⟩ => ⟨(Nat.prime_of_mem_primeFactors hp).mem_primeFactors hd q.ne_zero, hp⟩,
      fun ⟨hp, hn⟩ => ⟨hn, Nat.dvd_of_mem_primeFactors hp⟩⟩
  have hr : (∏ p ∈ n.primeFactors.filter (fun p => p ∣ (q : ℕ)), p ^ n.factorization p) =
      removedPart q n := by
    rw [he]
    exact Finset.prod_subset (Finset.filter_subset _ _) (fun p _ hp => by
      have hh : p ∉ n.primeFactors := fun hh => hp (Finset.mem_filter.mpr ⟨‹_›, hh⟩)
      have hz : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hh
      simp [hz])
  unfold strippedPart QuotientWordSpec.strippedPart
  rw [← hr, Finset.prod_filter_mul_prod_filter_not]
  exact (Nat.prod_primeFactors_pow_factorization hn).symm

private theorem stripped_modEq (q : ℕ+) (b : ℕ) {a c : ℕ} (ha : 0 < a) (hc : 0 < c)
    (h : a ≡ c [MOD quotientRevealModulus q b])
    (hg : ∀ p ∈ (q : ℕ).primeFactors, ¬ p ^ b ∣ a) :
    strippedPart q a ≡ strippedPart q c [MOD (q : ℕ)] := by
  have he (p : ℕ) (hp : p ∈ (q : ℕ).primeFactors) : a.factorization p = c.factorization p := by
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hd : p ^ b ∣ quotientRevealModulus q b :=
      (Finset.dvd_prod_of_mem (fun p : ℕ => p ^ b) hp).trans (dvd_mul_left _ _)
    have hh (k : ℕ) (hk : k ≤ b) :
        k ≤ a.factorization p ↔ k ≤ c.factorization p := by
      rw [← hprime.pow_dvd_iff_le_factorization ha.ne', ← hprime.pow_dvd_iff_le_factorization hc.ne']
      exact h.dvd_iff ((pow_dvd_pow p hk).trans hd)
    have hb₁ : a.factorization p < b :=
      lt_of_not_ge fun hb => hg p hp ((hprime.pow_dvd_iff_le_factorization ha.ne').2 hb)
    have hb₂ : c.factorization p < b := lt_of_not_ge fun hb => hb₁.not_ge ((hh b le_rfl).2 hb)
    exact le_antisymm ((hh _ hb₁.le).1 le_rfl) ((hh _ hb₂.le).2 le_rfl)
  have hr : removedPart q a = removedPart q c :=
    Finset.prod_congr rfl fun p hp => by rw [he p hp]
  have hd : removedPart q a * (q : ℕ) ∣ quotientRevealModulus q b := by
    unfold quotientRevealModulus QuotientWordSpec.quotientRevealModulus
    rw [mul_comm (removedPart q a)]
    apply Nat.mul_dvd_mul_left
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    exact pow_dvd_pow p (le_of_lt (lt_of_not_ge fun hb =>
      hg p hp (((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization ha.ne').2 hb)))
  have h' := h.of_dvd hd
  have h'' : removedPart q a * strippedPart q a ≡
      removedPart q a * strippedPart q c [MOD removedPart q a * (q : ℕ)] := by
    calc
      _ = a := removed_mul_stripped q ha.ne'
      _ ≡ c [MOD removedPart q a * (q : ℕ)] := h'
      _ = _ := ((congrArg (· * strippedPart q c) hr).trans (removed_mul_stripped q hc.ne')).symm
  apply Nat.ModEq.mul_left_cancel' _ h''
  exact Finset.prod_ne_zero_iff.mpr fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero

theorem quotientWordDecode : quotientWordDecodeStatement := by
  classical
  intro G _ q P b m
  let good (r : ZMod (quotientRevealModulus q b)) :=
    ∃ n : ℕ, 0 < n ∧ n ∉ quotientExceptional q b m ∧ (n : ZMod (quotientRevealModulus q b)) = r
  refine ⟨fun r => if h : good r then arithmeticWord (quotientLetter q P) m h.choose else 1, ?_⟩
  intro n hn hg
  have hgood : good (n : ZMod (quotientRevealModulus q b)) := ⟨n, hn, hg, rfl⟩
  change _ = (if h : good _ then _ else _)
  rw [dite_eq_left hgood]
  funext i
  change quotientLetter q P (n + i) = quotientLetter q P (hgood.choose + i)
  have hmod := (ZMod.natCast_eq_natCast_iff _ _ _).mp hgood.choose_spec.2.2.symm
  have hstrip := stripped_modEq q b (a := n + i) (c := hgood.choose + i)
    (by omega) (Nat.add_pos_left hgood.choose_spec.1 _)
    (hmod.add_right i) (fun p hp hd => hg ⟨i, p, hp, hd⟩)
  simp only [quotientLetter_eq]
  congr 1
  apply Units.ext
  simpa only [ZMod.coe_unitOfCoprime] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hstrip

private theorem uniformPrefix_shifted_dvd (N : ℕ+) (d i : ℕ) (hd : 0 < d) :
    (uniformPrefix N : Measure ℕ).real {n | d ∣ n + i} ≤ (d : ℝ)⁻¹ + (N : ℝ)⁻¹ := by
  classical
  let s := Finset.Icc 1 (N : ℕ)
  let t := s.filter (fun n => d ∣ n + i)
  have hcard : t.card ≤ (N : ℕ) / d + 1 := by
    rw [← Finset.card_range ((N : ℕ) / d + 1)]
    apply Finset.card_le_card_of_injOn (fun n : ℕ => n / d)
      (t := Finset.range ((N : ℕ) / d + 1))
    · intro n hn
      have hn' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hn'))
    · intro a ha c hc he
      have ha' := (Finset.mem_filter.mp ha).2
      have hc' := (Finset.mem_filter.mp hc).2
      have hm : a ≡ c [MOD d] :=
        (Nat.ModEq.add_right_cancel' i ((ha'.modEq_zero_nat).trans hc'.zero_modEq_nat))
      have hae := Nat.mod_add_div a d
      have hce := Nat.mod_add_div c d
      change a % d = c % d at hm
      change a / d = c / d at he
      rw [hm, he] at hae
      exact hae.symm.trans hce
  have hs : s.card = (N : ℕ) := by simp [s, Nat.card_Icc]
  have ht : (t : Set ℕ) = Set.Icc 1 (N : ℕ) ∩ {n | d ∣ n + i} := by
    ext n
    simp [t, s]
  change (ProbabilityTheory.uniformOn (Set.Icc 1 (N : ℕ)) {n | d ∣ n + i}).toReal ≤ _
  rw [ProbabilityTheory.uniformOn, ProbabilityTheory.cond_apply (by measurability), ← ht]
  have hco : (s : Set ℕ) = Set.Icc 1 (N : ℕ) := by simp [s]
  rw [← hco, Measure.count_apply_finset, Measure.count_apply_finset, hs,
    ENNReal.toReal_mul, ENNReal.toReal_inv]
  simp only [ENNReal.toReal_natCast]
  have hN : (0 : ℝ) < (N : ℝ) := by exact_mod_cast N.pos
  have hc : (t.card : ℝ) ≤ (N : ℝ) / d + 1 := by
    calc
      _ ≤ ((↑N : ℕ) / d : ℕ) + (1 : ℝ) := by exact_mod_cast hcard
      _ ≤ _ := by gcongr; exact Nat.cast_div_le
  calc
    _ ≤ (N : ℝ)⁻¹ * ((N : ℝ) / d + 1) := by gcongr
    _ = _ := by field_simp

theorem quotientExceptionalProbability : quotientExceptionalProbabilityStatement := by
  classical
  intro q N b m
  let μ : Measure ℕ := uniformPrefix N
  let E (i : Fin m) (p : ℕ) : Set ℕ := {n | p ^ b ∣ n + (i : ℕ)}
  have he : quotientExceptional q b m = ⋃ i : Fin m, ⋃ p ∈ (q : ℕ).primeFactors, E i p := by
    ext n
    simp only [quotientExceptional, QuotientWordSpec.quotientExceptional, Set.mem_ofPred_eq,
      Set.mem_iUnion, E, exists_prop]
  change μ.real (quotientExceptional q b m) ≤ _
  rw [he]
  calc
    _ ≤ ∑ i : Fin m, μ.real (⋃ p ∈ (q : ℕ).primeFactors, E i p) :=
      measureReal_iUnion_fintype_le _
    _ ≤ ∑ i : Fin m, ∑ p ∈ (q : ℕ).primeFactors, (((2 : ℝ) ^ b)⁻¹ + (N : ℝ)⁻¹) := by
      apply Finset.sum_le_sum
      intro i _
      refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
      refine (uniformPrefix_shifted_dvd N (p ^ b) i
        (pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)).trans ?_
      push_cast
      gcongr
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    _ = _ := by simp; ring

private theorem quotientRevealModulus_pos (q : ℕ+) (b : ℕ) :
    0 < quotientRevealModulus q b :=
  Nat.mul_pos q.pos (Finset.prod_pos fun _ hp =>
    pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)

/-- The payload width used in the exceptional cost admits an injective binary code. -/
theorem quotientLetterBinaryCode {G : Type*} [CommGroup G] [Finite G]
    (q : ℕ+) (P : (ZMod (q : ℕ))ˣ → G) :
    Nonempty (QuotientAlphabet q P ↪
      (Fin ⌈Real.logb 2 (Nat.card (QuotientAlphabet q P) : ℝ)⌉₊ → Bool)) := by
  let α := QuotientAlphabet q P
  let w := ⌈Real.logb 2 (Nat.card α : ℝ)⌉₊
  let := Fintype.ofFinite α
  have hcard : Nat.card α ≤ 2 ^ w := by
    have hp : (0 : ℝ) < (Nat.card α : ℝ) := by exact_mod_cast Nat.card_pos
    have hw := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hp).mp
      (Nat.le_ceil (Real.logb 2 (Nat.card α : ℝ)))
    rw [Real.rpow_natCast] at hw
    exact Nat.cast_le.mp (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hw :
      (Nat.card α : ℝ) ≤ ((2 ^ w : ℕ) : ℝ))
  apply Function.Embedding.nonempty_of_card_le
  change Fintype.card α ≤ Fintype.card (Fin w → Bool)
  have hb : Nat.card Bool = 2 := by simp [Nat.card_eq_fintype_card]
  simpa only [← Nat.card_eq_fintype_card, Nat.card_fun, Nat.card_fin, hb] using hcard

private theorem fibreEntropyBound {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (A : ℕ → α) (S : Set ℕ) (k : ℕ)
    (hcard : {y : α | μ (S ∩ A ⁻¹' {y}) ≠ 0}.ncard ≤ k) :
    (μ S).toReal * entropyBits (fun y => (μ (S ∩ A ⁻¹' {y})).toReal / (μ S).toReal)
      ≤ (μ S).toReal * Real.logb 2 k := by
  by_cases hS : μ S = 0
  · simp [hS]
  let ν := ProbabilityTheory.cond μ S
  let : IsProbabilityMeasure ν := ProbabilityTheory.cond_isProbabilityMeasure hS
  let p := OrdinaryV89.ApEntropyDefsSpec.letterLaw ν A
  have hp := OrdinaryV89.letterLaw_isProbabilityVector ν (measurable_of_countable A)
  change OrdinaryV89.ApEntropyDefsSpec.IsProbabilityVector p at hp
  have he (y : α) : p y = (μ (S ∩ A ⁻¹' {y})).toReal / (μ S).toReal := by
    simp [p, ν, OrdinaryV89.ApEntropyDefsSpec.letterLaw,
      ProbabilityTheory.cond_apply (s := S) MeasurableSet.of_discrete, ENNReal.toReal_mul,
      ENNReal.toReal_inv, div_eq_mul_inv, mul_comm]
  simp_rw [← he]
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  refine (entropySupportBound hp).trans ?_
  have hsub : Function.support p ⊆ {y : α | μ (S ∩ A ⁻¹' {y}) ≠ 0} := by
    intro y hy
    change p y ≠ 0 at hy
    exact fun hz => hy (by simp [he, hz])
  have hn : (Function.support p).Nonempty := by
    by_contra! hh
    have hz : ∀ y, p y = 0 := fun y => by
      by_contra hy
      have hys : y ∈ Function.support p := hy
      rw [hh] at hys
      exact hys
    simpa [hz] using hp.2
  exact div_le_div_of_nonneg_right (Real.log_le_log
    (by exact_mod_cast (hn.ncard_pos))
    (by exact_mod_cast (Set.ncard_le_ncard hsub).trans hcard))
    (Real.log_nonneg (by norm_num))

theorem quotientWordEntropyBound : quotientWordEntropyBoundStatement := by
  classical
  intro G _ _ q P N b m
  let α := Fin m → QuotientAlphabet q P
  let : MeasurableSpace α := ⊤
  let : MeasurableSingletonClass α := ⟨fun _ => trivial⟩
  let μ : Measure ℕ := uniformPrefix N
  let E := quotientExceptional q b m
  let A : ℕ → α := arithmeticWord (quotientLetter q P) m
  let B (n : ℕ) : Bool := decide (n ∈ E)
  have hA : Measurable A := measurable_of_countable _
  have hB : Measurable B := measurable_of_countable _
  let M := quotientRevealModulus q b
  have hM : 0 < M := quotientRevealModulus_pos q b
  let : NeZero M := ⟨hM.ne'⟩
  obtain ⟨decode, hd⟩ := quotientWordDecode q P b m
  have hnull : μ {n | ¬ 0 < n} = 0 := by
    change ProbabilityTheory.uniformOn (Set.Icc 1 (N : ℕ)) _ = 0
    rw [ProbabilityTheory.uniformOn, ProbabilityTheory.cond_apply (by measurability)]
    have hdis : Set.Icc 1 (N : ℕ) ∩ {n | ¬ 0 < n} = ∅ := by
      ext n
      simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        iff_false]
      omega
    rw [hdis, measure_empty, mul_zero]
  have hgood : {y : α | μ (B ⁻¹' {false} ∩ A ⁻¹' {y}) ≠ 0}.ncard ≤ M := by
    have hsub : {y : α | μ (B ⁻¹' {false} ∩ A ⁻¹' {y}) ≠ 0} ⊆ Set.range decode := by
      intro y hy
      by_contra hz
      apply hy
      refine measure_mono_null (fun n hn => ?_) hnull
      intro hp
      have hnE : n ∉ E := by simpa [B] using hn.1
      have hnA : A n = y := hn.2
      exact hz ⟨(n : ZMod M), (hd n hp hnE).symm.trans hnA⟩
    have hcM : Nat.card (ZMod M) = M := by rw [Nat.card_eq_fintype_card, ZMod.card]
    refine (Set.ncard_le_ncard hsub).trans ?_
    rw [← hcM, ← Set.image_univ, ← Set.ncard_univ]
    exact Set.ncard_image_le
  have hbad : {y : α | μ (B ⁻¹' {true} ∩ A ⁻¹' {y}) ≠ 0}.ncard ≤ Nat.card α :=
    Set.ncard_le_card _
  have hchain := conditionalEntropyChainRule μ (G := ⊥) bot_le hB hA
  rw [conditionalEntropyBot μ (hB.prodMk hA), conditionalEntropyBot μ hB, bot_sup_eq] at hchain
  have hdet := conditionalEntropyDetermined μ (G := ⊥) bot_le (hB.prodMk hA)
    (by rw [bot_sup_eq]; exact measurable_snd.comp (comap_measurable _))
  change EntropySpec.conditionalEntropyBits μ ⊥ A ≤ _ at hdet
  rw [conditionalEntropyBot μ hA, conditionalEntropyBot μ (hB.prodMk hA), hchain] at hdet
  have hcond : EntropySpec.conditionalEntropyGivenBits μ A B ≤
      Real.logb 2 M + (μ E).toReal * Real.logb 2 (Nat.card α) := by
    rw [conditionalEntropyGivenFibres μ hA hB, Fintype.sum_bool]
    have hf := fibreEntropyBound μ A (B ⁻¹' {false}) M hgood
    have ht := fibreEntropyBound μ A (B ⁻¹' {true}) (Nat.card α) hbad
    have he : B ⁻¹' {true} = E := by ext n; simp [B]
    rw [he] at ht ⊢
    have hf' : (μ (B ⁻¹' {false})).toReal * Real.logb 2 M ≤ Real.logb 2 M := by
      have h1 : (μ (B ⁻¹' {false})).toReal ≤ 1 := by
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top
          (prob_le_one (μ := μ) (s := B ⁻¹' {false}))
      exact mul_le_of_le_one_left
        (Real.logb_nonneg (by norm_num) (by exact_mod_cast hM)) h1
    linarith
  have hbool : letterEntropyBits μ B ≤ 1 := by
    refine (letterEntropyRangeBound μ hB).2.trans ?_
    by_cases hz : (Set.range B).ncard = 0
    · simp [hz]
    have hc : (Set.range B).ncard ≤ 2 := by simpa using (Set.range B).ncard_le_card
    have := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hz)
      (show ((Set.range B).ncard : ℝ) ≤ 2 by exact_mod_cast hc)
    exact (div_le_one (Real.log_pos (by norm_num))).mpr this
  have hcard : Real.logb 2 (Nat.card α : ℝ) =
      (m : ℝ) * Real.logb 2 (Nat.card (QuotientAlphabet q P) : ℝ) := by
    simp [α, Nat.card_fun, Real.logb_pow]
  change letterEntropyBits μ A ≤ Real.logb 2 M + 1 + quotientExceptionalCost q P N b m
  have hpayload : (μ E).toReal * Real.logb 2 (Nat.card α : ℝ) ≤
      quotientExceptionalCost q P N b m := by
    rw [hcard]
    change _ ≤ (μ E).toReal * (m *
      (⌈Real.logb 2 (Nat.card (QuotientAlphabet q P) : ℝ)⌉₊ : ℝ))
    gcongr
    exact Nat.le_ceil _
  change letterEntropyBits μ A ≤ letterEntropyBits μ B + conditionalEntropyGivenBits μ A B at hdet
  linarith

private theorem eventually_logSampleSize (p : ℝ → Prop) (hp : ∀ᶠ x in atTop, p x) :
    ∃ N₀ : ℕ, ∀ (N : ℕ+), N₀ ≤ (N : ℕ) → p (logSampleSize N) := by
  have ht : Tendsto (fun N : ℕ => Real.logb 2 (N : ℝ)) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (ht.eventually hp)
  exact ⟨N₀, fun N hN => hN₀ (N : ℕ) hN⟩

private theorem sampleSize_rpow (N : ℕ+) : (2 : ℝ) ^ logSampleSize N = (N : ℝ) :=
  Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast N.pos)

private theorem exceptionalCost_bound {G : Type*} [CommGroup G] [Finite G]
    (q : ℕ+) (P : (ZMod (q : ℕ))ˣ → G) (D : ℝ) (N : ℕ+) (m : ℕ)
    (hL : 1 ≤ logSampleSize N) (hm : (m : ℝ) ≤ (logSampleSize N) ^ D) :
    quotientExceptionalCost q P N (quotientRevealExponent D N) m ≤
      ((q : ℕ).primeFactors.card *
        (⌈Real.logb 2 (Nat.card (QuotientAlphabet q P) : ℝ)⌉₊ : ℝ)) *
        ((logSampleSize N) ^ (-(4 : ℝ)) +
          (logSampleSize N) ^ (2 * D) * Real.exp (-Real.log 2 * logSampleSize N)) := by
  let L := logSampleSize N
  let b := quotientRevealExponent D N
  let C : ℝ := (q : ℕ).primeFactors.card
  let T : ℝ := (⌈Real.logb 2 (Nat.card (QuotientAlphabet q P) : ℝ)⌉₊ : ℝ)
  have hT : 0 ≤ T := Nat.cast_nonneg _
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hb : (2 * D + 4) * Real.logb 2 L ≤ (b : ℝ) := Nat.le_ceil _
  have hpow : L ^ (2 * D + 4) ≤ (2 : ℝ) ^ b := by
    rw [← Real.rpow_natCast]
    have he : L ^ (2 * D + 4) = (2 : ℝ) ^ ((2 * D + 4) * Real.logb 2 L) := by
      rw [mul_comm (2 * D + 4) (Real.logb 2 L),
        Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) hLpos]
    rw [he]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hb
  have hinv : ((2 : ℝ) ^ b)⁻¹ ≤ (L ^ (2 * D + 4))⁻¹ :=
    inv_anti₀ (Real.rpow_pos_of_pos hLpos _) hpow
  have hN : (N : ℝ)⁻¹ = Real.exp (-Real.log 2 * L) := by
    rw [← sampleSize_rpow N, Real.rpow_def_of_pos (by norm_num), neg_mul, Real.exp_neg]
  change ((uniformPrefix N : Measure ℕ) (quotientExceptional q b m)).toReal * (m * T)
    ≤ C * T * _
  calc
    _ ≤ (C * m * (((2 : ℝ) ^ b)⁻¹ + (N : ℝ)⁻¹)) * (m * T) :=
      mul_le_mul_of_nonneg_right (quotientExceptionalProbability q N b m)
        (mul_nonneg (Nat.cast_nonneg _) hT)
    _ = C * T * ((m : ℝ) * m * (((2 : ℝ) ^ b)⁻¹ + (N : ℝ)⁻¹)) := by ring
    _ ≤ C * T * ((L ^ D * L ^ D) * ((L ^ (2 * D + 4))⁻¹ + (N : ℝ)⁻¹)) := by
      gcongr
    _ = _ := by
      rw [← Real.rpow_add hLpos, show D + D = 2 * D by ring, mul_add,
        ← Real.rpow_neg hLpos.le, ← Real.rpow_add hLpos,
        show 2 * D + -(2 * D + 4) = -(4 : ℝ) by ring, hN]

theorem quotientExceptionalCostUniform : quotientExceptionalCostUniformStatement := by
  intro G _ _ q P D _ ε hε
  let C : ℝ :=
    (q : ℕ).primeFactors.card * (⌈Real.logb 2 (Nat.card (QuotientAlphabet q P) : ℝ)⌉₊ : ℝ)
  have ht : Tendsto (fun x : ℝ => C * (x ^ (-(4 : ℝ)) +
      x ^ (2 * D) * Real.exp (-Real.log 2 * x))) atTop (𝓝 0) := by
    simpa using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 4)).add
        (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * D) _ (Real.log_pos (by norm_num)))).const_mul C
  have hp := (eventually_ge_atTop (1 : ℝ)).and (ht.eventually (gt_mem_nhds hε))
  obtain ⟨N₀, hN₀⟩ := eventually_logSampleSize _ hp
  exact ⟨N₀, fun N hN m hm =>
    (exceptionalCost_bound q P D N m (hN₀ N hN).1 hm).trans (hN₀ N hN).2.le⟩

private theorem log_revealModulus (q : ℕ+) (b : ℕ) :
    Real.logb 2 (quotientRevealModulus q b : ℝ) =
      Real.logb 2 (q : ℝ) + b * Real.logb 2 ((∏ p ∈ (q : ℕ).primeFactors, p : ℕ) : ℝ) := by
  have hprod : 0 < ∏ p ∈ (q : ℕ).primeFactors, p :=
    Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hprod' : (0 : ℝ) < ((∏ p ∈ (q : ℕ).primeFactors, p : ℕ) : ℝ) := by
    exact_mod_cast hprod
  have hq : (0 : ℝ) < (q : ℝ) := by exact_mod_cast q.pos
  unfold quotientRevealModulus QuotientWordSpec.quotientRevealModulus
  rw [Finset.prod_pow]
  simp only [Nat.cast_mul, Nat.cast_pow]
  rw [Real.logb_mul hq.ne' (pow_ne_zero _ hprod'.ne'), Real.logb_pow]

theorem quotientWordEntropyUniform : quotientWordEntropyUniformStatement := by
  intro G _ _ q P D hD ε hε
  let R : ℝ := Real.logb 2 ((∏ p ∈ (q : ℕ).primeFactors, p : ℕ) : ℝ)
  let Q : ℝ := Real.logb 2 (q : ℝ) + R + 2
  have hR : 0 ≤ R := Real.logb_nonneg (by norm_num) (by
    exact_mod_cast (Finset.prod_pos (fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos) :
      0 < (∏ p ∈ (q : ℕ).primeFactors, p : ℕ)))
  have ht₁ : Tendsto (fun x : ℝ => Real.logb 2 x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 0 1 one_ne_zero
  have ht₂ : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have ht : Tendsto (fun x : ℝ => (2 * D + 4) * R * (Real.logb 2 x / x) + Q * x⁻¹)
      atTop (𝓝 0) := by
    simpa using (ht₁.const_mul ((2 * D + 4) * R)).add (ht₂.const_mul Q)
  obtain ⟨N₀, hN₀⟩ := eventually_logSampleSize _
    ((eventually_ge_atTop (1 : ℝ)).and (ht.eventually (gt_mem_nhds hε)))
  obtain ⟨N₁, hN₁⟩ := quotientExceptionalCostUniform q P D hD 1 one_pos
  refine ⟨max N₀ N₁, fun N hN m hm => ?_⟩
  let L := logSampleSize N
  let b := quotientRevealExponent D N
  have hL : 1 ≤ L := (hN₀ N ((le_max_left _ _).trans hN)).1
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hlim := (hN₀ N ((le_max_left _ _).trans hN)).2
  have hc := hN₁ N ((le_max_right _ _).trans hN) m hm
  have hb : (b : ℝ) ≤ (2 * D + 4) * Real.logb 2 L + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg (by linarith) (Real.logb_nonneg (by norm_num) hL))).le
  have hlog : Real.logb 2 (quotientRevealModulus q b : ℝ) + 2 ≤ ε * L := by
    have he : (2 * D + 4) * R * (Real.logb 2 L / L) + Q * L⁻¹ =
        ((2 * D + 4) * Real.logb 2 L * R + Q) / L := by ring
    change _ < ε at hlim
    rw [he] at hlim
    have hlim' := (div_lt_iff₀ hLpos).mp hlim
    rw [log_revealModulus]
    change Real.logb 2 (q : ℝ) + b * R + 2 ≤ _
    have hbR := mul_le_mul_of_nonneg_right hb hR
    dsimp [Q] at hlim'
    linarith
  have hH := quotientWordEntropyBound q P N b m
  have hnonneg : 0 ≤ blockEntropy (quotientLetter q P) N m :=
    div_nonneg ENNReal.toReal_nonneg (Real.log_nonneg (by norm_num))
  change |blockEntropy (quotientLetter q P) N m| ≤ _
  rw [abs_of_nonneg hnonneg]
  linarith

end

end ShiftLimits
