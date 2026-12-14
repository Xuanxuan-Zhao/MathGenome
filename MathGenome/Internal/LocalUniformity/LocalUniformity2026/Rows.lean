import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Rows
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCount
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCoeff
import Mathlib.Analysis.Normed.Ring.Finite
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZFixed
import Batteries.Tactic.OpenPrivate

namespace LocalUniformity.Eisenstein.Rows

open Classical RowsSpec CoeffSpec FixedSpec
open scoped BigOperators

noncomputable section

open private idealFinset mem_idealFinset idealFinset_linear_bound elementsOver
  idealDiskEquiv idealMul idealNorm_mul factor_pairs_card from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCount
open private norm_of_generator from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCount
open private principal_nonzero valuation_eq_count from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Eis
open private val_pos_prime val_pos_iff from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSymbols
open private good_prime_six good_of_le from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCoeff

def energy : energyType := energyValue
def excludedEnergy : excludedEnergyType := excludedEnergyValue

private theorem q_one_le (n : NonzeroIdeal) : (1 : ℝ) ≤ idealNorm n := by
  exact_mod_cast ZCount.ideal_norm_pos n

private theorem row_eq_elements (H : ℝ) : rowIndices H = elementsOver H := by
  ext k
  change (0 < ‖embedding k‖ ^ 2 ∧ _) ↔ k ≠ 0 ∧ _
  rw [sq_pos_iff, norm_ne_zero_iff, map_ne_zero_iff _ embedding_injective]
  rfl

private theorem row_finite (H : ℝ) : (rowIndices H).Finite := by
  rw [row_eq_elements, ← Set.finite_coe_iff]
  letI := (ZCount.ideals_up_to_finite H).to_subtype
  exact Finite.of_equiv _ (idealDiskEquiv H)

private theorem outer_finite (S : Set (Ideal Integer)) (F : ℝ) :
    (outerIndices S F).Finite :=
  (ZCount.ideals_up_to_finite (2 * F)).subset fun _ hf => hf.2.2.le

private theorem column_finite (S : Set (Ideal Integer)) (Y : ℝ)
    (p : NonzeroIdeal → Prop) : (columnIndices S Y p).Finite :=
  (ZCount.ideals_up_to_finite Y).subset fun _ hn => hn.2.1

private theorem finiteSum_eq {α β : Type*} [AddCommMonoid β] {s : Set α}
    (hs : s.Finite) (g : α → β) :
    (∑ᶠ x : s, g x.val) = ∑ x ∈ hs.toFinset, g x := by
  classical
  let := hs.fintype
  rw [finsum_eq_sum_of_fintype, Finset.sum_subtype _ (fun _ => Set.Finite.mem_toFinset _) g]

private theorem no_columns {S : Set (Ideal Integer)} {v X : ℝ}
    (hvX : v * X < 1) (p : NonzeroIdeal → Prop) :
    IsEmpty (columnIndices S (v * X) p) :=
  ⟨fun n => (not_lt_of_ge ((q_one_le n.val).trans n.property.2.1)) hvX⟩

theorem short_vanish : shortVanishStatement := by
  intro I moduli S M h hS hM ξ W hW H X F hH hX hF hX1 hXv
  have hv := I.lower_pos.trans_le I.lower_le_upper
  have hvX : I.upper * X < 1 := by
    rw [mul_comm]
    exact (lt_div_iff₀ hv).mp hXv
  letI := no_columns (S := S) hvX (fun _ => True)
  have hz (f k) : rowSum S ξ W I.upper X (fun _ => True) f k = 0 :=
    finsum_eq_zero_of_forall_eq_zero (fun n => isEmptyElim n)
  simp only [energyValue, energyWithColumns, hz, norm_zero, zero_pow (by decide : 2 ≠ 0),
    finsum_zero, mul_zero]

private theorem addChar_fixed_norm {M : NonzeroIdeal} {h : M.val ≤ principal 3}
    [Finite (PrimaryResidues M h)] (ξ : Character M h) (n : NonzeroIdeal) :
    ‖fixedValue ξ n‖ = 1 := by
  haveI : Finite (Additive (PrimaryResidues M h)) := ‹Finite (PrimaryResidues M h)›
  exact AddChar.norm_apply _ _

private theorem uniformNorm_bound (I : CompactRatios) {W : ℝ → ℂ}
    (hW : smoothSupported I W) : ∀ x, ‖W x‖ ≤ uniformNorm W := by
  have hb := isCompact_Icc.bddAbove_image (hW.1.continuous.norm.continuousOn :
    ContinuousOn (fun x => ‖W x‖) (Set.Icc I.lower I.upper))
  obtain ⟨C, hC⟩ := hb
  have hC0 : 0 ≤ C := (norm_nonneg (W I.lower)).trans
    (hC ⟨I.lower, ⟨le_rfl, I.lower_le_upper⟩, rfl⟩)
  intro x
  unfold uniformNorm
  refine le_ciSup (f := fun y : ℝ => ‖W y‖) ?_ x
  refine ⟨C, ?_⟩
  rintro _ ⟨y, rfl⟩
  by_cases hy : y ∈ Set.Icc I.lower I.upper
  · exact hC ⟨y, hy, rfl⟩
  · have hz : W y = 0 := by
      by_contra hne
      exact hy (hW.2 hne)
    simpa [hz] using hC0

private theorem symbol_mul_and_norm {moduli : Finset (Ideal Integer)}
    {S : Set (Ideal Integer)} {n : NonzeroIdeal} (hn : Good moduli S n) :
    (∀ a b, sexticSymbol n (a * b) = sexticSymbol n a * sexticSymbol n b) ∧
    (∀ a, ‖sexticSymbol n a‖ ≤ 1) := by
  have hprime (P : NonzeroIdeal) (hv : idealValuation P.val n ≠ 0) :
      ∃ A : MulChar (Integer ⧸ P.val) ℂ,
        (∀ a, localSymbolPower 6 P 1 a = A (Ideal.Quotient.mk P.val a)) ∧ orderOf A = 6 := by
    have hp := val_pos_prime P n (Nat.pos_of_ne_zero hv)
    have hP : Good moduli S P := good_of_le hn ((val_pos_iff P n hp).mp (Nat.pos_of_ne_zero hv))
    obtain ⟨A, hA, ho⟩ := Symbols.residue_symbol_order 6 P (Or.inr (Or.inr rfl))
      hp (good_prime_six hP hp)
    exact ⟨A, fun a => by
      rw [localSymbolPower]
      split_ifs with ha
      · rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
        haveI : P.val.IsPrime := hp
        rw [MulChar.map_zero]
      · rw [zpow_one, hA], ho⟩
  have hs (a : Integer) : (Function.mulSupport fun P : NonzeroIdeal =>
      localSymbolPower 6 P 1 a ^ idealValuation P.val n).Finite := by
    apply ((Eis.prime_ideal_factorization n).1.preimage Subtype.val_injective.injOn).subset
    intro P hP hv
    change idealValuation P.val n = 0 at hv
    apply hP
    change localSymbolPower 6 P 1 a ^ idealValuation P.val n = 1
    rw [hv, pow_zero]
  constructor
  · intro a b
    unfold sexticSymbol residueSymbolPower
    rw [← finprod_mul_distrib]
    · apply finprod_congr
      intro P
      by_cases hv : idealValuation P.val n = 0
      · simp [hv]
      obtain ⟨A, hA, _⟩ := hprime P hv
      rw [hA, hA, hA, map_mul, map_mul, mul_pow]
    · exact hs a
    · exact hs b
  · intro a
    unfold sexticSymbol residueSymbolPower
    rw [finprod_eq_prod _ (hs a), norm_prod]
    apply Finset.prod_le_one₀
    · exact fun P _ => norm_nonneg _
    · intro P hP
      by_cases hv : idealValuation P.val n = 0
      · simp [hv]
      obtain ⟨A, hA, ho⟩ := hprime P hv
      rw [hA, norm_pow]
      apply pow_le_one₀ (norm_nonneg _)
      by_cases ha : IsUnit (Ideal.Quotient.mk P.val a)
      · have he := congrArg (fun B : MulChar (Integer ⧸ P.val) ℂ =>
            B (Ideal.Quotient.mk P.val a)) (pow_orderOf_eq_one A)
        rw [ho, MulChar.pow_apply' _ (by decide : 6 ≠ 0), MulChar.one_apply ha] at he
        exact (Complex.norm_eq_one_of_pow_eq_one he (by decide)).le
      · rw [MulChar.map_nonunit _ ha, norm_zero]
        exact zero_le_one


private theorem row_card (H : ℝ) :
    (row_finite H).toFinset.card = 6 * (idealFinset H).card := by
  classical
  letI := (row_finite H).fintype
  letI := (ZCount.ideals_up_to_finite H).fintype
  have he : rowIndices H ≃ idealsUpTo H × Fin 6 :=
    (Equiv.cast (congrArg (fun s : Set Integer => ↥s) (row_eq_elements H))).trans (idealDiskEquiv H).symm
  rw [Set.Finite.card_toFinset, Fintype.card_congr he, Fintype.card_prod, Fintype.card_fin,
    idealFinset, Set.Finite.card_toFinset, mul_comm]

private theorem row_norm_lower (H : ℝ) (k : rowIndices H) : 1 ≤ H := by
  have hk : k.val ≠ 0 := by
    intro hz
    have hp := k.property.1
    simp [hz, normSquared] at hp
  let J : NonzeroIdeal := ⟨principal k.val, (principal_nonzero _).2 hk⟩
  exact (q_one_le J).trans ((norm_of_generator J rfl).trans_le k.property.2)

private theorem column_sum_bound {I : CompactRatios} {moduli : Finset (Ideal Integer)}
    {S : Set (Ideal Integer)} {M : NonzeroIdeal} {h : M.val ≤ principal 3}
    [Finite (PrimaryResidues M h)] (hS : ValidExclusions moduli S)
    (ξ : Character M h) {W : ℝ → ℂ} (hW : smoothSupported I W)
    {X : ℝ} (hX1 : X ≤ 1) (f : NonzeroIdeal) (k : Integer) :
    ‖rowSum S ξ W I.upper X (fun _ => True) f k‖ ≤
      ((idealFinset I.upper).card : ℝ) * uniformNorm W := by
  classical
  unfold rowSum
  rw [finiteSum_eq (column_finite S (I.upper * X) (fun _ => True))
    (fun n => aValue n * fixedValue ξ n * sexticSymbol n (k * normalizedGenerator f ^ 4) *
      W ((idealNorm n : ℝ) / X))]
  have hsub : (column_finite S (I.upper * X) (fun _ => True)).toFinset ⊆
      idealFinset I.upper := by
    intro n hn
    have hn' := ((Set.Finite.mem_toFinset _).mp hn).2.1
    apply mem_idealFinset.mpr
    exact hn'.trans (mul_le_of_le_one_right
      (I.lower_pos.trans_le I.lower_le_upper).le hX1)
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ ∑ n ∈ (column_finite S (I.upper * X) (fun _ => True)).toFinset, uniformNorm W := by
      apply Finset.sum_le_sum
      intro n hn
      have hn' := ((Set.Finite.mem_toFinset _).mp hn).1
      simp only [norm_mul, ZCoeff.a_norm moduli S n ⟨hS, hn'.1⟩ hn'.2,
        addChar_fixed_norm, one_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        ((symbol_mul_and_norm ⟨hS, hn'.1⟩).2 _)).trans (uniformNorm_bound I hW _)
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      gcongr
      · exact (norm_nonneg (W 0)).trans (uniformNorm_bound I hW 0)

theorem short_bound : shortBoundStatement := by
  classical
  have hreps := ZFixed.representatives
  intro I
  obtain ⟨A, hA, hcount⟩ := idealFinset_linear_bound
  let B : ℝ := (idealFinset I.upper).card
  refine ⟨12 * A ^ 2 * I.upper * (1 + B ^ 2), by
    have := I.lower_pos.trans_le I.lower_le_upper
    positivity, ?_⟩
  intro moduli S M h hS hM ξ W hW H X F hH hX hF hX1
  by_cases hshort : X < 1 / I.upper
  · rw [short_vanish I moduli S M h hS hM ξ W hW H X F hH hX hF hX1 hshort]
    have := I.lower_pos.trans_le I.lower_le_upper
    positivity
  have hv := I.lower_pos.trans_le I.lower_le_upper
  have hinv : (X * F)⁻¹ ≤ I.upper / F := by
    rw [mul_inv_rev, mul_comm F⁻¹, div_eq_mul_inv]
    gcongr
    exact (inv_le_comm₀ hX hv).2 (by simpa [one_div] using le_of_not_gt hshort)
  by_cases hH1 : 1 ≤ H
  · letI := (hreps moduli S M h hS hM).1
    have hW0 := (norm_nonneg (W 0)).trans (uniformNorm_bound I hW 0)
    have houter : ((outer_finite S F).toFinset.card : ℝ) ≤ A * (2 * F) :=
      (Nat.cast_le.mpr (Finset.card_le_card (fun f hf =>
        mem_idealFinset.mpr ((Set.Finite.mem_toFinset _).mp hf).2.2.le))).trans
        (hcount _ (by linarith))
    have hrows : ((row_finite H).toFinset.card : ℝ) ≤ 6 * (A * H) := by
      rw [row_card, Nat.cast_mul, Nat.cast_ofNat]
      gcongr
      exact hcount _ hH1
    have hB0 : 0 ≤ B := by dsimp [B]; positivity
    unfold energyValue energyWithColumns
    rw [finiteSum_eq (outer_finite S F) (fun f => ∑ᶠ k : rowIndices H,
      ‖rowSum S ξ W I.upper X (fun _ => True) f k.val‖ ^ 2)]
    have hk (f : NonzeroIdeal) := finiteSum_eq (row_finite H) (fun k =>
      ‖rowSum S ξ W I.upper X (fun _ => True) f k‖ ^ 2)
    simp_rw [hk]
    calc
      _ ≤ (X * F)⁻¹ * ∑ _f ∈ (outer_finite S F).toFinset,
          ∑ _k ∈ (row_finite H).toFinset, (B * uniformNorm W) ^ 2 := by
        gcongr with f hf k hk
        exact column_sum_bound hS ξ hW hX1 f k
      _ ≤ (I.upper / F) * (A * (2 * F) * (6 * (A * H) * (B * uniformNorm W) ^ 2)) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        gcongr
      _ ≤ _ := by
        have hFp : (0 : ℝ) < F := by linarith
        calc
          _ = 12 * A ^ 2 * I.upper * B ^ 2 * H * uniformNorm W ^ 2 := by
            field_simp
            <;> ring
          _ ≤ _ := by gcongr; linarith
  · haveI : IsEmpty (rowIndices H) := ⟨fun k => hH1 (row_norm_lower H k)⟩
    have hz (f : outerIndices S F) :
        (∑ᶠ k : rowIndices H, ‖rowSum S ξ W I.upper X (fun _ => True) f.val k.val‖ ^ 2) = 0 :=
      finsum_eq_zero_of_forall_eq_zero (fun k => isEmptyElim k)
    simp only [energyValue, energyWithColumns, hz, finsum_zero, mul_zero]
    positivity


private def prodIdeal (a b : NonzeroIdeal) : NonzeroIdeal := idealMul (a, b)

private theorem prodIdeal_norm (a b : NonzeroIdeal) :
    (idealNorm (prodIdeal a b) : ℝ) = (idealNorm a : ℝ) * idealNorm b := by
  exact_mod_cast idealNorm_mul (a, b)

private theorem prodIdeal_left_injective (a : NonzeroIdeal) :
    Function.Injective (prodIdeal a) := by
  intro b c h
  apply Subtype.ext
  exact mul_left_cancel₀ a.property (congrArg Subtype.val h)

private theorem exists_prod_of_le {a n : NonzeroIdeal} (hn : n.val ≤ a.val) :
    ∃ b : NonzeroIdeal, prodIdeal a b = n := by
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr hn
  exact ⟨⟨J, fun hz => n.property (by rw [hJ, hz, Ideal.mul_bot])⟩, Subtype.ext hJ.symm⟩

private theorem prodIdeal_val (a b : NonzeroIdeal) (P : Ideal Integer) :
    idealValuation P (prodIdeal a b) = idealValuation P a + idealValuation P b := by
  change Eis.idealValuation P (prodIdeal a b) = Eis.idealValuation P a + Eis.idealValuation P b
  rw [valuation_eq_count P (prodIdeal a b), valuation_eq_count P a, valuation_eq_count P b]
  change (UniqueFactorizationMonoid.normalizedFactors (a.val * b.val)).count P = _
  rw [UniqueFactorizationMonoid.normalizedFactors_mul a.property b.property, Multiset.count_add]

private theorem goodSquarefree_of_le {S : Set (Ideal Integer)} {n j : NonzeroIdeal}
    (hn : GoodSquarefree S n) (hj : n.val ≤ j.val) : GoodSquarefree S j := by
  obtain ⟨b, rfl⟩ := exists_prod_of_le hj
  exact ⟨fun P hP hle => hn.1 P hP (Ideal.mul_le_left.trans hle),
    fun P => by have hh := hn.2 P; rw [prodIdeal_val] at hh; omega⟩

private theorem coprime_iff_val {a b : NonzeroIdeal} :
    Coprime a b ↔ ∀ P, idealValuation P a = 0 ∨ idealValuation P b = 0 := by
  constructor
  · intro hc P
    by_contra! he
    have hp : P.IsPrime ∧ P ≠ ⊥ := by
      by_contra hn
      exact he.1 (by simp [idealValuation, hn])
    have ha := (Eis.valuation_le_iff P a hp.1 hp.2 1).1 (Nat.pos_of_ne_zero he.1)
    have hb := (Eis.valuation_le_iff P b hp.1 hp.2 1).1 (Nat.pos_of_ne_zero he.2)
    simp only [pow_one] at ha hb
    exact hp.1.ne_top (top_le_iff.mp (hc ▸ sup_le ha hb))
  · intro hv
    by_contra hc
    obtain ⟨P, hp, hle⟩ := Ideal.exists_le_maximal _ hc
    have ha : a.val ≤ P := le_sup_left.trans hle
    have hb : b.val ≤ P := le_sup_right.trans hle
    have hP0 : P ≠ ⊥ := fun h => a.property (le_bot_iff.mp (h ▸ ha))
    have hpa := (Eis.valuation_le_iff P a hp.isPrime hP0 1).2 (by simpa using ha)
    have hpb := (Eis.valuation_le_iff P b hp.isPrime hP0 1).2 (by simpa using hb)
    rcases hv P with he | he <;> omega

private theorem coprime_of_squarefree_prod {a b : NonzeroIdeal}
    (hn : Squarefree (prodIdeal a b)) : Coprime a b := by
  apply coprime_iff_val.mpr
  intro P
  have ht := hn P
  rw [prodIdeal_val] at ht
  omega

private theorem goodSquarefree_prod {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    (hS : ValidExclusions moduli S) {a b : NonzeroIdeal}
    (ha : GoodSquarefree S a) (hb : GoodSquarefree S b) (hc : Coprime a b) :
    GoodSquarefree S (prodIdeal a b) := by
  refine ⟨?_, ?_⟩
  · intro P hP hle
    exact ((hS.2.2.1 P hP).2.mul_le.mp hle).elim (ha.1 P hP) (hb.1 P hP)
  · intro P
    rw [prodIdeal_val]
    have h₁ := ha.2 P
    have h₂ := hb.2 P
    rcases coprime_iff_val.mp hc P with hz | hz <;> omega

private theorem symbol_zero_of_not_coprime {moduli : Finset (Ideal Integer)}
    {S : Set (Ideal Integer)} {a b : NonzeroIdeal} (ha : Good moduli S a)
    (hab : ¬ Coprime a b) (t : Integer) :
    sexticSymbol a (t * normalizedGenerator b ^ 4) = 0 := by
  obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hab
  have hPa : a.val ≤ P := le_sup_left.trans hle
  have hPb : b.val ≤ P := le_sup_right.trans hle
  have hP0 : P ≠ ⊥ := fun hz => a.property (le_bot_iff.mp (hz ▸ hPa))
  change residueSymbolPower 6 a 1 _ = 0
  apply (Symbols.symbol_nonunit 6 a 1 _ (Or.inr (Or.inr rfl)) ?_).2
  · intro hu
    have hmem : normalizedGenerator b ∈ P := hPb (by
      rw [← (Eis.normalized_generator_spec b).1.1]
      exact Ideal.mem_span_singleton_self _)
    have hzero : Ideal.Quotient.mk P (normalizedGenerator b) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    have hu' := hu.map (Ideal.Quotient.factor hPa)
    rw [Ideal.Quotient.factor_mk, map_mul, map_pow, hzero, zero_pow (by decide : 4 ≠ 0),
      mul_zero] at hu'
    letI := hP
    exact not_isUnit_zero hu'
  · intro Q hp hQa
    exact good_prime_six (good_of_le ha hQa) hp

private theorem fixedValue_mul (hreps : representativesStatement)
    {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    {M : NonzeroIdeal} {h : M.val ≤ principal 3}
    (hS : ValidExclusions moduli S) (hM : AdmissibleModulus moduli S M)
    (ξ : Character M h) {a b : NonzeroIdeal} (ha : IsGood S a.val) (hb : IsGood S b.val)
    (hc : IsGood S (prodIdeal a b).val) :
    fixedValue ξ (prodIdeal a b) = fixedValue ξ a * fixedValue ξ b := by
  have hrep (n : NonzeroIdeal) (hn : IsGood S n.val) :
      Represents n (Classical.epsilon (Represents (M := M) (h := h) n)) :=
    Classical.epsilon_spec ((hreps moduli S M h hS hM).2.1 n hn)
  let rep (n : NonzeroIdeal) : PrimaryResidues M h := Classical.epsilon (Represents n)
  have hm : rep (prodIdeal a b) = rep a * rep b := by
    apply Subtype.ext
    apply Units.ext
    change ((rep (prodIdeal a b)).val : Integer ⧸ M.val) =
      ((rep a).val : Integer ⧸ M.val) * ((rep b).val : Integer ⧸ M.val)
    rw [← hrep _ hc, ← hrep _ ha, ← hrep _ hb,
      Eis.normalized_generator_mul a b (prodIdeal a b) rfl, map_mul]
  change ξ (Additive.ofMul (rep (prodIdeal a b))) = _
  rw [hm]
  exact ξ.map_add_eq_mul _ _


private theorem divisor_norm_le {r j : NonzeroIdeal} (hj : r.val ≤ j.val) :
    (idealNorm j : ℝ) ≤ idealNorm r := by
  obtain ⟨b, rfl⟩ := exists_prod_of_le hj
  rw [prodIdeal_norm]
  exact le_mul_of_one_le_right (by positivity) (q_one_le b)

private def divisors (r : NonzeroIdeal) : Finset NonzeroIdeal :=
  (idealFinset (idealNorm r)).filter (fun j => r.val ≤ j.val)

@[simp] private theorem mem_divisors {r j : NonzeroIdeal} :
    j ∈ divisors r ↔ r.val ≤ j.val := by
  classical
  simp only [divisors, Finset.mem_filter, mem_idealFinset]
  exact ⟨And.right, fun h => ⟨divisor_norm_le h, h⟩⟩

private theorem divisors_card (r : NonzeroIdeal) : (divisors r).card = idealDivisorCount r := by
  classical
  let e : {p : NonzeroIdeal × NonzeroIdeal // idealMul p = r} ≃ (divisors r : Type) :=
    Equiv.ofBijective (fun p => ⟨p.val.1, mem_divisors.mpr (show r.val ≤ p.val.1.val by
      exact (congrArg Subtype.val p.property).ge.trans Ideal.mul_le_left)⟩) ⟨by
      intro p q he
      have h₁ : p.val.1 = q.val.1 := congrArg Subtype.val he
      have h₂ : p.val.2 = q.val.2 := (prodIdeal_left_injective q.val.1) (by
        rw [← h₁]
        change idealMul p.val = idealMul (p.val.1, q.val.2)
        rw [p.property, h₁]
        exact q.property.symm)
      exact Subtype.ext (Prod.ext h₁ h₂), by
      intro j
      obtain ⟨b, hb⟩ := exists_prod_of_le (mem_divisors.mp j.property)
      exact ⟨⟨(j.val, b), hb⟩, rfl⟩⟩
  rw [← factor_pairs_card r, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

private theorem mobius_indicator (n r : NonzeroIdeal) :
    (∑ j ∈ divisors r, if n.val ≤ j.val then (idealMobius j : ℂ) else 0) =
      if Coprime n r then 1 else 0 := by
  classical
  let a : NonzeroIdeal := ⟨n.val ⊔ r.val, fun hz => n.property
    (le_bot_iff.mp (le_sup_left.trans hz.le))⟩
  have hs : Function.support (fun j : NonzeroIdeal =>
      if a.val ≤ j.val then idealMobius j else 0) ⊆ (divisors r : Set NonzeroIdeal) := by
    intro j hj
    apply mem_divisors.mpr
    by_contra hn
    exact hj (ite_eq_right fun ha => hn (le_sup_right.trans ha))
  have hm := Eis.mobius_divisor_sum a
  rw [finsum_eq_sum_of_support_subset _ hs] at hm
  exact_mod_cast (show (∑ j ∈ divisors r, if n.val ≤ j.val then idealMobius j else 0) =
    if Coprime n r then 1 else 0 by
      simp only [a, sup_le_iff] at hm
      rw [← hm]
      apply Finset.sum_congr rfl
      intro j hj
      simp [(mem_divisors.mp hj)])

private theorem mobius_norm (j : NonzeroIdeal) : ‖(idealMobius j : ℂ)‖ ≤ 1 := by
  unfold idealMobius
  split_ifs <;> simp

private def summand {M : NonzeroIdeal} {h : M.val ≤ principal 3}
    (ξ : Character M h) (W : ℝ → ℂ) (X : ℝ) (f : NonzeroIdeal) (k : Integer)
    (n : NonzeroIdeal) : ℂ :=
  aValue n * fixedValue ξ n * sexticSymbol n (k * normalizedGenerator f ^ 4) *
    W ((idealNorm n : ℝ) / X)

private theorem rowSum_finset {M : NonzeroIdeal} {h : M.val ≤ principal 3}
    (S : Set (Ideal Integer)) (ξ : Character M h) (W : ℝ → ℂ) (v X : ℝ)
    (p : NonzeroIdeal → Prop) (f : NonzeroIdeal) (k : Integer) :
    rowSum S ξ W v X p f k =
      ∑ n ∈ (column_finite S (v * X) p).toFinset, summand ξ W X f k n :=
  finiteSum_eq (column_finite S (v * X) p) (summand ξ W X f k)

private def extractionFactor {M : NonzeroIdeal} {h : M.val ≤ principal 3}
    (ξ : Character M h) (f : NonzeroIdeal) (k : Integer) (j : NonzeroIdeal) : ℂ :=
  aValue j * fixedValue ξ j * sexticSymbol j (k * normalizedGenerator f ^ 4)

private theorem summand_prod (hreps : representativesStatement)
    {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    {M : NonzeroIdeal} {h : M.val ≤ principal 3}
    (hS : ValidExclusions moduli S) (hM : AdmissibleModulus moduli S M)
    (ξ : Character M h) (W : ℝ → ℂ) (X : ℝ) (f : NonzeroIdeal) (k : Integer)
    {j m : NonzeroIdeal} (hj : GoodSquarefree S j) (hm : GoodSquarefree S m)
    (hc : Coprime j m) :
    summand ξ W X f k (prodIdeal j m) =
      extractionFactor ξ f k j *
        summand ξ W (X / idealNorm j) (prodIdeal f j) k m := by
  have hn := goodSquarefree_prod hS hj hm hc
  have hmul := (symbol_mul_and_norm (n := m) ⟨hS, hm.1⟩).1
  have hpow (a : Integer) : sexticSymbol m (a ^ 4) = sexticSymbol m a ^ 4 := by
    simp only [pow_succ, pow_zero, one_mul, hmul]
  unfold summand extractionFactor
  rw [ZCoeff.a_mul moduli S j m _ ⟨hS, hj.1⟩ ⟨hS, hm.1⟩ hj.2 hm.2 hc rfl,
    fixedValue_mul hreps hS hM ξ hj.1 hm.1 hn.1]
  have hs : sexticSymbol (prodIdeal j m) (k * normalizedGenerator f ^ 4) =
      sexticSymbol j (k * normalizedGenerator f ^ 4) *
        sexticSymbol m (k * normalizedGenerator f ^ 4) :=
    Symbols.symbol_mul_denominator 6 1 j m _ _ rfl
  rw [hs, Eis.normalized_generator_mul f j (prodIdeal f j) rfl, mul_pow,
    ← mul_assoc k, hmul (k * normalizedGenerator f ^ 4), hpow, prodIdeal_norm]
  rw [div_div_eq_mul_div, mul_comm (idealNorm j : ℝ)]
  ring


/-- Extract a divisor from a column. The enlarged set of remaining columns contributes
zero when it shares a prime with the extracted divisor. -/
private theorem extract_column (hreps : representativesStatement)
    {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    {M : NonzeroIdeal} {h : M.val ≤ principal 3}
    (hS : ValidExclusions moduli S) (hM : AdmissibleModulus moduli S M)
    (ξ : Character M h) (W : ℝ → ℂ) {v X : ℝ} (f j : NonzeroIdeal)
    (hj : GoodSquarefree S j) (k : Integer) :
    rowSum S ξ W v X (fun n => n.val ≤ j.val) f k =
      extractionFactor ξ f k j *
        rowSum S ξ W v (X / idealNorm j) (fun _ => True) (prodIdeal f j) k := by
  classical
  let t := (column_finite S (v * X) (fun n => n.val ≤ j.val)).toFinset
  let s := (column_finite S (v * (X / idealNorm j)) (fun m => Coprime j m)).toFinset
  let u := (column_finite S (v * (X / idealNorm j)) (fun _ => True)).toFinset
  have hq : (0 : ℝ) < idealNorm j := (zero_lt_one.trans_le (q_one_le j))
  have hscale (m : NonzeroIdeal) :
      (idealNorm (prodIdeal j m) : ℝ) ≤ v * X ↔
        (idealNorm m : ℝ) ≤ v * (X / idealNorm j) := by
    rw [prodIdeal_norm, mul_comm (idealNorm j : ℝ), ← le_div_iff₀ hq, mul_div_assoc]
  have he :
      (∑ m ∈ s, extractionFactor ξ f k j * summand ξ W (X / idealNorm j) (prodIdeal f j) k m) =
        ∑ n ∈ t, summand ξ W X f k n := by
    apply Finset.sum_nbij (prodIdeal j)
    · intro m hm
      have hm' := (Set.Finite.mem_toFinset _).mp hm
      exact (Set.Finite.mem_toFinset _).2
        ⟨goodSquarefree_prod hS hj hm'.1 hm'.2.2, (hscale m).2 hm'.2.1, Ideal.mul_le_left⟩
    · exact (prodIdeal_left_injective j).injOn
    · intro n hn
      have hn' := (Set.Finite.mem_toFinset _).mp hn
      obtain ⟨m, rfl⟩ := exists_prod_of_le hn'.2.2
      exact ⟨m, (Set.Finite.mem_toFinset _).2
        ⟨goodSquarefree_of_le hn'.1 Ideal.mul_le_right, (hscale m).1 hn'.2.1,
          coprime_of_squarefree_prod hn'.1.2⟩, rfl⟩
    · intro m hm
      have hm' := (Set.Finite.mem_toFinset _).mp hm
      exact (summand_prod hreps hS hM ξ W X f k hj hm'.1 hm'.2.2).symm
  rw [rowSum_finset, rowSum_finset, Finset.mul_sum]
  change (∑ n ∈ t, summand ξ W X f k n) =
    ∑ m ∈ u, extractionFactor ξ f k j * summand ξ W (X / idealNorm j) (prodIdeal f j) k m
  rw [← he]
  apply Finset.sum_subset
  · intro m hm
    have hm' := (Set.Finite.mem_toFinset _).mp hm
    exact (Set.Finite.mem_toFinset _).2 ⟨hm'.1, hm'.2.1, trivial⟩
  · intro m hm hnot
    have hm' := (Set.Finite.mem_toFinset _).mp hm
    have hbad : ¬ Coprime m j := by
      intro hc
      apply hnot
      exact (Set.Finite.mem_toFinset _).2
        ⟨hm'.1, hm'.2.1, (sup_comm j.val m.val).trans hc⟩
    have hs := symbol_zero_of_not_coprime ⟨hS, hm'.1.1⟩ hbad (k * normalizedGenerator f ^ 4)
    unfold summand
    rw [Eis.normalized_generator_mul f j (prodIdeal f j) rfl, mul_pow, ← mul_assoc k, hs]
    simp

private def replacementRow {M : NonzeroIdeal} {h : M.val ≤ principal 3}
    (S : Set (Ideal Integer)) (ξ : Character M h) (W : ℝ → ℂ) (v X : ℝ)
    (f : NonzeroIdeal) (k : Integer) (j : NonzeroIdeal) : ℂ :=
  if Coprime j f then
    (idealMobius j : ℂ) * extractionFactor ξ f k j *
      rowSum S ξ W v (X / idealNorm j) (fun _ => True) (prodIdeal f j) k
  else 0

private theorem excluded_row_eq (hreps : representativesStatement)
    {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    {M : NonzeroIdeal} {h : M.val ≤ principal 3}
    (hS : ValidExclusions moduli S) (hM : AdmissibleModulus moduli S M)
    (ξ : Character M h) (W : ℝ → ℂ) (v X : ℝ) (f : NonzeroIdeal)
    (k : Integer) {r : NonzeroIdeal} (hr : GoodSquarefree S r) :
    rowSum S ξ W v X (fun n => Coprime n r) f k =
      ∑ j ∈ divisors r, replacementRow S ξ W v X f k j := by
  classical
  let s := (column_finite S (v * X) (fun _ => True)).toFinset
  let c := summand ξ W X f k
  calc
    _ = ∑ n ∈ s, if Coprime n r then c n else 0 := by
      rw [rowSum_finset, ← Finset.sum_filter]
      congr 1
      ext n
      simp [s, columnIndices, and_assoc]
    _ = ∑ n ∈ s, (∑ j ∈ divisors r, if n.val ≤ j.val then (idealMobius j : ℂ) else 0) * c n := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [mobius_indicator]
      split_ifs <;> simp
    _ = ∑ j ∈ divisors r, (idealMobius j : ℂ) *
        rowSum S ξ W v X (fun n => n.val ≤ j.val) f k := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      rw [rowSum_finset, Finset.mul_sum]
      simp_rw [ite_mul, zero_mul, ← Finset.sum_filter]
      congr 1
      ext n
      simp [s, columnIndices, and_assoc]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := goodSquarefree_of_le hr (mem_divisors.mp hj)
      rw [extract_column hreps hS hM ξ W f j hj']
      by_cases hc : Coprime j f
      · simp [replacementRow, hc, mul_assoc]
      · have hs := symbol_zero_of_not_coprime ⟨hS, hj'.1⟩ hc k
        simp [replacementRow, hc, extractionFactor, hs]

private theorem norm_sum_sq {α : Type*} (s : Finset α) (g : α → ℂ) :
    ‖∑ x ∈ s, g x‖ ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, ‖g x‖ ^ 2 := by
  calc
    _ ≤ (∑ x ∈ s, ‖g x‖) ^ 2 := by gcongr; exact norm_sum_le _ _
    _ ≤ _ := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun x => ‖g x‖)

private theorem energyWithColumns_finset {M : NonzeroIdeal} {h : M.val ≤ principal 3}
    (S : Set (Ideal Integer)) (ξ : Character M h) (W : ℝ → ℂ) (v H X F : ℝ)
    (p : NonzeroIdeal → Prop) :
    energyWithColumns S ξ W v H X F p = (X * F)⁻¹ *
      ∑ f ∈ (outer_finite S F).toFinset, ∑ k ∈ (row_finite H).toFinset,
        ‖rowSum S ξ W v X p f k‖ ^ 2 := by
  unfold energyWithColumns
  rw [finiteSum_eq (outer_finite S F) (fun f => ∑ᶠ k : rowIndices H,
    ‖rowSum S ξ W v X p f k.val‖ ^ 2)]
  have hk (f : NonzeroIdeal) := finiteSum_eq (row_finite H) (fun k =>
    ‖rowSum S ξ W v X p f k‖ ^ 2)
  simp_rw [hk]


private theorem replacementRow_bound {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    {M : NonzeroIdeal} {h : M.val ≤ principal 3} [Finite (PrimaryResidues M h)]
    (hS : ValidExclusions moduli S)
    (ξ : Character M h) (W : ℝ → ℂ) (v X : ℝ) (f j : NonzeroIdeal)
    (hj : GoodSquarefree S j) (k : Integer) (hc : Coprime j f) :
    ‖replacementRow S ξ W v X f k j‖ ^ 2 ≤
      ‖rowSum S ξ W v (X / idealNorm j) (fun _ => True) (prodIdeal f j) k‖ ^ 2 := by
  rw [replacementRow, ite_eq_left hc]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [norm_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  simp only [extractionFactor, norm_mul, ZCoeff.a_norm moduli S j ⟨hS, hj.1⟩ hj.2,
    addChar_fixed_norm, one_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (mobius_norm j)).trans
    ((symbol_mul_and_norm ⟨hS, hj.1⟩).2 _)

private theorem outer_replace_mem {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    (hS : ValidExclusions moduli S) {F : ℝ} {f j : NonzeroIdeal}
    (hf : f ∈ outerIndices S F) (hj : GoodSquarefree S j) (hc : Coprime j f) :
    prodIdeal f j ∈ outerIndices S (F * idealNorm j) := by
  have hcf : Coprime f j := by
    change f.val ⊔ j.val = ⊤
    rw [sup_comm]
    exact hc
  have hq : (0 : ℝ) < idealNorm j := zero_lt_one.trans_le (q_one_le j)
  refine ⟨goodSquarefree_prod hS hf.1 hj hcf, ?_⟩
  change (F * (idealNorm j : ℝ) ≤ (idealNorm (prodIdeal f j) : ℝ)) ∧
    (idealNorm (prodIdeal f j) : ℝ) < 2 * (F * idealNorm j)
  rw [prodIdeal_norm, ← mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_right hf.2.1 hq.le, mul_lt_mul_of_pos_right hf.2.2 hq⟩

/-- For one divisor, the map on squarefree outer indices is injective and the
rescaling preserves the normalization. -/
private theorem replacement_energy_bound {moduli : Finset (Ideal Integer)}
    {S : Set (Ideal Integer)} {M : NonzeroIdeal} {h : M.val ≤ principal 3}
    [Finite (PrimaryResidues M h)] (hS : ValidExclusions moduli S)
    (ξ : Character M h) (W : ℝ → ℂ) (v H X F : ℝ) (j : NonzeroIdeal)
    (hj : GoodSquarefree S j) (hXF : 0 ≤ X * F) :
    (X * F)⁻¹ * ∑ f ∈ (outer_finite S F).toFinset, ∑ k ∈ (row_finite H).toFinset,
        ‖replacementRow S ξ W v X f k j‖ ^ 2 ≤
      energyValue S ξ W v H (X / idealNorm j) (F * idealNorm j) := by
  classical
  have hq : (0 : ℝ) < idealNorm j := zero_lt_one.trans_le (q_one_le j)
  have hn : (X / (idealNorm j : ℝ)) * (F * idealNorm j) = X * F := by
    field_simp
  unfold energyValue
  rw [energyWithColumns_finset, hn]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hXF)
  let s := (outer_finite S F).toFinset
  let s' := s.filter (fun f => Coprime j f)
  let t := (outer_finite S (F * idealNorm j)).toFinset
  have hz : (∑ f ∈ s', ∑ k ∈ (row_finite H).toFinset,
        ‖replacementRow S ξ W v X f k j‖ ^ 2) =
      ∑ f ∈ s, ∑ k ∈ (row_finite H).toFinset, ‖replacementRow S ξ W v X f k j‖ ^ 2 := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro f hf hf'
    have hc : ¬ Coprime j f := fun he => hf' (Finset.mem_filter.mpr ⟨hf, he⟩)
    simp [replacementRow, hc]
  change (∑ f ∈ s, _) ≤ ∑ f ∈ t, _
  rw [← hz]
  apply Finset.sum_le_sum_of_injOn (fun f => prodIdeal f j)
  · intro a _ b _ he
    apply prodIdeal_left_injective j
    apply Subtype.ext
    exact (mul_comm _ _).trans ((congrArg Subtype.val he).trans (mul_comm _ _))
  · intro f hf
    rcases Finset.mem_image.mp hf with ⟨a, ha, rfl⟩
    obtain ⟨has, hac⟩ := Finset.mem_filter.mp ha
    exact (Set.Finite.mem_toFinset _).2
      (outer_replace_mem hS ((Set.Finite.mem_toFinset _).1 has) hj hac)
  · intro f hf
    exact Finset.sum_le_sum (fun k _ =>
      replacementRow_bound hS ξ W v X f j hj k (Finset.mem_filter.mp hf).2)
  · intro f _ _
    exact Finset.sum_nonneg (fun k _ => sq_nonneg _)

theorem remove_exclusion : removeExclusionStatement := by
  classical
  have hreps := ZFixed.representatives
  intro I moduli S M h hS hM ξ W hW H X F hH hX hF r hr
  letI := (hreps moduli S M h hS hM).1
  have hXF : 0 ≤ X * F := mul_nonneg hX.le (zero_le_one.trans hF)
  let e (j : NonzeroIdeal) : ℝ :=
    energyValue S ξ W I.upper H (X / idealNorm j) (F * idealNorm j)
  have hb : BddAbove (replacementEnergies S ξ W I.upper H X F r) := by
    have he : replacementEnergies S ξ W I.upper H X F r = e '' (divisors r : Set NonzeroIdeal) := by
      ext x
      simp [replacementEnergies, e, eq_comm]
    rw [he]
    exact ((divisors r).finite_toSet.image e).bddAbove
  have he (j : NonzeroIdeal) (hj : j ∈ divisors r) :
      e j ≤ sSup (replacementEnergies S ξ W I.upper H X F r) :=
    le_csSup hb ⟨j, mem_divisors.mp hj, rfl⟩
  let d : ℝ := (divisors r).card
  let fs := (outer_finite S F).toFinset
  let ks := (row_finite H).toFinset
  let R := replacementRow S ξ W I.upper X
  let L := rowSum S ξ W I.upper X (fun n => Coprime n r)
  unfold excludedEnergyValue
  rw [energyWithColumns_finset]
  change (X * F)⁻¹ * (∑ f ∈ fs, ∑ k ∈ ks, ‖L f k‖ ^ 2) ≤ _
  calc
    _ ≤ (X * F)⁻¹ * (∑ f ∈ fs, ∑ k ∈ ks, d * ∑ j ∈ divisors r, ‖R f k j‖ ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hXF)
      apply Finset.sum_le_sum
      intro f hf
      apply Finset.sum_le_sum
      intro k hk
      change ‖rowSum S ξ W I.upper X (fun n => Coprime n r) f k‖ ^ 2 ≤ _
      rw [excluded_row_eq hreps hS hM ξ W I.upper X f k hr]
      exact norm_sum_sq _ _
    _ = d * ∑ j ∈ divisors r, (X * F)⁻¹ * ∑ f ∈ fs, ∑ k ∈ ks, ‖R f k j‖ ^ 2 := by
      simp_rw [← Finset.mul_sum]
      rw [mul_left_comm]
      have hswap (f : NonzeroIdeal) :
          (∑ k ∈ ks, ∑ j ∈ divisors r, ‖R f k j‖ ^ 2) =
            ∑ j ∈ divisors r, ∑ k ∈ ks, ‖R f k j‖ ^ 2 :=
        Finset.sum_comm
      simp_rw [hswap]
      rw [Finset.sum_comm (s := fs)]
    _ ≤ d * ∑ j ∈ divisors r, e j := by
      have hd : 0 ≤ d := by dsimp [d]; positivity
      apply mul_le_mul_of_nonneg_left _ hd
      exact Finset.sum_le_sum (fun j hj => replacement_energy_bound hS ξ W I.upper H X F j
        (goodSquarefree_of_le hr (mem_divisors.mp hj)) hXF)
    _ ≤ d * ∑ _j ∈ divisors r, sSup (replacementEnergies S ξ W I.upper H X F r) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum he) (by dsimp [d]; positivity)
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, d, divisors_card]
      ring

end
end LocalUniformity.Eisenstein.Rows
