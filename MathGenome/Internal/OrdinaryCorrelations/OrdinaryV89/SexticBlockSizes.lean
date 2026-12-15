import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticBlockSizes
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticSieveDefs
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticIdealSizes
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace OrdinaryV89.SexticBlockSizes

open LocalUniformity.Eisenstein SexticSieveDefs.Spec
open scoped BigOperators
open UniqueFactorizationMonoid

noncomputable section
open Classical

open private valuation_eq_count from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Eis
open private normCard normCard_mul normCard_pow normCard_prod
  idealMul factor_pairs_card exponentsEquiv from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCount

private abbrev V (P : Ideal Integer) (I : NonzeroIdeal) : ℕ := idealValuation P I

private theorem val_count (P : Ideal Integer) (I : NonzeroIdeal) :
    V P I = (normalizedFactors I.val).count P := valuation_eq_count P I

private def imul (I J : NonzeroIdeal) : NonzeroIdeal :=
  ⟨I.val * J.val, mul_ne_zero I.property J.property⟩

private def ipow (I : NonzeroIdeal) (n : ℕ) : NonzeroIdeal :=
  ⟨I.val ^ n, pow_ne_zero _ I.property⟩

private theorem val_ext {I J : NonzeroIdeal} (h : ∀ P, V P I = V P J) : I = J := by
  apply Subtype.ext
  rw [← (SexticIdeals.prime_ideal_factorization I).2, ← (SexticIdeals.prime_ideal_factorization J).2]
  simp_rw [h]

private theorem val_mul (P : Ideal Integer) (I J : NonzeroIdeal) :
    V P (imul I J) = V P I + V P J := by
  rw [val_count, val_count, val_count]
  change (normalizedFactors (I.val * J.val)).count P = _
  rw [normalizedFactors_mul I.property J.property, Multiset.count_add]

private theorem val_pow (P : Ideal Integer) (I : NonzeroIdeal) (n : ℕ) :
    V P (ipow I n) = n * V P I := by
  rw [val_count, val_count]
  change (normalizedFactors (I.val ^ n)).count P = _
  rw [normalizedFactors_pow, Multiset.count_nsmul]

private theorem le_iff_val {I J : NonzeroIdeal} : I.val ≤ J.val ↔ ∀ P, V P J ≤ V P I := by
  rw [← Ideal.dvd_iff_le, dvd_iff_normalizedFactors_le_normalizedFactors J.property I.property,
    Multiset.le_iff_count]
  exact forall_congr' fun P => by rw [val_count, val_count]

private theorem q_pos (I : NonzeroIdeal) : 0 < Spec.q I.val := by
  exact_mod_cast ZCount.ideal_norm_pos I

private theorem q_ge_one (I : NonzeroIdeal) : 1 ≤ Spec.q I.val := by
  exact_mod_cast ZCount.ideal_norm_pos I

private theorem q_mul (I J : NonzeroIdeal) :
    Spec.q (imul I J).val = Spec.q I.val * Spec.q J.val := by
  exact_mod_cast normCard_mul I.property J.property

private theorem q_pow (I : NonzeroIdeal) (n : ℕ) :
    Spec.q (ipow I n).val = Spec.q I.val ^ n := by
  exact_mod_cast normCard_pow I.property n

private theorem q_mono {I J : NonzeroIdeal} (h : I.val ≤ J.val) :
    Spec.q J.val ≤ Spec.q I.val := by
  obtain ⟨K, hk⟩ := Ideal.dvd_iff_le.mpr h
  have hn : K ≠ 0 := by
    intro he
    exact I.property (hk.trans (by simp [he]))
  rw [show I = imul J ⟨K, hn⟩ from Subtype.ext hk, q_mul]
  exact le_mul_of_one_le_right (q_pos J).le (q_ge_one ⟨K, hn⟩)

private theorem prime_of_val_ne_zero {P : Ideal Integer} {I : NonzeroIdeal} (h : V P I ≠ 0) :
    Prime P := by
  rw [val_count] at h
  exact prime_of_normalized_factor _ (Multiset.count_pos.mp (Nat.pos_of_ne_zero h))

private def primes (I : NonzeroIdeal) : Finset (Ideal Integer) :=
  (SexticIdeals.prime_ideal_factorization I).1.toFinset

private theorem mem_primes (I : NonzeroIdeal) (P : Ideal Integer) :
    P ∈ primes I ↔ V P I ≠ 0 := by
  simp [primes, V, Function.mem_support]

private def part (I : NonzeroIdeal) (f : Ideal Integer → ℕ) : NonzeroIdeal :=
  ⟨∏ P ∈ primes I, P ^ f P,
    Finset.prod_ne_zero_iff.mpr fun P hP =>
      pow_ne_zero _ (prime_of_val_ne_zero ((mem_primes I P).mp hP)).ne_zero⟩

private theorem val_part (I : NonzeroIdeal) (f : Ideal Integer → ℕ) (P : Ideal Integer) :
    V P (part I f) = if P ∈ primes I then f P else 0 := by
  rw [val_count]
  change (normalizedFactors (∏ Q ∈ primes I, Q ^ f Q)).count P = _
  have hn : ∀ Q ∈ primes I, Prime Q := fun Q hQ =>
    prime_of_val_ne_zero ((mem_primes I Q).mp hQ)
  suffices hh : ∀ s : Finset (Ideal Integer), (∀ Q ∈ s, Prime Q) →
      (normalizedFactors (∏ Q ∈ s, Q ^ f Q)).count P = if P ∈ s then f P else 0 from
    hh _ hn
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simp only [Finset.prod_empty, normalizedFactors_one, Multiset.count_zero, Finset.notMem_empty, ite_false]
  | insert Q s hQ ih =>
    intro hs
    have hprime := hs Q (Finset.mem_insert_self ..)
    have hs' : ∀ R ∈ s, Prime R := fun R hR => hs R (Finset.mem_insert_of_mem hR)
    rw [Finset.prod_insert hQ, normalizedFactors_mul (pow_ne_zero _ hprime.ne_zero)
      (Finset.prod_ne_zero_iff.mpr fun R hR => pow_ne_zero _ (hs' R hR).ne_zero),
      Multiset.count_add, ih hs', normalizedFactors_pow, Multiset.count_nsmul,
      normalizedFactors_irreducible hprime.irreducible, normalize_eq]
    by_cases he : P = Q
    · subst Q
      simp [hQ]
    · simp [he]

private theorem part_fprod (I : NonzeroIdeal) (f : Ideal Integer → ℕ)
    (hf : ∀ P, V P I = 0 → f P = 0) :
    (part I f).val = ∏ᶠ P : Ideal Integer, P ^ f P := by
  symm
  exact finprod_eq_prod_of_mulSupport_subset _ fun P hp =>
    (mem_primes I P).mpr fun h => hp (by simp [hf P h])

private theorem val_part' (I : NonzeroIdeal) (f : Ideal Integer → ℕ)
    (hf : ∀ P, V P I = 0 → f P = 0) (P : Ideal Integer) :
    V P (part I f) = f P := by
  rw [val_part]
  by_cases h : V P I = 0 <;> simp [mem_primes, h, hf]

private theorem component_fprod (I : NonzeroIdeal) (j : Fin 5) :
    (part I (fun P => if V P I = j.val + 1 then 1 else 0)).val = componentValue I j := by
  rw [part_fprod _ _ (by intro P h; simp [h]), componentValue, finprod_mem_def]
  apply finprod_congr
  intro P
  by_cases h : V P I = j.val + 1 <;> simp [Set.mulIndicator, h]

private def rpart (I : NonzeroIdeal) : NonzeroIdeal :=
  part I fun P => min 1 (V P I)

private theorem radical_eq (I : NonzeroIdeal) : (rpart I).val = radicalValue I :=
  part_fprod _ _ (by intro P h; simp [h])

private theorem val_rad (I : NonzeroIdeal) (P : Ideal Integer) :
    V P (rpart I) = min 1 (V P I) :=
  val_part' _ _ (by intro Q h; simp [h]) P

private def dpart (b g : NonzeroIdeal) : NonzeroIdeal :=
  part b fun P => if g.val ≤ P then V P b else 0

private def ypart (b g : NonzeroIdeal) : NonzeroIdeal :=
  part b fun P => if 2 ≤ V P b ∧ ¬g.val ≤ P then V P b else 0

private def xpart (b g : NonzeroIdeal) : NonzeroIdeal :=
  part b fun P => if V P b = 1 ∧ ¬g.val ≤ P then 1 else 0

private theorem val_d (b g : NonzeroIdeal) (P : Ideal Integer) :
    V P (dpart b g) = if g.val ≤ P then V P b else 0 :=
  val_part' _ _ (by intro Q h; simp [h]) P

private theorem val_y (b g : NonzeroIdeal) (P : Ideal Integer) :
    V P (ypart b g) = if 2 ≤ V P b ∧ ¬g.val ≤ P then V P b else 0 :=
  val_part' _ _ (by intro Q h; simp [h]) P

private theorem val_x (b g : NonzeroIdeal) (P : Ideal Integer) :
    V P (xpart b g) = if V P b = 1 ∧ ¬g.val ≤ P then 1 else 0 :=
  val_part' _ _ (by intro Q h; simp [h]) P

private theorem d_eq (b g : NonzeroIdeal) : (dpart b g).val = sharedPartValue b g.val := by
  rw [dpart, part_fprod _ _ (by intro P h; simp [h]), sharedPartValue, finprod_mem_def]
  apply finprod_congr
  intro P
  by_cases h : g.val ≤ P <;> simp [Set.mulIndicator, h]

private theorem y_eq (b g : NonzeroIdeal) : (ypart b g).val = higherPartValue b g.val := by
  rw [ypart, part_fprod _ _ (by intro P h; simp [h]), higherPartValue, finprod_mem_def]
  apply finprod_congr
  intro P
  by_cases h : 2 ≤ V P b ∧ ¬g.val ≤ P <;> simp [Set.mulIndicator, h]

private theorem x_eq (b g : NonzeroIdeal) : (xpart b g).val = linearPartValue b g.val := by
  rw [xpart, part_fprod _ _ (by intro P h; simp [h]), linearPartValue, finprod_mem_def]
  apply finprod_congr
  intro P
  by_cases h : V P b = 1 ∧ ¬g.val ≤ P <;> simp [Set.mulIndicator, h]

private theorem separation (b g : NonzeroIdeal) :
    imul (imul (dpart b g) (ypart b g)) (xpart b g) = b := by
  apply val_ext
  intro P
  rw [val_mul, val_mul, val_d, val_y, val_x]
  by_cases hg : g.val ≤ P
  · simp [hg]
  · by_cases h : 2 ≤ V P b
    · simp [hg, h, show V P b ≠ 1 by omega]
    · by_cases hh : V P b = 1
      · simp [hg, hh]
      · simp [hg, show V P b = 0 by omega]

theorem supported_separation : Spec.supportedSeparation := by
  intro b g
  refine ⟨(dpart b g, ypart b g, xpart b g),
    ⟨val_d b g, val_y b g, val_x b g, d_eq b g, y_eq b g, x_eq b g,
      congrArg Subtype.val (separation b g)⟩, ?_⟩
  rintro ⟨d, y, x⟩ ⟨hd, hy, hx, _⟩
  exact Prod.ext (val_ext fun P => (hd P).trans (val_d b g P).symm) <|
    Prod.ext (val_ext fun P => (hy P).trans (val_y b g P).symm)
      (val_ext fun P => (hx P).trans (val_x b g P).symm)

private def comp (I : NonzeroIdeal) (j : Fin 5) : NonzeroIdeal :=
  part I fun P => if V P I = j.val + 1 then 1 else 0

private theorem comp_eq (I : NonzeroIdeal) (j : Fin 5) :
    (comp I j).val = componentValue I j := component_fprod I j

private theorem val_comp (I : NonzeroIdeal) (j : Fin 5) (P : Ideal Integer) :
    V P (comp I j) = if V P I = j.val + 1 then 1 else 0 :=
  val_part' _ _ (by intro Q h; simp [h]) P

private theorem comp_divides (I : NonzeroIdeal) (j : Fin 5) : I.val ≤ (comp I j).val := by
  apply le_iff_val.mpr
  intro P
  rw [val_comp]
  split <;> omega

theorem dyadic_partition : Spec.dyadicPartition := by
  intro S B hB
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hg {x : ℝ} (hx : 1 ≤ x) (n : ℕ) :
      InDyadicBand ((2 : ℝ)^n) x ↔
        (n : ℝ) ≤ Real.log x / Real.log 2 ∧ Real.log x / Real.log 2 < (n : ℝ) + 1 := by
    rw [InDyadicBand, Set.mem_Ico, ← pow_succ', le_div_iff₀ hl, div_lt_iff₀ hl,
      ← Real.log_pow, ← Nat.cast_succ, ← Real.log_pow,
      Real.log_le_log_iff (by positivity) (by linarith),
      Real.log_lt_log_iff (by linarith) (by positivity)]
  refine ⟨?_, ?_⟩
  · intro b hb
    let k (j : Fin 5) := ⌊Real.log (Spec.q (comp b j).val) / Real.log 2⌋₊
    have hp (j : Fin 5) : 0 ≤ Real.log (Spec.q (comp b j).val) / Real.log 2 :=
      div_nonneg (Real.log_nonneg (q_ge_one _)) hl.le
    have hk : inBlockValue k b := by
      intro j
      rw [← comp_eq]
      exact (hg (q_ge_one _) _).mpr ⟨Nat.floor_le (hp j), Nat.lt_floor_add_one _⟩
    refine ⟨k, hk, fun n hn => funext fun j => ?_⟩
    have h := (hg (q_ge_one (comp b j)) (n j)).mp (by simpa only [comp_eq] using hn j)
    exact (Nat.floor_eq_iff (hp j)).mpr h |>.symm
  · let N := ⌊Real.log B / Real.log 2⌋₊ + 1
    have hcap (k : Spec.blockIndices S B) (j : Fin 5) : k.val j < N := by
      obtain ⟨b, hb, hk⟩ := k.property
      have h := (hg (q_ge_one (comp b j)) (k.val j)).mp (by simpa only [comp_eq] using hk j)
      have hq : Spec.q (comp b j).val ≤ B := (q_mono (comp_divides b j)).trans hb.2.2
      exact Nat.lt_succ_of_le ((Nat.le_floor_iff (div_nonneg (Real.log_nonneg hB) hl.le)).mpr
        (h.1.trans (div_le_div_of_nonneg_right (Real.log_le_log (q_pos _) hq) hl.le)))
    let f (k : Spec.blockIndices S B) (j : Fin 5) : Fin N := ⟨k.val j, hcap k j⟩
    have hf : Function.Injective f := fun k k' h =>
      Subtype.ext (funext fun j => congrArg Fin.val (congrFun h j))
    let := Finite.of_injective f hf
    refine ⟨Set.toFinite _, ?_⟩
    have hc := Nat.card_le_card_of_injective f hf
    rw [Nat.card_pi] at hc
    simp at hc
    have hN : (N : ℝ) ≤ 1 + Real.log B / Real.log 2 := by
      have h := Nat.floor_le (div_nonneg (Real.log_nonneg hB) hl.le)
      dsimp only [N]
      push_cast
      linarith
    exact (show (Nat.card (Spec.blockIndices S B) : ℝ) ≤ (N : ℝ)^5 by exact_mod_cast hc).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg N) hN 5)

private def gpart (b b' : NonzeroIdeal) : NonzeroIdeal :=
  part b fun P => min (min 1 (V P b)) (min 1 (V P b'))

private theorem val_g (b b' : NonzeroIdeal) (P : Ideal Integer) :
    V P (gpart b b') = min (min 1 (V P b)) (min 1 (V P b')) :=
  val_part' _ _ (by intro Q h; simp [h]) P

private theorem g_eq (b b' : NonzeroIdeal) : (gpart b b').val = commonRadicalValue b b' := by
  rw [commonRadicalValue, ← radical_eq, ← radical_eq]
  symm
  apply le_antisymm
  · apply sup_le
    · exact le_iff_val.mpr fun P => by rw [val_rad, val_g]; exact min_le_left _ _
    · exact le_iff_val.mpr fun P => by rw [val_rad, val_g]; exact min_le_right _ _
  · let K : NonzeroIdeal := ⟨(rpart b).val ⊔ (rpart b').val,
      by intro h; exact (rpart b).property (le_bot_iff.mp (le_sup_left.trans_eq h))⟩
    change (gpart b b').val ≤ K.val
    apply le_iff_val.mpr
    intro P
    rw [val_g]
    exact le_min
      ((le_iff_val.mp (show (rpart b).val ≤ K.val from le_sup_left) P).trans_eq (val_rad b P))
      ((le_iff_val.mp (show (rpart b').val ≤ K.val from le_sup_right) P).trans_eq (val_rad b' P))

theorem common_radical_ne_bot (b b' : NonzeroIdeal) :
    commonRadicalValue b b' ≠ ⊥ := (g_eq b b') ▸ (gpart b b').property

private theorem divides_prime {g : NonzeroIdeal} {P : Ideal Integer} (hP : Prime P) :
    g.val ≤ P ↔ 1 ≤ V P g := by
  rw [Eis.valuation_le_iff P g (Ideal.isPrime_of_prime hP) hP.ne_zero 1, pow_one]

private theorem val_rad_shared {a g : NonzeroIdeal}
    (hg : ∀ P, V P g ≤ min 1 (V P a)) :
    rpart (dpart a g) = g := by
  apply val_ext
  intro P
  rw [val_rad, val_d]
  by_cases ha : V P a = 0
  · have h := hg P
    simp [ha] at h ⊢
    exact h.symm
  · have hp := prime_of_val_ne_zero ha
    rw [divides_prime hp]
    have h := hg P
    by_cases hp' : 1 ≤ V P g
    · rw [ite_eq_left hp']
      omega
    · rw [ite_eq_right hp']
      omega

private theorem shared_le (a g : NonzeroIdeal) : a.val ≤ (dpart a g).val := by
  exact le_iff_val.mpr fun P => by rw [val_d]; split <;> omega

private theorem linear_le (a g : NonzeroIdeal) : a.val ≤ (xpart a g).val := by
  exact le_iff_val.mpr fun P => by rw [val_x]; split <;> omega

private theorem radical_split (a g : NonzeroIdeal) :
    rpart a = imul (imul (rpart (dpart a g)) (xpart a g)) (rpart (ypart a g)) := by
  apply val_ext
  intro P
  rw [val_mul, val_mul, val_rad, val_rad, val_rad, val_d, val_x, val_y]
  by_cases h : g.val ≤ P
  · simp [h]
  · by_cases h' : V P a = 1
    · simp [h, h']
    · by_cases h'' : 2 ≤ V P a
      · simp [h, h', h'']
      · simp [h, show V P a = 0 by omega]

private theorem weighted_radical_le (a g : NonzeroIdeal) :
    a.val ≤ (imul (imul (rpart (dpart a g)) (xpart a g)) (ipow (rpart (ypart a g)) 2)).val := by
  apply le_iff_val.mpr
  intro P
  rw [val_mul, val_mul, val_pow, val_rad, val_rad, val_d, val_x, val_y]
  by_cases h : g.val ≤ P
  · simp [h]
  · by_cases h' : V P a = 1
    · simp [h, h']
    · by_cases h'' : 2 ≤ V P a
      · simp [h, h', min_eq_left (by omega : 1 ≤ V P a), h'']
      · simp [h, show V P a = 0 by omega]

private theorem comp_linear (a g : NonzeroIdeal) :
    comp a 0 = imul (comp (dpart a g) 0) (xpart a g) := by
  apply val_ext
  intro P
  rw [val_mul, val_comp, val_comp, val_d, val_x]
  by_cases h : g.val ≤ P <;> simp [h]

private theorem q_radical (b : NonzeroIdeal) (hb : sixthPowerFreeValue b) :
    Spec.q (rpart b).val = ∏ j : Fin 5, Spec.q (comp b j).val := by
  rw [radical_eq, SexticSieveDefs.radical_eq_components b hb]
  simp_rw [← comp_eq]
  exact_mod_cast normCard_prod Finset.univ (fun j : Fin 5 => (comp b j).val)
    (fun j _ => (comp b j).property)

private theorem shared_sixth_free (b g : NonzeroIdeal) (hb : sixthPowerFreeValue b) :
    sixthPowerFreeValue (dpart b g) := fun P =>
  ((le_iff_val.mp (shared_le b g)) P).trans_lt (hb P)

private def outside (b g : NonzeroIdeal) : NonzeroIdeal :=
  part b fun P => if 0 < V P b ∧ ¬g.val ≤ P then 1 else 0

private theorem outside_eq (b g : NonzeroIdeal) :
    (outside b g).val = radicalOutsideValue b g.val := by
  rw [outside, part_fprod _ _ (by intro P h; simp [h]), radicalOutsideValue, finprod_mem_def]
  apply finprod_congr
  intro P
  by_cases h : 0 < V P b ∧ ¬g.val ≤ P <;> simp [Set.mulIndicator, h]

private theorem val_out (b g : NonzeroIdeal) (P : Ideal Integer) :
    V P (outside b g) = if 0 < V P b ∧ ¬g.val ≤ P then 1 else 0 :=
  val_part' _ _ (by intro Q h; simp [h]) P

private theorem outside_split (b g : NonzeroIdeal) :
    rpart b = imul g (outside b g) → Spec.q (rpart b).val = Spec.q g.val * Spec.q (outside b g).val :=
  fun h => by rw [h, q_mul]

private theorem radical_outside (b g : NonzeroIdeal)
    (hg : ∀ P, V P g ≤ min 1 (V P b)) :
    rpart b = imul g (outside b g) := by
  apply val_ext
  intro P
  rw [val_mul, val_rad, val_out]
  have hh := hg P
  by_cases hv : V P b = 0
  · simp [hv] at hh ⊢
    exact hh.symm
  · rw [divides_prime (prime_of_val_ne_zero hv)]
    by_cases hs : 1 ≤ V P g
    · simp [hs]
      omega
    · rw [ite_eq_left ⟨Nat.pos_of_ne_zero hv, hs⟩]
      omega

private def commonKind (b b' : NonzeroIdeal) (same : Prop) [Decidable same] : NonzeroIdeal :=
  part b fun P => if 0 < V P b ∧ 0 < V P b' ∧
    ((V P b = V P b') ↔ same) then 1 else 0

private theorem val_kind (b b' : NonzeroIdeal) (same : Prop) [Decidable same] (P : Ideal Integer) :
    V P (commonKind b b' same) = if 0 < V P b ∧ 0 < V P b' ∧
      ((V P b = V P b') ↔ same) then 1 else 0 :=
  val_part' _ _ (by intro Q h; simp [h]) P

private theorem matching_eq (b b' : NonzeroIdeal) :
    (commonKind b b' True).val = matchingRadicalValue b b' := by
  rw [commonKind, part_fprod _ _ (by intro P h; simp [h]), matchingRadicalValue, finprod_mem_def]
  apply finprod_congr
  intro P
  have h : (0 < V P b ∧ 0 < V P b' ∧ ((V P b = V P b') ↔ True)) ↔
      (0 < V P b ∧ V P b = V P b') := by
    simp only [iff_true]
    constructor
    · exact fun h => ⟨h.1, h.2.2⟩
    · exact fun h => ⟨h.1, h.2 ▸ h.1, h.2⟩
  by_cases hh : 0 < V P b ∧ V P b = V P b'
  · simp [Set.mulIndicator, hh, h.mpr hh]
  · rw [ite_eq_right (show ¬(0 < V P b ∧ 0 < V P b' ∧ (V P b = V P b' ↔ True)) from
      fun H => hh (h.mp H))]
    simp [Set.mulIndicator, hh]

private theorem differing_eq (b b' : NonzeroIdeal) :
    (commonKind b b' False).val = differingRadicalValue b b' := by
  rw [commonKind, part_fprod _ _ (by intro P h; simp [h]), differingRadicalValue, finprod_mem_def]
  apply finprod_congr
  intro P
  by_cases h : 0 < V P b ∧ 0 < V P b' ∧ V P b ≠ V P b' <;> simp [Set.mulIndicator, h]

private theorem common_kind_split (b b' : NonzeroIdeal) :
    gpart b b' = imul (commonKind b b' True) (commonKind b b' False) := by
  apply val_ext
  intro P
  rw [val_mul, val_kind, val_kind, val_g]
  by_cases hb : 0 < V P b <;> by_cases hb' : 0 < V P b' <;>
    by_cases h : V P b = V P b' <;> simp [hb, hb', h] <;> omega

private theorem conductor_q (b b' : NonzeroIdeal) :
    (conductorNormValue b b' : ℝ) = Spec.q (commonKind b b' False).val *
      Spec.q (outside b (gpart b b')).val * Spec.q (outside b' (gpart b b')).val := by
  change Spec.q (conductorValue b b') = _
  rw [conductorValue, ← differing_eq, ← g_eq, ← outside_eq, ← outside_eq]
  exact (q_mul (imul _ _) _).trans (by rw [q_mul])

private theorem radical_dyadic (k : Fin 5 → ℕ) (b : NonzeroIdeal)
    (hb : sixthPowerFreeValue b) (hk : inBlockValue k b) :
    blockScaleValue k ≤ Spec.q (rpart b).val ∧ Spec.q (rpart b).val ≤ 32 * blockScaleValue k := by
  rw [q_radical b hb]
  constructor
  · exact Finset.prod_le_prod₀ (fun _ _ => by positivity)
      (fun j _ => by simpa only [comp_eq] using (hk j).1)
  · calc
      _ ≤ ∏ j : Fin 5, 2 * (2 : ℝ)^k j :=
        Finset.prod_le_prod₀ (fun _ _ => by positivity)
          (fun j _ => by simpa only [comp_eq] using (hk j).2.le)
      _ = _ := by norm_num [Finset.prod_mul_distrib, blockScaleValue]

private theorem pair_g_le (b b' a : NonzeroIdeal) (ha : a ∈ ({b,b'} : Set NonzeroIdeal)) :
    ∀ P, V P (gpart b b') ≤ min 1 (V P a) := by
  intro P
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
  rcases ha with rfl | rfl
  · exact (val_g _ _ _).le.trans (min_le_left _ _)
  · exact (val_g _ _ _).le.trans (min_le_right _ _)

theorem radical_shared_part (b b' a d : NonzeroIdeal)
    (ha : a ∈ ({b, b'} : Set NonzeroIdeal))
    (hd : d.val = sharedPartValue a (commonRadicalValue b b')) :
    radicalValue d = commonRadicalValue b b' := by
  rw [← g_eq] at hd
  have h : d = dpart a (gpart b b') := Subtype.ext (hd.trans (d_eq _ _).symm)
  rw [h, ← radical_eq, val_rad_shared (pair_g_le b b' a ha), g_eq]

private theorem cut_scale (k : Fin 5 → ℕ) (b b' a : NonzeroIdeal)
    (ha : a ∈ ({b,b'} : Set NonzeroIdeal))
    (hb : sixthPowerFreeValue a) (hk : inBlockValue k a) :
    let g := gpart b b'
    let d := dpart a g
    let x := xpart a g
    let y := ypart a g
    let X := Spec.linearScale k d
    let Y := Spec.higherScale k d
    let U' := reducedScaleValue (blockScaleValue k) b b'
    (X ≤ Spec.q x.val ∧ Spec.q x.val ≤ 2 * X) ∧
    (Y ≤ Spec.q (rpart y).val ∧ Spec.q (rpart y).val ≤ 16 * Y) ∧
    (U' ≤ X * Y ∧ X * Y ≤ 32 * U') ∧
    Spec.q g.val * X * Y^2 ≤ Spec.q a.val := by
  let g := gpart b b'
  let d := dpart a g
  let x := xpart a g
  let y := ypart a g
  let X := Spec.linearScale k d
  let Y := Spec.higherScale k d
  let U' := reducedScaleValue (blockScaleValue k) b b'
  change (X ≤ Spec.q x.val ∧ Spec.q x.val ≤ 2 * X) ∧
    (Y ≤ Spec.q (rpart y).val ∧ Spec.q (rpart y).val ≤ 16 * Y) ∧
    (U' ≤ X * Y ∧ X * Y ≤ 32 * U') ∧
    Spec.q g.val * X * Y^2 ≤ Spec.q a.val
  let s := Finset.univ.erase (0 : Fin 5)
  let L (j : Fin 5) : ℝ := 2 ^ k j / Spec.q (comp d j).val
  let R (j : Fin 5) : ℝ := Spec.q (comp a j).val / Spec.q (comp d j).val
  have hL (j : Fin 5) : 0 < L j := div_pos (by positivity) (q_pos _)
  have hR (j : Fin 5) : 0 < R j := div_pos (q_pos _) (q_pos _)
  have hLR (j : Fin 5) : L j ≤ R j ∧ R j ≤ 2 * L j := by
    dsimp only [L, R]
    rw [← mul_div_assoc]
    exact ⟨div_le_div_of_nonneg_right (by simpa only [comp_eq] using (hk j).1) (q_pos _).le,
      div_le_div_of_nonneg_right (by simpa only [comp_eq] using (hk j).2.le) (q_pos _).le⟩
  have hx : R 0 = Spec.q x.val := by
    dsimp only [R, x, d]
    rw [comp_linear, q_mul, mul_comm, mul_div_cancel_right₀ _ (q_pos _).ne']
  have hgd : rpart d = g := val_rad_shared (pair_g_le b b' a ha)
  have hs : (0 : Fin 5) ∉ s := Finset.notMem_erase _ _
  have huniv : insert (0 : Fin 5) s = Finset.univ :=
    Finset.insert_erase (Finset.mem_univ _)
  have hRprod : ∏ j : Fin 5, R j = Spec.q (rpart a).val / Spec.q g.val := by
    dsimp only [R]
    rw [Finset.prod_div_distrib, ← q_radical a hb, ← q_radical d (shared_sixth_free a g hb), hgd]
  have hLprod : ∏ j : Fin 5, L j = U' := by
    dsimp only [L, U', reducedScaleValue, blockScaleValue]
    rw [Finset.prod_div_distrib, ← q_radical d (shared_sixth_free a g hb), hgd, g_eq]
  have hrad : Spec.q (rpart a).val = Spec.q g.val * Spec.q x.val * Spec.q (rpart y).val := by
    have h := congrArg (fun I : NonzeroIdeal => Spec.q I.val) (radical_split a g)
    change _ = Spec.q (imul (imul (rpart d) x) (rpart y)).val at h
    rw [q_mul, q_mul, hgd] at h
    exact h
  have hy : ∏ j ∈ s, R j = Spec.q (rpart y).val := by
    rw [← huniv, Finset.prod_insert hs, hx, hrad] at hRprod
    field_simp [(q_pos g).ne'] at hRprod
    exact mul_left_cancel₀ (q_pos x).ne' (by convert hRprod using 1)
  have hX : X = max 1 (L 0) := by simp [X, Spec.linearScale, L, comp_eq]
  have hY : Y = max 1 (∏ j ∈ s, L j) := by simp [Y, Spec.higherScale, L, comp_eq, s]
  have hxl : X ≤ Spec.q x.val :=
    hX.symm ▸ max_le (q_ge_one x) (hx ▸ (hLR 0).1)
  have hxu : Spec.q x.val ≤ 2 * X := by
    rw [← hx, hX]
    exact (hLR 0).2.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
  have hyl : Y ≤ Spec.q (rpart y).val := by
    rw [hY, ← hy]
    exact max_le (hy.symm ▸ q_ge_one _) (Finset.prod_le_prod₀
      (fun j _ => (hL j).le) (fun j _ => (hLR j).1))
  have hyu : Spec.q (rpart y).val ≤ 16 * Y := by
    rw [← hy, hY]
    calc
      _ ≤ ∏ j ∈ s, 2 * L j := Finset.prod_le_prod₀ (fun j _ => (hR j).le) (fun j _ => (hLR j).2)
      _ = 16 * ∏ j ∈ s, L j := by norm_num [s, Finset.prod_mul_distrib]
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
  have hXp : 1 ≤ X := hX.symm ▸ le_max_left _ _
  have hYp : 1 ≤ Y := hY.symm ▸ le_max_left _ _
  refine ⟨⟨hxl, hxu⟩, ⟨hyl, hyu⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [← hLprod, ← huniv, Finset.prod_insert hs, hX, hY]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _)
      (Finset.prod_nonneg fun j _ => (hL j).le) (le_trans zero_le_one (le_max_left _ _))
  · have hh := (radical_dyadic k a hb hk).2
    rw [hrad] at hh
    have he : blockScaleValue k = U' * Spec.q g.val := by
      dsimp only [U', reducedScaleValue]
      rw [← g_eq, div_mul_cancel₀ _ (q_pos g).ne']
    rw [he] at hh
    have hh' : Spec.q x.val * Spec.q (rpart y).val ≤ 32 * U' := by
      apply le_of_mul_le_mul_left _ (q_pos g)
      convert hh using 1 <;> ring
    exact (mul_le_mul hxl hyl (by linarith) (q_pos x).le).trans hh'
  · have hh := q_mono (weighted_radical_le a g)
    rw [q_mul, q_mul, q_pow, hgd] at hh
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hxl (q_pos g).le)
      (pow_le_pow_left₀ (by linarith) hyl 2) (sq_nonneg _) (by positivity)).trans hh

theorem block_sizes : Spec.blockSizes := by
  intro S B hB k b b' hb hb' hk hk'
  let g := gpart b b'
  let U' := reducedScaleValue (blockScaleValue k) b b'
  let D := Spec.q (commonKind b b' False).val
  let C : ℝ := conductorNormValue b b'
  have hG : 0 < Spec.q g.val := q_pos g
  have hU : 0 < U' := by
    dsimp only [U', reducedScaleValue]
    rw [← g_eq]
    exact div_pos (Finset.prod_pos fun _ _ => by positivity) hG
  have hout (a : NonzeroIdeal) (ha : a ∈ ({b,b'} : Set NonzeroIdeal))
      (ha' : sixthPowerFreeValue a) (hka : inBlockValue k a) :
      U' ≤ Spec.q (outside a g).val ∧ Spec.q (outside a g).val ≤ 32 * U' := by
    have h := radical_dyadic k a ha' hka
    rw [outside_split a g (radical_outside a g (pair_g_le b b' a ha))] at h
    dsimp only [U', reducedScaleValue]
    rw [← g_eq]
    constructor
    · apply (div_le_iff₀ hG).mpr
      simpa [mul_comm] using h.1
    · rw [← mul_div_assoc]
      apply (le_div_iff₀ hG).mpr
      convert h.2 using 1; ring
  have h₁ := hout b (by simp) hb.2.1 hk
  have h₂ := hout b' (by simp) hb'.2.1 hk'
  refine ⟨⟨by rw [← g_eq]; exact hG, hU, by rw [← differing_eq]; exact q_pos _,
    ?_, ?_⟩, ?_⟩
  · rw [conductor_q, ← differing_eq, pow_two, ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h₁.1 (q_pos _).le) h₂.1 hU.le (by positivity)
  · rw [conductor_q, ← differing_eq]
    calc
      _ ≤ D * (32 * U') * (32 * U') :=
        mul_le_mul (mul_le_mul_of_nonneg_left h₁.2 (q_pos _).le) h₂.2
          (q_pos _).le (by dsimp only [D]; positivity)
      _ = _ := by dsimp only [D]; ring
  · intro a ha d y x hd hy hx
    rw [← g_eq] at hd hy hx
    have hd' : d = dpart a g := Subtype.ext (hd.trans (d_eq a g).symm)
    have hy' : y = ypart a g := Subtype.ext (hy.trans (y_eq a g).symm)
    have hx' : x = xpart a g := Subtype.ext (hx.trans (x_eq a g).symm)
    subst d y x
    have ha' : a ∈ columnsValue S B := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rcases ha with rfl | rfl <;> assumption
    have hka : inBlockValue k a := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rcases ha with rfl | rfl <;> assumption
    obtain ⟨hX, hY, hXY, hsize⟩ := cut_scale k b b' a ha ha'.2.1 hka
    rw [← g_eq, ← radical_eq]
    let X := Spec.linearScale k (dpart a g)
    let Y := Spec.higherScale k (dpart a g)
    have hXp : 0 ≤ X := zero_le_one.trans (le_max_left _ _)
    have hsz : Spec.q g.val * X * Y^2 ≤ B := hsize.trans ha'.2.2
    refine ⟨hX, hY, hXY, hsz, ?_⟩
    calc
      _ ≤ Spec.q g.val * (X * Y)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hU.le hXY.1 2) hG.le
      _ = X * (Spec.q g.val * X * Y^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsz hXp

theorem dual_sizes : Spec.dualSizes := by
  intro S A B hA hB k b b' e hb hb' hk hk' he
  obtain ⟨⟨hG, hU, hD, hC₁, hC₂⟩, hside⟩ := block_sizes S B hB k b b' hb hb' hk hk'
  let U' := reducedScaleValue (blockScaleValue k) b b'
  let C : ℝ := conductorNormValue b b'
  let D := Spec.q (differingRadicalValue b b')
  let G := Spec.q (commonRadicalValue b b')
  let Z := dualScaleValue A (blockScaleValue k) b b' e
  change 0 < U' at hU
  change D * U'^2 ≤ C at hC₁
  change C ≤ 1024 * D * U'^2 at hC₂
  have hD₁ : 1 ≤ D := by dsimp only [D]; rw [← differing_eq]; exact q_ge_one _
  have hE := q_ge_one e
  have hC : 0 < C := (by positivity : 0 < D * U'^2).trans_le hC₁
  have hDGe : D * Spec.q e.val ≤ G := by
    rw [← matching_eq] at he
    dsimp only [D, G]
    rw [← differing_eq, ← g_eq, common_kind_split, q_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (q_mono he) (q_pos _).le
  have hZ : Z = U'^2 * D * Spec.q e.val / A := rfl
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · apply div_le_div_of_nonneg_left (by linarith) hU
    have hs : U' ≤ Real.sqrt C := by
      rw [Real.le_sqrt hU.le hC.le]
      exact (le_mul_of_one_le_left (sq_nonneg _) hD₁).trans hC₁
    exact hs.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) hE)
  · intro Φ f K hf h hh
    have hApos : 0 < A := by linarith
    have hs : 0 ≤ A * normSquared (embedding h) / (C * Spec.q e.val) := by
      exact div_nonneg (mul_nonneg hApos.le (sq_nonneg _)) (by positivity)
    have hm := hf.2.2.2.2.2
      ⟨hs, subset_tsupport _ hh⟩
    have hm' : A * normSquared (embedding h) / (C * Spec.q e.val) ≤ K := hm.2
    change normSquared (embedding h) ≤ 1024 * K * Z
    rw [hZ, ← mul_div_assoc]
    apply (le_div_iff₀ hApos).mpr
    calc
      normSquared (embedding h) * A ≤ K * (C * Spec.q e.val) := by
        rw [mul_comm]
        exact (div_le_iff₀ (mul_pos hC (q_pos e))).mp hm'
      _ ≤ K * ((1024 * D * U'^2) * Spec.q e.val) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC₂ (q_pos e).le) hf.1.le
      _ = _ := by ring
  · intro a ha d hd
    rw [← g_eq] at hd
    have hd' : d = dpart a (gpart b b') := Subtype.ext (hd.trans (d_eq _ _).symm)
    have hh := (hside a ha d (ypart a (gpart b b')) (xpart a (gpart b b'))
      (hd'.symm ▸ (g_eq b b') ▸ d_eq _ _) (g_eq b b' ▸ y_eq _ _) (g_eq b b' ▸ x_eq _ _)).2.2.2.2
    change Z ≤ Spec.linearScale k d * B / A
    rw [hZ]
    apply div_le_div_of_nonneg_right _ (by linarith)
    calc
      U'^2 * D * Spec.q e.val = U'^2 * (D * Spec.q e.val) := by ring
      _ ≤ U'^2 * G := mul_le_mul_of_nonneg_left hDGe (sq_nonneg _)
      _ = G * U'^2 := mul_comm _ _
      _ ≤ _ := hh

private def Divisors (I : NonzeroIdeal) := {J : NonzeroIdeal // I.val ≤ J.val}

private theorem divisor_to_pair (I : NonzeroIdeal) (J : Divisors I) :
    ∃ K : NonzeroIdeal, idealMul (J.val, K) = I := by
  obtain ⟨K, hk⟩ := Ideal.dvd_iff_le.mpr J.property
  have hn : K ≠ 0 := by
    intro h
    exact I.property (hk.trans (by simp [h]))
  exact ⟨⟨K, hn⟩, Subtype.ext hk.symm⟩

private def divisorEmbed (I : NonzeroIdeal) :
    Divisors I ↪ {p : NonzeroIdeal × NonzeroIdeal // idealMul p = I} where
  toFun J := ⟨(J.val, (divisor_to_pair I J).choose), (divisor_to_pair I J).choose_spec⟩
  inj' := fun _ _ h => Subtype.ext (congrArg (fun p => p.val.1) h)

private instance factor_pairs_finite (I : NonzeroIdeal) :
    Finite {p : NonzeroIdeal × NonzeroIdeal // idealMul p = I} :=
  Finite.of_equiv _ (exponentsEquiv I).symm

private instance divisors_finite (I : NonzeroIdeal) : Finite (Divisors I) :=
  Finite.of_injective (divisorEmbed I) (divisorEmbed I).injective

private theorem divisors_card (I : NonzeroIdeal) :
    Nat.card (Divisors I) ≤ idealDivisorCount I :=
  (Nat.card_le_card_of_injective (divisorEmbed I) (divisorEmbed I).injective).trans_eq
    (factor_pairs_card I)

private theorem div_radical_pow (I : NonzeroIdeal) (hI : sixthPowerFreeValue I) :
    (ipow (rpart I) 5).val ≤ I.val := by
  apply le_iff_val.mpr
  intro P
  rw [val_pow, val_rad]
  have h := hI P
  change V P I < 6 at h
  omega

private theorem divisor_bound_uniform (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (B : ℝ), 1 ≤ B → ∀ I : NonzeroIdeal, Spec.q I.val ≤ B →
      (Nat.card (Divisors I) : ℝ) ≤ K * B ^ ε := by
  obtain ⟨K, hK, hτ⟩ := SexticIdealSizes.divisor_power_bound 1 ε (by norm_num) hε
  refine ⟨K, hK, fun B hB I hI => ?_⟩
  have hh := hτ I
  rw [Real.rpow_one] at hh
  exact (show (Nat.card (Divisors I) : ℝ) ≤ idealDivisorCount I by
    exact_mod_cast divisors_card I).trans (hh.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (q_pos I).le hI hε.le) hK.le))

private theorem ideal_count_linear :
    ∃ K : ℝ, 0 < K ∧ ∀ Y : ℝ, 1 ≤ Y → (Nat.card (idealsUpTo Y) : ℝ) ≤ K * Y := by
  obtain ⟨C, hC, hcount⟩ := SexticIdealSizes.ideal_count
  let c := Real.pi / (3 * Real.sqrt 3)
  refine ⟨C + c, add_pos_of_pos_of_nonneg hC (by dsimp only [c]; positivity), ?_⟩
  intro Y hY
  have hs : Real.sqrt Y ≤ Y := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith [mul_nonneg (by linarith : 0 ≤ Y) (by linarith : 0 ≤ Y - 1)]
  have h := (le_abs_self _).trans (hcount Y hY)
  change (Nat.card (idealsUpTo Y) : ℝ) - c * Y ≤ C * Real.sqrt Y at h
  exact sub_le_iff_le_add.mp (h.trans (mul_le_mul_of_nonneg_left hs hC.le)) |>.trans_eq
    (by ring)

theorem higher_part_count : Spec.higherPartCount := by
  intro ε hε
  obtain ⟨C, hC, hbound⟩ := divisor_bound_uniform (ε/5) (by positivity)
  obtain ⟨K, hK, hcount⟩ := ideal_count_linear
  refine ⟨K * C, mul_pos hK hC, ?_⟩
  intro Y hY
  have : Fintype (idealsUpTo Y) := (ZCount.ideals_up_to_finite Y).fintype
  let carrier := Σ r : idealsUpTo Y, Divisors (ipow r.val 5)
  let f (y : Spec.higherPartsUpTo Y) : carrier :=
    ⟨⟨rpart y.val, by change Spec.q (rpart y.val).val ≤ Y; rw [radical_eq]; exact y.property.1⟩,
      ⟨y.val, div_radical_pow y.val fun P => by
        rcases y.property.2 P with h | h
        · simp [h]
        · exact h.2⟩⟩
  have hf : Function.Injective f := fun y y' h =>
    Subtype.ext (congrArg (fun p : carrier => p.2.val) h)
  have : Finite (Spec.higherPartsUpTo Y) := Finite.of_injective f hf
  refine ⟨Set.toFinite _, ?_⟩
  calc
    _ ≤ (Nat.card carrier : ℝ) := by exact_mod_cast Nat.card_le_card_of_injective f hf
    _ = ∑ r : idealsUpTo Y, (Nat.card (Divisors (ipow r.val 5)) : ℝ) := by
      rw [Nat.card_sigma, Nat.cast_sum]
    _ ≤ ∑ _r : idealsUpTo Y, C * Y ^ ε := by
      apply Finset.sum_le_sum
      intro r _
      have hr : Spec.q r.val.val ≤ Y := r.property
      have hpow : Spec.q (ipow r.val 5).val ≤ Y ^ 5 := by
        rw [q_pow]
        exact pow_le_pow_left₀ (q_pos r.val).le hr _
      have h := hbound (Y ^ 5) (one_le_pow₀ hY) _ hpow
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ Y)] at h
      norm_num at h
      convert h using 3
      ring
    _ = (Nat.card (idealsUpTo Y) : ℝ) * (C * Y ^ ε) := by
      simp [Nat.card_eq_fintype_card, nsmul_eq_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right (hcount Y hY) (by positivity)).trans_eq (by ring)

theorem higher_part_mem_counting_range (b g y : NonzeroIdeal) (Y : ℝ)
    (hb : sixthPowerFreeValue b)
    (hy : y.val = higherPartValue b g.val) (hY : Spec.q (radicalValue y) ≤ Y) :
    y ∈ Spec.higherPartsUpTo Y := by
  refine ⟨hY, ?_⟩
  have h : y = ypart b g := Subtype.ext (hy.trans (y_eq b g).symm)
  intro P
  change V P y = 0 ∨ (2 ≤ V P y ∧ V P y < 6)
  rw [h, val_y]
  split
  · rename_i hp
    exact Or.inr ⟨hp.1, hb P⟩
  · exact Or.inl rfl

private def admissible (b : NonzeroIdeal) (p : Spec.MassIndex) : Prop :=
  let (g, d, other, e, t, y) := p
  (radicalValue d = g.val ∧ radicalValue other = g.val ∧ sixthPowerFreeValue other ∧ g.val ≤ e.val) ∧
  (sharedPartValue b g.val = d.val ∧ higherPartValue b g.val = y.val ∧ linearPartValue b g.val ≤ t.val)

private abbrev admissibleData (b : NonzeroIdeal) := {p : Spec.MassIndex // admissible b p}

private theorem admissible_divisors (b : NonzeroIdeal) (g d other e t y : NonzeroIdeal)
    (hp : admissible b (g, d, other, e, t, y)) :
    b.val ≤ g.val ∧ (ipow b 5).val ≤ other.val ∧ b.val ≤ e.val ∧ b.val ≤ t.val := by
  obtain ⟨⟨hg, hother, hfree, he⟩, hd, hy, ht⟩ := hp
  have hd' : d = dpart b g := Subtype.ext (hd.symm.trans (d_eq b g).symm)
  have hg' : b.val ≤ g.val := by
    rw [← hg, ← radical_eq]
    apply le_iff_val.mpr
    intro P
    rw [val_rad, hd']
    exact (min_le_right _ _).trans (le_iff_val.mp (shared_le b g) P)
  have hother' : rpart other = g := Subtype.ext ((radical_eq other).trans hother)
  have hp : (ipow b 5).val ≤ (ipow g 5).val := by
    apply le_iff_val.mpr
    intro P
    rw [val_pow, val_pow]
    exact Nat.mul_le_mul_left _ (le_iff_val.mp hg' P)
  rw [← x_eq] at ht
  exact ⟨hg', hp.trans (hother' ▸ div_radical_pow other hfree), hg'.trans he,
    (linear_le b g).trans ht⟩

private def dataEmbed (b : NonzeroIdeal) :
    admissibleData b ↪ (Divisors b × Divisors (ipow b 5) × Divisors b × Divisors b) where
  toFun := by
    rintro ⟨⟨g, d, other, e, t, y⟩, hp⟩
    have h := admissible_divisors b g d other e t y hp
    exact (⟨g, h.1⟩, ⟨other, h.2.1⟩, ⟨e, h.2.2.1⟩, ⟨t, h.2.2.2⟩)
  inj' := by
    rintro ⟨⟨g, d, o, e, t, y⟩, hp⟩ ⟨⟨g', d', o', e', t', y'⟩, hp'⟩ hh
    have hg : g = g' := congrArg (fun p => p.1.val) hh
    subst g'
    have ho : o = o' := congrArg (fun p => p.2.1.val) hh
    have he : e = e' := congrArg (fun p => p.2.2.1.val) hh
    have ht : t = t' := congrArg (fun p => p.2.2.2.val) hh
    have hd : d = d' := Subtype.ext (hp.2.1.symm.trans hp'.2.1)
    have hy : y = y' := Subtype.ext (hp.2.2.1.symm.trans hp'.2.2.1)
    subst o' e' t' d' y'
    rfl

private instance admissible_finite (b : NonzeroIdeal) : Finite (admissibleData b) :=
  Finite.of_injective (dataEmbed b) (dataEmbed b).injective

private theorem data_count (ε : ℝ) (hε : 0 < ε) : ∃ K : ℝ, 0 < K ∧
    ∀ B : ℝ, 1 ≤ B → ∀ b : NonzeroIdeal, Spec.q b.val ≤ B →
      (Nat.card (admissibleData b) : ℝ) ≤ K * (2 * B) ^ ε := by
  let δ := ε / 8
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨K, hK, hdiv⟩ := divisor_bound_uniform δ hδ
  refine ⟨K^4, by positivity, ?_⟩
  intro B hB b hb
  have hb5 : Spec.q (ipow b 5).val ≤ B^5 := by
    rw [q_pow]
    exact pow_le_pow_left₀ (q_pos b).le hb 5
  have h1 := hdiv B hB b hb
  have h5 := hdiv (B^5) (one_le_pow₀ hB) (ipow b 5) hb5
  have hcard := Nat.card_le_card_of_injective (dataEmbed b) (dataEmbed b).injective
  simp only [Nat.card_prod] at hcard
  calc
    _ ≤ (Nat.card (Divisors b) : ℝ) * ((Nat.card (Divisors (ipow b 5)) : ℝ) *
          ((Nat.card (Divisors b) : ℝ) * (Nat.card (Divisors b) : ℝ))) := by exact_mod_cast hcard
    _ ≤ (K * B^δ) * ((K * (B^5)^δ) * ((K * B^δ) * (K * B^δ))) := by
      gcongr
    _ = K^4 * B^ε := by
      rw [show (B^5 : ℝ)^δ = B^(5*δ) by
        rw [Real.rpow_mul (by linarith : 0 ≤ B), ← Real.rpow_natCast]; norm_num]
      have hBp : 0 < B := by linarith
      calc
        _ = K^4 * (B^δ * (B^(5*δ) * (B^δ * B^δ))) := by ring
        _ = _ := by
          rw [← Real.rpow_add hBp, ← Real.rpow_add hBp, ← Real.rpow_add hBp]
          congr 2
          dsimp only [δ]
          ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by linarith) (by linarith) hε.le) (by positivity)

private theorem mass_as_sum {family : Set NonzeroIdeal} [Fintype family] (z : family → ℂ)
    (p : Spec.MassIndex) :
    Spec.groupedMass z p = ∑ b : family, if admissible b.val p then ‖z b‖ ^ 2 else 0 := by
  rcases p with ⟨g, d, o, e, t, y⟩
  unfold Spec.groupedMass
  dsimp only
  split
  · rename_i h
    simp only [admissible, h, true_and, coefficientMassValue, finsum_eq_sum_of_fintype]
  · rename_i h
    simp only [admissible, h, false_and, ite_false, Finset.sum_const_zero]

theorem mass_bound : Spec.massBound := by
  intro ε hε
  obtain ⟨K, hK, hcount⟩ := data_count ε hε
  refine ⟨K, hK, ?_⟩
  intro S B hB family hfamily z
  let : Fintype family := ((SexticSieveDefs.columns_finite S B).subset hfamily).fintype
  have hfin (b : family) : {p | admissible b.val p}.Finite := by
    have : Finite (↑{p | admissible b.val p} : Type) := admissible_finite b.val
    exact Set.toFinite _
  let s (b : family) : Finset Spec.MassIndex := (hfin b).toFinset
  have hs (b : family) (p : Spec.MassIndex) : p ∈ s b ↔ admissible b.val p := by
    simp [s]
  let all : Finset Spec.MassIndex := Finset.univ.biUnion s
  have hsub : Function.support (Spec.groupedMass z) ⊆ ↑all := by
    intro p hp
    by_contra h
    have hnone (b : family) : ¬ admissible b.val p := fun hb =>
      h (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _, (hs b p).mpr hb⟩)
    exact hp (by simp [mass_as_sum, hnone])
  refine ⟨all.finite_toSet.subset hsub, ?_⟩
  rw [finsum_eq_finsetSum_of_support_subset _ hsub, finsum_eq_sum_of_fintype]
  simp_rw [mass_as_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _
  calc
    _ = ∑ p ∈ all, if p ∈ s b then ‖z b‖^2 else 0 := by simp only [hs]
    _ = ∑ _p ∈ s b, ‖z b‖^2 := by
      rw [← Finset.sum_filter]
      congr 1
      ext p
      simp only [Finset.mem_filter]
      exact ⟨And.right, fun hp => ⟨Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _, hp⟩, hp⟩⟩
    _ = (Nat.card (admissibleData b.val) : ℝ) * ‖z b‖^2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact congrArg (fun n : ℕ => (n : ℝ) * ‖z b‖^2)
        (Nat.card_eq_card_finite_toFinset (hfin b)).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (hcount B hB _ (hfamily b.property).2.2) (sq_nonneg _)

end
end OrdinaryV89.SexticBlockSizes
