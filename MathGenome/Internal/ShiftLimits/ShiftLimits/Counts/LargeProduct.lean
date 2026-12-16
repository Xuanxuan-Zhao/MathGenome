import MathGenome.Internal.ShiftLimits.ShiftLimits.Counts.Marks
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Counts.LargeProduct
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.PrimeCounts

open Finset Real Filter
open scoped BigOperators

namespace ShiftLimits

noncomputable section

abbrev largeProductMass := LargeProductSpec.largeProductMass

theorem divisibilityWeightZero : LargeProductSpec.divisibilityWeightZeroStatement := by
  intro N P h
  rw [Nat.div_eq_of_lt h, Nat.cast_zero, zero_div]

private theorem weightedPrimeInterval :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (B : Finset ℕ), (∀ p ∈ B, Nat.Prime p) →
      ∀ a b : ℝ, 0 < a → a ≤ b →
        (∑ p ∈ B, if a < (p : ℝ) ∧ (p : ℝ) ≤ b then log (p : ℝ) / p else 0)
          ≤ log b - log a + A := by
  classical
  obtain ⟨D, hD, hM⟩ := OrdinaryV89.PrimeCounts.weightedMertens
  refine ⟨2 * D + log 2, by positivity, ?_⟩
  intro B hB a b ha hab
  have h_nonneg (p : ℕ) : 0 ≤ log (p : ℝ) / p :=
    div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
  rw [← sum_filter]
  have hlog := log_le_log ha hab
  by_cases hb : 2 ≤ b
  · have hsub : B.filter (fun p : ℕ => a < (p : ℝ) ∧ (p : ℝ) ≤ b) ⊆
        LocalUniformity.primesUpTo b := by
      intro p hp
      obtain ⟨hpB, _, hpb⟩ := mem_filter.mp hp
      exact (LocalUniformity.mem_primesUpTo b p).2 ⟨hB p hpB, hpb⟩
    by_cases ha₂ : 2 ≤ a
    · have hsub' : B.filter (fun p : ℕ => a < (p : ℝ) ∧ (p : ℝ) ≤ b) ⊆
          LocalUniformity.primesUpTo b \ LocalUniformity.primesUpTo a := by
        intro p hp
        refine mem_sdiff.mpr ⟨hsub hp, ?_⟩
        intro hp'
        exact (not_le_of_gt (mem_filter.mp hp).2.1)
          ((LocalUniformity.mem_primesUpTo a p).mp hp').2
      have hmono : LocalUniformity.primesUpTo a ⊆ LocalUniformity.primesUpTo b := by
        intro p hp
        obtain ⟨hpp, hpa⟩ := (LocalUniformity.mem_primesUpTo a p).mp hp
        exact (LocalUniformity.mem_primesUpTo b p).mpr ⟨hpp, hpa.trans hab⟩
      have hsplit := sum_sdiff (f := fun p : ℕ => log (p : ℝ) / p) hmono
      have hle := sum_le_sum_of_subset_of_nonneg hsub' (fun p _ _ => h_nonneg p)
      linarith [(abs_le.mp (hM a ha₂)).1, (abs_le.mp (hM b hb)).2,
        log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)]
    · have hle := sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => h_nonneg p)
      have halog : log a ≤ log 2 := log_le_log ha (le_of_not_ge ha₂)
      linarith [(abs_le.mp (hM b hb)).2]
  · have he : B.filter (fun p : ℕ => a < (p : ℝ) ∧ (p : ℝ) ≤ b) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hpB, _, hpb⟩ := mem_filter.mp hp
      have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast (hB p hpB).two_le
      exact hb (hp₂.trans hpb)
    rw [he, sum_empty]
    linarith [log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)]

private theorem coordinateLogWeight {B : Finset ℕ} {k : ℕ} {L U A : ℝ}
    (hB : ∀ p ∈ B, Nat.Prime p)
    (hInterval : ∀ a b : ℝ, 0 < a → a ≤ b →
      (∑ p ∈ B, if a < (p : ℝ) ∧ (p : ℝ) ≤ b then log (p : ℝ) / p else 0)
        ≤ log b - log a + A)
    (hL : 0 < L) (hLU : L ≤ U) (i : Fin (k + 1)) :
    (∑ p : Fin (k + 1) → B,
      let P : ℝ := ∏ j, (p j : ℕ)
      if L < P ∧ P ≤ U then log (p i : ℕ) / P else 0)
      ≤ (log U - log L + A) * reciprocalPrimeMass B ^ k := by
  classical
  let P (p : Fin (k + 1) → B) : ℝ := ∏ j, (p j : ℕ)
  let Q (q : Fin k → B) : ℝ := ∏ j, (q j : ℕ)
  let f (p : Fin (k + 1) → B) : ℝ :=
    if L < P p ∧ P p ≤ U then log (p i : ℕ) / P p else 0
  let e := Fin.insertNthEquiv (fun _ : Fin (k + 1) => ↥B) i
  have hQ (q) : 0 < Q q :=
    prod_pos fun j _ => Nat.cast_pos.mpr (hB _ (q j).property).pos
  change (∑ p, f p) ≤ _
  rw [← e.sum_comp f, Fintype.sum_prod_type_right]
  calc
    (∑ q : Fin k → B, ∑ p : B, f (e (p, q))) ≤
        ∑ q : Fin k → B, (log U - log L + A) * (1 / Q q) := by
      apply sum_le_sum
      intro q _
      have hpos := hQ q
      have he (p : B) : P (e (p, q)) = (p : ℕ) * Q q := by
        dsimp [P, e]
        rw [Fin.prod_univ_succAbove _ i]
        simp [Q, Fin.insertNthEquiv]
      have hw (p : B) : f (e (p, q)) = (1 / Q q) *
          (if L / Q q < (p : ℝ) ∧ (p : ℝ) ≤ U / Q q then log (p : ℝ) / p else 0) := by
        have hcond : (L < P (e (p, q)) ∧ P (e (p, q)) ≤ U) ↔
            (L / Q q < (p : ℝ) ∧ (p : ℝ) ≤ U / Q q) := by
          rw [he, div_lt_iff₀ hpos, le_div_iff₀ hpos]
        dsimp only [f]
        rw [if_congr hcond rfl rfl, he]
        dsimp [e, Fin.insertNthEquiv]
        rw [Fin.insertNth_apply_same]
        split
        · ring
        · simp
      simp_rw [hw]
      rw [← mul_sum, sum_coe_sort B (fun p : ℕ =>
        if L / Q q < (p : ℝ) ∧ (p : ℝ) ≤ U / Q q then log (p : ℝ) / p else 0),
        mul_comm (log U - log L + A)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h := hInterval (L / Q q) (U / Q q) (div_pos hL hpos)
        (div_le_div_of_nonneg_right hLU hpos.le)
      rw [log_div (hL.trans_le hLU).ne' hpos.ne', log_div hL.ne' hpos.ne'] at h
      linarith
    _ = _ := by
      rw [← mul_sum]
      congr 1
      unfold reciprocalPrimeMass MarksSpec.reciprocalPrimeMass
      simp only [Q, one_div, ← prod_inv_distrib]
      simpa only [sum_coe_sort B (fun p : ℕ => (p : ℝ)⁻¹), prod_const, card_univ,
        Fintype.card_fin] using
        (Fintype.prod_sum (fun (_ : Fin k) (p : B) => ((p : ℕ) : ℝ)⁻¹)).symm

theorem largeProductBound : LargeProductSpec.largeProductBoundStatement := by
  classical
  intro k hk C hC
  obtain ⟨A, hA, hInterval⟩ := weightedPrimeInterval
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  refine ⟨2 * (k + 1 : ℝ) * C ^ k * (1 + A), by positivity, ?_⟩
  intro B N hN hB hmass η hη hη₂
  let X : ℝ := N
  let L : ℝ := X ^ (1 - η)
  let P (p : Fin (k + 1) → B) : ℝ := ∏ i, (p i : ℕ)
  let good (p : Fin (k + 1) → B) : Prop := Function.Injective p ∧ L < P p ∧ P p ≤ X
  have hX₂ : 2 ≤ X := by
    dsimp [X]
    exact_mod_cast hN
  have hX : 0 < X := by linarith
  have hlog : 0 < log X := log_pos (by linarith)
  have hL : 0 < L := rpow_pos_of_pos hX _
  have hLX : L ≤ X := by
    dsimp [L]
    simpa only [rpow_one] using
      (rpow_le_rpow_of_exponent_le (show 1 ≤ X by linarith) (show 1 - η ≤ 1 by linarith))
  have hlogL : log L = (1 - η) * log X := log_rpow hX _
  have hp₂ (p : B) : (2 : ℝ) ≤ (p : ℕ) := by
    exact_mod_cast (hB _ p.property).1.two_le
  have hP (p) : 0 < P p := prod_pos fun i _ => lt_of_lt_of_le (by norm_num) (hp₂ (p i))
  have hmass_eq : largeProductMass B N (k + 1) η =
      ∑ p : Fin (k + 1) → B, if good p then 1 / P p else 0 := by
    unfold largeProductMass LargeProductSpec.largeProductMass
    apply sum_congr rfl
    intro p _
    have hle : P p ≤ X ↔ (∏ i, (p i : ℕ)) ≤ N := by
      simpa only [Nat.cast_prod] using
        (Nat.cast_le (α := ℝ) (m := ∏ i, (p i : ℕ)) (n := N))
    simp only [good, hle]
    simp only [X, L, P, Nat.cast_prod]
  -- On the boundary layer, log P is at least half of log N. Expanding
  -- log P as the sum of the coordinate logarithms lets us enlarge the sum
  -- to all tuples, including those with repeated primes.
  have hlower : log X / 2 * largeProductMass B N (k + 1) η ≤
      ∑ p : Fin (k + 1) → B, ∑ i : Fin (k + 1),
        if L < P p ∧ P p ≤ X then log (p i : ℕ) / P p else 0 := by
    rw [hmass_eq, mul_sum]
    apply sum_le_sum
    intro p _
    by_cases h : L < P p ∧ P p ≤ X
    · simp only [ite_eq_left h, ← sum_div]
      rw [← log_prod (fun i _ => (lt_of_lt_of_le (by norm_num) (hp₂ (p i))).ne')]
      change _ ≤ log (P p) / P p
      have hlogp : log L ≤ log (P p) := log_le_log hL h.1.le
      have hhalf : log X / 2 ≤ log (P p) := by nlinarith
      by_cases hg : good p
      · rw [ite_eq_left hg, mul_one_div]
        exact div_le_div_of_nonneg_right hhalf (hP p).le
      · rw [ite_eq_right hg, mul_zero]
        exact div_nonneg (by linarith) (hP p).le
    · have hg : ¬ good p := fun g => h g.2
      simp [h, hg]
  have hupper :
      (∑ p : Fin (k + 1) → B, ∑ i : Fin (k + 1),
        if L < P p ∧ P p ≤ X then log (p i : ℕ) / P p else 0)
        ≤ (k + 1 : ℝ) * ((η * log X + A) * C ^ k) := by
    rw [sum_comm]
    calc
      _ ≤ ∑ _i : Fin (k + 1), (η * log X + A) * C ^ k := by
        apply sum_le_sum
        intro i _
        have h := coordinateLogWeight (B := B) (fun p hp => (hB p hp).1)
          (hInterval B fun p hp => (hB p hp).1) hL hLX i
        have hlogdiff : log X - log L + A = η * log X + A := by rw [hlogL]; ring
        rw [hlogdiff] at h
        refine h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ hmass _)
          (by positivity))
        exact sum_nonneg fun p _ => by positivity
      _ = _ := by simp [Nat.cast_add, nsmul_eq_mul]
  have hbound := hlower.trans hupper
  calc
    largeProductMass B N (k + 1) η ≤
        (k + 1 : ℝ) * ((η * log X + A) * C ^ k) / (log X / 2) :=
      (le_div_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using hbound)
    _ = (2 * (k + 1 : ℝ) * C ^ k) * (η + A / log X) := by
      field_simp
    _ ≤ 2 * (k + 1 : ℝ) * C ^ k * (1 + A) * (η + 1 / log X) := by
      rw [mul_assoc (2 * (k + 1 : ℝ) * C ^ k) (1 + A)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hηA : 0 ≤ A * η := by positivity
      have hInv : 0 ≤ 1 / log X := by positivity
      linarith [show (1 + A) * (η + 1 / log X) =
        η + A * η + 1 / log X + A / log X by ring]

/-- Apply the pointwise estimate uniformly along the cutoffs of the count data. -/
theorem largeProductBound_of_countData {r : ℕ} {N : ℕ → ℕ+}
    (data : CountData N r) {k : ℕ} (hk : 0 < k) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ j in Filter.atTop,
      ∀ η : ℝ, 0 < η → η < 1 / 2 →
        largeProductMass (countBinsUnion (data.bins j)) (N j) k η
          ≤ K * (η + 1 / Real.log (N j : ℕ)) := by
  obtain ⟨C, hC⟩ := data.mass_bounded
  obtain ⟨K, hK, h⟩ := largeProductBound k hk (max C 0) (le_max_right _ _)
  refine ⟨K, hK, ?_⟩
  filter_upwards [(Filter.tendsto_atTop.1 data.cutoff_tendsto) 2] with j hj
  refine h _ _ hj (fun p hp => ?_) ((hC j).trans (le_max_left _ _))
  obtain ⟨a, _, hap⟩ := Finset.mem_biUnion.mp hp
  exact ⟨(data.prime_mem j a p hap).1, (data.prime_mem j a p hap).2.2⟩

end

end ShiftLimits
