import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingFamilies
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingTable
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.PrimeCounts

namespace OrdinaryV89.CodingFamilies

open Filter Finset Real
open CodingTableSpec CodingTestsSpec
open scoped BigOperators

noncomputable section

abbrev primes := @CodingFamiliesSpec.primes
abbrev firstSteps := @CodingFamiliesSpec.firstSteps

variable {κ : ℝ} {N : ℕ}

private theorem height_pos (hκ : 0 < κ) : 0 < height κ := by
  unfold height
  exact Nat.ceil_pos.mpr (by positivity)

private abbrev first (hκ : 0 < κ) : Fin (height κ) := ⟨0, height_pos hκ⟩

private abbrev exponent (a : Table κ N) (j : Fin (height κ)) : ℕ := (a.1 j).val
private abbrev prefixExponent (a : Table κ N) (j : Fin (height κ)) : ℕ :=
  ∑ i : Fin (height κ) with i ≤ j, exponent a i
private abbrev totalExponent (a : Table κ N) : ℕ := ∑ i : Fin (height κ), exponent a i

private theorem exponent_bounds (a : Table κ N) (j : Fin (height κ)) :
    exponentLower N j ≤ (exponent a j : ℝ) ∧ (exponent a j : ℝ) < exponentUpper N j :=
  (CodingTable.memExponentRange κ N j _).mp (a.1 j).property

private theorem index_cast_le (j : Fin (height κ)) : (j.val : ℝ) + 1 ≤ height κ := by
  exact_mod_cast Nat.succ_le_of_lt j.isLt

private theorem log_two_pos : 0 < log 2 := log_pos (by norm_num)

private theorem eventually_log_ge (C : ℝ) : ∀ᶠ N : ℕ in atTop, C ≤ log (N : ℝ) :=
  (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop C

private theorem log_pos_of_log_ge {N : ℕ} (hL : 1 ≤ log (N : ℝ)) :
    0 < log (N : ℝ) := zero_lt_one.trans_le hL

private theorem exponent_lower (hL : 1 ≤ log (N : ℝ)) (a : Table κ N)
    (j : Fin (height κ)) : log (N : ℝ) ^ 3 ≤ exponent a j := by
  have hnonneg : 0 ≤ log (N : ℝ) := (log_pos_of_log_ge hL).le
  have hl := (exponent_bounds a j).1
  unfold exponentLower at hl
  split at hl
  · exact (pow_le_pow_right₀ hL (by decide : 3 ≤ 5)).trans hl
  · have hj : (1 : ℝ) ≤ j.val + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j.val]
    exact (le_mul_of_one_le_left (by positivity) hj).trans hl

private theorem exponent_pos (hL : 1 ≤ log (N : ℝ)) (a : Table κ N)
    (j : Fin (height κ)) : 0 < exponent a j := by
  exact_mod_cast (show (0 : ℝ) < exponent a j from
    (pow_pos (log_pos_of_log_ge hL) 3).trans_le (exponent_lower hL a j))

private theorem exponent_at_first_dominates (a : Table κ N) (hκ : 0 < κ)
    (hL : (height κ : ℝ) + 1 ≤ log (N : ℝ))
    {j : Fin (height κ)} (hj : j.val ≠ 0) : exponent a j < exponent a (first hκ) := by
  have hL₁ : 1 ≤ log (N : ℝ) := le_trans (by linarith [Nat.cast_nonneg (α := ℝ) (height κ)]) hL
  have hupper := (exponent_bounds a j).2
  have hfirst := (exponent_bounds a (first hκ)).1
  simp only [exponentUpper, hj, ite_false] at hupper
  change log (N : ℝ)^5 ≤ (exponent a (first hκ) : ℝ) at hfirst
  have hheight : (j.val : ℝ) + 1 + 1 / 2 ≤ (height κ : ℝ) + 1 := by
    linarith [index_cast_le j]
  have hle : (j.val : ℝ) + 1 + 1 / 2 ≤ log (N : ℝ)^2 :=
    (hheight.trans hL).trans (le_self_pow₀ hL₁ (by decide))
  exact_mod_cast (hupper.trans_le (calc
    _ ≤ log (N : ℝ)^2 * log (N : ℝ)^3 :=
      mul_le_mul_of_nonneg_right hle (by positivity)
    _ = _ := (by ring : log (N : ℝ)^2 * log (N : ℝ)^3 = log (N : ℝ)^5)
    _ ≤ _ := hfirst))

private theorem log_scale_bounds (hκ : 0 < κ)
    (hL : (height κ : ℝ) + 1 ≤ log (N : ℝ)) (a : Table κ N) :
    log 2 * log (N : ℝ)^5 ≤ log (scale a : ℝ) ∧
    log (scale a : ℝ) ≤ (2 * height κ * log 2) * log (N : ℝ)^5 := by
  have hfirst := (exponent_bounds a (first hκ)).1
  change log (N : ℝ)^5 ≤ (exponent a (first hκ) : ℝ) at hfirst
  have hk₀ : exponent a (first hκ) ≤ totalExponent a :=
    single_le_sum (fun i _ => Nat.zero_le (exponent a i)) (mem_univ _)
  have hupper : (totalExponent a : ℝ) ≤ (height κ : ℝ) * (2 * log (N : ℝ)^5) := by
    push_cast
    calc
      _ ≤ ∑ _ : Fin (height κ), (2 * log (N : ℝ)^5) := by
        apply sum_le_sum
        intro j _
        have hj := (exponent_bounds a (first hκ)).2
        change (exponent a (first hκ) : ℝ) < 2 * log (N : ℝ)^5 at hj
        by_cases hzero : j.val = 0
        · have : j = first hκ := Fin.ext hzero
          simpa only [this] using hj.le
        · exact (Nat.cast_le.mpr (exponent_at_first_dominates a hκ hL hzero).le).trans hj.le
      _ = _ := by simp
  simp only [scale, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  constructor
  · rw [mul_comm (log 2)]
    exact mul_le_mul_of_nonneg_right (hfirst.trans (Nat.cast_le.mpr hk₀)) log_two_pos.le
  · convert mul_le_mul_of_nonneg_right hupper log_two_pos.le using 1; ring

theorem logScale : CodingFamiliesSpec.scaleStatement := by
  intro κ hκ _
  refine ⟨log 2, 2 * height κ * log 2, log_two_pos, ?_, ?_⟩
  · exact mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr (height_pos hκ))) log_two_pos
  · filter_upwards [eventually_log_ge ((height κ : ℝ) + 1)] with N hL a
    exact log_scale_bounds hκ hL a

private theorem mem_interval {X : ℕ} {p : Nat.Primes} :
    p ∈ intervalPrimes X ↔ X < p.val ∧ p.val ≤ 2 * X :=
  Finset.mem_subtype.trans Finset.mem_Ioc

private theorem mem_bin {a : Table κ N} {j : Fin (height κ)} {p : Nat.Primes}
    (hp : p ∈ A a j) :
    2 ^ exponent a j < p.val ∧ p.val ≤ 2 * 2 ^ exponent a j :=
  mem_interval.mp ((CodingTable.subsetSpecification κ N a j).1 hp)

private theorem prefix_add_later (a : Table κ N) (j : Fin (height κ)) :
    prefixExponent a j + (∑ i : Later j, exponent a i.val) = totalExponent a := by
  rw [← Finset.sum_subtype (Finset.univ.filter (j < ·)) (by simp) (exponent a)]
  simpa only [not_le] using
    sum_filter_add_sum_filter_not Finset.univ (· ≤ j) (exponent a)

private theorem prefix_lower (a : Table κ N) {i j : Fin (height κ)} (hij : i ≤ j) :
    exponent a i ≤ prefixExponent a j :=
  single_le_sum (fun l _ => Nat.zero_le (exponent a l)) (by simp [hij])

private theorem prefix_mono (a : Table κ N) {i j : Fin (height κ)} (hij : i ≤ j) :
    prefixExponent a i ≤ prefixExponent a j :=
  sum_le_sum_of_subset fun _ hl => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hl).2.trans hij⟩

private theorem prefix_lt (hL : 1 ≤ log (N : ℝ)) (a : Table κ N)
    {i j : Fin (height κ)} (hij : i < j) : prefixExponent a i < prefixExponent a j := by
  apply sum_lt_sum_of_subset
  · exact fun l hl => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hl).2.trans hij.le⟩
  · exact mem_filter.mpr ⟨mem_univ j, le_rfl⟩
  · simp [not_le.mpr hij]
  · exact exponent_pos hL a j
  · exact fun _ _ _ => Nat.zero_le _

private theorem prefix_first (a : Table κ N) {j : Fin (height κ)} (hj : j.val = 0) :
    prefixExponent a j = exponent a j := by
  have hj' (i : Fin (height κ)) : i ≤ j ↔ i = j := by
    rw [Fin.le_iff_val_le_val, Fin.ext_iff]
    omega
  change (∑ i : Fin (height κ) with i ≤ j, exponent a i) = _
  rw [show (Finset.univ.filter (· ≤ j)) = {j} by ext; simp [hj'], sum_singleton]

private theorem prefix_le_total (a : Table κ N) (j : Fin (height κ)) :
    prefixExponent a j ≤ totalExponent a := by
  rw [← prefix_add_later a j]
  exact Nat.le_add_right _ _


private theorem pow_two_step {i j : ℕ} (h : i < j) : 2 * 2^i ≤ (2 : ℕ)^j := by
  rw [mul_comm, ← pow_succ]
  exact Nat.pow_le_pow_right (by decide) h

private theorem exponent_distinct (hκ : 0 < κ)
    (hL : (height κ : ℝ) + 1 ≤ log (N : ℝ)) (a : Table κ N)
    {i j : Fin (height κ)} (hij : i ≠ j) : exponent a i ≠ exponent a j := by
  have hnz {i j : Fin (height κ)} (hi : i.val ≠ 0) (hj : j.val ≠ 0)
      (hij : i < j) : exponent a i < exponent a j := by
    have h₁ := (exponent_bounds a i).2
    have h₂ := (exponent_bounds a j).1
    simp only [exponentUpper, exponentLower, hi, hj, ite_false] at h₁ h₂
    have hc : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hij
    have hc' : (i.val : ℝ) + 1 + 1 / 2 ≤ (j.val : ℝ) + 1 := by linarith
    have hL₁ : 0 ≤ log (N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (height κ)]
    exact_mod_cast h₁.trans_le ((mul_le_mul_of_nonneg_right hc' (pow_nonneg hL₁ 3)).trans h₂)
  by_cases hi : i.val = 0
  · have he : i = first hκ := Fin.ext hi
    have hj : j.val ≠ 0 := fun hj => hij (Fin.ext (hi.trans hj.symm))
    rw [he]
    exact (exponent_at_first_dominates a hκ hL hj).ne'
  by_cases hj : j.val = 0
  · rw [show j = first hκ from Fin.ext hj]
    exact (exponent_at_first_dominates a hκ hL hi).ne
  rcases lt_or_gt_of_ne hij with h | h
  · exact (hnz hi hj h).ne
  · exact (hnz hj hi h).ne'

private theorem prefix_gt_all (hκ : 0 < κ)
    (hL : (height κ : ℝ) + 1 ≤ log (N : ℝ)) (a : Table κ N)
    (i j : Fin (height κ)) (hj : j.val ≠ 0) :
    exponent a i < prefixExponent a j := by
  have hL₁ : 1 ≤ log (N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (height κ)]
  have he : exponent a i ≤ exponent a (first hκ) := by
    by_cases hi : i.val = 0
    · rw [show i = first hκ from Fin.ext hi]
    · exact (exponent_at_first_dominates a hκ hL hi).le
  have hj₁ : first hκ < j := by
    change 0 < j.val
    omega
  exact he.trans_lt (by simpa only [prefix_first a (j := first hκ) rfl] using prefix_lt hL₁ a hj₁)

private theorem prefix_lt_total (hL : 1 ≤ log (N : ℝ)) (a : Table κ N)
    (j : Fin (height κ)) (hj : j.val + 1 ≠ height κ) :
    prefixExponent a j < totalExponent a := by
  have hj' : j.val + 1 < height κ := by have := j.isLt; omega
  let i : Fin (height κ) := ⟨j.val + 1, hj'⟩
  exact (prefix_lt hL a (show j < i from Nat.lt_succ_self _)).trans_le (prefix_le_total a i)

private def testBase (B P : ℕ) : TestFamily → ℕ
  | .q => B * P
  | .r => P
  | .tst => 16 * P

private theorem test_interval (B P : ℕ) (t : TestFamily) :
    testPrimes B P t = intervalPrimes (testBase B P t) := by cases t <;> rfl

private theorem test_base_ge (B P : ℕ) (hB : 64 ≤ B) (t : TestFamily) :
    P ≤ testBase B P t := by
  cases t
  · exact Nat.le_mul_of_pos_left _ (by omega)
  · exact le_rfl
  · exact Nat.le_mul_of_pos_left _ (by decide)

private theorem disjoint_of_bands {X Y : ℕ} {F G : Finset Nat.Primes}
    (hF : F ⊆ intervalPrimes X) (hG : G ⊆ intervalPrimes Y) (hXY : 2 * X ≤ Y) :
    Disjoint F G := by
  rw [Finset.disjoint_left]
  intro p hp hq
  exact (not_lt_of_ge ((mem_interval.mp (hF hp)).2.trans hXY)) (mem_interval.mp (hG hq)).1

private theorem D_band {a : Table κ N} {j : Fin (height κ)} (hj : j.val ≠ 0) :
    D a j = intervalPrimes (if j.val + 1 = height κ then 4 * scale a else prefixScale a j) := by
  unfold D
  simp only [hj, ite_false]
  split <;> rfl

private theorem a_disjoint_a (hκ : 0 < κ) (hL : (height κ : ℝ) + 1 ≤ log (N : ℝ))
    (a : Table κ N) {i j : Fin (height κ)} (hij : i ≠ j) :
    Disjoint (A a i) (A a j) := by
  have hi := (CodingTable.subsetSpecification κ N a i).1
  have hj := (CodingTable.subsetSpecification κ N a j).1
  rcases lt_or_gt_of_ne (exponent_distinct hκ hL a hij) with h | h
  · exact disjoint_of_bands hi hj (pow_two_step h)
  · exact (disjoint_of_bands hj hi (pow_two_step h)).symm

private theorem a_disjoint_d (hκ : 0 < κ) (hL : (height κ : ℝ) + 1 ≤ log (N : ℝ))
    (a : Table κ N) (i : Fin (height κ)) (j : {j : Fin (height κ) // j.val ≠ 0}) :
    Disjoint (A a i) (D a j.val) := by
  rw [D_band j.property]
  apply disjoint_of_bands (CodingTable.subsetSpecification κ N a i).1 (Subset.rfl)
  have hlt := prefix_gt_all hκ hL a i j.val j.property
  split
  · have h : 2 * 2^exponent a i ≤ scale a := pow_two_step (hlt.trans_le (prefix_le_total a j.val))
    exact h.trans (by omega)
  · exact pow_two_step hlt

private theorem a_disjoint_test (hκ : 0 < κ) (hκ₁ : κ < 1) {B : ℕ} (hL : (height κ : ℝ) + 1 ≤ log (N : ℝ))
    (a : Table κ N) (hB : 64 ≤ B) (i : Fin (height κ)) (t : TestFamily) :
    Disjoint (A a i) (testPrimes B (scale a) t) := by
  rw [test_interval]
  have hh : 1 < height κ := by
    have h : (1 : ℝ) < 400 / κ := (lt_div_iff₀ hκ).mpr (by linarith)
    have hh : (1 : ℝ) < (height κ : ℝ) := h.trans_le (Nat.le_ceil _)
    exact_mod_cast hh
  let j : Fin (height κ) := ⟨1, hh⟩
  have hlt := (prefix_gt_all hκ hL a i j (by change (1 : ℕ) ≠ 0; decide)).trans_le (prefix_le_total a j)
  exact disjoint_of_bands (CodingTable.subsetSpecification κ N a i).1 Subset.rfl
    ((pow_two_step hlt).trans (test_base_ge B _ hB t))

private theorem d_disjoint_d (hL : 1 ≤ log (N : ℝ)) (a : Table κ N)
    {i j : {j : Fin (height κ) // j.val ≠ 0}} (hij : i ≠ j) :
    Disjoint (D a i.val) (D a j.val) := by
  have hordered {i j : {j : Fin (height κ) // j.val ≠ 0}} (h : i.val < j.val) :
      Disjoint (D a i.val) (D a j.val) := by
    have hi : i.val.val + 1 ≠ height κ := by
      have hj := j.val.isLt
      change i.val.val < j.val.val at h
      omega
    rw [D_band i.property, ite_eq_right hi, D_band j.property]
    apply disjoint_of_bands Subset.rfl Subset.rfl
    have h₂ : 2 * prefixScale a i.val ≤ prefixScale a j.val := pow_two_step (prefix_lt hL a h)
    split
    · have h₃ : prefixScale a j.val ≤ scale a :=
        Nat.pow_le_pow_right (by decide) (prefix_le_total a j.val)
      omega
    · exact h₂
  rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun h => hij (Subtype.ext h)) with h | h
  · exact hordered h
  · exact (hordered h).symm

private theorem d_disjoint_test (hL : 1 ≤ log (N : ℝ)) (a : Table κ N)
    {B : ℕ} (hB : 64 ≤ B) (j : {j : Fin (height κ) // j.val ≠ 0}) (t : TestFamily) :
    Disjoint (D a j.val) (testPrimes B (scale a) t) := by
  rw [D_band j.property, test_interval]
  split
  · cases t
    · exact disjoint_of_bands Subset.rfl Subset.rfl
        (by
          have h := Nat.mul_le_mul_right (scale a) (show 8 ≤ B by omega)
          change 2 * (4 * scale a) ≤ B * scale a
          omega)
    · exact (disjoint_of_bands Subset.rfl Subset.rfl (by change 2 * scale a ≤ 4 * scale a; omega)).symm
    · exact disjoint_of_bands Subset.rfl Subset.rfl (by change 2 * (4 * scale a) ≤ 16 * scale a; omega)
  · rename_i hj
    exact disjoint_of_bands Subset.rfl Subset.rfl
      ((pow_two_step (prefix_lt_total hL a j.val hj)).trans (test_base_ge B _ hB t))


private theorem test_disjoint {B P : ℕ} (hB : 64 ≤ B) {t u : TestFamily} (h : t ≠ u) :
    Disjoint (testPrimes B P t) (testPrimes B P u) := by
  have hBP := Nat.mul_le_mul_right P hB
  rw [test_interval, test_interval, Finset.disjoint_left]
  intro p hp hq
  have hp' := mem_interval.mp hp
  have hq' := mem_interval.mp hq
  cases t <;> cases u <;> first | exact h rfl | (simp only [testBase] at hp' hq'; omega)

private theorem family_disjoint (hκ : 0 < κ) (hκ₁ : κ < 1) {B : ℕ} (hB : 64 ≤ B)
    (hL : (height κ : ℝ) + 1 ≤ log (N : ℝ)) (a : Table κ N)
    {f g : CodingFamiliesSpec.Family κ} (hfg : f ≠ g) :
    Disjoint (primes B a f) (primes B a g) := by
  have hL₁ : 1 ≤ log (N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (height κ)]
  rcases f with i | (i | t) <;> rcases g with j | (j | u)
  · exact a_disjoint_a hκ hL a (fun h => hfg (congrArg Sum.inl h))
  · exact a_disjoint_d hκ hL a i j
  · exact a_disjoint_test hκ hκ₁ hL a hB i u
  · exact (a_disjoint_d hκ hL a j i).symm
  · exact d_disjoint_d hL₁ a (fun h => hfg (congrArg (fun v => Sum.inr (Sum.inl v)) h))
  · exact d_disjoint_test hL₁ a hB i u
  · exact (a_disjoint_test hκ hκ₁ hL a hB j t).symm
  · exact (d_disjoint_test hL₁ a hB j t).symm
  · exact test_disjoint hB (fun h => hfg (congrArg (fun v => Sum.inr (Sum.inr v)) h))

private theorem bin_large (hL : 1 ≤ log (N : ℝ)) (hL₂ : 4 / log 2 ≤ log (N : ℝ))
    (a : Table κ N) (j : Fin (height κ)) : N^4 ≤ (2 : ℕ)^exponent a j := by
  have hLpos := log_pos_of_log_ge hL
  have hN : (0 : ℝ) < N := by
    by_contra! h
    have hz : (N : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
    simp [hz] at hLpos
  have h₁ : 4 ≤ log (N : ℝ) * log 2 := (div_le_iff₀ log_two_pos).mp hL₂
  have h₂ : log (N : ℝ) * log (N : ℝ) ≤ (exponent a j : ℝ) := by
    rw [← pow_two]
    exact (pow_le_pow_right₀ hL (by decide : 2 ≤ 3)).trans (exponent_lower hL a j)
  have h₃ : log ((N : ℝ)^4) ≤ log ((2 : ℝ)^exponent a j) := by
    rw [log_pow, log_pow]
    calc
      _ ≤ (log (N : ℝ) * log 2) * log (N : ℝ) :=
        mul_le_mul_of_nonneg_right h₁ hLpos.le
      _ = (log (N : ℝ) * log (N : ℝ)) * log 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h₂ log_two_pos.le
  exact_mod_cast (log_le_log_iff (pow_pos hN _) (by positivity)).mp h₃

private theorem interval_lower_bound (hκ : 0 < κ) (hL : 1 ≤ log (N : ℝ))
    (hL₂ : 4 / log 2 ≤ log (N : ℝ)) {B : ℕ} (hB : 64 ≤ B)
    (a : Table κ N) (f : CodingFamiliesSpec.Family κ) :
    ∃ X : ℕ, N^4 ≤ X ∧ primes B a f ⊆ intervalPrimes X := by
  rcases f with i | (i | t)
  · exact ⟨2^exponent a i, bin_large hL hL₂ a i, (CodingTable.subsetSpecification κ N a i).1⟩
  · change ∃ X, N^4 ≤ X ∧ D a i.val ⊆ intervalPrimes X
    rw [D_band i.property]
    have hprefix : N^4 ≤ prefixScale a i.val := (bin_large hL hL₂ a i.val).trans
      (Nat.pow_le_pow_right (by decide) (prefix_lower a le_rfl))
    refine ⟨_, ?_, Subset.rfl⟩
    split
    · have hp : prefixScale a i.val ≤ scale a :=
        Nat.pow_le_pow_right (by decide) (prefix_le_total a i.val)
      omega
    · exact hprefix
  · change ∃ X, N^4 ≤ X ∧ testPrimes B (scale a) t ⊆ intervalPrimes X
    rw [test_interval]
    have he : exponent a (first hκ) ≤ totalExponent a :=
      single_le_sum (fun i _ => Nat.zero_le (exponent a i)) (mem_univ _)
    have hP : N^4 ≤ scale a := (bin_large hL hL₂ a (first hκ)).trans
      (Nat.pow_le_pow_right (by decide) he)
    exact ⟨_, hP.trans (test_base_ge B _ hB t), Subset.rfl⟩

theorem separation : CodingFamiliesSpec.separationStatement := by
  intro κ hκ hκ₁ B hB
  filter_upwards [eventually_log_ge ((height κ : ℝ) + 1),
    eventually_log_ge (4 / log 2), eventually_ge_atTop (9 : ℕ)] with N hL hL₂ hN a
  have hL₁ : 1 ≤ log (N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (height κ)]
  refine ⟨fun _ _ h => family_disjoint hκ hκ₁ hB.2 hL a h, ?_⟩
  intro f p hp
  obtain ⟨X, hX, hf⟩ := interval_lower_bound hκ hL₁ hL₂ hB.2 a f
  have hN' : (2*N)^3 ≤ N^4 := by
    calc
      (2*N)^3 = 8 * N^3 := by ring
      _ ≤ N * N^3 := Nat.mul_le_mul_right _ (by omega)
      _ = N^4 := by ring
  exact (hN'.trans hX).trans_lt (mem_interval.mp (hf hp)).1

private theorem level_band (a : Table κ N) (j : Fin (height κ)) (p : Nat.Primes)
    (hp : p ∈ D a j) : prefixScale a j ≤ p.val ∧ p.val ≤ 8 * prefixScale a j := by
  by_cases hj : j.val = 0
  · have hp' : p ∈ A a j := by simpa only [D, hj, ite_true] using hp
    have h := mem_bin hp'
    simp only [prefixScale, show (∑ i : Fin (height κ) with i ≤ j, exponent a i) =
      exponent a j from prefix_first a hj]
    exact ⟨h.1.le, by omega⟩
  rw [D_band hj] at hp
  split at hp
  · rename_i hlast
    rw [CodingTable.scaleAtLast κ N a j hlast]
    have h := mem_interval.mp hp
    omega
  · have h := mem_interval.mp hp
    omega

private theorem level_step_band (a : Table κ N) (j : Fin (height κ)) (x : LevelDraw a j) :
    scale a ≤ levelStep x ∧ levelStep x ≤ (8 * 2^height κ) * scale a := by
  have hj := level_band a j x.1.val x.1.property
  have hi (i : Later j) := mem_bin (a := a) (j := i.val) (x.2 i).property
  have hfact : prefixScale a j * (∏ i : Later j, 2^exponent a i.val) = scale a := by
    rw [Finset.prod_pow_eq_pow_sum]
    change 2^prefixExponent a j * 2^(∑ i : Later j, exponent a i.val) = 2^totalExponent a
    rw [← pow_add, prefix_add_later]
  have hcard : Fintype.card (Later j) ≤ height κ := by
    simpa using Fintype.card_le_of_injective (f := (Subtype.val : Later j → Fin (height κ)))
      Subtype.val_injective
  unfold levelStep
  constructor
  · rw [← hfact]
    exact Nat.mul_le_mul hj.1 (Finset.prod_le_prod fun i _ => (hi i).1.le)
  · calc
      _ ≤ (8 * prefixScale a j) * ∏ i : Later j, (2 * 2^exponent a i.val) :=
        Nat.mul_le_mul hj.2 (Finset.prod_le_prod fun i _ => (hi i).2)
      _ = (8 * 2^Fintype.card (Later j)) * scale a := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← hfact]
        ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hcard))

theorem steps : CodingFamiliesSpec.stepsStatement := by
  intro κ _ _ B hB E hE
  refine ⟨8 * 2^height κ + 2*B + 32 + 2 * E.sup id, by positivity, ?_⟩
  apply Eventually.of_forall
  intro N a
  constructor
  · intro j x
    obtain ⟨hl, hu⟩ := level_step_band a j x
    exact ⟨hl, hu.trans (Nat.mul_le_mul_right _ (by omega))⟩
  · intro t d hd p hp
    rw [test_interval] at hp
    have h := mem_interval.mp hp
    have hd' : 0 < d := by
      cases t
      · have : d = 1 := by simpa [testDilates] using hd
        omega
      · exact hE.2 d hd
      · have : d = 1 := by simpa [testDilates] using hd
        omega
    refine ⟨(test_base_ge B _ hB.2 t).trans (h.1.le.trans (Nat.le_mul_of_pos_left _ hd')), ?_⟩
    calc
      _ ≤ d * (2 * testBase B (scale a) t) := Nat.mul_le_mul_left d h.2
      _ ≤ _ := by
        cases t
        · have h₁ : d = 1 := by simpa [testDilates] using hd
          subst d
          simp only [testBase, one_mul, ← mul_assoc]
          exact Nat.mul_le_mul_right _ (by omega)
        · simp only [testBase, ← mul_assoc]
          have hd'' : d ≤ E.sup id := Finset.le_sup (f := id) hd
          exact Nat.mul_le_mul_right _ (by omega)
        · have h₁ : d = 1 := by simpa [testDilates] using hd
          subst d
          simp only [testBase, one_mul, ← mul_assoc]
          exact Nat.mul_le_mul_right _ (by omega)


private theorem prod_first_later {M : Type*} [CommMonoid M] {j : Fin (height κ)}
    (hj : j.val = 0) (f : Fin (height κ) → M) :
    f j * (∏ i : Later j, f i.val) = ∏ i, f i := by
  rw [← Finset.prod_subtype (Finset.univ.filter (j < ·)) (by simp) f]
  have hcut : Finset.univ.filter (· ≤ j) = {j} := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.le_iff_val_le_val, Fin.ext_iff]
    omega
  simpa only [not_le, hcut, prod_singleton] using
    prod_filter_mul_prod_filter_not Finset.univ (· ≤ j) f

private theorem bin_card_le (k : ℕ) : (primeBin k).card ≤ 2^k := by
  change @Finset.card (Subtype Nat.Prime) ((Ioc (2^k) (2*2^k)).subtype Nat.Prime) ≤ _
  rw [Finset.card_subtype]
  exact (Finset.card_filter_le _ _).trans (by rw [Nat.card_Ioc]; omega)

private theorem subset_card_upper (a : Table κ N) (j : Fin (height κ)) :
    ((A a j).card : ℝ) ≤ (N : ℝ) ^ (-gamma κ) * (2^exponent a j : ℕ) := by
  rw [(CodingTable.subsetSpecification κ N a j).2]
  unfold subsetSize
  refine (Nat.floor_le (by positivity)).trans ?_
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (bin_card_le _)) (by positivity)

private theorem count_first (a : Table κ N) (j : Fin (height κ)) (hj : j.val = 0) (hN : 0 < N) :
    ((firstSteps a j).card : ℝ) ≤ (scale a : ℝ) * (N : ℝ) ^ (-gamma κ * height κ) := by
  classical
  have hd : D a j = A a j := by simp only [D, hj, ite_true]
  have hcard : Fintype.card (LevelDraw a j) = ∏ i, (A a i).card := by
    simp only [LevelDraw, Fintype.card_prod, Fintype.card_pi, Fintype.card_coe, hd]
    exact prod_first_later hj (fun i => (A a i).card)
  have himage : (firstSteps a j).card ≤ Fintype.card (LevelDraw a j) := Finset.card_image_le
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  calc
    _ ≤ (Fintype.card (LevelDraw a j) : ℝ) := Nat.cast_le.mpr himage
    _ = ∏ i, ((A a i).card : ℝ) := by rw [hcard, Nat.cast_prod]
    _ ≤ ∏ i : Fin (height κ), (N : ℝ) ^ (-gamma κ) * (2^exponent a i : ℕ) :=
      Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => subset_card_upper a i
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN'.le]
      simp only [Nat.cast_pow, Nat.cast_ofNat]
      rw [Finset.prod_pow_eq_pow_sum, scale, Nat.cast_pow, Nat.cast_ofNat, mul_comm]

theorem firstStepCount : CodingFamiliesSpec.firstStepCountStatement := by
  intro κ hκ _
  refine ⟨1, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN a j hj
  have hc := count_first a j hj (by omega)
  simp only [one_mul]
  refine ⟨hc, hc.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN)
  have hh : 400 / κ ≤ (height κ : ℝ) := Nat.le_ceil _
  have hh' := (div_le_iff₀ hκ).mp hh
  unfold gamma
  nlinarith


private theorem interval_card_eq (X : ℕ) :
    (intervalPrimes X).card = (LocalUniformity.GramSpec.primeBand X false true).card := by
  change @Finset.card (Subtype Nat.Prime) ((Ioc X (2*X)).subtype Nat.Prime) = _
  rw [Finset.card_subtype]
  congr 1
  ext p
  unfold LocalUniformity.GramSpec.primeBand LocalUniformity.primesUpTo
  simp only [mem_filter, mem_Ioc, mem_Icc, Bool.false_eq_true, ↓reduceIte,
    Nat.le_floor_iff (show (0 : ℝ) ≤ 2 * X by positivity)]
  norm_cast
  exact ⟨fun ⟨⟨hlo, hhi⟩, hp⟩ => ⟨⟨⟨hp.one_lt.le, hhi⟩, hp⟩, hlo, hhi⟩,
    fun ⟨⟨_, hp⟩, hlo, hhi⟩ => ⟨⟨hlo, hhi⟩, hp⟩⟩

private def LowerPrimeBound (c : ℝ) : Prop :=
  ∀ X : ℕ, 3 ≤ X → c * ((X : ℝ) / log X) ≤ (intervalPrimes X).card

private theorem lower_prime_bound : ∃ c : ℝ, 0 < c ∧ LowerPrimeBound c := by
  obtain ⟨c, _, hc, _, h⟩ := PrimeCounts.dyadicPrimesHalfOpen
  refine ⟨c, hc, fun X hX => ?_⟩
  rw [interval_card_eq]
  exact (h X (by exact_mod_cast hX)).1

private theorem full_card_pos {c : ℝ} (hc : 0 < c) (hb : LowerPrimeBound c) {X : ℕ}
    (hX : 3 ≤ X) : (0 : ℝ) < (intervalPrimes X).card := by
  have hX' : (3 : ℝ) ≤ X := by exact_mod_cast hX
  have hlog : 0 < log (X : ℝ) := log_pos (by linarith)
  exact (mul_pos hc (div_pos (by linarith) hlog)).trans_le (hb X hX)

private theorem full_coeff {c : ℝ} (hc : 0 < c) (hb : LowerPrimeBound c) {X : ℕ}
    (hX : 3 ≤ X) {p : Nat.Primes} (hp : p ∈ intervalPrimes X) :
    (p.val : ℝ) / (intervalPrimes X).card ≤ (2 / c) * log X := by
  have hX' : (3 : ℝ) ≤ X := by exact_mod_cast hX
  have hlog : 0 < log (X : ℝ) := log_pos (by linarith)
  have hcnt : 0 < c * ((X : ℝ) / log X) := mul_pos hc (div_pos (by linarith) hlog)
  calc
    _ ≤ (2 * (X : ℝ)) / (intervalPrimes X).card :=
      div_le_div_of_nonneg_right (by exact_mod_cast (mem_interval.mp hp).2) (by positivity)
    _ ≤ (2 * (X : ℝ)) / (c * ((X : ℝ) / log X)) :=
      div_le_div_of_nonneg_left (by positivity) hcnt (hb X hX)
    _ = _ := by field_simp

private theorem four_le_bin {X : ℕ} (hN : 3 ≤ N) (hX : N^4 ≤ X) : 3 ≤ X :=
  (hN.trans (Nat.le_self_pow (by decide) N)).trans hX

private theorem rounded_lower {c : ℝ} (hc : 0 < c) (hb : LowerPrimeBound c)
    (hκ₁ : κ < 1) (hN : 3 ≤ N) (hcN : 4 / c ≤ (N : ℝ)) {k : ℕ} (hk : N^4 ≤ 2^k) :
    (N : ℝ) ^ (-gamma κ) * (primeBin k).card / 2 ≤ (subsetSize κ N k : ℝ) := by
  let X : ℕ := 2^k
  have hX : 3 ≤ X := four_le_bin hN hk
  have hX' : (3 : ℝ) ≤ X := by exact_mod_cast hX
  have hlog : 0 < log (X : ℝ) := log_pos (by linarith)
  have hsqrt : (0 : ℝ) < sqrt X := sqrt_pos.mpr (by linarith)
  have hlog' : log (X : ℝ) ≤ 2 * sqrt X := by
    have h := log_le_rpow_div (show (0 : ℝ) ≤ X by positivity) (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [← sqrt_eq_rpow] at h
    linarith
  have hN' : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hsq : (N : ℝ)^2 ≤ sqrt X := by
    apply le_sqrt_of_sq_le
    rw [← pow_mul]
    exact_mod_cast hk
  have hcount : c * ((N : ℝ)^2 / 2) ≤ (primeBin k).card := calc
    _ ≤ c * (sqrt X / 2) := by gcongr
    _ = c * ((X : ℝ) / (2 * sqrt X)) := by
      have hsqX := sq_sqrt (show (0 : ℝ) ≤ X by positivity)
      congr 1
      apply (eq_div_iff (show 2 * sqrt (X : ℝ) ≠ 0 by positivity)).mpr
      nlinarith
    _ ≤ c * ((X : ℝ) / log X) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) hlog hlog') hc.le
    _ ≤ _ := hb X hX
  have hw : (N : ℝ)⁻¹ ≤ (N : ℝ) ^ (-gamma κ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by unfold gamma; linarith)
  have hlarge : 2 ≤ (N : ℝ) ^ (-gamma κ) * (primeBin k).card := calc
    _ ≤ c * N / 2 := by linarith [(div_le_iff₀ hc).mp hcN]
    _ = (N : ℝ)⁻¹ * (c * ((N : ℝ)^2 / 2)) := by field_simp
    _ ≤ _ := mul_le_mul hw hcount (by positivity) (by positivity)
  unfold subsetSize
  linarith [Nat.lt_floor_add_one ((N : ℝ) ^ (-gamma κ) * ((primeBin k).card : ℝ))]

private theorem rounding_eventually {c : ℝ} (hc : 0 < c) (hb : LowerPrimeBound c)
    (hκ₁ : κ < 1) :
    ∀ᶠ N : ℕ in atTop, ∀ (a : Table κ N) (j : Fin (height κ)),
      (N : ℝ) ^ (-gamma κ) * (primeBin (exponent a j)).card / 2 ≤ (A a j).card ∧
      (0 : ℝ) < (A a j).card := by
  filter_upwards [eventually_log_ge 1, eventually_log_ge (4 / log 2),
    eventually_ge_atTop (3 : ℕ),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (4 / c)] with N hL hL₂ hN hcN a j
  have hk := bin_large hL hL₂ a j
  have hround := rounded_lower hc hb hκ₁ hN hcN hk
  rw [(CodingTable.subsetSpecification κ N a j).2]
  have hpos : (0 : ℝ) < (primeBin (exponent a j)).card := full_card_pos hc hb (four_le_bin hN hk)
  exact ⟨hround, (show 0 < (N : ℝ) ^ (-gamma κ) * (primeBin (exponent a j)).card / 2 by
    exact div_pos (mul_pos (rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _) hpos) (by norm_num)).trans_le hround⟩

theorem nonempty : CodingFamiliesSpec.nonemptyStatement := by
  intro κ hκ hκ₁ B hB
  obtain ⟨c, hc, hb⟩ := lower_prime_bound
  filter_upwards [rounding_eventually hc hb hκ₁, eventually_log_ge 1,
    eventually_log_ge (4 / log 2), eventually_ge_atTop (3 : ℕ),
    CodingTable.exponentRangesEventuallyNonempty κ] with N hr hL hL₂ hN hExp
  constructor
  · let k : Exponents κ N := fun j => ⟨(hExp j).choose, (hExp j).choose_spec⟩
    have hs (j : Fin (height κ)) :=
      CodingTable.subsetChoicesNonempty κ N (k j).val hκ (by omega)
    exact ⟨⟨k, fun j => ⟨(hs j).choose, (hs j).choose_spec⟩⟩⟩
  · intro a f
    have hpositive (X : ℕ) (hX : 3 ≤ X) : (intervalPrimes X).Nonempty :=
      Finset.card_pos.mp (Nat.cast_pos.mp (full_card_pos hc hb hX))
    rcases f with j | (j | t)
    · exact Finset.card_pos.mp (Nat.cast_pos.mp (hr a j).2)
    · change (D a j.val).Nonempty
      rw [D_band j.property]
      apply hpositive
      have hp : N^4 ≤ prefixScale a j.val := (bin_large hL hL₂ a j.val).trans
        (Nat.pow_le_pow_right (by decide) (prefix_lower a le_rfl))
      have hp' : prefixScale a j.val ≤ scale a :=
        Nat.pow_le_pow_right (by decide) (prefix_le_total a j.val)
      exact four_le_bin hN (by split <;> omega)
    · change (testPrimes B (scale a) t).Nonempty
      rw [test_interval]
      apply hpositive
      have hP : N^4 ≤ scale a := (bin_large hL hL₂ a (first hκ)).trans
        (Nat.pow_le_pow_right (by decide) ((prefix_lower a le_rfl).trans (prefix_le_total a (first hκ))))
      exact four_le_bin hN (hP.trans (test_base_ge B _ hB.2 t))


private theorem subset_coeff {c : ℝ} (hc : 0 < c) (hb : LowerPrimeBound c)
    {a : Table κ N} {j : Fin (height κ)} {p : Nat.Primes} (hp : p ∈ A a j)
    (hN : 0 < N) (hk : 3 ≤ (2 : ℕ)^exponent a j)
    (hr : (N : ℝ) ^ (-gamma κ) * (primeBin (exponent a j)).card / 2 ≤ (A a j).card) :
    (p.val : ℝ) / (A a j).card ≤
      (4 / c) * log ((2 : ℕ)^exponent a j : ℕ) * (N : ℝ) ^ gamma κ := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hc' : (0 : ℝ) < (primeBin (exponent a j)).card := full_card_pos hc hb hk
  have hpos : 0 < (N : ℝ) ^ (-gamma κ) * (primeBin (exponent a j)).card / 2 :=
    div_pos (mul_pos (rpow_pos_of_pos hN' _) hc') (by norm_num)
  have hp' := (CodingTable.subsetSpecification κ N a j).1 hp
  calc
    _ ≤ (p.val : ℝ) / ((N : ℝ) ^ (-gamma κ) * (primeBin (exponent a j)).card / 2) :=
      div_le_div_of_nonneg_left (by positivity) hpos hr
    _ = (2 * ((p.val : ℝ) / (primeBin (exponent a j)).card)) * (N : ℝ) ^ gamma κ := by
      rw [rpow_neg hN'.le]
      field_simp
    _ ≤ _ := by
      have h := full_coeff hc hb hk hp'
      change (p.val : ℝ) / (primeBin (exponent a j)).card ≤ _ at h
      have h' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2))
        (rpow_nonneg hN'.le (gamma κ))
      convert h' using 1
      ring

private theorem bin_log_upper (a : Table κ N) (j : Fin (height κ))
    (hL : 1 ≤ log (N : ℝ)) :
    log ((2 : ℕ)^exponent a j : ℕ) ≤
      (2 * (height κ + 1) * log 2) * (log (N : ℝ))^(if j.val = 0 then 5 else 3 : ℕ) := by
  have hu := (exponent_bounds a j).2
  have hnonneg := (log_pos_of_log_ge hL).le
  have h_exp : (exponent a j : ℝ) ≤
      (2 * ((height κ : ℝ) + 1)) * (log (N : ℝ))^(if j.val = 0 then 5 else 3 : ℕ) := by
    by_cases hj : j.val = 0
    · simp only [exponentUpper, hj, ite_true] at hu ⊢
      have hcoef : (2 : ℝ) ≤ 2 * ((height κ : ℝ) + 1) := by
        linarith [Nat.cast_nonneg (α := ℝ) (height κ)]
      exact hu.le.trans (mul_le_mul_of_nonneg_right hcoef (pow_nonneg hnonneg _))
    · simp only [exponentUpper, hj, ite_false] at hu ⊢
      have hcoef : (j.val : ℝ) + 1 + 1 / 2 ≤ 2 * ((height κ : ℝ) + 1) := by
        linarith [index_cast_le j, Nat.cast_nonneg (α := ℝ) (height κ)]
      exact hu.le.trans (mul_le_mul_of_nonneg_right hcoef (pow_nonneg hnonneg _))
  rw [Nat.cast_pow, Nat.cast_ofNat, log_pow]
  convert mul_le_mul_of_nonneg_right h_exp log_two_pos.le using 1
  ring

theorem coefficients : CodingFamiliesSpec.coefficientsStatement := by
  intro κ hκ hκ₁ B hB
  obtain ⟨c, hc, hb⟩ := lower_prime_bound
  let M : ℝ := log B + 2 * ((height κ : ℝ) + 1) * log 2
  have hBnat : 64 ≤ B := hB.2
  have hB' : (64 : ℝ) ≤ B := by exact_mod_cast hBnat
  have hlogB : 0 < log (B : ℝ) := log_pos (by linarith)
  have hM : 0 < M :=
    add_pos hlogB (mul_pos (mul_pos (by norm_num) (by positivity)) log_two_pos)
  have hMbase : 2 * ((height κ : ℝ) + 1) * log 2 ≤ M := by
    dsimp [M]; linarith
  refine ⟨(4 / c) * M, by positivity, ?_⟩
  filter_upwards [rounding_eventually hc hb hκ₁, eventually_log_ge ((height κ : ℝ) + 1),
    eventually_log_ge (4 / log 2), eventually_ge_atTop (3 : ℕ)] with N hr hL hL₂ hN a
  have hL₁ : 1 ≤ log (N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (height κ)]
  have hbin (j : Fin (height κ)) : 3 ≤ (2 : ℕ)^exponent a j :=
    four_le_bin hN (bin_large hL₁ hL₂ a j)
  have hlogbin (j : Fin (height κ)) :
      log ((2 : ℕ)^exponent a j : ℕ) ≤ M * (log (N : ℝ))^(if j.val = 0 then 5 else 3 : ℕ) :=
    (bin_log_upper a j hL₁).trans (mul_le_mul_of_nonneg_right hMbase
      (pow_nonneg (log_pos_of_log_ge hL₁).le _))
  have hP : (3 : ℕ) ≤ scale a :=
    (hbin (first hκ)).trans (Nat.pow_le_pow_right (by decide)
      ((prefix_lower a le_rfl).trans (prefix_le_total a (first hκ))))
  have hBP : log ((B * scale a : ℕ) : ℝ) ≤ M * log (N : ℝ)^5 := by
    have hPpos : (0 : ℝ) < scale a := Nat.cast_pos.mpr (by omega)
    rw [Nat.cast_mul, log_mul (by positivity : (B : ℝ) ≠ 0) hPpos.ne']
    have hpow : (1 : ℝ) ≤ log (N : ℝ)^5 := one_le_pow₀ hL₁
    have hh := (log_scale_bounds hκ hL a).2
    have hu : 2 * (height κ : ℝ) * log 2 ≤ 2 * ((height κ : ℝ) + 1) * log 2 := by
      gcongr
      linarith
    calc
      _ ≤ log (B : ℝ) * log (N : ℝ)^5
            + (2 * ((height κ : ℝ) + 1) * log 2) * log (N : ℝ)^5 :=
        add_le_add (le_mul_of_one_le_right hlogB.le hpow)
          (hh.trans (mul_le_mul_of_nonneg_right hu (by positivity)))
      _ = _ := by unfold M; ring
  have hfull {X : ℕ} (hX : 3 ≤ X) {p : Nat.Primes} (hp : p ∈ intervalPrimes X)
      {Y : ℝ} (hY : 0 ≤ Y) (hl : log (X : ℝ) ≤ M * Y) :
      (p.val : ℝ) / (intervalPrimes X).card ≤ (4 / c * M) * Y := calc
    _ ≤ (2 / c) * log X := full_coeff hc hb hX hp
    _ ≤ (2 / c) * (M * Y) := mul_le_mul_of_nonneg_left hl (by positivity)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hc.le)
        (mul_nonneg hM.le hY)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j p hp
    have h := subset_coeff hc hb hp (by omega) (hbin j) (hr a j).1
    exact h.trans (by
      rw [mul_assoc (4 / c) M]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hlogbin j) (by positivity))
        (by positivity))
  · intro j p hp
    exact hfull (hbin j) hp (pow_nonneg (log_pos_of_log_ge hL₁).le _) (hlogbin j)
  · intro j p hj hp
    rw [D_band hj] at hp ⊢
    let X := if j.val + 1 = height κ then 4 * scale a else prefixScale a j
    have hpre : 3 ≤ prefixScale a j :=
      (hbin j).trans (Nat.pow_le_pow_right (by decide) (prefix_lower a le_rfl))
    have hpre' : prefixScale a j ≤ scale a :=
      Nat.pow_le_pow_right (by decide) (prefix_le_total a j)
    have hX : 3 ≤ X := by dsimp [X]; split <;> omega
    have hX' : X ≤ B * scale a := by
      have h := test_base_ge B (scale a) hB.2 .q
      change scale a ≤ B * scale a at h
      dsimp [X]
      split
      · exact Nat.mul_le_mul_right _ (by omega)
      · exact hpre'.trans h
    exact hfull hX hp (by positivity) ((log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hX')).trans hBP)
  · intro t p hp
    rw [test_interval] at hp ⊢
    have hbase := test_base_ge B (scale a) hB.2 t
    have hX : 3 ≤ testBase B (scale a) t := hP.trans hbase
    have hX' : testBase B (scale a) t ≤ B * scale a := by
      cases t
      · exact le_rfl
      · exact test_base_ge B _ hB.2 .q
      · exact Nat.mul_le_mul_right _ (by omega)
    exact hfull hX hp (by positivity) ((log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hX')).trans hBP)


/-- The common (O((\log N)^5 N^\gamma)) bound on the coefficients of all the families. -/
theorem familyCoefficients (κ : ℝ) (hκ : 0 < κ) (hκ₁ : κ < 1)
    (B : ℕ) (hB : validBase B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ (a : Table κ N)
      (f : CodingFamiliesSpec.Family κ) (p : Nat.Primes), p ∈ primes B a f →
      (p.val : ℝ) / (primes B a f).card ≤ C * log (N : ℝ)^5 * (N : ℝ) ^ gamma κ := by
  obtain ⟨C, hC, hb⟩ := coefficients κ hκ hκ₁ B hB
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb, eventually_log_ge 1, eventually_ge_atTop (1 : ℕ)] with N h hL hN a f p hp
  obtain ⟨hA, _, hD, htest⟩ := h a
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hg : 0 ≤ gamma κ := by unfold gamma; linarith
  have hw : (1 : ℝ) ≤ (N : ℝ)^gamma κ := Real.one_le_rpow hN' hg
  have hfull : C * log (N : ℝ)^5 ≤ C * log (N : ℝ)^5 * (N : ℝ)^gamma κ :=
    le_mul_of_one_le_right (mul_nonneg hC.le (pow_nonneg (log_pos_of_log_ge hL).le _)) hw
  rcases f with j | (j | t)
  · refine (hA j p hp).trans ?_
    have hpower : (if j.val = 0 then 5 else 3 : ℕ) ≤ 5 := by split <;> decide
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL hpower) hC.le) (by positivity)
  · exact (hD j.val p j.property hp).trans hfull
  · exact (htest t p hp).trans hfull

end
end OrdinaryV89.CodingFamilies
