import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingAveragedWeights
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingFamilies
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRowLaws
import Batteries.Tactic.OpenPrivate

namespace OrdinaryV89.CodingAveragedWeights

open Filter Finset Real MeasureTheory
open CodingTableSpec CodingFamiliesSpec CodingTestsSpec CodingRowsSpec CodingAveragedWeightsSpec

noncomputable section

variable {κ : ℝ} {N : ℕ}

theorem weight_eq_primeWeight (F : Finset Nat.Primes) (hF : F.Nonempty) :
    weight F = primeWeight ℝ F hF := by
  funext z
  simp [weight, primeWeight, one_div]

private def mean {α : Type*} [Fintype α] (g : α → ℝ) : ℝ :=
  (Fintype.card α : ℝ)⁻¹ * ∑ x, g x

private theorem mean_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    mean (fun _ : α => c) = c := by
  have h : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [mean, nsmul_eq_mul, h]

private theorem mean_mul_left {α : Type*} [Fintype α] (c : ℝ) (g : α → ℝ) :
    mean (fun x => c * g x) = c * mean g := by
  simp only [mean, ← mul_sum]; ring

private theorem mean_mul_right {α : Type*} [Fintype α] (c : ℝ) (g : α → ℝ) :
    mean (fun x => g x * c) = mean g * c := by
  simpa only [mul_comm] using mean_mul_left c g

private theorem mean_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (g : β → ℝ) : mean (fun x => g (e x)) = mean g := by
  rw [mean, mean, Fintype.card_congr e, Equiv.sum_comp e g]

private theorem mean_prod {α β : Type*} [Fintype α] [Fintype β] (g : α → β → ℝ) :
    mean (fun xy : α × β => g xy.1 xy.2) = mean (fun x => mean (g x)) := by
  simp only [mean, Fintype.card_prod, Nat.cast_mul, mul_inv, Fintype.sum_prod_type, ← mul_sum]
  ring

private theorem mean_split {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] (i : ι)
    (g : X i → ((j : {j // j ≠ i}) → X j.val) → ℝ) :
    mean (fun k : (j : ι) → X j => g (k i) (fun j => k j.val)) =
      mean (fun x => mean (g x)) :=
  (mean_equiv (Equiv.piSplitAt i X) (fun xy => g xy.1 xy.2)).trans (mean_prod g)

private theorem mean_eval {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] [Nonempty ((i : ι) → X i)]
    (i : ι) (g : X i → ℝ) :
    mean (fun k : (j : ι) → X j => g (k i)) = mean g := by
  let ⟨k⟩ := ‹Nonempty ((i : ι) → X i)›
  let : Nonempty ((j : {j // j ≠ i}) → X j.val) := ⟨fun j => k j.val⟩
  simpa only [mean_const] using mean_split i (fun x _ => g x)

private theorem table_mean (g : Table κ N → ℝ) :
    tableAverage g = mean (fun k : Exponents κ N => mean (fun v : Subsets k => g ⟨k, v⟩)) := by
  simp only [tableAverage, Fintype.sum_sigma, tableMass, exponentMass, subsetMass, mean,
    Fintype.card_pi, Fintype.card_coe, Nat.cast_prod, Finset.prod_inv_distrib, Finset.mul_sum]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro v _
  ring

private theorem subset_mean (k : Exponents κ N) (g : Subsets k → ℝ) :
    (∑ v : Subsets k, subsetMass k v * g v) = mean g := by
  simp [mean, subsetMass, Fintype.card_pi, Nat.cast_prod, Finset.prod_inv_distrib, mul_sum]

private def linearWeight (F : Finset Nat.Primes) (g : Nat.Primes → ℝ) : ℝ :=
  (F.card : ℝ)⁻¹ * ∑ p ∈ F, g p

private theorem mean_fixedCard {α : Type*} [DecidableEq α] (S : Finset α)
    {m : ℕ} (hm : 0 < m) (hmS : m ≤ S.card) (g : α → ℝ) :
    mean (fun v : ↥(S.powersetCard m) => (v.val.card : ℝ)⁻¹ * ∑ p ∈ v.val, g p) =
      (S.card : ℝ)⁻¹ * ∑ p ∈ S, g p := by
  classical
  have hcard : ∀ v : ↥(S.powersetCard m), v.val.card = m :=
    fun v => (mem_powersetCard.mp v.property).2
  have hsub : ∀ v : ↥(S.powersetCard m), v.val ⊆ S :=
    fun v => (mem_powersetCard.mp v.property).1
  simp only [mean, hcard, Fintype.card_coe, ← mul_sum]
  rw [← mul_assoc]
  have hsum (v : ↥(S.powersetCard m)) :
      (∑ p ∈ v.val, g p) = ∑ p ∈ S, if p ∈ v.val then g p else 0 := by
    rw [← sum_filter]
    congr 1
    ext p
    simp only [mem_filter]
    exact ⟨fun hp => ⟨hsub v hp, hp⟩, And.right⟩
  simp_rw [hsum]
  rw [sum_comm, mul_sum, mul_sum]
  apply sum_congr rfl
  intro p hp
  rw [sum_coe_sort (f := fun x => if p ∈ x then g p else 0), ← sum_filter]
  have hcount : ((S.powersetCard m).filter (p ∈ ·)).card =
      (S.card - 1).choose (m - 1) := by
    simpa [singleton_subset_iff] using
      card_filter_powersetCard_subset {p} S m (singleton_subset_iff.mpr hp) (by rw [card_singleton]; omega)
  rw [sum_const, nsmul_eq_mul, hcount, card_powersetCard]
  have hchoose : 0 < S.card.choose m := Nat.choose_pos hmS
  have hS : 0 < S.card := hm.trans_le hmS
  have hid : S.card * (S.card - 1).choose (m - 1) = S.card.choose m * m := by
    simpa only [Nat.sub_add_cancel hS, Nat.sub_add_cancel hm] using
      Nat.add_one_mul_choose_eq (S.card - 1) (m - 1)
  have hid' : (S.card : ℝ) * ((S.card - 1).choose (m - 1) : ℝ) =
      (S.card.choose m : ℝ) * m := by exact_mod_cast hid
  have hSc : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
  have hmc : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hcc : (S.card.choose m : ℝ) ≠ 0 := by exact_mod_cast hchoose.ne'
  field_simp
  linear_combination g p * hid'

private theorem fullFamily_eq (b : ℕ) (k : Exponents κ N) (v : Subsets k)
    (f : {j : Fin (height κ) // j.val ≠ 0} ⊕ TestFamily) :
    primes (2 ^ b) ⟨k, v⟩ (.inr f) = primeBin (fullExponent b k (.inr f)) := by
  rcases f with j | t
  · simp only [primes, D, j.property, ite_false, fullExponent]
    split
    · simp only [primeBin, scale, pow_add, pow_succ, pow_zero]
      norm_num
    · rfl
  · cases t <;> simp [primes, testPrimes, primeBin, fullExponent, scale, pow_add]

private theorem subset_linear (hκ : 0 < κ) (hN : 1 ≤ N)
    (b : ℕ) (k : Exponents κ N) (hne : ∀ v : Subsets k, ∀ j, (A ⟨k, v⟩ j).Nonempty)
    (f : Family κ) (g : Nat.Primes → ℝ) :
    mean (fun v : Subsets k => linearWeight (primes (2^b) ⟨k, v⟩ f) g) =
      linearWeight (primeBin (fullExponent b k f)) g := by
  let : Nonempty (Subsets k) := ⟨fun j => Classical.choice
    ((CodingTable.subsetChoicesNonempty κ N (k j).val hκ hN).coe_sort)⟩
  rcases f with j | f
  · change mean (fun v : Subsets k => linearWeight (v j).val g) =
      linearWeight (primeBin (k j).val) g
    rw [mean_eval (X := fun j => ↥(subsetChoices κ N (k j).val)) j
      (fun v => linearWeight v.val g)]
    obtain ⟨v⟩ := ‹Nonempty (Subsets k)›
    have hs := CodingTable.subsetSpecification κ N ⟨k, v⟩ j
    exact mean_fixedCard _ (hs.2 ▸ (hne v j).card_pos) (hs.2 ▸ card_le_card hs.1) g
  · simp_rw [fullFamily_eq b k]
    exact mean_const _

private def term (z : ProfiniteInt) (p : Nat.Primes) : ℝ := by
  classical
  exact if ProfiniteInt.Divides p.val z then p.val else 0

theorem subsetAverage : subsetAverageStatement := by
  intro κ hκ hκ₁ b hb
  filter_upwards [CodingFamilies.nonempty κ hκ hκ₁ (2^b) ⟨⟨b, rfl⟩, hb⟩,
    eventually_ge_atTop (1 : ℕ)] with N hn hN k f z
  rw [subset_mean]
  exact subset_linear hκ hN b k (fun v j => hn.2 ⟨k, v⟩ (.inl j)) f (term z)

open private height_pos first eventually_log_ge exponent_bounds index_cast_le pow_two_step exponent
  prefix_lower prefix_le_total D_band mem_interval mem_bin from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingFamilies

private theorem mean_le_const {α : Type*} [Fintype α] [Nonempty α] {g : α → ℝ} {c : ℝ}
    (h : ∀ x, g x ≤ c) : mean g ≤ c := by
  rw [← mean_const (α := α) c]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => h x) (by positivity)

private theorem mean_comm {α β : Type*} [Fintype α] [Fintype β] (g : α → β → ℝ) :
    mean (fun x => mean (g x)) = mean (fun y => mean (fun x => g x y)) := by
  simp only [mean, ← mul_sum, ← mul_assoc]
  rw [sum_comm (s := (univ : Finset α))]
  ring

private theorem mean_split_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] (i : ι)
    (g : ((j : ι) → X j) → ℝ) :
    mean g = mean (fun x => mean (fun r => g ((Equiv.piSplitAt i X).symm (x, r)))) :=
  (mean_equiv (Equiv.piSplitAt i X).symm g).symm.trans (mean_prod (fun x r => g ((Equiv.piSplitAt i X).symm (x, r))))

private theorem bin_unique {p : Nat.Primes} {x y : ℕ}
    (hx : p ∈ primeBin x) (hy : p ∈ primeBin y) : x = y := by
  have hx := mem_interval.mp hx
  have hy := mem_interval.mp hy
  rcases lt_trichotomy x y with h | h | h
  · exact False.elim ((lt_irrefl _) (hy.1.trans_le (hx.2.trans (pow_two_step h))))
  · exact h
  · exact False.elim ((lt_irrefl _) (hx.1.trans_le (hy.2.trans (pow_two_step h))))

private theorem sum_hit_le_one {α : Type*} [Fintype α] {P : α → Prop} [DecidablePred P]
    (h : ∀ x y, P x → P y → x = y) :
    (∑ x : α, if P x then (1 : ℝ) else 0) ≤ 1 := by
  classical
  by_cases he : ∃ x, P x
  · obtain ⟨x, hx⟩ := he
    rw [Finset.sum_eq_single x]
    · simp [hx]
    · intro y _ hy
      exact ite_eq_right fun hp => hy (h y x hp hx)
    · simp
  · simp [not_exists.mp he]

private theorem range_card_bound (hL : 2 ≤ Real.log N) (i : Fin (height κ)) :
    Real.log N ^ (if i.val = 0 then 5 else 3 : ℕ) / 4 ≤ (exponentRange N i).card := by
  let L : ℝ := Real.log N
  have hlo : 0 ≤ exponentLower N i := by
    unfold exponentLower
    split <;> positivity
  have hceil := Nat.ceil_lt_add_one hlo
  have hup := Nat.le_ceil (exponentUpper N i)
  have hgap : L ^ (if i.val = 0 then 5 else 3 : ℕ) / 4 + 1 ≤
      exponentUpper N i - exponentLower N i := by
    have hL3 : 4 ≤ L^3 := by
      calc
        (4 : ℝ) ≤ 2^3 := by norm_num
        _ ≤ L^3 := by gcongr
    by_cases hi : i.val = 0
    · have hL5 : 4 ≤ L^5 := hL3.trans (pow_le_pow_right₀ (by dsimp [L]; linarith) (by decide))
      simp only [exponentLower, exponentUpper, hi, ite_true, ← show L = Real.log N from rfl]
      linarith
    · simp only [exponentLower, exponentUpper, hi, ite_false, ← show L = Real.log N from rfl]
      ring_nf
      linarith
  have horder : ⌈exponentLower N i⌉₊ ≤ ⌈exponentUpper N i⌉₊ := by
    apply Nat.ceil_mono
    have : 0 ≤ L ^ (if i.val = 0 then 5 else 3 : ℕ) / 4 := by positivity
    linarith
  rw [exponentRange, Nat.card_Ico, Nat.cast_sub horder]
  linarith

private theorem bin_uses_coordinate (hκ : 0 < κ) (b : ℕ) (f : Family κ) :
    ∃ i : Fin (height κ), logarithmicDegree f = (if i.val = 0 then 5 else 3) ∧
      ∃ s : Finset (Fin (height κ)), i ∈ s ∧ ∃ c : ℕ,
        ∀ k : Exponents κ N, fullExponent b k f = c + ∑ j ∈ s, (k j).val := by
  rcases f with j | f
  · exact ⟨j, rfl, {j}, by simp, 0, fun k => by simp [fullExponent]⟩
  · refine ⟨first hκ, rfl, ?_⟩
    rcases f with j | t
    · by_cases hj : j.val.val + 1 = height κ
      · exact ⟨univ, mem_univ _, 2, fun k => by simp [fullExponent, hj]⟩
      · refine ⟨univ.filter (· ≤ j.val), mem_filter.mpr ⟨mem_univ _, Nat.zero_le _⟩,
          0, fun k => by simp [fullExponent, hj]⟩
    · cases t
      · exact ⟨univ, mem_univ _, b, fun k => rfl⟩
      · exact ⟨univ, mem_univ _, 0, fun k => by simp [fullExponent]⟩
      · exact ⟨univ, mem_univ _, 4, fun k => rfl⟩

private theorem exponent_mean (g : Exponents κ N → ℝ) :
    (∑ k : Exponents κ N, exponentMass k * g k) = mean g := by
  simp [mean, exponentMass, Fintype.card_pi, Nat.cast_prod, Finset.prod_inv_distrib, mul_sum]

theorem inclusion : inclusionStatement := by
  classical
  intro κ hκ _ b _
  refine ⟨4, by norm_num, ?_⟩
  filter_upwards [CodingTable.exponentRangesEventuallyNonempty κ, eventually_log_ge 2] with
    N hr hL f p
  obtain ⟨i, hd, s, his, c, hc⟩ := bin_uses_coordinate (N := N) hκ b f
  let X := fun j : Fin (height κ) => ↥(exponentRange N j)
  let e := Equiv.piSplitAt i X
  have : Nonempty ((j : {j // j ≠ i}) → X j.val) :=
    ⟨fun j => Classical.choice (hr j.val).coe_sort⟩
  rw [exponent_mean, hd, mean_split_inv i, mean_comm]
  apply mean_le_const
  intro r
  change mean (fun x : X i =>
    if p ∈ primeBin (fullExponent b (e.symm (x, r)) f) then (1 : ℝ) else 0) ≤ _
  have hsum : (∑ x : X i,
      if p ∈ primeBin (fullExponent b (e.symm (x, r)) f) then (1 : ℝ) else 0) ≤ 1 := by
    apply sum_hit_le_one
    intro x y hx hy
    have h := bin_unique hx hy
    rw [hc, hc, ← s.sum_erase_add _ his, ← s.sum_erase_add _ his] at h
    have he : (∑ j ∈ s.erase i, (e.symm (x, r) j).val) =
        ∑ j ∈ s.erase i, (e.symm (y, r) j).val := by
      apply sum_congr rfl
      intro j hj
      simp [e, Equiv.piSplitAt_symm_apply, (mem_erase.mp hj).1]
    have hx' : e.symm (x, r) i = x := by simp [e, Equiv.piSplitAt_symm_apply]
    have hy' : e.symm (y, r) i = y := by simp [e, Equiv.piSplitAt_symm_apply]
    rw [he, hx', hy'] at h
    exact Subtype.ext (by omega)
  have hb := range_card_bound hL i
  have hp : 0 < Real.log N ^ (if i.val = 0 then 5 else 3 : ℕ) := by positivity
  calc
    _ ≤ ((exponentRange N i).card : ℝ)⁻¹ := by
      simpa [mean, X] using
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg (exponentRange N i).card))
    _ ≤ 4 / _ := by
      rw [← one_div, div_le_div_iff₀ (Nat.cast_pos.mpr (hr i).card_pos) hp]
      linarith

private theorem coeff_linear (F : Finset Nat.Primes) (p : Nat.Primes) :
    linearWeight F (fun q => if q = p then (p.val : ℝ) else 0) =
      if p ∈ F then (p.val : ℝ) / F.card else 0 := by
  simp [linearWeight, div_eq_mul_inv, mul_comm]

private theorem mean_mono {α : Type*} [Fintype α] {g h : α → ℝ}
    (hle : ∀ x, g x ≤ h x) : mean g ≤ mean h :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => hle x) (by positivity)

private theorem coefficient_full (b : ℕ) (hκ : 0 < κ) (hN : 1 ≤ N)
    (hne : ∀ (a : Table κ N) (f : Family κ), (primes (2 ^ b) a f).Nonempty)
    (f : Family κ) (p : Nat.Primes) :
    averagedCoefficient (N := N) (2 ^ b) f p =
      mean (fun k : Exponents κ N =>
        if p ∈ primeBin (fullExponent b k f) then
          (p.val : ℝ) / (primeBin (fullExponent b k f)).card else 0) := by
  unfold averagedCoefficient
  simp_rw [table_mean, ← coeff_linear, subset_linear hκ hN b _ (fun v j => hne _ (.inl j))]

private theorem full_coeff_bound (b : ℕ) (a : Table κ N) (f : Family κ) (p : Nat.Primes)
    {C : ℝ}
    (hA : ∀ (j : Fin (height κ)) (p : Nat.Primes), p ∈ primeBin (a.1 j).val →
        (p.val : ℝ) / (primeBin (a.1 j).val).card ≤ C * Real.log N ^ (if j.val = 0 then 5 else 3 : ℕ))
    (hD : ∀ (j : Fin (height κ)) (p : Nat.Primes), j.val ≠ 0 → p ∈ D a j →
        (p.val : ℝ) / (D a j).card ≤ C * Real.log N ^ 5)
    (hT : ∀ (t : TestFamily) (p : Nat.Primes), p ∈ testPrimes (2 ^ b) (scale a) t →
        (p.val : ℝ) / (testPrimes (2 ^ b) (scale a) t).card ≤ C * Real.log N ^ 5)
    (hp : p ∈ primeBin (fullExponent b a.1 f)) :
    (p.val : ℝ) / (primeBin (fullExponent b a.1 f)).card ≤ C * Real.log N ^ logarithmicDegree f := by
  rcases f with j | f
  · exact hA j p hp
  · rw [← fullFamily_eq b a.1 a.2 f] at hp ⊢
    rcases f with j | t
    · exact hD j.val p j.property hp
    · exact hT t p hp

theorem coefficient : coefficientStatement := by
  intro κ hκ hκ₁ B hB
  obtain ⟨⟨b, rfl⟩, hb⟩ := hB
  have hbase : validBase (2 ^ b) := ⟨⟨b, rfl⟩, hb⟩
  obtain ⟨C, hC, hc⟩ := CodingFamilies.coefficients κ hκ hκ₁ _ hbase
  obtain ⟨I, hI, hi⟩ := inclusion κ hκ hκ₁ b hb
  refine ⟨C * I, mul_pos hC hI, ?_⟩
  filter_upwards [hc, hi, CodingFamilies.nonempty κ hκ hκ₁ _ hbase,
    eventually_ge_atTop (1 : ℕ), eventually_log_ge 2] with N hc hi hn hN hL f p
  rw [coefficient_full b hκ hN hn.2]
  constructor
  · apply mul_nonneg (by positivity)
    exact sum_nonneg fun k _ => by split <;> positivity
  · let Y := Real.log N ^ logarithmicDegree f
    have hY : 0 < Y := by dsimp [Y]; positivity
    have hi' := hi f p
    rw [exponent_mean] at hi'
    calc
      _ ≤ mean (fun k : Exponents κ N => (C * Y) *
          (if p ∈ primeBin (fullExponent b k f) then (1 : ℝ) else 0)) := by
        apply mean_mono
        intro k
        split_ifs with hp
        · let v : Subsets k := fun j => Classical.choice
            (CodingTable.subsetChoicesNonempty κ N (k j).val hκ hN).coe_sort
          obtain ⟨_, hA, hD, hT⟩ := hc ⟨k, v⟩
          simpa only [mul_one] using full_coeff_bound b ⟨k, v⟩ f p hA hD hT hp
        · rw [mul_zero]
      _ ≤ (C * Y) * (I / Y) := by
        rw [mean_mul_left]
        exact mul_le_mul_of_nonneg_left hi' (by positivity)
      _ = C * I := by field_simp

private theorem mean_coordinate_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] [Nonempty ((i : ι) → X i)]
    (i : ι) (u : ((j : ι) → X j) → ℝ) (v : X i → ℝ)
    (hu : ∀ k l, (∀ j, j ≠ i → k j = l j) → u k = u l) :
    mean (fun k => u k * v (k i)) = mean u * mean (fun k : (j : ι) → X j => v (k i)) := by
  obtain ⟨k⟩ := ‹Nonempty ((i : ι) → X i)›
  let e := Equiv.piSplitAt i X
  have he (x : X i) (r : (j : {j // j ≠ i}) → X j.val) :
      u (e.symm (x, r)) = u (e.symm (k i, r)) := by
    apply hu
    intro j hj
    simp [e, Equiv.piSplitAt_symm_apply, hj]
  have hv (x : X i) (r : (j : {j // j ≠ i}) → X j.val) : e.symm (x, r) i = x := by
    simp [e, Equiv.piSplitAt_symm_apply]
  have : Nonempty (X i) := ⟨k i⟩
  rw [mean_eval i v, mean_split_inv i (fun k => u k * v (k i)), mean_split_inv i u]
  change mean (fun x => mean (fun r => u (e.symm (x, r)) * v (e.symm (x, r) i))) =
    mean (fun x => mean (fun r => u (e.symm (x, r)))) * mean v
  simp_rw [he, hv, mean_mul_right]
  rw [mean_mul_left, mean_const]

private theorem mean_family_factor (hκ : 0 < κ) (hN : 1 ≤ N)
    (hr : ∀ j : Fin (height κ), (exponentRange N j).Nonempty)
    {i j : Fin (height κ)} (hij : i < j) (g h : Finset Nat.Primes → ℝ) :
    tableAverage (N := N) (fun a => g (D a i) * h (A a j)) =
      tableAverage (N := N) (fun a => g (D a i)) * tableAverage (N := N) (fun a => h (A a j)) := by
  let sub (l : Fin (height κ)) (x : ↥(exponentRange N l)) :=
    ↥(subsetChoices κ N x.val)
  let : Nonempty (Exponents κ N) := ⟨fun l => Classical.choice (hr l).coe_sort⟩
  have hs (k : Exponents κ N) : Nonempty (Subsets k) :=
    ⟨fun l => Classical.choice (CodingTable.subsetChoicesNonempty κ N (k l).val hκ hN).coe_sort⟩
  let u (k : Exponents κ N) := mean (fun v : Subsets k => g (D ⟨k, v⟩ i))
  let w (x : ↥(exponentRange N j)) := mean (fun F : sub j x => h F.val)
  have hv (k : Exponents κ N) : mean (fun v : Subsets k => h (A ⟨k, v⟩ j)) = w (k j) := by
    have := hs k
    exact mean_eval (X := fun l => sub l (k l)) j (fun F => h F.val)
  have hinv (k : Exponents κ N) (v v' : Subsets k)
      (he : ∀ l, l ≠ j → v l = v' l) : D ⟨k, v⟩ i = D ⟨k, v'⟩ i := by
    by_cases hi : i.val = 0
    · simp [D, hi, A, he i hij.ne]
    · simp [D, hi, prefixScale, scale]
  have hf (k : Exponents κ N) :
      mean (fun v : Subsets k => g (D ⟨k, v⟩ i) * h (A ⟨k, v⟩ j)) = u k * w (k j) := by
    have := hs k
    rw [← hv]
    exact mean_coordinate_mul (X := fun l => sub l (k l)) j
      (fun v => g (D ⟨k, v⟩ i)) (fun F => h F.val)
      (fun v v' he => congrArg g (hinv k v v' he))
  simp_rw [table_mean, hf, hv]
  apply mean_coordinate_mul j u w
  intro k k' he
  by_cases hi : i.val = 0
  · have help (k : Exponents κ N) :
        u k = mean (fun F : sub i (k i) => g F.val) := by
      have := hs k
      simpa only [u, D, hi, ite_true, A] using
        mean_eval (X := fun l => sub l (k l)) i (fun F => g F.val)
    rw [help, help, he i hij.ne]
  · have hilast : i.val + 1 ≠ height κ := by have := j.isLt; omega
    have help (k : Exponents κ N) :
        u k = g (intervalPrimes (2 ^ (∑ l : Fin (height κ) with l ≤ i, (k l).val))) := by
      have := hs k
      simp only [u, D, hi, hilast, ite_false, prefixScale, mean_const]
    rw [help, help]
    congr 3
    apply sum_congr rfl
    intro l hl
    have hli := (mem_filter.mp hl).2
    rw [he l (fun hl => hij.not_ge (hl ▸ hli))]

open private exponent_at_first_dominates from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingFamilies

private theorem successive_supports (hκ : 0 < κ) (hN : 1 ≤ N)
    (hL : (height κ : ℝ) + 1 ≤ Real.log N)
    {i j : Fin (height κ)} (hij : i < j) (a a' : Table κ N) :
    Disjoint (D a i) (A a' j) := by
  classical
  have hj : j.val ≠ 0 := by change i.val < j.val at hij; omega
  have hjfirst : j ≠ first hκ := fun h => hj (congrArg Fin.val h)
  let k := Function.update a.1 j (a'.1 j)
  let v : Subsets k := fun l => Classical.choice
    (CodingTable.subsetChoicesNonempty κ N (k l).val hκ hN).coe_sort
  have hlt : (a'.1 j).val < (a.1 (first hκ)).val := by
    simpa [k, exponent, Function.update_of_ne hjfirst.symm] using
      exponent_at_first_dominates (⟨k, v⟩ : Table κ N) hκ hL hj
  have hbound := pow_two_step hlt
  apply disjoint_left.mpr
  intro p hp hq
  have hsmall := (mem_bin hq).2
  have hlarge : 2 ^ (a.1 (first hκ)).val < p.val := by
    by_cases hi : i.val = 0
    · have hei : i = first hκ := Fin.ext hi
      subst i
      rw [show D a (first hκ) = A a (first hκ) from rfl] at hp
      exact (mem_bin hp).1
    · have hilast : i.val + 1 ≠ height κ := by have := j.isLt; omega
      rw [D_band hi, ite_eq_right hilast] at hp
      have hpi : first hκ ≤ i := Nat.zero_le _
      exact (Nat.pow_le_pow_right (by decide) (prefix_lower a hpi)).trans_lt (mem_interval.mp hp).1
  exact (hsmall.trans hbound).not_gt hlarge

theorem factor : factorStatement := by
  intro κ hκ _
  filter_upwards [CodingTable.exponentRangesEventuallyNonempty κ,
    eventually_ge_atTop (1 : ℕ), eventually_log_ge ((height κ : ℝ) + 1)] with N hr hN hL i j hj
  have hij : i < j := by change i.val < j.val; omega
  exact ⟨mean_family_factor hκ hN hr hij, successive_supports hκ hN hL hij⟩

open ProfiniteInt
open private localPrimeWeight measurable_localPrimeWeight primeTerm primeTerm_eq
  primeTerm_product integral_primeTerm_product measurableSet_primeDivides
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRowLaws

private def support (F : Table κ N → Finset Nat.Primes) : Finset Nat.Primes :=
  univ.biUnion F

private def primeMass (F : Table κ N → Finset Nat.Primes) (p : Nat.Primes) : ℝ :=
  tableAverage fun a => if p ∈ F a then ((F a).card : ℝ)⁻¹ else 0

private theorem linear_expand (F : Table κ N → Finset Nat.Primes) (g : Nat.Primes → ℝ) :
    tableAverage (fun a => linearWeight (F a) g) =
      ∑ p ∈ support F, primeMass F p * g p := by
  classical
  have h (a : Table κ N) : linearWeight (F a) g =
      ∑ p ∈ support F, (if p ∈ F a then ((F a).card : ℝ)⁻¹ else 0) * g p := by
    simp_rw [ite_mul, zero_mul]
    rw [← sum_filter, linearWeight, mul_sum]
    congr 1
    ext p
    simp only [mem_filter, support, mem_biUnion, mem_univ, true_and]
    exact ⟨fun hp => ⟨⟨a, hp⟩, hp⟩, And.right⟩
  simp only [h, primeMass, tableAverage, mul_sum, sum_mul, mul_assoc]
  exact sum_comm

private theorem weight_expand (F : Table κ N → Finset Nat.Primes) (z : ProfiniteInt) :
    tableAverage (fun a => weight (F a) z) =
      ∑ p ∈ support F, primeMass F p * primeTerm p z := by
  simpa only [primeTerm_eq, term, linearWeight, weight] using linear_expand F (term z)

private theorem primeMass_nonneg (F : Table κ N → Finset Nat.Primes) (p : Nat.Primes) :
    0 ≤ primeMass F p := by
  apply sum_nonneg
  intro a _
  apply mul_nonneg (CodingTable.tableMassNonnegative κ N a)
  dsimp only
  split <;> positivity

private theorem primeMass_sum (F : Table κ N → Finset Nat.Primes)
    (hn : ∀ a, (F a).Nonempty) (hπ : ∑ a : Table κ N, tableMass a = 1) :
    (∑ p ∈ support F, primeMass F p) = 1 := by
  have h := linear_expand F (fun _ => 1)
  simp only [mul_one] at h
  rw [← h]
  have he (a : Table κ N) : linearWeight (F a) (fun _ => 1) = 1 := by
    simp [linearWeight, nsmul_eq_mul, Nat.cast_ne_zero.mpr (hn a).card_ne_zero]
  simpa [tableAverage, he] using hπ

private theorem primeMass_coeff (B : ℕ) (f : Family κ) (p : Nat.Primes) :
    primeMass (fun a : Table κ N => primes B a f) p * p.val =
      averagedCoefficient (N := N) B f p := by
  classical
  simp only [primeMass, averagedCoefficient, tableAverage, sum_mul, mul_assoc]
  apply sum_congr rfl
  intro a _
  congr 1
  split_ifs <;> simp [div_eq_mul_inv, mul_comm]

private theorem weighted_second_moment (S : Finset Nat.Primes) (c : Nat.Primes → ℝ)
    (hc : ∀ p, 0 ≤ c p) (hsum : ∑ p ∈ S, c p = 1) {C : ℝ}
    (hb : ∀ p ∈ S, c p * (p.val : ℝ) ≤ C) :
    Integrable (fun z => (∑ p ∈ S, c p * primeTerm p z) ^ 2) haar ∧
      (∫ z, (∑ p ∈ S, c p * primeTerm p z) ^ 2 ∂haar) ≤ 1 + C := by
  classical
  have hex (z : ProfiniteInt) : (∑ p ∈ S, c p * primeTerm p z) ^ 2 =
      ∑ p ∈ S, ∑ q ∈ S, (c p * c q) * (primeTerm p z * primeTerm q z) := by
    rw [pow_two, sum_mul]
    simp only [mul_sum]
    apply sum_congr rfl
    intro p _
    apply sum_congr rfl
    intro q _
    ring
  have hint (p q : Nat.Primes) :
      Integrable (fun z => (c p * c q) * (primeTerm p z * primeTerm q z)) haar := by
    apply Integrable.const_mul
    rw [primeTerm_product]
    exact (integrable_const _).indicator
      ((measurableSet_primeDivides p).inter (measurableSet_primeDivides q))
  simp_rw [hex]
  refine ⟨integrable_finsetSum _ (fun p _ => integrable_finsetSum _ (fun q _ => hint p q)), ?_⟩
  rw [integral_finsetSum _ (fun p _ => integrable_finsetSum _ (fun q _ => hint p q))]
  simp_rw [integral_finsetSum _ (fun q _ => hint _ q), integral_const_mul, integral_primeTerm_product]
  calc
    _ ≤ ∑ p ∈ S, ∑ q ∈ S, c p * (c q + if p = q then C else 0) := by
      apply sum_le_sum
      intro p hp
      apply sum_le_sum
      intro q _
      by_cases h : p = q
      · subst q
        simp only [ite_true]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left ((hb p hp).trans (le_add_of_nonneg_left (hc p))) (hc p)
      · simp [h]
    _ = 1 + C := by
      simp_rw [← mul_sum, sum_add_distrib]
      have he (p : Nat.Primes) (hp : p ∈ S) : (∑ q ∈ S, if p = q then C else 0) = C := by
        simp [hp]
      rw [sum_congr rfl (fun p hp => by rw [hsum, he p hp]), ← sum_mul, hsum, one_mul]

private theorem independent_squares (S T : Finset Nat.Primes) (hc : Disjoint S T)
    (c d : Nat.Primes → ℝ) :
    ProbabilityTheory.IndepFun (fun z => (∑ p ∈ S, c p * primeTerm p z) ^ 2)
      (fun z => (∑ p ∈ T, d p * primeTerm p z) ^ 2) haar := by
  let F : Bool → Finset Nat.Primes := fun b => if b then T else S
  let w : Bool → Nat.Primes → ℝ := fun b => if b then d else c
  let g (b : Bool) (x : (p : (F b : Set Nat.Primes)) → PrimeIntegers p.val) : ℝ :=
    (∑ p ∈ (F b).attach, w b p.val * localPrimeWeight p.val (x ⟨p.val, p.property⟩)) ^ 2
  have hd : Pairwise (fun i j => Disjoint (F i : Set Nat.Primes) (F j : Set Nat.Primes)) := by
    intro i j hij
    apply Finset.disjoint_coe.mpr
    cases i <;> cases j
    · exact (hij rfl).elim
    · exact hc
    · exact hc.symm
    · exact (hij rfl).elim
  have hm (b : Bool) : Measurable (g b) := by
    apply Measurable.pow_const
    exact Finset.measurable_sum _ fun p _ =>
      measurable_const.mul ((measurable_localPrimeWeight p.val).comp (measurable_pi_apply _))
  have he (b : Bool) (z : ProfiniteInt) :
      g b (fun p => z p.val) = (∑ p ∈ F b, w b p * primeTerm p z) ^ 2 := by
    exact congrArg (· ^ 2) ((F b).sum_attach (fun p => w b p * primeTerm p z))
  have hh : ProbabilityTheory.iIndepFun (fun b z => g b (fun p => z p.val)) haar :=
    CodingRowLaws.primeBlocksIndependent (fun b => (F b : Set Nat.Primes)) g hd hm
  have hi := ProbabilityTheory.iIndepFun.indepFun hh (show false ≠ true by decide)
  simp only [he] at hi
  simpa [F, w] using hi

private def dFamily (i : Fin (height κ)) : Family κ :=
  if h : i.val = 0 then .inl i else .inr (.inl ⟨i, h⟩)

private theorem dFamily_eq (B : ℕ) (a : Table κ N) (i : Fin (height κ)) :
    primes B a (dFamily i) = D a i := by
  by_cases h : i.val = 0 <;> simp [dFamily, h, primes, D]

theorem secondMoment : secondMomentStatement := by
  intro κ hκ hκ₁ B hB E _
  obtain ⟨C, hC, hc⟩ := coefficient κ hκ hκ₁ B hB
  refine ⟨(1 + C)^2, by positivity, ?_⟩
  filter_upwards [hc, factor κ hκ hκ₁, CodingFamilies.nonempty κ hκ hκ₁ B hB,
    CodingTable.tableLawEventuallyNormalized κ hκ hκ₁] with N hc hf hn hπ
  let F (f : Family κ) (a : Table κ N) := primes B a f
  have hex (f : Family κ) (z : ProfiniteInt) : averagedWeight (N := N) B f z =
      ∑ p ∈ support (F f), primeMass (F f) p * primeTerm p z := weight_expand (F f) z
  have hm (f : Family κ) :
      Integrable (fun z => averagedWeight (N := N) B f z ^ 2) haar ∧
        (∫ z, averagedWeight (N := N) B f z ^ 2 ∂haar) ≤ 1 + C := by
    simp_rw [hex f]
    exact weighted_second_moment (support (F f)) (primeMass (F f)) (primeMass_nonneg _)
      (primeMass_sum _ (fun a => hn.2 a f) hπ)
      (fun p _ => (primeMass_coeff (N := N) B f p).trans_le (hc f p).2)
  constructor
  · intro f
    exact ⟨(hm f).1, (hm f).2.trans (le_self_pow₀ (by linarith) (by decide))⟩
  · intro i j hij
    let f := dFamily i
    let t : Family κ := .inl j
    have he (z : ProfiniteInt) : averagedProduct (N := N) i j z =
        averagedWeight (N := N) B f z * averagedWeight (N := N) B t z := by
      simp only [averagedProduct, averagedWeight, f, t, dFamily_eq]
      change _ = tableAverage (fun a => weight (D a i) z) *
        tableAverage (fun a => weight (A a j) z)
      exact (hf i j hij).1 (fun S => weight S z) (fun T => weight T z)
    have hd : Disjoint (support (F f)) (support (F t)) := by
      apply disjoint_left.mpr
      intro p hp hq
      obtain ⟨a, _, hp⟩ := mem_biUnion.mp hp
      obtain ⟨a', _, hq⟩ := mem_biUnion.mp hq
      exact disjoint_left.mp ((hf i j hij).2 a a') (dFamily_eq B a i ▸ hp) hq
    have hind := independent_squares _ _ hd (primeMass (F f)) (primeMass (F t))
    have hind' : ProbabilityTheory.IndepFun (fun z => averagedWeight (N := N) B f z ^ 2)
        (fun z => averagedWeight (N := N) B t z ^ 2) haar := by
      simpa only [hex f, hex t] using hind
    have h₁ := hm f
    have h₂ := hm t
    simp_rw [he, mul_pow]
    refine ⟨hind'.integrable_mul h₁.1 h₂.1, ?_⟩
    rw [hind'.integral_fun_mul_eq_mul_integral h₁.1.aestronglyMeasurable h₂.1.aestronglyMeasurable,
      pow_two]
    exact mul_le_mul h₁.2 h₂.2 (integral_nonneg fun z => sq_nonneg _) (by positivity)

end
end OrdinaryV89.CodingAveragedWeights
