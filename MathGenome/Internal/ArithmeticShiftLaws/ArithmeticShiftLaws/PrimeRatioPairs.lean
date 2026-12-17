import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PrimeRatioPairs
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ProgressionIntervals
import Mathlib.Analysis.PSeries
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin

open Filter Finset

namespace ArithmeticShiftLaws.PrimeRatioPairs

open ProgressionIntervals

private theorem intervalPrime_mem {q : ℕ} {b : ZMod q} {δ x : ℝ}
    (hy : 0 ≤ (1 + δ) * x) {p : ℕ} (hp : p ∈ intervalPrimes b δ x) :
    x ≤ (p : ℝ) ∧ (p : ℝ) ≤ (1 + δ) * x ∧ p.Prime ∧ (p : ZMod q) = b := by
  obtain ⟨hI, hx, hprime, hb⟩ := mem_filter.mp hp
  exact ⟨hx, (Nat.le_floor_iff hy).mp (mem_Ioc.mp hI).2, hprime, hb⟩

private theorem choose_intervals {ratio η : ℝ} (hratio : 0 < ratio) (hη : 0 < η) :
    ∃ r δ : ℝ, 0 < r ∧ 0 < δ ∧ ratio * (1 + δ) < r ∧
      (1 + δ) * r < ratio + η ∧ (1 + δ < r ∨ (1 + δ) * r < 1) := by
  have ⟨r, hrr, hrη, hrne⟩ : ∃ r : ℝ, ratio < r ∧ r < ratio + η ∧ r ≠ 1 := by
    by_cases h : ratio < 1
    · obtain ⟨r, hr, hlt⟩ := exists_between (lt_min h (lt_add_of_pos_right ratio hη))
      exact ⟨r, hr, hlt.trans_le (min_le_right _ _), (hlt.trans_le (min_le_left _ _)).ne⟩
    · obtain ⟨r, hr, hlt⟩ := exists_between (lt_add_of_pos_right ratio hη)
      exact ⟨r, hr, hlt, ((le_of_not_gt h).trans_lt hr).ne'⟩
  have hr := hratio.trans hrr
  have hsep : 0 < |r - 1| / (r + 1) :=
    div_pos (abs_pos.mpr (sub_ne_zero.mpr hrne)) (by positivity)
  obtain ⟨δ, hδ, hsmall⟩ := exists_between (lt_min
    (div_pos (sub_pos.mpr hrr) hr)
    (lt_min (div_pos (sub_pos.mpr hrη) hr) hsep))
  have hlow := (lt_div_iff₀ hr).mp (hsmall.trans_le (min_le_left _ _))
  have hhigh := (lt_div_iff₀ hr).mp
    (hsmall.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hgap := (lt_div_iff₀ (show 0 < r + 1 by positivity)).mp
    (hsmall.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨r, δ, hr, hδ, ?_, by linarith, ?_⟩
  · nlinarith [mul_pos hδ (sub_pos.mpr hrr)]
  · rcases hrne.lt_or_gt with h | h
    · rw [abs_of_neg (sub_neg.mpr h)] at hgap
      right
      linarith
    · rw [abs_of_pos (sub_pos.mpr h)] at hgap
      left
      nlinarith [mul_pos hδ hr]

/-- Both prime counts have a common positive lower bound proportional to x / log x. -/
private theorem paired_counts {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a)
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ x : ℝ in atTop, 1 < x ∧
      d * (x / Real.log x) ≤ ((intervalPrimes (1 : ZMod q) δ x).card : ℝ) ∧
      d * (x / Real.log x) ≤ ((intervalPrimes a δ (r * x)).card : ℝ) := by
  obtain ⟨c, hc, hcount⟩ := prime_count_lower_bound (q := q) hδ
  let d := min c (c * r / 2)
  have hscale : Tendsto (fun x : ℝ ↦ r * x) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hr).mpr tendsto_id
  refine ⟨d, lt_min hc (by positivity), ?_⟩
  filter_upwards [hcount, hscale.eventually hcount, eventually_gt_atTop (1 : ℝ),
    hscale.eventually (eventually_gt_atTop (1 : ℝ)), eventually_ge_atTop r]
    with x hfirst hsecond hx hy hxr
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hlogx := Real.log_pos hx
  have hlogy : 0 < Real.log (r * x) := Real.log_pos hy
  have hlog : Real.log (r * x) ≤ 2 * Real.log x := by
    rw [Real.log_mul hr.ne' hx0.ne']
    linarith [Real.log_le_log hr hxr]
  refine ⟨hx, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans
      (hfirst _ isUnit_one)
  · calc
      d * (x / Real.log x) ≤ (c * r / 2) * (x / Real.log x) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = (c * (r * x)) / (2 * Real.log x) := by ring
      _ ≤ (c * (r * x)) / Real.log (r * x) :=
        div_le_div_of_nonneg_left (by positivity) hlogy hlog
      _ ≤ _ := by
        rw [mul_div_assoc]
        exact hsecond a ha

private theorem pair_in_intervals {q : ℕ} {a : ZMod q} {d r δ x : ℝ}
    (hx : 1 < x) (hδ : 0 < δ)
    (hp : d * (x / Real.log x) ≤ ((intervalPrimes (1 : ZMod q) δ x).card : ℝ))
    (hl : d * (x / Real.log x) ≤ ((intervalPrimes a δ (r * x)).card : ℝ)) :
    ∃ (n : ℕ) (p l : Fin n ↪ ℕ),
      (∀ i, p i ∈ intervalPrimes (1 : ZMod q) δ x ∧ l i ∈ intervalPrimes a δ (r * x)) ∧
      d / ((1 + δ) * Real.log x) ≤ ∑ i, (p i : ℝ)⁻¹ := by
  let P := intervalPrimes (1 : ZMod q) δ x
  let L := intervalPrimes a δ (r * x)
  let n := min P.card L.card
  obtain ⟨p, hpm⟩ := Function.Embedding.exists_of_card_le_finset
    (α := Fin n) (s := P) (by simpa only [Fintype.card_fin] using (min_le_left P.card L.card : n ≤ P.card))
  obtain ⟨l, hlm⟩ := Function.Embedding.exists_of_card_le_finset
    (α := Fin n) (s := L) (by simpa only [Fintype.card_fin] using (min_le_right P.card L.card : n ≤ L.card))
  have hpn (i : Fin n) := hpm (Set.mem_range_self i)
  have hln (i : Fin n) := hlm (Set.mem_range_self i)
  have hcount : d * (x / Real.log x) ≤ (n : ℝ) := by
    simpa only [n, Nat.cast_min] using le_min hp hl
  have hs : 0 < 1 + δ := by positivity
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hy : 0 < (1 + δ) * x := mul_pos hs hx0
  refine ⟨n, p, l, fun i ↦ ⟨hpn i, hln i⟩, ?_⟩
  calc
    d / ((1 + δ) * Real.log x) =
        (d * (x / Real.log x)) * ((1 + δ) * x)⁻¹ := by
      field_simp
    _ ≤ (n : ℝ) * ((1 + δ) * x)⁻¹ :=
      mul_le_mul_of_nonneg_right hcount (inv_nonneg.mpr hy.le)
    _ = ∑ _i : Fin n, ((1 + δ) * x)⁻¹ := by simp
    _ ≤ _ := sum_le_sum fun i _ ↦ by
      obtain ⟨_, hupper, hprime, _⟩ := intervalPrime_mem hy.le (hpn i)
      exact inv_anti₀ (Nat.cast_pos.mpr hprime.pos) hupper

/-- Prime pairs with an approximate prescribed ratio and arbitrarily large reciprocal mass. -/
theorem exists_prime_ratio_pairs : Spec.ExistsPrimeRatioPairs := by
  classical
  intro q hq a ha ratio η hratio hη B₀
  obtain ⟨r, δ, hr, hδ, hlow, hhigh, hdisjoint⟩ := choose_intervals hratio hη
  obtain ⟨d, hd, hevent⟩ := paired_counts ha hr hδ
  obtain ⟨T, hT⟩ := eventually_atTop.mp hevent
  let lo := min 1 r
  let hi := (1 + δ) * max 1 r
  have hlo : 0 < lo := lt_min zero_lt_one hr
  have hs : 0 < 1 + δ := by positivity
  let A := max 2 (max T (hi / lo + 1))
  have hA : 1 < A := (show (1 : ℝ) < 2 by norm_num).trans_le (le_max_left _ _)
  have hTA : T ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hsep : hi < lo * A := by
    have hlt : hi / lo < A :=
      (lt_add_of_pos_right _ zero_lt_one).trans_le
        ((le_max_right _ _).trans (le_max_right _ _))
    simpa only [mul_comm] using (div_lt_iff₀ hlo).mp hlt
  let x (j : ℕ) := A ^ (j + 1)
  have hx (j : ℕ) : 0 < x j := pow_pos (zero_lt_one.trans hA) _
  have hxT (j : ℕ) : T ≤ x j :=
    hTA.trans (by simpa only [x, pow_one] using
      (pow_le_pow_right₀ hA.le (show 1 ≤ j + 1 by omega)))
  have hgap {j k : ℕ} (hjk : j < k) : hi * x j < lo * x k := by
    calc
      hi * x j < (lo * A) * x j := mul_lt_mul_of_pos_right hsep (hx j)
      _ = lo * A ^ (j + 1 + 1) := by simp only [x, pow_succ', mul_assoc]
      _ ≤ lo * x k := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA.le (by omega)) hlo.le
  have hblocks (j : ℕ) :
      ∃ (n : ℕ) (p l : Fin n ↪ ℕ),
        (∀ i, p i ∈ intervalPrimes (1 : ZMod q) δ (x j) ∧
          l i ∈ intervalPrimes a δ (r * x j)) ∧
        d / ((1 + δ) * Real.log (x j)) ≤ ∑ i, (p i : ℝ)⁻¹ := by
    obtain ⟨hx1, hp, hl⟩ := hT (x j) (hxT j)
    exact pair_in_intervals hx1 hδ hp hl
  choose n p l hmem hmass using hblocks
  have hp (j : ℕ) (i : Fin (n j)) :=
    intervalPrime_mem (mul_nonneg hs.le (hx j).le) (hmem j i).1
  have hl (j : ℕ) (i : Fin (n j)) :=
    intervalPrime_mem (mul_nonneg hs.le (mul_nonneg hr.le (hx j).le)) (hmem j i).2
  have hpBounds (j : ℕ) (i : Fin (n j)) :
      (p j i : ℝ) ∈ Set.Icc (lo * x j) (hi * x j) := by
    refine ⟨?_, ?_⟩
    · exact (show lo * x j ≤ x j by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (min_le_left (1 : ℝ) r) (hx j).le).trans (hp j i).1
    · exact (hp j i).2.1.trans
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hs.le (le_max_left _ _)) (hx j).le)
  have hlBounds (j : ℕ) (i : Fin (n j)) :
      (l j i : ℝ) ∈ Set.Icc (lo * x j) (hi * x j) := by
    refine ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) (hx j).le).trans (hl j i).1, ?_⟩
    rw [show hi * x j = (1 + δ) * (max 1 r * x j) by simp [hi, mul_assoc]]
    exact (hl j i).2.1.trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_right _ _) (hx j).le) hs.le)
  have sameBlock {j k : ℕ} {v : ℝ} (hj : v ∈ Set.Icc (lo * x j) (hi * x j))
      (hk : v ∈ Set.Icc (lo * x k) (hi * x k)) : j = k :=
    le_antisymm (le_of_not_gt fun h ↦ (hgap h).not_ge (hj.1.trans hk.2))
      (le_of_not_gt fun h ↦ (hgap h).not_ge (hk.1.trans hj.2))
  have withinBlock (j : ℕ) (i i' : Fin (n j)) : p j i ≠ l j i' := by
    intro heq
    have heq' : (p j i : ℝ) = (l j i' : ℝ) := by exact_mod_cast heq
    rcases hdisjoint with h | h
    · exact ((hp j i).2.1.trans_lt (mul_lt_mul_of_pos_right h (hx j))).not_ge
        ((hl j i').1.trans heq'.ge)
    · have hlt := mul_lt_mul_of_pos_right h (hx j)
      rw [mul_assoc, one_mul] at hlt
      exact ((hl j i').2.1.trans_lt hlt).not_ge ((hp j i).1.trans heq'.le)
  have ratioBound (j : ℕ) (i : Fin (n j)) :
      |(l j i : ℝ) / (p j i : ℝ) - ratio| < η := by
    have hp0 : 0 < (p j i : ℝ) := (hx j).trans_le (hp j i).1
    have hlo' : ratio < (l j i : ℝ) / (p j i : ℝ) := (lt_div_iff₀ hp0).mpr (calc
      ratio * (p j i : ℝ) ≤ ratio * ((1 + δ) * x j) :=
        mul_le_mul_of_nonneg_left (hp j i).2.1 hratio.le
      _ < r * x j := by
        rw [← mul_assoc]
        exact mul_lt_mul_of_pos_right hlow (hx j)
      _ ≤ (l j i : ℝ) := (hl j i).1)
    have hhi' : (l j i : ℝ) / (p j i : ℝ) < ratio + η := (div_lt_iff₀ hp0).mpr (calc
      (l j i : ℝ) ≤ (1 + δ) * (r * x j) := (hl j i).2.1
      _ < (ratio + η) * x j := by
        rw [← mul_assoc]
        exact mul_lt_mul_of_pos_right hhigh (hx j)
      _ ≤ (ratio + η) * (p j i : ℝ) := mul_le_mul_of_nonneg_left (hp j i).1 (by positivity))
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  let c := d / ((1 + δ) * Real.log A)
  have hc : 0 < c := div_pos hd (mul_pos hs (Real.log_pos hA))
  have hm (j : ℕ) : c * (1 / ((j : ℝ) + 1)) ≤ ∑ i, (p j i : ℝ)⁻¹ := by
    convert hmass j using 1
    dsimp only [x, c]
    rw [Real.log_pow, Nat.cast_add, Nat.cast_one]
    field_simp [hs.ne', (Real.log_pos hA).ne', (show (j : ℝ) + 1 ≠ 0 by positivity)]
  have hdiverges := (tendsto_const_mul_atTop_of_pos hc).mpr
    Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨N, hN⟩ := (hdiverges.eventually_ge_atTop B₀).exists
  let I := Σ j : Fin N, Fin (n j)
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let P (i : I) := p i.1 i.2
  let L (i : I) := l i.1 i.2
  have hinj (f : ∀ j, Fin (n j) ↪ ℕ)
      (hf : ∀ j i, (f j i : ℝ) ∈ Set.Icc (lo * x j) (hi * x j)) :
      Function.Injective (fun i : I ↦ f i.1 i.2) := by
    rintro ⟨j, i⟩ ⟨k, i'⟩ heq
    change f j i = f k i' at heq
    have heq' : (f j i : ℝ) = (f k i' : ℝ) := by exact_mod_cast heq
    have hkb := hf k i'
    rw [← heq'] at hkb
    have hjk : j = k := Fin.ext (sameBlock (hf j i) hkb)
    subst k
    obtain rfl := (f j).injective heq
    rfl
  refine ⟨_, P ∘ e, L ∘ e, (hinj p hpBounds).comp e.injective,
    (hinj l hlBounds).comp e.injective, ?_, ?_, ?_⟩
  · intro i i'
    change P (e i) ≠ L (e i')
    generalize e i = u
    generalize e i' = v
    obtain ⟨j, ij⟩ := u
    obtain ⟨k, ik⟩ := v
    intro heq
    change p j ij = l k ik at heq
    have heq' : (p j ij : ℝ) = (l k ik : ℝ) := by exact_mod_cast heq
    have hkb := hlBounds k ik
    rw [← heq'] at hkb
    have hjk : j = k := Fin.ext (sameBlock (hpBounds j ij) hkb)
    subst k
    exact withinBlock j ij ik heq
  · intro i
    exact ⟨(hp (e i).1 (e i).2).2.2.1, (hl (e i).1 (e i).2).2.2.1,
      (hp (e i).1 (e i).2).2.2.2, (hl (e i).1 (e i).2).2.2.2, ratioBound (e i).1 (e i).2⟩
  · change B₀ ≤ ∑ i, (P (e i) : ℝ)⁻¹
    calc
      B₀ ≤ c * ∑ j ∈ range N, (1 / ((j : ℝ) + 1)) := hN
      _ = ∑ j : Fin N, c * (1 / ((j : ℝ) + 1)) := by
        rw [Finset.mul_sum]
        exact (Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ c * (1 / ((j : ℝ) + 1))) N).symm
      _ ≤ ∑ j : Fin N, ∑ i : Fin (n j), (p j i : ℝ)⁻¹ := sum_le_sum fun j _ ↦ hm j
      _ = ∑ i : I, (P i : ℝ)⁻¹ := (Fintype.sum_sigma (fun i : I ↦ (P i : ℝ)⁻¹)).symm
      _ = _ := (Equiv.sum_comp e (fun i : I ↦ (P i : ℝ)⁻¹)).symm

end ArithmeticShiftLaws.PrimeRatioPairs
