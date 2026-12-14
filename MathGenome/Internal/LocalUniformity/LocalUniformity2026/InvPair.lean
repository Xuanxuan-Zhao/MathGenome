import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvPair
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvPairModel
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvPairObservable
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Algebra.MvPolynomial.Funext
import Batteries.Tactic.OpenPrivate

open scoped BigOperators

namespace LocalUniformity.InvPair

open InvPairSpec InvSizeSpec

noncomputable section

universe u v

private theorem q_pos (A : ℝ) (C : ℕ) : 0 < Q A C := Real.exp_pos _

private theorem q_square_le (A : ℝ) (C : ℕ) (hA : 2 ≤ A) :
    Q A C ^ 2 ≤ Q A (C + 1) := by
  unfold Q power
  rw [pow_two (Real.exp (A ^ C)), ← Real.exp_add, Real.exp_le_exp, pow_succ]
  have hn : 0 ≤ A ^ C := pow_nonneg (by linarith) _
  nlinarith

theorem commonChoices : commonChoicesStatement := by
  classical
  intro r C
  refine ⟨C + 1, ?_⟩
  intro A n hA hn H t f ht hH
  have hnum : 0 < (n : ℝ) ^ r := pow_pos (Nat.cast_pos.mpr hn) _
  have hcard : 0 < (H.card : ℝ) :=
    (div_pos hnum (q_pos A C)).trans_le hH
  have hnonempty : H.Nonempty := Finset.card_pos.mp (by exact_mod_cast hcard)
  obtain ⟨x, _⟩ := hnonempty
  have huniv : (Finset.univ : Finset (Fin t)).Nonempty := ⟨f x, Finset.mem_univ _⟩
  let b := (n : ℝ) ^ r / Q A (C + 1)
  have hmul : (t : ℝ) * b ≤ (H.card : ℝ) := calc
    (t : ℝ) * b ≤ Q A C * b := mul_le_mul_of_nonneg_right ht (by
      exact (div_pos hnum (q_pos A (C + 1))).le)
    _ ≤ (n : ℝ) ^ r / Q A C := by
      dsimp [b]
      rw [← mul_div_assoc]
      apply (div_le_div_iff₀ (q_pos A (C + 1)) (q_pos A C)).2
      calc
        (Q A C * (n : ℝ) ^ r) * Q A C = (n : ℝ) ^ r * Q A C ^ 2 := by ring
        _ ≤ (n : ℝ) ^ r * Q A (C + 1) :=
          mul_le_mul_of_nonneg_left (q_square_le A C hA) hnum.le
    _ ≤ _ := hH
  have hp : (Finset.univ : Finset (Fin t)).card • b ≤ (H.card : ℝ) := by
    simpa [nsmul_eq_mul] using hmul
  obtain ⟨a, _, ha⟩ :=
    Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
      (M := ℝ) (f := f) (fun _ _ => Finset.mem_univ _) huniv hp
  exact ⟨a, ha⟩

private theorem mem_cube {r n : ℕ} {a x : Point r} :
    x ∈ cube a n ↔ ∀ i, a i + 1 ≤ x i ∧ x i ≤ a i + n := by
  simp [cube, box, Fintype.mem_piFinset]

private theorem mem_overlap {r n : ℕ} {h x : Point r} :
    x ∈ overlap n h ↔ x ∈ cube 0 n ∧ x + h ∈ cube 0 n := by
  simp only [overlap, box, Fintype.mem_piFinset, Finset.mem_Icc, mem_cube,
    Pi.zero_apply, zero_add, Pi.add_apply, max_le_iff, le_min_iff]
  constructor
  · intro hx
    exact ⟨fun i => ⟨(hx i).1.1, (hx i).2.1⟩,
      fun i => ⟨by have := (hx i).1.2; omega, by have := (hx i).2.2; omega⟩⟩
  · rintro ⟨hx, hy⟩ i
    exact ⟨⟨(hx i).1, by have := (hy i).1; omega⟩,
      ⟨(hx i).2, by have := (hy i).2; omega⟩⟩

private theorem sub_mem_shifts {r n : ℕ} {x y : Point r}
    (hx : x ∈ cube 0 n) (hy : y ∈ cube 0 n) : x - y ∈ shifts r n := by
  simp only [shifts, box, Fintype.mem_piFinset, Finset.mem_Icc, Pi.sub_apply]
  intro i
  have hxi := mem_cube.mp hx i
  have hyi := mem_cube.mp hy i
  simp only [Pi.zero_apply, zero_add] at hxi hyi
  omega

private theorem card_cube {r n : ℕ} (a : Point r) : (cube a n).card = n ^ r := by
  unfold cube box
  rw [Fintype.card_piFinset]
  have h (i : Fin r) : (Finset.Icc (a i + 1) (a i + (n : ℤ))).card = n := by
    rw [Int.card_Icc]
    omega
  simp [h]

private theorem card_shifts (r n : ℕ) : (shifts r n).card = (2 * n + 1) ^ r := by
  unfold shifts box
  rw [Fintype.card_piFinset]
  have h : (Finset.Icc (-(n : ℤ)) (n : ℤ)).card = 2 * n + 1 := by
    rw [Int.card_Icc]
    omega
  simp [h]

/-- The exact finite autocorrelation identity on integer cubes. -/
theorem sum_correlations {r n : ℕ} (f : Point r → ℂ) :
    (∑ h ∈ shifts r n, ∑ x ∈ overlap n h, correlation f h x) =
      (∑ x ∈ cube 0 n, f x) * star (∑ x ∈ cube 0 n, f x) := by
  classical
  have hs := Finset.sum_sigma' (shifts r n) (overlap n) (fun h x => correlation f h x)
  rw [hs]
  change _ = _ * (starRingEnd ℂ) (∑ x ∈ cube 0 n, f x)
  rw [map_sum, Finset.sum_mul_sum, ← Finset.sum_product']
  apply Finset.sum_nbij'
    (fun p : (h : Point r) × Point r => (p.2 + p.1, p.2))
    (fun p : Point r × Point r => ⟨p.1 - p.2, p.2⟩)
  · rintro ⟨h, x⟩ hp
    obtain ⟨hx, hy⟩ := mem_overlap.mp (Finset.mem_sigma.mp hp).2
    exact Finset.mem_product.mpr ⟨hy, hx⟩
  · rintro ⟨y, x⟩ hp
    obtain ⟨hy, hx⟩ := Finset.mem_product.mp hp
    exact Finset.mem_sigma.mpr
      ⟨sub_mem_shifts hy hx, mem_overlap.mpr ⟨hx, by simpa using hy⟩⟩
  · rintro ⟨h, x⟩ _
    simp
  · rintro ⟨y, x⟩ _
    simp
  · rintro ⟨h, x⟩ _
    rfl

/-- Popular shifts, with explicit losses before the restriction to cubes. -/
theorem popularOverlaps {r n : ℕ} (hn : 0 < n) (q : ℝ) (hq : 0 < q)
    (f : Point r → ℂ) (hf : ∀ x ∈ cube 0 n, ‖f x‖ ≤ q)
    (hm : q⁻¹ ≤ ‖mean (cube 0 n) f‖) :
    ∃ H : Finset (Point r), H ⊆ shifts r n ∧
      (n : ℝ) ^ r / (2 * (3 : ℝ) ^ r * q ^ 4) ≤ (H.card : ℝ) ∧
      ∀ h ∈ H,
        (n : ℝ) ^ r / (2 * (3 : ℝ) ^ r * q ^ 2) ≤
          ‖∑ x ∈ overlap n h, correlation f h x‖ ∧
        (2 * (3 : ℝ) ^ r * q ^ 2)⁻¹ ≤ ‖mean (overlap n h) (correlation f h)‖ := by
  classical
  let m := (n : ℝ) ^ r
  let b := 2 * (3 : ℝ) ^ r * q ^ 2
  let c (h : Point r) := ‖∑ x ∈ overlap n h, correlation f h x‖
  let H := (shifts r n).filter (fun h => m / b ≤ c h)
  have hmp : 0 < m := pow_pos (Nat.cast_pos.mpr hn) _
  have hbp : 0 < b := by dsimp [b]; positivity
  have hcub : ((cube (r := r) 0 n).card : ℝ) = m := by rw [card_cube, Nat.cast_pow]
  have hsub (h : Point r) : overlap n h ⊆ cube 0 n :=
    fun _ hx => (mem_overlap.mp hx).1
  have hcard (h : Point r) : ((overlap n h).card : ℝ) ≤ m := by
    rw [← hcub]
    exact_mod_cast Finset.card_le_card (hsub h)
  have hcp (h : Point r) : c h ≤ ((overlap n h).card : ℝ) * q ^ 2 := by
    unfold c
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _x ∈ overlap n h, q ^ 2 := by
        apply Finset.sum_le_sum
        intro x hx
        obtain ⟨hx₁, hx₂⟩ := mem_overlap.mp hx
        rw [correlation, Complex.norm_mul, show ‖star (f x)‖ = ‖f x‖ from Complex.norm_conj _,
          pow_two]
        exact mul_le_mul (hf _ hx₂) (hf _ hx₁) (norm_nonneg _) hq.le
      _ = _ := by simp
  have hsc : ((shifts r n).card : ℝ) ≤ (3 : ℝ) ^ r * m := by
    rw [card_shifts, Nat.cast_pow, ← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    push_cast
    linarith
  have hnormmean (S : Finset (Point r)) (g : Point r → ℂ) :
      ‖mean S g‖ = ‖∑ x ∈ S, g x‖ / (S.card : ℝ) := by rw [mean, norm_div]; simp
  have hsum : m / q ≤ ‖∑ x ∈ cube 0 n, f x‖ := by
    rw [hnormmean, hcub] at hm
    have hh := (le_div_iff₀ hmp).mp hm
    simpa [div_eq_mul_inv, mul_comm] using hh
  have htotal : (m / q) ^ 2 ≤ ∑ h ∈ shifts r n, c h := calc
    (m / q) ^ 2 ≤ ‖∑ x ∈ cube 0 n, f x‖ ^ 2 :=
      pow_le_pow_left₀ (div_nonneg hmp.le hq.le) hsum _
    _ = ‖∑ h ∈ shifts r n, ∑ x ∈ overlap n h, correlation f h x‖ := by
      rw [sum_correlations, Complex.norm_mul, pow_two]
      congr 1
      exact (Complex.norm_conj _).symm
    _ ≤ _ := norm_sum_le _ _
  have hbad :
      (∑ h ∈ (shifts r n).filter (fun h => ¬ m / b ≤ c h), c h) ≤ (m / q) ^ 2 / 2 := calc
    _ ≤ ∑ _h ∈ (shifts r n).filter (fun h => ¬ m / b ≤ c h), m / b := by
      exact Finset.sum_le_sum (fun h hh => (lt_of_not_ge (Finset.mem_filter.mp hh).2).le)
    _ ≤ ((shifts r n).card : ℝ) * (m / b) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _)
        (div_nonneg hmp.le hbp.le)
    _ ≤ ((3 : ℝ) ^ r * m) * (m / b) :=
      mul_le_mul_of_nonneg_right hsc (div_nonneg hmp.le hbp.le)
    _ = _ := by
      dsimp [b]
      have h3 : (3 : ℝ) ^ r ≠ 0 := by positivity
      field_simp
  have hgood : (∑ h ∈ H, c h) ≤ (H.card : ℝ) * (m * q ^ 2) := calc
    _ ≤ ∑ _h ∈ H, m * q ^ 2 := Finset.sum_le_sum fun h _ =>
      (hcp h).trans (mul_le_mul_of_nonneg_right (hcard h) (sq_nonneg _))
    _ = _ := by simp
  rw [← Finset.sum_filter_add_sum_filter_not (s := shifts r n)
    (p := fun h => m / b ≤ c h)] at htotal
  change _ ≤ (∑ h ∈ H, c h) + _ at htotal
  have hh : (m / q) ^ 2 / 2 ≤ (H.card : ℝ) * (m * q ^ 2) := by linarith
  refine ⟨H, Finset.filter_subset _ _, ?_, ?_⟩
  · have hh' : (m / q) ^ 2 / 2 / (m * q ^ 2) ≤ (H.card : ℝ) :=
      (div_le_iff₀ (by positivity)).mpr hh
    have he : (m / q) ^ 2 / 2 / (m * q ^ 2) = m / (2 * q ^ 4) := by
      field_simp
    rw [he] at hh'
    refine le_trans ?_ hh'
    apply div_le_div_of_nonneg_left hmp.le (by positivity)
    have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ r := one_le_pow₀ (by norm_num)
    nlinarith [mul_nonneg (sub_nonneg.mpr h3) (show 0 ≤ q ^ 4 by positivity)]
  · intro h hhmem
    have he := (Finset.mem_filter.mp hhmem).2
    refine ⟨he, ?_⟩
    have hp : 0 < ((overlap n h).card : ℝ) := by
      by_contra! ht
      have hz : ((overlap n h).card : ℝ) = 0 := le_antisymm ht (by positivity)
      have hch := hcp h
      rw [hz, zero_mul] at hch
      exact (not_lt_of_ge hch) ((div_pos hmp hbp).trans_le he)
    rw [hnormmean]
    apply (le_div_iff₀ hp).mpr
    rw [inv_mul_eq_div]
    exact (div_le_div_of_nonneg_right (hcard h) hbp.le).trans he

private theorem mem_box {r : ℕ} {l u x : Point r} :
    x ∈ box l u ↔ ∀ i, l i ≤ x i ∧ x i ≤ u i := by
  simp [box, Fintype.mem_piFinset]

private theorem card_box {r : ℕ} (l u : Point r) :
    (box l u).card = ∏ i, (u i + 1 - l i).toNat := by
  rw [box, Fintype.card_piFinset]
  apply Finset.prod_congr rfl
  intro i _
  rw [Int.card_Icc]

private theorem prod_gap {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (ε : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i ≤ b i)
    (hb : ∀ i, b i ≤ 1) (he : ∀ i, b i - a i ≤ ε) :
    (∏ i ∈ s, b i) - (∏ i ∈ s, a i) ≤ (s.card : ℝ) * ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi,
      Nat.cast_add, Nat.cast_one]
    have h₁ : (∏ j ∈ s, b j) ≤ 1 :=
      Finset.prod_le_one₀ (fun j _ => (ha j).trans (hab j)) fun j _ => hb j
    have h₂ : 0 ≤ (∏ j ∈ s, b j) - (∏ j ∈ s, a j) :=
      sub_nonneg.mpr (Finset.prod_le_prod₀ (fun j _ => ha j) fun j _ => hab j)
    calc
      _ = (b i - a i) * (∏ j ∈ s, b j) +
          a i * ((∏ j ∈ s, b j) - (∏ j ∈ s, a j)) := by ring
      _ ≤ ε + (s.card : ℝ) * ε := add_le_add
        ((mul_le_of_le_one_right (sub_nonneg.mpr (hab i)) h₁).trans (he i))
        ((mul_le_of_le_one_left h₂ ((hab i).trans (hb i))).trans ih)
      _ = _ := by ring

private theorem card_trim {r : ℕ} (l u : Point r) (n m : ℕ) (hn : 0 < n)
    (hm : 0 < m) (hl : ∀ i, l i ≤ u i + 1)
    (hu : ∀ i, u i + 1 - l i ≤ n) :
    let blocks : Point r := fun i => (u i + 1 - l i) / (m : ℤ)
    let V := box l (fun i => l i + m * blocks i - 1)
    ((box l u).card : ℝ) - (V.card : ℝ) ≤
       (r : ℝ) * ((m : ℝ) / n) * (n : ℝ) ^ r := by
  intro blocks V
  let a : Fin r → ℝ := fun i => ((m : ℤ) * blocks i : ℤ) / (n : ℝ)
  let b : Fin r → ℝ := fun i => (u i + 1 - l i : ℤ) / (n : ℝ)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdiv (i : Fin r) : 0 ≤ blocks i ∧ 0 ≤ u i + 1 - l i - m * blocks i ∧
      u i + 1 - l i - m * blocks i < m := by
    have hm' : (0 : ℤ) < m := by exact_mod_cast hm
    have hn₁ : 0 ≤ u i + 1 - l i := by have := hl i; omega
    have hle := Int.ediv_mul_le (u i + 1 - l i) (ne_of_gt hm')
    have hlt := (Int.ediv_lt_iff_lt_mul hm').mp
      (show (u i + 1 - l i) / (m : ℤ) < (u i + 1 - l i) / (m : ℤ) + 1 by omega)
    exact ⟨Int.ediv_nonneg hn₁ hm'.le, by dsimp [blocks]; linarith,
      by dsimp [blocks]; linarith⟩
  have ha (i : Fin r) : 0 ≤ a i :=
    div_nonneg (by exact_mod_cast mul_nonneg (Int.natCast_nonneg m) (hdiv i).1) hn'.le
  have hab (i : Fin r) : a i ≤ b i := by
    apply div_le_div_of_nonneg_right _ hn'.le
    exact_mod_cast sub_nonneg.mp (hdiv i).2.1
  have hb (i : Fin r) : b i ≤ 1 := by
    apply (div_le_iff₀ hn').mpr
    rw [one_mul]
    exact_mod_cast hu i
  have he (i : Fin r) : b i - a i ≤ (m : ℝ) / n := by
    dsimp [a, b]
    rw [← sub_div]
    apply div_le_div_of_nonneg_right _ hn'.le
    exact_mod_cast (hdiv i).2.2.le
  have h := prod_gap Finset.univ a b ((m : ℝ) / n) ha hab hb he
  have hA : (∏ i, a i) = (V.card : ℝ) / (n : ℝ) ^ r := by
    dsimp [a]
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    dsimp [V]
    rw [card_box, Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro i _
    have heq : l i + m * blocks i - 1 + 1 - l i = (m : ℤ) * blocks i := by omega
    rw [heq]
    exact_mod_cast (Int.toNat_of_nonneg (mul_nonneg (Int.natCast_nonneg m) (hdiv i).1)).symm
  have hB : (∏ i, b i) = ((box l u).card : ℝ) / (n : ℝ) ^ r := by
    dsimp [b]
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [card_box, Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro i _
    exact_mod_cast (Int.toNat_of_nonneg (sub_nonneg.mpr (hl i))).symm
  rw [hA, hB, ← sub_div, Finset.card_univ, Fintype.card_fin] at h
  exact (div_le_iff₀ (pow_pos hn' _)).mp h

/-- Partition the retained part of a rectangular box into cubes of a prescribed
side, discarding fewer than that many positions in each coordinate. -/
theorem cubeInBox {r : ℕ} (l u : Point r) (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (hl : ∀ i, l i ≤ u i + 1) (hu : ∀ i, u i + 1 - l i ≤ n)
    (f : Point r → ℂ) (q δ : ℝ) (hq : 0 ≤ q) (hδ : 0 < δ)
    (hf : ∀ x ∈ box l u, ‖f x‖ ≤ q)
    (hs : δ * (n : ℝ) ^ r ≤ ‖∑ x ∈ box l u, f x‖)
    (hloss : (r : ℝ) * ((m : ℝ) / n) * q ≤ δ / 2) :
    ∃ a : Point r, cube a m ⊆ box l u ∧
      (∀ i, l i - 1 ≤ a i ∧ a i ≤ u i) ∧ δ / 2 ≤ ‖mean (cube a m) f‖ := by
  classical
  let B := box l u
  let blocks : Point r := fun i => (u i + 1 - l i) / (m : ℤ)
  let top : Point r := fun i => l i + m * blocks i - 1
  let V := box l top
  let I := box (fun _ => 0) (fun i => blocks i - 1)
  let a (j : Point r) : Point r := fun i => l i - 1 + m * j i
  let block (x : Point r) : Point r := fun i => (x i - l i) / (m : ℤ)
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have htop (i : Fin r) : top i ≤ u i := by
    have he := Int.ediv_mul_le (u i + 1 - l i) (ne_of_gt hm')
    rw [mul_comm] at he
    dsimp [top, blocks]
    omega
  have hVB : V ⊆ B := fun x hx => mem_box.mpr fun i =>
    ⟨(mem_box.mp hx i).1, (mem_box.mp hx i).2.trans (htop i)⟩
  have hblock (x : Point r) (hx : x ∈ V) : block x ∈ I :=
    mem_box.mpr fun i => by
      obtain ⟨hlo, hhi⟩ := mem_box.mp hx i
      exact ⟨Int.ediv_nonneg (sub_nonneg.mpr hlo) hm'.le, by
        have hlt : x i - l i < blocks i * m := by dsimp [top] at hhi; linarith
        have hle := (Int.ediv_lt_iff_lt_mul hm').mpr hlt
        dsimp [block]
        omega⟩
  have hfiber (j : Point r) (hj : j ∈ I) :
      V.filter (fun x => block x = j) = cube (a j) m := by
    ext x
    rw [Finset.mem_filter, mem_box, mem_cube]
    constructor
    · rintro ⟨_, he⟩ i
      have hji : (x i - l i) / (m : ℤ) = j i := congrFun he i
      have h₁ := (Int.le_ediv_iff_mul_le hm').mp hji.ge
      have h₂ := (Int.ediv_lt_iff_lt_mul hm').mp (show (x i - l i) / (m : ℤ) < j i + 1 by omega)
      dsimp [a]
      constructor <;> linarith
    · intro hx
      have hobs (i : Fin r) := mem_box.mp hj i
      constructor
      · intro i
        obtain ⟨hlo, hhi⟩ := hx i
        dsimp [a] at hlo hhi
        exact ⟨by nlinarith [(hobs i).1, mul_nonneg hm'.le (hobs i).1],
          by
            dsimp [top]
            have hh : j i + 1 ≤ blocks i := by have := (hobs i).2; omega
            nlinarith [mul_le_mul_of_nonneg_left hh hm'.le]⟩
      · funext i
        dsimp [block]
        obtain ⟨hlo, hhi⟩ := hx i
        dsimp [a] at hlo hhi
        apply le_antisymm
        · have hh : x i - l i < (j i + 1) * m := by linarith
          have := (Int.ediv_lt_iff_lt_mul hm').mpr hh
          omega
        · exact (Int.le_ediv_iff_mul_le hm').mpr (by linarith)
  have hsum : (∑ j ∈ I, ∑ x ∈ cube (a j) m, f x) = ∑ x ∈ V, f x := by
    calc
      _ = ∑ j ∈ I, ∑ x ∈ V.filter (fun x => block x = j), f x :=
        Finset.sum_congr rfl fun j hj => by rw [hfiber j hj]
      _ = _ := Finset.sum_fiberwise_of_maps_to hblock f
  have hcard : (∑ j ∈ I, (cube (a j) m).card) = V.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := block) hblock]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hfiber j hj]
  have hbnd : ‖∑ x ∈ B \ V, f x‖ ≤ (δ / 2) * (n : ℝ) ^ r := calc
    _ ≤ ∑ x ∈ B \ V, ‖f x‖ := norm_sum_le _ _
    _ ≤ ∑ _x ∈ B \ V, q := Finset.sum_le_sum fun x hx => hf x (Finset.mem_sdiff.mp hx).1
    _ = ((B.card : ℝ) - (V.card : ℝ)) * q := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset hVB,
        Nat.cast_sub (Finset.card_le_card hVB)]
    _ ≤ _ := by
      have ht := mul_le_mul_of_nonneg_right (card_trim l u n m hn hm hl hu) hq
      change ((B.card : ℝ) - (V.card : ℝ)) * q ≤ _ at ht
      calc
        _ ≤ _ := ht
        _ = ((r : ℝ) * ((m : ℝ) / n) * q) * (n : ℝ) ^ r := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hloss (by positivity)
  have hret : (δ / 2) * (n : ℝ) ^ r ≤ ‖∑ x ∈ V, f x‖ := by
    rw [← Finset.sum_sdiff hVB] at hs
    have htri := norm_add_le (∑ x ∈ B \ V, f x) (∑ x ∈ V, f x)
    linarith
  suffices ∃ j ∈ I, δ / 2 ≤ ‖mean (cube (a j) m) f‖ by
    obtain ⟨j, hj, hmean⟩ := this
    refine ⟨a j, ?_, ?_, hmean⟩
    · rw [← hfiber j hj]
      exact (Finset.filter_subset _ _).trans hVB
    · intro i
      obtain ⟨hlo, hhi⟩ := mem_box.mp hj i
      have hm₀ : (0 : ℤ) ≤ m := hm'.le
      have hhi' : j i ≤ blocks i := by omega
      have he₁ := mul_nonneg hm₀ hlo
      have he₂ := mul_le_mul_of_nonneg_left hhi' hm₀
      have ht := htop i
      dsimp [a, top] at *
      constructor <;> linarith
  by_contra! he
  have hvpos : 0 < (δ / 2) * (n : ℝ) ^ r :=
    mul_pos (by linarith) (pow_pos (Nat.cast_pos.mpr hn) _)
  have hI : I.Nonempty := by
    by_contra! hI
    rw [hI, Finset.sum_empty] at hsum
    rw [← hsum, norm_zero] at hret
    exact hvpos.not_ge hret
  have hstrict : (∑ j ∈ I, ‖∑ x ∈ cube (a j) m, f x‖) <
      ∑ j ∈ I, (δ / 2) * ((cube (a j) m).card : ℝ) := by
    apply Finset.sum_lt_sum_of_nonempty hI
    intro j hj
    have hp : 0 < ((cube (a j) m).card : ℝ) := by rw [card_cube, Nat.cast_pow]; positivity
    have hh := he j hj
    rw [mean, norm_div, Complex.norm_natCast] at hh
    exact (div_lt_iff₀ hp).mp hh
  rw [← Finset.mul_sum, ← Nat.cast_sum, hcard] at hstrict
  have hvcard : (V.card : ℝ) ≤ (n : ℝ) ^ r := by
    have hbc : B.card ≤ (cube (r := r) 0 n).card := by
      rw [card_box, card_cube]
      have hnc : (∏ _i : Fin r, n) = n ^ r := by simp
      rw [← hnc]
      exact Finset.prod_le_prod fun i _ => by
        have hi := hu i
        omega
    rw [← Nat.cast_pow, ← card_cube (0 : Point r)]
    exact_mod_cast (Finset.card_le_card hVB).trans hbc
  rw [← hsum] at hret
  exact (not_lt_of_ge hret) ((norm_sum_le _ _).trans_lt
    (hstrict.trans_le (mul_le_mul_of_nonneg_left hvcard (by linarith))))

/-- Fixed powers and multiplicative constants fit in a single enlarged size exponent. -/
private theorem absorb_factor (K : ℝ) (hK : 0 < K) (C p : ℕ) :
    ∃ D : ℕ, ∀ A : ℝ, 2 ≤ A → K * Q A C ^ p ≤ Q A D := by
  obtain ⟨j, _, hj⟩ := exists_nat_pow_near
    (le_max_left 1 ((p : ℝ) + max 0 (Real.log K))) (by norm_num : (1 : ℝ) < 2)
  refine ⟨C + (j + 1), fun A hA => ?_⟩
  have hpos : (1 : ℝ) ≤ A ^ C := one_le_pow₀ (by linarith)
  have hupper : (p : ℝ) + max 0 (Real.log K) ≤ A ^ (j + 1) :=
    ((le_max_right _ _).trans hj.le).trans (pow_le_pow_left₀ (by norm_num) hA _)
  unfold Q
  rw [← Real.exp_log hK, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  change Real.log K + (p : ℝ) * A ^ C ≤ A ^ (C + (j + 1))
  rw [pow_add]
  have h₁ := mul_le_mul_of_nonneg_left hupper (show 0 ≤ A ^ C from zero_le_one.trans hpos)
  have h₂ := mul_le_mul_of_nonneg_right hpos (le_max_left 0 (Real.log K))
  have h₃ := le_max_right 0 (Real.log K)
  nlinarith

theorem selection : selectionStatement := by
  classical
  intro r C
  let K := 8 * ((r : ℝ) + 1) * (3 : ℝ) ^ r
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨D, hD⟩ := absorb_factor (2 * K) (by positivity) C 4
  refine ⟨D, D + 1, ?_⟩
  intro A n hA hn f hf hmean
  let q := Q A C
  have hq : 0 < q := q_pos A C
  have hq₁ : 1 ≤ q := Real.one_le_exp (pow_nonneg (by linarith) _)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn.1
  have hN : Q A D < (n : ℝ) := by
    apply (Real.lt_log_iff_exp_lt hn').mp
    exact (pow_lt_pow_right₀ (by linarith : (1 : ℝ) < A) (Nat.lt_succ_self D)).trans_le hn.2
  have hKq : 2 * (K * q ^ 4) ≤ Q A D := by simpa [mul_assoc] using hD A hA
  have hKqp : 0 < K * q ^ 4 := by positivity
  have hscale : (2 : ℝ) ≤ (n : ℝ) / (K * q ^ 4) := (le_div_iff₀ hKqp).2
    (hKq.trans hN.le)
  let m := ⌊(n : ℝ) / (K * q ^ 4)⌋₊
  have hmfloor : (m : ℝ) ≤ (n : ℝ) / (K * q ^ 4) := Nat.floor_le (by positivity)
  have hmlo : (n : ℝ) / (2 * (K * q ^ 4)) ≤ (m : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((n : ℝ) / (K * q ^ 4))
    change (n : ℝ) / (K * q ^ 4) < (m : ℝ) + 1 at hlt
    have he : (n : ℝ) / (2 * (K * q ^ 4)) = ((n : ℝ) / (K * q ^ 4)) / 2 := by ring
    rw [he]
    linarith
  have hm : 0 < m := by
    exact_mod_cast (div_pos hn' (by positivity : 0 < 2 * (K * q ^ 4))).trans_le hmlo
  have hδp : 0 < (2 * (3 : ℝ) ^ r * q ^ 2)⁻¹ := by positivity
  have hKδ : 2 * (2 * (3 : ℝ) ^ r * q ^ 2) ≤ 2 * (K * q ^ 4) := by
    have hr : 0 ≤ (r : ℝ) := by positivity
    have hq24 : q ^ 2 ≤ q ^ 4 := pow_le_pow_right₀ hq₁ (by norm_num)
    have h3 : 0 ≤ (3 : ℝ) ^ r := by positivity
    have hfirst : 2 * (3 : ℝ) ^ r * q ^ 2 ≤ 2 * (3 : ℝ) ^ r * q ^ 4 :=
      mul_le_mul_of_nonneg_left hq24 (by positivity)
    have hsecond : 2 * (3 : ℝ) ^ r * q ^ 4 ≤ K * q ^ 4 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      dsimp [K]
      nlinarith
    linarith [hfirst.trans hsecond]
  have hcardloss : 2 * (3 : ℝ) ^ r * q ^ 4 ≤ 2 * (K * q ^ 4) := by
    have hr : 0 ≤ (r : ℝ) := by positivity
    have h3 : 0 ≤ (3 : ℝ) ^ r := by positivity
    have hh : 2 * (3 : ℝ) ^ r ≤ 2 * K := by dsimp [K]; nlinarith
    exact mul_le_mul_of_nonneg_right hh (show 0 ≤ q ^ 4 by positivity) |>.trans_eq (by ring)
  obtain ⟨H, hH, hcount, hcorr⟩ := popularOverlaps hn.1 q hq f hf
    (by simpa [LargeMean, precision, q, one_div] using hmean)
  refine ⟨H, m, hH, ?_, hm, ?_, ?_⟩
  · exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (hcardloss.trans hKq)).trans hcount
  · exact (div_le_div_of_nonneg_left hn'.le (by positivity) hKq).trans hmlo
  · intro h hh
    obtain ⟨hsum, hmean'⟩ := hcorr h hh
    have hprec : precision A D ≤ (2 * (3 : ℝ) ^ r * q ^ 2)⁻¹ / 2 := by
      rw [precision, inv_eq_one_div, div_div, mul_comm (2 * (3 : ℝ) ^ r * q ^ 2) 2]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (hKδ.trans hKq)
    refine ⟨(hprec.trans (half_le_self hδp.le)).trans hmean', ?_⟩
    let l : Point r := fun i => max 1 (1 - h i)
    let u : Point r := fun i => min (n : ℤ) (n - h i)
    have hsum' : (2 * (3 : ℝ) ^ r * q ^ 2)⁻¹ * (n : ℝ) ^ r ≤
        ‖∑ x ∈ box l u, correlation f h x‖ := by
      change _ ≤ ‖∑ x ∈ overlap n h, correlation f h x‖
      simpa [div_eq_mul_inv, mul_comm] using hsum
    have hne : (box l u).Nonempty := by
      by_contra! hempty
      rw [hempty, Finset.sum_empty, norm_zero] at hsum'
      exact (not_le_of_gt (mul_pos hδp (pow_pos hn' r))) hsum'
    obtain ⟨x, hx⟩ := hne
    have hL (i : Fin r) : l i ≤ u i + 1 := by
      obtain ⟨hx₁, hx₂⟩ := mem_box.mp hx i
      omega
    have hU (i : Fin r) : u i + 1 - l i ≤ n := by
      dsimp [l,u]
      omega
    have hfun (x : Point r) (hx : x ∈ box l u) : ‖correlation f h x‖ ≤ q ^ 2 := by
      obtain ⟨hx₁, hx₂⟩ := mem_overlap.mp hx
      rw [correlation, Complex.norm_mul, show ‖star (f x)‖ = ‖f x‖ from Complex.norm_conj _,
        pow_two]
      exact mul_le_mul (hf _ hx₂) (hf _ hx₁) (norm_nonneg _) hq.le
    have hloss : (r : ℝ) * ((m : ℝ) / n) * q ^ 2 ≤
        (2 * (3 : ℝ) ^ r * q ^ 2)⁻¹ / 2 := by
      have hm' : (m : ℝ) / (n : ℝ) ≤ 1 / (K * q ^ 4) := by
        apply (div_le_iff₀ hn').2
        simpa only [div_mul_eq_mul_div, one_mul] using hmfloor
      calc
        _ ≤ (r : ℝ) * (1 / (K * q ^ 4)) * q ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm' (by positivity)) (sq_nonneg _)
        _ ≤ _ := by
          have h3 : 0 < (3 : ℝ) ^ r := by positivity
          have hr : 0 ≤ (r : ℝ) := by positivity
          have hfac : (4 * (3 : ℝ) ^ r * (r : ℝ)) * q ^ 4 ≤ K * q ^ 4 := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            dsimp [K]
            nlinarith
          rw [inv_eq_one_div, div_div]
          have hh : (r : ℝ) * (1 / (K * q ^ 4)) * q ^ 2 =
              ((r : ℝ) * q ^ 2) / (K * q ^ 4) := by ring
          rw [hh]
          apply (div_le_div_iff₀ hKqp (by positivity)).mpr
          calc
            _ = (4 * (3 : ℝ) ^ r * (r : ℝ)) * q ^ 4 := by ring
            _ ≤ _ := by simpa using hfac
    obtain ⟨a, ha, hab, htest⟩ := cubeInBox l u n m hn.1 hm hL hU _ _ _ (sq_nonneg _)
      hδp hfun hsum' hloss
    refine ⟨a, ha, ?_, hprec.trans htest⟩
    intro i
    obtain ⟨hlo, hhi⟩ := hab i
    dsimp [l, u] at hlo hhi
    omega

/-- The controlled relative square and central quotient with their descended tests. -/
theorem geometry : geometryStatement.{u,v} :=
  InvPairObservable.observable.{u,v}


/-- A retained cube bounds every side length of the overlap from below. -/
theorem overlap_side_ge_cube {r n m : ℕ} {h b : Point r} (hm : 0 < m)
    (hsub : cube b m ⊆ overlap n h) (i : Fin r) :
    (m : ℤ) ≤ min (n : ℤ) (n - h i) - max 1 (1 - h i) + 1 := by
  have hfirst : (fun j => b j + 1) ∈ cube b m := mem_cube.mpr fun j => by
    have hm' : (0 : ℤ) < m := by exact_mod_cast hm
    omega
  have hlast : (fun j => b j + (m : ℤ)) ∈ cube b m := mem_cube.mpr fun j => by
    have hm' : (0 : ℤ) < m := by exact_mod_cast hm
    omega
  have hlo := (mem_box.mp (hsub hfirst) i).1
  have hhi := (mem_box.mp (hsub hlast) i).2
  change max 1 (1 - h i) ≤ b i + 1 at hlo
  change b i + (m : ℤ) ≤ min (n : ℤ) (n - h i) at hhi
  omega

/-- Passing to a cube based at zero amounts to translating the sample. -/
theorem mean_cube_translate {r m : ℕ} (b : Point r) (f : Point r → ℂ) :
    mean (cube b m) f = mean (cube 0 m) (fun x => f (x + b)) := by
  classical
  unfold mean
  rw [card_cube, card_cube]
  congr 1
  symm
  apply Finset.sum_bij (fun x _ => x + b)
  · intro x hx
    apply mem_cube.mpr
    intro i
    obtain ⟨hlo, hhi⟩ := mem_cube.mp hx i
    simp only [Pi.zero_apply, zero_add] at hlo hhi
    change b i + 1 ≤ x i + b i ∧ x i + b i ≤ b i + (m : ℤ)
    omega
  · intro x _ y _ he
    exact add_right_cancel he
  · intro y hy
    refine ⟨y - b, mem_cube.mpr (fun i => ?_), sub_add_cancel y b⟩
    obtain ⟨hlo, hhi⟩ := mem_cube.mp hy i
    simp only [Pi.sub_apply, Pi.zero_apply, zero_add]
    omega
  · intros
    rfl

open InvPolySpec in
/-- The descended test has exactly the original correlation mean on each
finite set of sample points. -/
theorem mean_pair_eq_correlation {N P R : NilpotentLieGroup.{u,v}} {k r : ℕ}
    {M : FilteredNilmanifold N k} {X : FilteredNilmanifold P k}
    {Y : FilteredNilmanifold R k} {U : Subgroup (N.G × N.G)}
    (p : AdaptedPolynomial M.toFilteredLieGroup r) (F : M.Quotient → ℂ)
    (h : Point r) (a γ : N.G) (hγ : γ ∈ M.lattice)
    (f : P.G ≃* U) (q : P.G →* R.G)
    (g : AdaptedPolynomial X.toFilteredLieGroup r) (Fh : Y.Quotient → ℂ)
    (hg : ∀ x, (f (g.eval x)).val = pairTrajectory p h a γ x)
    (hFh : ∀ z, Fh (QuotientGroup.mk (q z)) =
      F (QuotientGroup.mk (a * (f z).val.1)) * star (F (QuotientGroup.mk (f z).val.2)))
    (S : Finset (Point r)) :
    mean S (fun x => Fh (QuotientGroup.mk (q (g.eval (realPoint x))))) =
      mean S (correlation (fun y => F (QuotientGroup.mk (p.eval (realPoint y)))) h) := by
  congr 1
  funext x
  rw [hFh, hg]
  exact InvPairObservable.pairTrajectory_test p F h x a γ hγ

section Translation

open InvPolySpec

open private binomialWeight binomialWeight_eq_zero from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvPairModel

private theorem coefficients_ext {r k : ℕ} (c d : MultiIndex r k → ℝ)
    (h : ∀ x : Fin r → ℝ, (∑ j, monomial j.val x * c j) = ∑ j, monomial j.val x * d j) :
    c = d := by
  classical
  let toExponent (a : MultiIndex r k) : Fin r →₀ ℕ := Finsupp.equivFunOnFinite.symm a.val
  have he : Function.Injective toExponent :=
    fun _ _ h => Subtype.ext (Finsupp.equivFunOnFinite.symm.injective h)
  let p (c : MultiIndex r k → ℝ) : MvPolynomial (Fin r) ℝ :=
    ∑ j, MvPolynomial.monomial (toExponent j) (c j)
  have hp : p c = p d := by
    apply MvPolynomial.funext
    intro x
    simp only [p, map_sum, MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simpa [toExponent, monomial, mul_comm] using h x
  funext j
  have hc (c : MultiIndex r k → ℝ) : (p c).coeff (toExponent j) = c j := by
    simp [p, MvPolynomial.coeff_monomial, he.eq_iff]
  simpa only [hc] using congrArg (fun p : MvPolynomial (Fin r) ℝ => p.coeff (toExponent j)) hp

theorem translated_inverse {r k d : ℕ} (b : Point r) (c : MultiIndex r k → Fin d → ℝ) :
    translatedCoefficients (-b) (translatedCoefficients b c) = c := by
  funext j i
  let coeff (a : MultiIndex r k) := translatedCoefficients (-b) (translatedCoefficients b c) a i
  have h : ∀ x : Fin r → ℝ, (∑ a, monomial a.val x * coeff a) =
      ∑ a, monomial a.val x * c a i := by
    intro x
    have h₁ := InvPairModel.translated_eval (-b) (translatedCoefficients b c) x
    have h₂ := InvPairModel.translated_eval b c (x + realPoint (-b))
    have hx : (x + realPoint (-b)) + realPoint b = x := by
      ext l
      simp [realPoint]
    rw [hx] at h₂
    simpa [coeff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      congrFun (h₁.trans h₂) i
  exact congrFun (coefficients_ext coeff (fun a => c a i) h) j

private theorem degree_sub {r : ℕ} {a j : Fin r → ℕ} (h : ∀ i, j i ≤ a i) :
    (∑ i, (a i - j i)) = totalDegree a - totalDegree j := by
  rw [totalDegree, totalDegree, Finset.sum_tsub_distrib Finset.univ (fun i _ => h i)]

private theorem binomialWeight_bound {r k n : ℕ} (b : Point r)
    (hb : ∀ i, |(b i : ℝ)| ≤ n) (a j : MultiIndex r k)
    (h : ∀ i, j.val i ≤ a.val i) :
    |binomialWeight b a.val j.val| ≤
      ((2 : ℝ) ^ k) ^ r * (n : ℝ) ^ (totalDegree a.val - totalDegree j.val) := by
  rw [binomialWeight, Finset.abs_prod]
  calc
    _ ≤ ∏ i : Fin r, (2 : ℝ) ^ k * (n : ℝ) ^ (a.val i - j.val i) := by
      refine Finset.prod_le_prod₀ (fun i _ => abs_nonneg (((a.val i).choose (j.val i) : ℝ) * (b i : ℝ) ^ (a.val i - j.val i))) ?_
      intro i _
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
      apply mul_le_mul _ (pow_le_pow_left₀ (abs_nonneg _) (hb i) _) (by positivity) (by positivity)
      have ha : a.val i ≤ k := (Finset.single_le_sum (f := a.val)
        (fun l _ => Nat.zero_le (a.val l)) (Finset.mem_univ i)).trans a.prop
      exact (Nat.cast_le.mpr (Nat.choose_le_two_pow _ _)).trans
        (by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) ha)
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finset.prod_pow_eq_pow_sum Finset.univ (fun i => a.val i - j.val i) (n : ℝ), degree_sub h]

private theorem binomialWeight_integral {r : ℕ} (b : Point r) (a j : Fin r → ℕ) :
    ∃ w : ℤ, binomialWeight b a j = (w : ℝ) := by
  refine ⟨∏ i, ((a i).choose (j i) : ℤ) * b i ^ (a i - j i), ?_⟩
  push_cast
  rfl

private theorem translate_small {r k d D E : ℕ} {A : ℝ} {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) (hsize : (n : ℝ) / Q A D ≤ m)
    (hQ : 1 ≤ Q A D) (b : Point r) (hb : ∀ i, |(b i : ℝ)| ≤ n)
    (c : MultiIndex r k → Fin d → ℝ)
    (hc : ∀ a, 0 < totalDegree a.val → Rj A D m (totalDegree a.val) (c a))
    (hE : (1 + (Fintype.card (MultiIndex r k) : ℝ) * ((2 : ℝ) ^ k) ^ r) *
      Q A D ^ (Fintype.card (MultiIndex r k) + k + 1) ≤ Q A E) :
    ∀ j, 0 < totalDegree j.val → Rj A E n (totalDegree j.val) (translatedCoefficients b c j) := by
  classical
  intro j hj
  let S := (Finset.univ : Finset (MultiIndex r k)).filter (fun a => ∀ i, j.val i ≤ a.val i)
  let w (a : MultiIndex r k) := binomialWeight b a.val j.val
  have hdeg {a : MultiIndex r k} (ha : a ∈ S) : totalDegree j.val ≤ totalDegree a.val :=
    Finset.sum_le_sum (fun i _ => (Finset.mem_filter.mp ha).2 i)
  have hc' (a : {a // a ∈ S}) := (hc a (hj.trans_le (hdeg a.property))).2.2
  choose q v e hqp hq hv using hc'
  choose u hu using (fun a : {a // a ∈ S} => binomialWeight_integral b a.val.val j.val)
  let P : ℕ := ∏ a, q a
  let R (a : {a // a ∈ S}) : ℕ := ∏ l ∈ Finset.univ.erase a, q l
  have hP (a : {a // a ∈ S}) : q a * R a = P :=
    Finset.mul_prod_erase _ _ (Finset.mem_univ _)
  have hPpos : 0 < P := Finset.prod_pos (fun a _ => hqp a)
  have hScard : Fintype.card {a // a ∈ S} ≤ Fintype.card (MultiIndex r k) :=
    Fintype.card_le_of_injective _ Subtype.val_injective
  have hPbound : (P : ℝ) ≤ Q A D ^ Fintype.card (MultiIndex r k) := by
    simp only [P, Nat.cast_prod]
    calc
      _ ≤ ∏ _ : {a // a ∈ S}, Q A D :=
        Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun a _ => hq a)
      _ ≤ _ := by simpa using pow_le_pow_right₀ hQ hScard
  have hQpos : 0 < Q A D := q_pos A D
  have hQpow (l : ℕ) (hl : l ≤ Fintype.card (MultiIndex r k) + k + 1) :
      Q A D ^ l ≤ Q A D ^ (Fintype.card (MultiIndex r k) + k + 1) :=
    pow_le_pow_right₀ hQ hl
  have hfac : 1 ≤ 1 + (Fintype.card (MultiIndex r k) : ℝ) * ((2 : ℝ) ^ k) ^ r := by linarith [show 0 ≤ (Fintype.card (MultiIndex r k) : ℝ) * ((2 : ℝ) ^ k) ^ r by positivity]
  refine ⟨hn, hj, P, fun i => ∑ a, u a * (R a : ℤ) * v a i,
    fun i => ∑ a, w a.val * e a i, hPpos, hPbound.trans ?_, ?_⟩
  · exact (hQpow _ (by omega)).trans ((le_mul_of_one_le_left (by positivity) hfac).trans hE)
  intro i
  have hsum : translatedCoefficients b c j i = ∑ a : {a // a ∈ S}, w a.val * c a.val i := by
    simp only [translatedCoefficients, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    change (∑ a : MultiIndex r k, w a * c a i) = _
    calc
      _ = ∑ a ∈ S, w a * c a i := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro a _ ha
        rw [show w a = 0 from binomialWeight_eq_zero b _ _ (by simpa [S] using ha), zero_mul]
      _ = _ := Finset.sum_subtype S (fun _ => Iff.rfl) (fun a => w a * c a i)
  constructor
  · rw [hsum]
    push_cast
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [(hv a i).1, mul_add, ← hu a]
    congr 1
    have hcast : (q a : ℝ) * (R a : ℝ) = P := by exact_mod_cast hP a
    have hqa : (q a : ℝ) ≠ 0 := by exact_mod_cast (hqp a).ne'
    have hp : (P : ℝ) ≠ 0 := by exact_mod_cast hPpos.ne'
    field_simp
    rw [← hcast]
    ring
  · have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    have hnmQ : (n : ℝ) ≤ Q A D * m := by
      linarith [(div_le_iff₀ hQpos).mp hsize]
    have hterm (a : {a // a ∈ S}) :
        |w a.val * e a i| ≤ ((2 : ℝ) ^ k) ^ r * Q A D ^ (k + 1) /
          (n : ℝ) ^ totalDegree j.val := by
      let l := totalDegree a.val.val
      let t := totalDegree j.val
      have htl : t ≤ l := hdeg a.property
      have hl : l ≤ k := a.val.prop
      have hpow : (n : ℝ) ^ l ≤ Q A D ^ l * (m : ℝ) ^ l := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ hnR.le hnmQ _
      rw [abs_mul]
      calc
        _ ≤ (((2 : ℝ) ^ k) ^ r * (n : ℝ) ^ (l - t)) * (Q A D / (m : ℝ) ^ l) :=
          mul_le_mul (binomialWeight_bound b hb a.val j (Finset.mem_filter.mp a.property).2)
            (hv a i).2 (abs_nonneg _) (by positivity)
        _ ≤ _ := by
          apply (le_div_iff₀ (pow_pos hnR _)).2
          change _ * (n : ℝ) ^ t ≤ _
          calc
            _ = ((2 : ℝ) ^ k) ^ r * (((n : ℝ) ^ (l - t) * (n : ℝ) ^ t) *
                (Q A D / (m : ℝ) ^ l)) := by ring
            _ = ((2 : ℝ) ^ k) ^ r * ((n : ℝ) ^ l * (Q A D / (m : ℝ) ^ l)) := by
              rw [← pow_add, Nat.sub_add_cancel htl]
            _ ≤ ((2 : ℝ) ^ k) ^ r * (Q A D ^ l * (m : ℝ) ^ l *
                  (Q A D / (m : ℝ) ^ l)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (by positivity)) (by positivity)
            _ = ((2 : ℝ) ^ k) ^ r * Q A D ^ (l + 1) := by
              rw [pow_succ]
              field_simp
            _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hQ (by omega)) (by positivity)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun a _ => hterm a)).trans ?_)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hcardR : (Fintype.card {a // a ∈ S} : ℝ) ≤ Fintype.card (MultiIndex r k) := by
      exact_mod_cast hScard
    have hh : (Fintype.card {a // a ∈ S} : ℝ) * ((2 : ℝ) ^ k) ^ r ≤
        1 + (Fintype.card (MultiIndex r k) : ℝ) * ((2 : ℝ) ^ k) ^ r :=
      (mul_le_mul_of_nonneg_right hcardR (by positivity)).trans (by linarith)
    rw [← mul_assoc]
    exact (mul_le_mul hh (hQpow _ (by omega)) (by positivity) (by positivity)).trans hE

theorem transfer : transferStatement := by
  classical
  intro k r C
  obtain ⟨D₀, hD₀⟩ := RatN.changeCoordinates C
  let D := max C D₀
  obtain ⟨E₀, hE₀⟩ := absorb_factor
    (1 + (Fintype.card (MultiIndex r k) : ℝ) * ((2 : ℝ) ^ k) ^ r)
    (by positivity) D (Fintype.card (MultiIndex r k) + k + 1)
  let E := max C E₀
  refine ⟨E, ?_⟩
  intro A n m d hA hm hmn hsize b W c hb hcoeff j hj
  have hmono {B B' : ℕ} (h : B ≤ B') := InvSize.boundsMonotone A B B' hA h
  have hQ : 1 ≤ Q A D := Real.one_le_exp (pow_nonneg (by linarith) _)
  have hn := hm.trans_le hmn
  obtain ⟨l, T, hT, _⟩ := hcoeff j hj
  let f := RatNSpec.realMap T
  have hl (a : MultiIndex r k) (ha : 0 < totalDegree a.val) :
      Rj A D m (totalDegree a.val) (f (translatedCoefficients b c a)) := by
    obtain ⟨l', T', hT', hsmall⟩ := hcoeff a ha
    have hsmall' := hD₀ A m _ d l' l hA W T' T _ true hT' hT
      ((RatN.smallRj _ _ _ _ _).mpr hsmall)
    obtain ⟨hm, hj, q, a, e, hq, hqb, he⟩ := (RatN.smallRj _ _ _ _ _).mp hsmall'
    have hQ' := (hmono (le_max_right C D₀)).2
    exact ⟨hm, hj, q, a, e, hq, hqb.trans hQ', fun i =>
      ⟨(he i).1, (he i).2.trans (div_le_div_of_nonneg_right hQ' (by positivity))⟩⟩
  have hsize' := (div_le_div_of_nonneg_left (by positivity : 0 ≤ (n : ℝ))
    (q_pos A C) (hmono (le_max_left C D₀)).2).trans hsize
  have he := translate_small hn hm hsize' hQ (-b)
    (by simpa using hb) (fun a => f (translatedCoefficients b c a)) hl
    ((hE₀ A hA).trans (hmono (le_max_right C E₀)).2) j hj
  have hcommute (b : Point r) (c : MultiIndex r k → Fin d → ℝ) :
      translatedCoefficients b (fun a => f (c a)) j =
      f (translatedCoefficients b c j) := by
    simp [translatedCoefficients, map_sum]
  rw [hcommute, translated_inverse b c] at he
  have hCE := hmono (le_max_left C E₀)
  exact ⟨l, T, ⟨hT.1.trans hCE.1, hT.2.1.trans hCE.1,
    fun i t => (hT.2.2.1 i t).trans hCE.2, hT.2.2.2⟩, he⟩

end Translation

/-- Pigeonhole a polynomial-size table of controlled rational data. This can
include coordinates of both a horizontal space and a list of frequencies. -/
theorem commonRationalChoices :
    ∀ r C : ℕ, ∃ D : ℕ, ∀ (A : ℝ) (n : ℕ) (ι : Type) [Fintype ι],
      2 ≤ A → 0 < n → ControlledCount A C (Fintype.card ι) →
      ∀ (H : Finset (Point r))
        (f : Point r → {b : ι → ℚ // ∀ i, (rationalHeight (b i) : ℝ) ≤ Q A C}),
      (n : ℝ) ^ r / Q A C ≤ (H.card : ℝ) →
      ∃ b, (n : ℝ) ^ r / Q A D ≤ ((H.filter (fun h => f h = b)).card : ℝ) := by
  classical
  intro r C
  obtain ⟨C₁, hC₁⟩ := RatN.count C
  let C' := max C C₁
  obtain ⟨D, hD⟩ := commonChoices r C'
  refine ⟨D, ?_⟩
  intro A n ι inst hA hn hι H f hH
  obtain ⟨t, ht, ⟨e⟩⟩ := hC₁ A ι hA hι
  have ht' := ht.trans (InvSize.boundsMonotone A _ _ hA (le_max_right C C₁)).2
  have hH' := (div_le_div_of_nonneg_left (by positivity : 0 ≤ (n : ℝ) ^ r)
    (q_pos A C) (InvSize.boundsMonotone A _ _ hA (le_max_left C C₁)).2).trans hH
  obtain ⟨a, ha⟩ := hD A n hA hn H t (fun h => e (f h)) ht' hH'
  let H' := H.filter (fun h => e (f h) = a)
  have hcard : 0 < H'.card := by
    exact_mod_cast (div_pos (pow_pos (Nat.cast_pos.mpr hn) r) (q_pos A D)).trans_le ha
  obtain ⟨h, hh⟩ := Finset.card_pos.mp hcard
  have he : e (f h) = a := (Finset.mem_filter.mp hh).2
  refine ⟨f h, ha.trans ?_⟩
  exact_mod_cast Finset.card_le_card (show H' ⊆ H.filter (fun x => f x = f h) from by
    intro x hx
    obtain ⟨hx, hxe⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hx, e.injective (hxe.trans he.symm)⟩)

end

end LocalUniformity.InvPair
