import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ColourBlock
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.AffineSignCount
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Algebra.Order.Floor.Semiring

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace ArithmeticShiftLaws.ColourBlock

open Specs

private theorem card_le_length {l : ℕ} {P : Finset ℕ} (hP : InBlock l P) :
    P.card ≤ l := by
  have hsub : P ⊆ Finset.Ico l (2 * l) :=
    fun p hp => Finset.mem_Ico.mpr ⟨(hP p hp).2.1, (hP p hp).2.2⟩
  have h := Finset.card_le_card hsub
  rw [Nat.card_Ico] at h
  omega

private theorem integral_colour {P : Finset ℕ} {k : ℕ} (p : P) (i : Fin k) (w : ℝ) :
    ∫ colour : P → Fin k, w * (if colour p = i then 1 else 0) ∂colourLaw P k =
      w * (1 / (k : ℝ)) := by
  classical
  have : NeZero k := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
  let ν := uniformOn (Set.univ : Set (Fin k))
  have hmeas : Measurable (fun colour : P → Fin k => colour p) := measurable_pi_apply p
  have hmap : (colourLaw P k).map (fun colour => colour p) = ν := by
    exact (measurePreserving_eval (μ := fun _ : P => ν) p).map_eq
  have hint := integral_map (μ := colourLaw P k) hmeas.aemeasurable
    (f := fun j : Fin k => w * (if j = i then (1 : ℝ) else 0))
    (Measurable.aestronglyMeasurable (Measurable.of_discrete))
  rw [hmap] at hint
  rw [← hint]
  have heq : (fun j : Fin k => w * (if j = i then (1 : ℝ) else 0)) =
      Set.indicator {i} (fun _ => w) := by
    funext j
    by_cases h : j = i <;> simp [h]
  rw [heq, integral_indicator_const w (measurableSet_singleton i)]
  simp [Measure.real, ν, uniformOn_univ, smul_eq_mul, mul_comm]

theorem discrepancyTail : DiscrepancyTail := by
  classical
  refine ⟨1 / 2, by norm_num, ?_⟩
  intro l k P hl hk hP i f hf z hz
  have : NeZero k := ⟨by omega⟩
  let μ := colourLaw P k
  have : IsProbabilityMeasure μ := by
    dsimp [μ, colourLaw]
    infer_instance
  let X (p : P) (colour : P → Fin k) : ℝ :=
    (f p / (p.val : ℝ)) * (if colour p = i then 1 else 0)
  let Y (p : P) (colour : P → Fin k) : ℝ := X p colour - ∫ q, X p q ∂μ
  have hlr : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hX (p : P) (colour : P → Fin k) : X p colour ∈ Set.Icc 0 (2 / (l : ℝ)) := by
    have hp : (l : ℝ) ≤ p.val := by exact_mod_cast (hP p.val p.property).2.1
    have hp0 := hlr.trans_le hp
    have hweight : f p / (p.val : ℝ) ≤ 2 / (l : ℝ) :=
      (div_le_div_of_nonneg_right (hf p).2 hp0.le).trans
        (div_le_div_of_nonneg_left (by norm_num) hlr hp)
    by_cases h : colour p = i
    · simpa [X, h] using And.intro (div_nonneg (hf p).1 hp0.le) hweight
    · simpa [X, h] using (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hlr.le)
  let c : ℝ≥0 := (‖(2 / (l : ℝ)) - 0‖₊ / 2) ^ 2
  have hc : (c : ℝ) = (1 / (l : ℝ)) ^ 2 := by
    dsimp [c]
    rw [sub_zero, abs_of_nonneg (div_nonneg (by norm_num) hlr.le)]
    congr 1
    field_simp
  have hsub (p : P) : HasSubgaussianMGF (Y p) c μ :=
    hasSubgaussianMGF_of_mem_Icc
      (Measurable.of_discrete.aemeasurable : AEMeasurable (X p) μ)
      (ae_of_all _ (hX p))
  have hindep : iIndepFun Y μ := by
    exact iIndepFun_pi (X := fun p (j : Fin k) =>
      (f p / (p.val : ℝ)) * (if j = i then 1 else 0) - ∫ q, X p q ∂μ)
      (fun _ => Measurable.of_discrete.aemeasurable)
  have heq : (fun colour => ∑ p : P, Y p colour) = fun colour => discrepancy colour i f := by
    funext colour
    simp only [Y, Finset.sum_sub_distrib, discrepancy]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [mul_comm (1 / (k : ℝ))]
    exact integral_colour p i _
  let S : ℝ≥0 := ∑ _ : P, c
  have hsum : HasSubgaussianMGF (fun colour => discrepancy colour i f) S μ := by
    rw [← heq]
    exact HasSubgaussianMGF.sum_of_iIndepFun hindep (fun p _ => hsub p)
  have hS : (S : ℝ) ≤ 1 / (l : ℝ) := by
    have hcard : (P.card : ℝ) ≤ l := by exact_mod_cast card_le_length hP
    simp only [S, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe]
    push_cast
    rw [hc]
    calc
      _ ≤ (l : ℝ) * (1 / (l : ℝ)) ^ 2 := by gcongr
      _ = _ := by field_simp
  by_cases hzero : S = 0
  · have hsum0 : HasSubgaussianMGF (fun colour => discrepancy colour i f) 0 μ :=
      hzero ▸ hsum
    have haem := hsum0.ae_eq_zero_of_hasSubgaussianMGF_zero
    have hnull : μ {colour | z ≤ |discrepancy colour i f|} = 0 := by
      have hn : ∀ᵐ colour ∂μ, ¬ z ≤ |discrepancy colour i f| := by
        filter_upwards [haem] with colour hh
        simpa [hh] using hz
      simpa only [not_not] using ae_iff.mp hn
    change μ.real _ ≤ _
    rw [Measure.real, hnull, ENNReal.toReal_zero]
    positivity
  have hpos : (0 : ℝ) < S := by exact_mod_cast (pos_of_ne_zero hzero)
  have hexp : Real.exp (-z ^ 2 / (2 * (S : ℝ))) ≤
      Real.exp (-(1 / 2) * (l : ℝ) * z ^ 2) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_mul, neg_mul, neg_le_neg_iff]
    apply (le_div_iff₀ (by positivity)).2
    calc
      1 / 2 * (l : ℝ) * z ^ 2 * (2 * (S : ℝ)) ≤
          1 / 2 * (l : ℝ) * z ^ 2 * (2 * (1 / (l : ℝ))) := by gcongr
      _ = _ := by field_simp
  let A := {colour : P → Fin k | z ≤ discrepancy colour i f}
  let B := {colour : P → Fin k | z ≤ -discrepancy colour i f}
  have hab : {colour : P → Fin k | z ≤ |discrepancy colour i f|} = A ∪ B := by
    ext colour
    simp [A, B, abs_eq_max_neg, le_max_iff]
  change μ.real _ ≤ _
  rw [hab]
  calc
    _ ≤ μ.real A + μ.real B := measureReal_union_le A B
    _ ≤ _ := by
      have hA := (hsum.measure_ge_le hz.le).trans hexp
      have hB := (hsum.neg.measure_ge_le hz.le).trans hexp
      change μ.real A ≤ _ at hA
      change μ.real B ≤ _ at hB
      linarith

theorem gridCovers : GridCovers := by
  intro l hl v hv
  have hlr : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  obtain ⟨hv₁, hv₂⟩ := abs_le.mp hv
  let x : ℝ := (v + l) * (l : ℝ) ^ 2
  have hx : 0 ≤ x := mul_nonneg (by linarith) (sq_nonneg _)
  have hmax : x ≤ ((2 * l ^ 3 : ℕ) : ℝ) := by
    push_cast
    dsimp [x]
    calc
      _ ≤ (2 * (l : ℝ)) * (l : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ = _ := by ring
  let j : Fin (2 * l ^ 3 + 1) := ⟨⌊x⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le hmax)⟩
  have hfloor := Nat.floor_le hx
  have hnext := Nat.lt_floor_add_one x
  have hsq : 0 < (l : ℝ) ^ 2 := by positivity
  have h₁ : (⌊x⌋₊ : ℝ) / (l : ℝ) ^ 2 ≤ v + l := (div_le_iff₀ hsq).2 hfloor
  have h₂ : v + l - (⌊x⌋₊ : ℝ) / (l : ℝ) ^ 2 ≤ 1 / (l : ℝ) ^ 2 := by
    rw [le_div_iff₀ hsq, sub_mul, div_mul_cancel₀ _ hsq.ne']
    change x - _ ≤ _
    linarith
  refine ⟨j, abs_le.mpr ⟨?_, ?_⟩, ?_⟩
  · dsimp [gridPoint, j]
    linarith [show 0 ≤ (⌊x⌋₊ : ℝ) / (l : ℝ) ^ 2 by positivity]
  · dsimp [gridPoint, j]
    linarith
  · rw [abs_of_nonneg]
    · dsimp [gridPoint, j]
      linarith
    · dsimp [gridPoint, j]
      linarith

private theorem exists_good_colour {J : Type} [Fintype J] {P : Finset ℕ} {k : ℕ}
    (hk : 0 < k) (i : J → Fin k) (f : J → P → ℝ) (B r : ℝ)
    (htail : ∀ j, (colourLaw P k).real {q | B ≤ |discrepancy q (i j) (f j)|} ≤ r)
    (hr : (Fintype.card J : ℝ) * r < 1) :
    ∃ q : P → Fin k, ∀ j, |discrepancy q (i j) (f j)| ≤ B := by
  classical
  have : NeZero k := ⟨hk.ne'⟩
  let μ := colourLaw P k
  have : IsProbabilityMeasure μ := by
    dsimp [μ, colourLaw]
    infer_instance
  let bad (j : J) := {q : P → Fin k | B ≤ |discrepancy q (i j) (f j)|}
  have hbad : μ.real (⋃ j, bad j) ≤ (Fintype.card J : ℝ) * r := by
    calc
      _ ≤ ∑ j, μ.real (bad j) := measureReal_iUnion_fintype_le bad
      _ ≤ ∑ _ : J, r := Finset.sum_le_sum fun j _ => htail j
      _ = _ := by simp
  have hproper : (⋃ j, bad j) ≠ Set.univ := by
    intro h
    rw [h] at hbad
    simp [Measure.real] at hbad
    exact (not_lt_of_ge hbad) hr
  obtain ⟨q, hq⟩ := Set.nonempty_compl.mpr hproper
  refine ⟨q, fun j => le_of_lt (lt_of_not_ge ?_)⟩
  exact fun h => hq (Set.mem_iUnion.mpr ⟨j, h⟩)

-- The polynomial number of tests is absorbed into the exponential tail.
private theorem tail_budget {l A m n : ℕ} (hl : 2 ≤ l) (hn : n ≤ A * l ^ m)
    {c : ℝ} (hc : 0 < c) :
    let q := m + (A + 2)
    let C := Real.sqrt ((q : ℝ) / c)
    let B := C * Real.sqrt (Real.log (2 * (l : ℝ)) / (l : ℝ))
    0 < C ∧ 0 < B ∧
      (n : ℝ) * (2 * Real.exp (-c * (l : ℝ) * B ^ 2)) < 1 := by
  intro q C B
  have hlr : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hx : (1 : ℝ) < 2 * (l : ℝ) := by exact_mod_cast (show 1 < 2 * l by omega)
  have hlog := Real.log_pos hx
  have hqr : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by dsimp [q]; omega)
  have hC : 0 < C := Real.sqrt_pos.2 (div_pos hqr hc)
  have hB : 0 < B := mul_pos hC (Real.sqrt_pos.2 (div_pos hlog hlr))
  have hcancel : -c * (l : ℝ) * B ^ 2 = -((q : ℝ) * Real.log (2 * (l : ℝ))) := by
    dsimp only [B, C]
    rw [mul_pow, Real.sq_sqrt (div_pos hqr hc).le, Real.sq_sqrt (div_pos hlog hlr).le]
    field_simp
  refine ⟨hC, hB, ?_⟩
  rw [hcancel, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by positivity)]
  have hstrict : 2 * n < (2 * l) ^ q := by
    have hA : 2 * A < (2 * l) ^ (A + 2) := by
      calc
        2 * A < 2 ^ (A + 2) := by
          rw [pow_add]
          have h := Nat.lt_two_pow_self (n := A)
          omega
        _ ≤ _ := Nat.pow_le_pow_left (by omega) _
    have hlm : 0 < l ^ m := pow_pos (by omega) _
    calc
      2 * n ≤ 2 * A * l ^ m := by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 2 hn
      _ < (2 * l) ^ (A + 2) * l ^ m := Nat.mul_lt_mul_of_pos_right hA hlm
      _ ≤ (2 * l) ^ (A + 2) * (2 * l) ^ m :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = _ := by rw [← pow_add, Nat.add_comm (A + 2) m]
  have hstrict' : (2 : ℝ) * (n : ℝ) < (2 * (l : ℝ)) ^ q := by exact_mod_cast hstrict
  rw [← mul_assoc, mul_comm (n : ℝ) 2, ← div_eq_mul_inv]
  exact (div_lt_one (by positivity)).2 hstrict'

open ArithmeticShiftLaws.AffineSignCount in
theorem balancedBlock : BalancedBlock := by
  classical
  intro d k hk
  obtain ⟨c, hc, htail⟩ := discrepancyTail
  obtain ⟨K, hK⟩ := primeThresholds d
  let m := d + 3
  let A := k * (K + 6)
  let q := m + (A + 2)
  let C := Real.sqrt ((q : ℝ) / c)
  refine ⟨C, Real.sqrt_pos.2 (div_pos ?_ hc), ?_⟩
  · exact_mod_cast (show 0 < q by dsimp [q, m]; omega)
  intro l P hl hP a
  let T := traces (fun t : (Fin d → ℝ) × ℝ × ℝ => 0 ≤ t.2.2)
    (fun t p => positiveSign
      (|∑ j : Fin d, t.1 j * a p j - t.2.1 * Real.log (p.val : ℝ)| - t.2.2))
  let L := Fin (2 * l + 1)
  let G := Fin (2 * l ^ 3 + 1)
  let J := Fin k × (L ⊕ (T ⊕ G))
  let weight : L ⊕ (T ⊕ G) → P → ℝ :=
    Sum.elim (fun j => initialWeight (j.val : ℝ))
      (Sum.elim (fun t p => if t.val p then 1 else 0)
        (fun j => cosineWeight (gridPoint l j)))
  have hweight (j : L ⊕ (T ⊕ G)) (p : P) : 0 ≤ weight j p ∧ weight j p ≤ 2 := by
    rcases j with j | t | j
    · dsimp [weight, initialWeight]
      split <;> norm_num
    · dsimp [weight]
      split <;> norm_num
    · dsimp [weight, cosineWeight]
      constructor
      · exact sub_nonneg.mpr (Real.cos_le_one _)
      · linarith [Real.neg_one_le_cos ((gridPoint l j) * Real.log (p.val : ℝ))]
  have hlp : 1 ≤ l := by omega
  have hlen : 2 * l + 1 ≤ 3 * l ^ m := by
    have h : l ≤ l ^ m := by
      simpa using Nat.pow_le_pow_right hlp (show 1 ≤ m by dsimp [m]; omega)
    omega
  have hgrid : 2 * l ^ 3 + 1 ≤ 3 * l ^ m := by
    have h : l ^ 3 ≤ l ^ m := Nat.pow_le_pow_right hlp (by dsimp [m]; omega)
    have : 0 < l ^ 3 := pow_pos (by omega) _
    omega
  have htrace : T.card ≤ K * l ^ m :=
    (hK l P hl hP a).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hlp (by dsimp [m]; omega)))
  have hcount : Fintype.card J ≤ A * l ^ m := by
    simp only [J, Fintype.card_prod, Fintype.card_sum, Fintype.card_coe, L, G, Fintype.card_fin]
    rw [show A * l ^ m = k * ((K + 6) * l ^ m) by simp [A, Nat.mul_assoc], Nat.add_mul]
    exact Nat.mul_le_mul_left _ (by omega)
  let B := C * Real.sqrt (Real.log (2 * (l : ℝ)) / (l : ℝ))
  let r := 2 * Real.exp (-c * (l : ℝ) * B ^ 2)
  obtain ⟨_, hB, hr⟩ := tail_budget hl hcount hc
  obtain ⟨colour, hcolour⟩ := exists_good_colour hk (J := J) Prod.fst
    (fun j => weight j.2) B r
    (fun j => htail l k P hl hk hP j.1 (weight j.2) (hweight j.2) B hB) hr
  refine ⟨colour, ?_, ?_, ?_⟩
  · intro i x hx
    let j : L := ⟨min ⌊x⌋₊ (2 * l), by omega⟩
    have hw : weight (Sum.inl j) = initialWeight x := by
      funext p
      have hp : p.val ≤ 2 * l := (hP p.val p.property).2.2.le
      have he : (p.val : ℝ) ≤ (j.val : ℝ) ↔ (p.val : ℝ) ≤ x := by
        rw [Nat.cast_le]
        change p.val ≤ min ⌊x⌋₊ (2 * l) ↔ _
        rw [le_min_iff, Nat.le_floor_iff (by linarith : 0 ≤ x)]
        simp [hp]
      simp [weight, initialWeight, he]
    simpa only [hw] using hcolour (i, Sum.inl j)
  · intro i u c' s hs
    let b (p : P) := positiveSign
      (|∑ j : Fin d, u j * a p j - c' * Real.log (p.val : ℝ)| - s)
    have hb : b ∈ T := by
      change b ∈ traces _ _
      simp only [traces, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(u, c', s), hs, rfl⟩
    let j : T := ⟨b, hb⟩
    have hw : weight (Sum.inr (Sum.inl j)) = thresholdWeight a u c' s := by
      funext p
      simp [weight, j, b, positiveSign, thresholdWeight, sub_pos]
    simpa only [hw] using hcolour (i, Sum.inr (Sum.inl j))
  · intro i j
    exact hcolour (i, Sum.inr (Sum.inr j))

end ArithmeticShiftLaws.ColourBlock
