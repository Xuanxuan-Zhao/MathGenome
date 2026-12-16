import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Prediction.MovingSigns
import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.ValuationCost
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Data.Nat.GCD.BigOperators

open Filter Finset
open scoped BigOperators Topology

namespace ShiftLimits.MovingSigns

noncomputable section

/-- Choose a single block beyond any threshold, with overshoot at most one new term. -/
theorem exists_block (K : ℕ) (x : ℝ) (hx : 0 < x) :
    ∃ B : Finset ℕ, (∀ p ∈ B, p.Prime ∧ K < p) ∧
      x ≤ reciprocalMass B ∧ reciprocalMass B ≤ x + 1 / (K + 1 : ℝ) := by
  classical
  let f (p : ℕ) : ℝ := if p.Prime ∧ K < p then 1 / (p : ℝ) else 0
  have hnon (p : ℕ) : 0 ≤ f p := by unfold f; split <;> positivity
  have htail : ¬ Summable f := by
    intro hf
    let g (p : ℕ) : ℝ := if p.Prime ∧ p ≤ K then 1 / (p : ℝ) else 0
    have hg : Summable g := summable_of_ne_finset_zero (s := range (K + 1)) (by
      intro p hp
      have hn : ¬ p ≤ K := by simp only [mem_range] at hp; omega
      simp [g, hn])
    apply not_summable_one_div_on_primes
    apply (hf.add hg).congr
    intro p
    by_cases hp : p.Prime <;> by_cases hk : p ≤ K <;>
      simp [f, g, hp, hk, show K < p ↔ ¬ p ≤ K by omega]
  have hcross : ∃ L, x ≤ ∑ p ∈ range L, f p := by
    by_contra! h
    exact htail (summable_of_sum_range_le hnon fun L ↦ (h L).le)
  let L := Nat.find hcross
  have hL : x ≤ ∑ p ∈ range L, f p := Nat.find_spec hcross
  have hLpos : 0 < L := by
    by_contra! h
    have : L = 0 := by omega
    simp [this] at hL
    linarith
  have hprev : ∑ p ∈ range (L - 1), f p < x :=
    lt_of_not_ge (Nat.find_min hcross (by omega))
  refine ⟨(range L).filter (fun p ↦ p.Prime ∧ K < p),
    fun p hp ↦ (mem_filter.mp hp).2, ?_, ?_⟩
  all_goals simp only [reciprocalMass, sum_filter]
  · exact hL
  · have hterm : f (L - 1) ≤ 1 / (K + 1 : ℝ) := by
      unfold f
      split
      · rename_i hp
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast (show K + 1 ≤ L - 1 by omega)
      · positivity
    rw [show L = (L - 1) + 1 by omega, sum_range_succ]
    simpa only [Nat.add_sub_cancel] using add_le_add hprev.le hterm

private theorem reciprocal_succ_limit :
    Tendsto (fun j : ℕ ↦ 1 / ((j : ℝ) + 1)) atTop (𝓝 0) := by
  simpa only [one_div, Function.comp_apply, Function.comp_def] using
    (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop))

theorem existsBlocks : Spec.existsBlocks := by
  intro c hc hc' A
  let x := -Real.log c / 2
  have hx : 0 < x := by
    dsimp [x]
    linarith [Real.log_neg hc hc']
  choose B hB hlow hupp using fun j : ℕ ↦ exists_block (max (A j) (2 * j)) x hx
  refine ⟨B, hB, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using tendsto_const_nhds.add reciprocal_succ_limit) hlow ?_⟩
  intro j
  apply (hupp j).trans
  simp only [← one_div]
  change x + 1 / (_ + 1 : ℝ) ≤ x + 1 / ((j : ℝ) + 1)
  apply add_le_add_right (one_div_le_one_div_of_le (by positivity) _)
  exact_mod_cast (show j + 1 ≤ max (A j) (2 * j) + 1 by omega)

theorem squareMassLimit : Spec.squareMassLimit := by
  intro A c B hB
  have hh : Tendsto (fun j ↦ reciprocalMass (B j) * (1 / ((j : ℝ) + 1))) atTop
      (𝓝 0) := by simpa using hB.2.mul reciprocal_succ_limit
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
  · intro j
    exact sum_nonneg fun _ _ ↦ by positivity
  · intro j
    change squareMass (B j) ≤ reciprocalMass (B j) * (1 / ((j : ℝ) + 1))
    rw [squareMass, reciprocalMass, sum_mul]
    apply sum_le_sum
    intro p hp
    have hp' := (hB.1 j p hp).2
    have hle : (j : ℝ) + 1 ≤ p := by exact_mod_cast (show j + 1 ≤ p by omega)
    rw [pow_two, ← one_div_mul_one_div]
    exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hle)
      (by positivity)

private theorem norm_prod_sub_le {ι 𝕜 : Type*} [NormedField 𝕜] (S : Finset ι)
    (a b : ι → 𝕜) (ha : ∀ i ∈ S, ‖a i‖ ≤ 1) (hb : ∀ i ∈ S, ‖b i‖ ≤ 1) :
    ‖(∏ i ∈ S, a i) - ∏ i ∈ S, b i‖ ≤ ∑ i ∈ S, ‖a i - b i‖ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hp ih =>
    rw [prod_insert hp, prod_insert hp, sum_insert hp]
    let x := ∏ i ∈ S, a i
    let y := ∏ i ∈ S, b i
    change ‖a p * x - b p * y‖ ≤ _
    have hx : ‖x‖ ≤ 1 := by
      rw [show ‖x‖ = ∏ i ∈ S, ‖a i‖ by simp [x, norm_prod]]
      exact prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun i hi ↦ ha i (mem_insert_of_mem hi)
    have hy := ih (fun i hi ↦ ha i (mem_insert_of_mem hi)) (fun i hi ↦ hb i (mem_insert_of_mem hi))
    rw [show a p * x - b p * y = (a p - b p) * x + b p * (x - y) by ring]
    calc
      _ ≤ ‖(a p - b p) * x‖ + ‖b p * (x - y)‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_mul, norm_mul]
        have H₁ := mul_le_mul_of_nonneg_left hx (norm_nonneg (a p - b p))
        have H₂ := mul_le_mul_of_nonneg_right (hb p (mem_insert_self _ _)) (norm_nonneg (x - y))
        simpa using add_le_add (by simpa using H₁) ((by simpa using H₂ : _ ≤ ‖x - y‖).trans hy)

theorem productLimit : Spec.productLimit := by
  intro A c B hc hB s
  let a (j : ℕ) := ∏ p ∈ B j, (1 - 2 * (s : ℝ) / (p : ℝ))
  let b (j : ℕ) := Real.exp (-(2 * (s : ℝ)) * reciprocalMass (B j))
  have hb : Tendsto b atTop (𝓝 (c ^ s)) := by
    have H := (Real.continuous_exp.tendsto _).comp (hB.2.const_mul (-(2 * (s : ℝ))))
    have he : -(2 * (s : ℝ)) * (-Real.log c / 2) = (s : ℝ) * Real.log c := by ring
    simpa [b, he, Real.exp_nat_mul, Real.exp_log hc, Function.comp_def] using H
  have hd : Tendsto (fun j ↦ ‖a j - b j‖) atTop (𝓝 0) := by
    have hlim : Tendsto (fun j ↦ (2 * (s : ℝ)) ^ 2 * squareMass (B j)) atTop (𝓝 0) := by
      simpa using (squareMassLimit A c B hB).const_mul ((2 * (s : ℝ)) ^ 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop s] with j hj
    let t (p : ℕ) : ℝ := 2 * (s : ℝ) / (p : ℝ)
    have ht : ∀ p ∈ B j, 0 ≤ t p ∧ t p ≤ 1 := by
      intro p hp
      have hlarge := (hB.1 j p hp).2
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (hB.1 j p hp).1.pos
      refine ⟨by positivity, (div_le_one hp0).2 ?_⟩
      exact_mod_cast (show 2 * s ≤ p by omega)
    have hb' : b j = ∏ p ∈ B j, Real.exp (-t p) := by
      rw [← Real.exp_sum]
      unfold b
      congr 1
      rw [reciprocalMass, mul_sum]
      apply sum_congr rfl
      intro p hp
      dsimp [t]
      ring
    rw [hb']
    apply (norm_prod_sub_le _ (fun p ↦ 1 - t p) (fun p ↦ Real.exp (-t p)) ?_ ?_).trans
    · rw [squareMass, mul_sum]
      apply sum_le_sum
      intro p hp
      have h := ht p hp
      have H := Real.abs_exp_sub_one_sub_id_le
        (show |-t p| ≤ 1 by simpa [abs_of_nonneg h.1] using h.2)
      rw [show 1 - t p - Real.exp (-t p) = -(Real.exp (-t p) - 1 - (-t p)) by ring,
        Real.norm_eq_abs, abs_neg]
      convert H using 1
      simp [t, div_eq_mul_inv, mul_pow, inv_pow]
    · intro p hp
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (ht p hp).2)]
      linarith [(ht p hp).1]
    · intro p hp
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (by linarith [(ht p hp).1])
  have hsub : Tendsto (fun j ↦ a j - b j) atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa [dist_eq_norm] using hd
  have ha : Tendsto a atTop (𝓝 (c ^ s)) := by
    simpa using (hsub.add hb)
  simpa [a, Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp ha

private theorem period_pos (B : Finset ℕ) (hp : ∀ p ∈ B, Nat.Prime p) :
    0 < period B := prod_pos fun p h ↦ (hp p h).pos

private def localMoment (p s : ℕ) (h : Fin s → ℤ) (x : ZMod p) : ℂ :=
  ∏ i, if x = -(h i : ZMod p) then -1 else 1

private theorem divisorMoment_eq {s : ℕ} (h : Fin s → ℤ) (B : Finset ℕ) (n : ℤ) :
    divisorMoment B h n = ∏ p ∈ B, localMoment p s h (n : ZMod p) := by
  classical
  rw [divisorMoment]
  simp only [divisorSign, localMoment]
  rw [Finset.prod_comm (s := (univ : Finset (Fin s))) (t := B)]
  refine prod_congr rfl fun p hp ↦ prod_congr rfl fun i hi ↦ ?_
  simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, ← eq_neg_iff_add_eq_zero]

private theorem localMoment_sum (p s : ℕ) [NeZero p] (h : Fin s → ℤ)
    (hh : Function.Injective (fun i ↦ (h i : ZMod p))) :
    ∑ z : ZMod p, localMoment p s h z = (p : ℂ) - 2 * (s : ℂ) := by
  classical
  let e : Fin s ↪ ZMod p := ⟨fun i ↦ -(h i : ZMod p), fun _ _ h' ↦ hh (neg_injective h')⟩
  let S := (univ : Finset (Fin s)).map e
  have hS : S.card = s := by simp [S]
  have heq (z : ZMod p) : localMoment p s h z = 1 - if z ∈ S then 2 else 0 := by
    by_cases hz : z ∈ S
    · obtain ⟨i, _, hi⟩ := mem_map.mp hz
      rw [localMoment, ← mul_prod_erase _ _ (mem_univ i)]
      rw [ite_eq_left hz]
      have hzi : z = -(h i : ZMod p) := hi.symm
      rw [ite_eq_left hzi]
      have H : (∏ j ∈ (univ : Finset (Fin s)).erase i,
          if z = -(h j : ZMod p) then (-1 : ℂ) else 1) = 1 := by
        apply prod_eq_one
        intro j hj
        apply ite_eq_right
        intro hj'
        exact (mem_erase.mp hj).1 (e.injective (hj'.symm.trans hzi))
      rw [H]
      norm_num
    · rw [ite_eq_right hz, sub_zero, localMoment]
      exact prod_eq_one fun i _ ↦ ite_eq_right fun hi ↦ hz (mem_map.mpr ⟨i, mem_univ _, hi.symm⟩)
  simp only [heq, sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ, ZMod.card, mul_one]
  rw [← sum_filter]
  have H : univ.filter (fun z : ZMod p ↦ z ∈ S) = S := by ext; simp
  rw [H]
  simp [hS, mul_comm]

private theorem period_dvd (B : Finset ℕ) {p : ℕ} (hp : p ∈ B) : p ∣ period B :=
  dvd_prod_of_mem (fun q : ℕ ↦ q) hp

private theorem residue_cast {m p : ℕ} [NeZero m] (hd : p ∣ m) (z : ZMod m) :
    (z.val : ZMod p) = ZMod.castHom hd (ZMod p) z := by
  rw [← map_natCast (ZMod.castHom hd (ZMod p)) z.val, ZMod.natCast_zmod_val]

private def residueSum (p : ℕ) (f : ZMod p → ℂ) : ℂ :=
  if hp : p = 0 then 0 else
    letI : NeZero p := ⟨hp⟩
    ∑ z : ZMod p, f z

private theorem residueSum_eq (p : ℕ) [NeZero p] (f : ZMod p → ℂ) :
    residueSum p f = ∑ z : ZMod p, f z := by
  simp [residueSum, NeZero.ne p]

private theorem sum_crt (B : Finset ℕ) (hp : ∀ p ∈ B, Nat.Prime p)
    (f : ∀ p, ZMod p → ℂ) :
    residueSum (period B) (fun z ↦ ∏ p ∈ B, f p (z.val : ZMod p)) =
      ∏ p ∈ B, residueSum p (f p) := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    change residueSum 1 (fun _ ↦ 1) = 1
    rw [residueSum_eq]
    simp
  | insert p B hpB ih =>
    have hp' := hp p (mem_insert_self _ _)
    have hB : ∀ q ∈ B, Nat.Prime q := fun q hq ↦ hp q (mem_insert_of_mem hq)
    have hcp : p.Coprime (period B) :=
      Nat.Coprime.prod_right fun q hq ↦
        (Nat.coprime_primes hp' (hB q hq)).mpr fun h ↦ hpB (h ▸ hq)
    let : NeZero p := ⟨hp'.ne_zero⟩
    let : NeZero (period B) := ⟨(period_pos B hB).ne'⟩
    let : NeZero (p * period B) := ⟨mul_ne_zero hp'.ne_zero (NeZero.ne _)⟩
    rw [show period (insert p B) = p * period B by simp [period, hpB],
      residueSum_eq, prod_insert hpB, residueSum_eq, ← ih hB, residueSum_eq]
    let e := ZMod.chineseRemainder hcp
    calc
      _ = ∑ w : ZMod p × ZMod (period B),
          f p w.1 * ∏ q ∈ B, f q (w.2.val : ZMod q) := by
        refine Fintype.sum_equiv e.toEquiv _ _ fun z ↦ ?_
        rw [prod_insert hpB]
        have he : e z = ((z.val : ZMod p), (z.val : ZMod (period B))) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val z]
          rw [map_natCast]
          rfl
        change _ = f p (e z).1 * ∏ q ∈ B, f q ((e z).2.val : ZMod q)
        rw [he]
        congr 1
        apply prod_congr rfl
        intro q hq
        rw [residue_cast (period_dvd B hq), map_natCast]
      _ = _ := by rw [Fintype.sum_prod_type]; simp_rw [← mul_sum, ← sum_mul]

private theorem range_sum_zmod {m : ℕ} [NeZero m] (f : ZMod m → ℂ) :
    (∑ n ∈ range m, f (n : ZMod m)) = ∑ z : ZMod m, f z := by
  classical
  symm
  apply sum_bij (fun z _ ↦ z.val)
  · intro z _
    exact mem_range.mpr z.val_lt
  · intro a _ b _ hab
    exact ZMod.val_injective m hab
  · intro n hn
    exact ⟨(n : ZMod m), mem_univ _, by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hn)]⟩
  · intro z _
    rw [ZMod.natCast_zmod_val]

theorem fullPeriodMoment : Spec.fullPeriodMoment := by
  intro B s h hp hh
  classical
  let : NeZero (period B) := ⟨(period_pos B hp).ne'⟩
  have denom : (period B : ℂ) ≠ 0 := by exact_mod_cast (period_pos B hp).ne'
  have hsum :
      (∑ n ∈ range (period B), divisorMoment B h (n : ℤ)) =
        ∏ p ∈ B, ((p : ℂ) - 2 * (s : ℂ)) := by
    simp_rw [divisorMoment_eq, Int.cast_natCast]
    trans ∏ p ∈ B, residueSum p (localMoment p s h)
    · rw [← sum_crt B hp (fun p ↦ localMoment p s h), residueSum_eq, ← range_sum_zmod]
      apply sum_congr rfl
      intro n hn
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hn)]
    · apply prod_congr rfl
      intro p hm
      let : NeZero p := ⟨(hp p hm).ne_zero⟩
      rw [residueSum_eq, localMoment_sum p s h (hh p hm)]
  rw [hsum, div_eq_iff denom, period, Nat.cast_prod, ← prod_mul_distrib]
  apply prod_congr rfl
  intro p hmem
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (hp p hmem).ne_zero
  field_simp

private theorem norm_divisorSign (B : Finset ℕ) (z : ℤ) : ‖divisorSign B z‖ = 1 := by
  rw [divisorSign, norm_prod]
  apply prod_eq_one
  intro p _
  split <;> simp

private theorem norm_divisorMoment {s : ℕ} (B : Finset ℕ) (h : Fin s → ℤ) (z : ℤ) :
    ‖divisorMoment B h z‖ = 1 := by simp [divisorMoment, norm_prod, norm_divisorSign]

private theorem divisorMoment_periodic (B : Finset ℕ) {s : ℕ} (h : Fin s → ℤ) :
    Function.Periodic (fun n : ℕ ↦ divisorMoment B h (n : ℤ)) (period B) := by
  intro n
  simp_rw [divisorMoment_eq, Int.cast_natCast, Nat.cast_add]
  apply prod_congr rfl
  intro p hp
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr (period_dvd B hp), add_zero]

private theorem prefix_sum {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → M) :
    ∑ n ∈ Icc 1 N, f n = ∑ n ∈ range N, f (n + 1) := by
  have he : Icc 1 N = Ico 1 (N + 1) := by
    ext n
    simp only [mem_Icc, mem_Ico]
    omega
  rw [he, sum_Ico_eq_sum_range]
  simp [add_comm]

theorem periodicMean : Spec.periodicMean := by
  intro B s h hp
  let m := period B
  let f (n : ℕ) := divisorMoment B h (n : ℤ)
  let μ := (∑ n ∈ range m, f n) / (m : ℂ)
  have hm : 0 < m := period_pos B hp
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hf : Function.Periodic f m := divisorMoment_periodic B h
  have hnorm (n : ℕ) : ‖f n‖ = 1 := norm_divisorMoment B h n
  have hμ : ‖μ‖ ≤ 1 := by
    have hd : (0 : ℝ) < m := by exact_mod_cast hm
    rw [show ‖μ‖ = ‖∑ n ∈ range m, f n‖ / (m : ℝ) by simp [μ]]
    apply (div_le_one hd).mpr
    simpa [hnorm] using norm_sum_le (range m) f
  let g := fun n ↦ f n - μ
  have hg : Function.Periodic g m := fun n ↦ by simp [g, hf n]
  have hzero : ∑ n ∈ range m, g n = 0 := by
    simp only [g, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    unfold μ
    field_simp
    ring
  have hblocks (q : ℕ) : ∑ n ∈ range (q * m), g n = 0 := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, sum_range_add, ih, zero_add]
      convert hzero using 1
      apply sum_congr rfl
      intro i _
      rw [Nat.mul_comm q m, add_comm (m * q)]
      simpa [Nat.mul_comm] using hg.nat_mul q i
  have hbound (N : ℕ) : ‖∑ n ∈ range N, g n‖ ≤ (m : ℝ) * 2 := by
    have hdecomp : N = N / m * m + N % m := by
      simpa [add_comm, Nat.mul_comm] using (Nat.mod_add_div N m).symm
    calc
      _ = ‖∑ n ∈ range (N % m), g (N / m * m + n)‖ := by
        conv_lhs => rw [hdecomp, sum_range_add, hblocks, zero_add]
      _ ≤ ∑ n ∈ range (N % m), ‖g (N / m * m + n)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ range (N % m), (2 : ℝ) := sum_le_sum fun n _ ↦ by
        exact (norm_sub_le _ _).trans (by linarith [hnorm (N / m * m + n)])
      _ ≤ _ := by
        simp only [sum_const, card_range, nsmul_eq_mul]
        gcongr
        exact Nat.le_of_lt (Nat.mod_lt _ hm)
  change Tendsto (fun N ↦ (∑ n ∈ Icc 1 N, f n) / (N : ℂ)) atTop (𝓝 μ)
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hlimit : Tendsto (fun N : ℕ ↦ ((m : ℝ) * 2 + 2) * (N : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul ((m : ℝ) * 2 + 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlimit
    (Eventually.of_forall fun _ ↦ dist_nonneg) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have heq : (∑ n ∈ Icc 1 N, f n) / (N : ℂ) - μ =
      ((∑ n ∈ range N, g n) + (f N - f 0)) / (N : ℂ) := by
    rw [prefix_sum, show (∑ n ∈ range N, f (n + 1)) =
        (∑ n ∈ range N, f n) + (f N - f 0) by
          rw [← add_sub_assoc]
          apply (eq_sub_iff_add_eq).mpr
          rw [← sum_range_succ' f N, sum_range_succ]]
    simp only [g, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    field_simp
    ring
  rw [dist_eq_norm, heq, norm_div, Complex.norm_natCast, ← div_eq_mul_inv]
  refine div_le_div_of_nonneg_right ((norm_add_le _ _).trans (add_le_add (hbound N) ?_)) (by positivity)
  exact (norm_sub_le _ _).trans (by simp [hnorm, one_add_one_eq_two])

private theorem signPhase_prime (B : Finset ℕ) (p : ℕ) (hp : p.Prime) (hB : p ∈ B) :
    (signPhase B p : ℂ) = -1 := by
  rw [signPhase, Phase.ofPrimeValues_apply_prime _ _ hp, ite_eq_left hB]
  simp

private theorem signPhase_eval (B : Finset ℕ) (n : ℕ) :
    (signPhase B n : ℂ) = ∏ p ∈ B, (-1 : ℂ) ^ n.factorization p := by
  classical
  change Circle.coeHom (∏ p ∈ n.factorization.support,
    (if p ∈ B then -(1 : Circle) else 1) ^ n.factorization p) = _
  rw [map_prod]
  simp only [map_pow]
  calc
    _ = ∏ p ∈ n.factorization.support ∩ B, (-1 : ℂ) ^ n.factorization p := by
      symm
      refine Finset.prod_subset_one_on_sdiff inter_subset_left ?_ ?_
      · intro p hp
        obtain ⟨hm, hn⟩ := mem_sdiff.mp hp
        have h : p ∉ B := fun h ↦ hn (mem_inter.mpr ⟨hm, h⟩)
        simp [h]
      · intro p hp
        rw [ite_eq_left (mem_inter.mp hp).2]
        rfl
    _ = _ := prod_subset inter_subset_right fun p hp hp' ↦ by
      have h : p ∉ n.factorization.support := fun h ↦ hp' (mem_inter.mpr ⟨h, hp⟩)
      rw [Finsupp.notMem_support_iff.mp h, pow_zero]

private theorem shifted_error (B : Finset ℕ) (hp : ∀ p ∈ B, Nat.Prime p) (N : ℕ)
    (hN : 0 < N) (h : ℤ) :
    ValuationCostSpec.average N
      (fun n ↦ ‖((signPhase B).circleExtend ((n : ℤ) + h) : ℂ) -
        divisorSign B ((n : ℤ) + h)‖) ≤
      ((N + h.toNat : ℕ) : ℝ) / (N : ℝ) * (4 * squareMass B) +
        2 * (h.natAbs : ℝ) / (N : ℝ) := by
  classical
  open ValuationCostSpec in
  let g (n : ℕ) : ℝ :=
    if 0 < (n : ℤ) + h then indicatorError B (signPhase B) ((n : ℤ) + h).toNat else 0
  let bad (n : ℕ) : ℝ := if (n : ℤ) + h ≤ 0 then 2 else 0
  have hpt (n : ℕ) : ‖((signPhase B).circleExtend ((n : ℤ) + h) : ℂ) -
        divisorSign B ((n : ℤ) + h)‖ ≤ g n + bad n := by
    by_cases hh : 0 < (n : ℤ) + h
    · simp only [g, bad, ite_eq_left hh, ite_eq_right (not_le.mpr hh), add_zero]
      unfold ValuationCostSpec.indicatorError Phase.circleExtend divisorSign
      rw [signPhase_eval]
      apply le_of_eq
      congr 2
      · apply prod_congr rfl
        intro p hm
        rw [signPhase_prime B p (hp p hm) hm]
      · apply prod_congr rfl
        intro p hm
        rw [signPhase_prime B p (hp p hm) hm]
        have hd : (p : ℤ) ∣ (n : ℤ) + h ↔ p ∣ ((n : ℤ) + h).toNat := by
          conv_lhs => rw [← Int.toNat_of_nonneg hh.le]
          exact Int.natCast_dvd_natCast
        simp [hd]
    · simp only [g, bad, ite_eq_right hh, ite_eq_left (le_of_not_gt hh), zero_add]
      exact (norm_sub_le _ _).trans (by norm_num [norm_divisorSign])
  have hg := ValuationCost.shiftedIndicatorMeanError N h B (signPhase B) hN hp
  have hc : ValuationCostSpec.indicatorCost B (signPhase B) ≤ 4 * squareMass B := by
    unfold ValuationCostSpec.indicatorCost squareMass
    rw [mul_sum]
    apply sum_le_sum
    intro p hm
    rw [signPhase_prime B p (hp p hm) hm]
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hp p hm).two_le
    have hnorm : ‖1 - (-1 : ℂ)‖ = 2 := by norm_num
    rw [hnorm, mul_one_div]
    have hpos : (0 : ℝ) < p := by linarith
    have hsub : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    apply (div_le_div_iff₀ (mul_pos hpos hsub) (by positivity)).mpr
    nlinarith
  have hbad : ValuationCostSpec.average N bad ≤ 2 * (h.natAbs : ℝ) / (N : ℝ) := by
    unfold ValuationCostSpec.average bad
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [← sum_filter]
    simp only [sum_const, nsmul_eq_mul]
    have hcard : ((Icc 1 N).filter (fun n : ℕ ↦ (n : ℤ) + h ≤ 0)).card ≤ h.natAbs := by
      have H : (Icc 1 N).filter (fun n : ℕ ↦ (n : ℤ) + h ≤ 0) ⊆ Icc 1 h.natAbs := by
        intro n hn
        obtain ⟨hn₁, hn₂⟩ := mem_filter.mp hn
        exact mem_Icc.mpr ⟨(mem_Icc.mp hn₁).1, by omega⟩
      simpa using card_le_card H
    have hcast : (((Icc 1 N).filter (fun n : ℕ ↦ (n : ℤ) + h ≤ 0)).card : ℝ) ≤ h.natAbs :=
      by exact_mod_cast hcard
    linarith
  calc
    _ ≤ ValuationCostSpec.average N (fun n ↦ g n + bad n) := by
      exact div_le_div_of_nonneg_right (sum_le_sum fun n _ ↦ hpt n) (by positivity)
    _ = ValuationCostSpec.average N g + ValuationCostSpec.average N bad := by
      simp [ValuationCostSpec.average, sum_add_distrib, add_div]
    _ ≤ _ := add_le_add (hg.trans (mul_le_mul_of_nonneg_left hc (by positivity))) hbad

theorem multiplicityError : Spec.multiplicityError := by
  intro B s h N hN hp
  let d (i : Fin s) (n : ℕ) :=
    ‖((signPhase B).circleExtend ((n : ℤ) + h i) : ℂ) - divisorSign B ((n : ℤ) + h i)‖
  have hpoint (n : ℕ) : ‖signMoment B h (fun _ ↦ 1) n - divisorMoment B h (n : ℤ)‖ ≤
      ∑ i, d i n := by
    simpa [signMoment, divisorMoment, d] using norm_prod_sub_le univ
      (fun i ↦ ((signPhase B).circleExtend ((n : ℤ) + h i) : ℂ))
      (fun i ↦ divisorSign B ((n : ℤ) + h i)) (by simp) (by simp [norm_divisorSign])
  calc
    _ ≤ ValuationCostSpec.average N (fun n ↦ ∑ i, d i n) :=
      div_le_div_of_nonneg_right (sum_le_sum fun n _ ↦ hpoint n) (by positivity)
    _ = ∑ i, ValuationCostSpec.average N (d i) := by
      unfold ValuationCostSpec.average
      simp only [div_eq_mul_inv, sum_mul]
      rw [sum_comm]
    _ ≤ ∑ i : Fin s, (((N + (h i).toNat : ℕ) : ℝ) / (N : ℝ) * (4 * squareMass B) +
        2 * ((h i).natAbs : ℝ) / (N : ℝ)) :=
      sum_le_sum fun i _ ↦ shifted_error B hp N hN (h i)
    _ = _ := by
      rw [sum_add_distrib, ← sum_mul, mul_comm _ (4 * squareMass B)]
      simp only [div_eq_mul_inv, sum_mul, mul_sum]

private theorem eventually_separated {A : ℕ → ℕ} {c : ℝ} {B : ℕ → Finset ℕ}
    (hB : IsBlockSequence A c B) {s : ℕ} (h : Fin s → ℤ) (hh : Function.Injective h) :
    ∀ᶠ j in atTop, ∀ p ∈ B j, Function.Injective (fun i ↦ (h i : ZMod p)) := by
  classical
  let M := (univ : Finset (Fin s × Fin s)).sup (fun ij ↦ (h ij.1 - h ij.2).natAbs)
  filter_upwards [eventually_ge_atTop M] with j hj p hp i k hik
  have hdiv : (p : ℤ) ∣ h i - h k := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
    exact hik
  by_contra hne
  have hd : h i - h k ≠ 0 := sub_ne_zero.mpr fun he ↦ hne (hh he)
  have hlo := Int.natAbs_le_of_dvd_ne_zero hdiv hd
  have hhi : (h i - h k).natAbs ≤ M := le_sup (f := fun ij ↦ (h ij.1 - h ij.2).natAbs)
    (mem_univ (i, k))
  have hpj := (hB.1 j p hp).2
  simp only [Int.natAbs_natCast] at hlo
  omega

private theorem mean_norm_sub_le (N : ℕ) (f g : ℕ → ℂ) :
    ‖Phase.mean N f - Phase.mean N g‖ ≤ ValuationCostSpec.average N (fun n ↦ ‖f n - g n‖) := by
  rw [Phase.mean, Phase.mean, ← sub_div, ← sum_sub_distrib, norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)

private theorem unsignedMoments {A : ℕ → ℕ} {c : ℝ} {B : ℕ → Finset ℕ}
    (hc : 0 < c) (hB : IsBlockSequence A c B)
    {s : ℕ} (h : Fin s → ℤ) (hh : Function.Injective h) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ᶠ N in atTop,
      ‖Phase.mean N (signMoment (B j) h (fun _ ↦ 1)) - (c : ℂ) ^ s‖ < ε := by
  let L (j : ℕ) : ℂ := ∏ p ∈ B j, (1 - 2 * (s : ℂ) / (p : ℂ))
  have hL : ∀ᶠ j in atTop, ‖L j - (c : ℂ) ^ s‖ < ε / 3 := by
    simpa [dist_eq_norm] using (Metric.tendsto_nhds.mp (productLimit A c B hc hB s))
      (ε / 3) (by positivity)
  have hsq : ∀ᶠ j in atTop, 4 * squareMass (B j) * (s : ℝ) < ε / 3 := by
    have ht := ((squareMassLimit A c B hB).const_mul (4 : ℝ)).mul_const (s : ℝ)
    simp only [mul_zero, zero_mul] at ht
    exact ht.eventually (gt_mem_nhds (by positivity))
  filter_upwards [eventually_separated hB h hh, hL, hsq] with j hsep hjL hjsq
  have hp : ∀ p ∈ B j, Nat.Prime p := fun p hm ↦ (hB.1 j p hm).1
  have hpmean := periodicMean (B j) s h hp
  rw [fullPeriodMoment (B j) s h hp hsep] at hpmean
  have hprefix : ∀ᶠ N in atTop,
      ‖Phase.mean N (fun n ↦ divisorMoment (B j) h (n : ℤ)) - L j‖ < ε / 3 := by
    simpa [L, dist_eq_norm] using (Metric.tendsto_nhds.mp hpmean) (ε / 3) (by positivity)
  have hinv : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def] using tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hratio (i : Fin s) :
      Tendsto (fun N : ℕ ↦ ((N + (h i).toNat : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
    have H := (tendsto_const_nhds (x := (1 : ℝ))).add (hinv.const_mul ((h i).toNat : ℝ))
    simp only [mul_zero, add_zero] at H
    apply H.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    push_cast
    field_simp
  have hratios : Tendsto (fun N : ℕ ↦ ∑ i : Fin s, ((N + (h i).toNat : ℕ) : ℝ) / (N : ℝ))
      atTop (𝓝 (s : ℝ)) := by
    simpa using tendsto_finsetSum univ (fun i _ ↦ hratio i)
  have hcost : Tendsto (fun N : ℕ ↦
      4 * squareMass (B j) * (∑ i : Fin s, ((N + (h i).toNat : ℕ) : ℝ) / (N : ℝ)) +
        2 * (∑ i : Fin s, ((h i).natAbs : ℝ)) / (N : ℝ))
      atTop (𝓝 (4 * squareMass (B j) * (s : ℝ))) := by
    simpa [div_eq_mul_inv] using (hratios.const_mul (4 * squareMass (B j))).add
      (hinv.const_mul (2 * (∑ i : Fin s, ((h i).natAbs : ℝ))))
  filter_upwards [eventually_ge_atTop (1 : ℕ), hprefix,
    hcost.eventually (gt_mem_nhds hjsq)] with N hN hnP hnC
  have hfit := (mean_norm_sub_le N (signMoment (B j) h (fun _ ↦ 1))
    (fun n ↦ divisorMoment (B j) h (n : ℤ))).trans
    (multiplicityError (B j) s h N (by omega) hp)
  have tri (x y z : ℂ) : ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
    simpa only [dist_eq_norm] using dist_triangle x y z
  apply (tri _ (Phase.mean N (fun n ↦ divisorMoment (B j) h (n : ℤ))) _).trans_lt
  linarith [tri (Phase.mean N (fun n ↦ divisorMoment (B j) h (n : ℤ))) (L j) ((c : ℂ) ^ s)]

private theorem signPhase_sq (B : Finset ℕ) (n : ℕ) : signPhase B n ^ 2 = 1 := by
  apply Subtype.ext
  simp only [Circle.coe_pow, Circle.coe_one]
  rw [signPhase_eval, ← prod_pow]
  exact prod_eq_one fun p _ ↦ by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num

private theorem signMoment_parity (B : Finset ℕ) {s : ℕ}
    (h : Fin s → ℤ) (e : Fin s → ℤ) (n : ℕ) :
    signMoment B h e n =
      ∏ i ∈ oddPositions e, ((signPhase B).circleExtend ((n : ℤ) + h i) : ℂ) := by
  unfold signMoment oddPositions
  rw [prod_filter]
  refine prod_congr rfl fun i _ ↦ ?_
  let z := (signPhase B).circleExtend ((n : ℤ) + h i)
  change (z : ℂ) ^ e i = _
  have hz : z ^ (2 : ℕ) = 1 := signPhase_sq B _
  rw [← Circle.coe_zpow, zpow_eq_zpow_emod' (e i) hz]
  have hh : e i % (2 : ℤ) = 0 ∨ e i % (2 : ℤ) = 1 := by omega
  rcases hh with hh | hh <;> simp [hh, z]

theorem signedMoments : Spec.signedMoments := by
  intro A c B hc hB s h hh e ε hε
  classical
  let S := oddPositions e
  let q : Fin S.card ≃ S := S.equivFin.symm
  let h' (i : Fin S.card) := h (q i).1
  have hinj : Function.Injective h' :=
    fun _ _ he ↦ q.injective (Subtype.ext (hh he))
  filter_upwards [unsignedMoments hc hB h' hinj hε] with j hj
  apply hj.mono
  intro N hN
  have hpt (n : ℕ) : signMoment (B j) h e n = signMoment (B j) h' (fun _ ↦ 1) n := by
    rw [signMoment_parity, signMoment]
    simp only [zpow_one]
    rw [← prod_attach]
    exact (Fintype.prod_equiv q _ _ fun _ ↦ rfl).symm
  rw [show signMoment (B j) h e = signMoment (B j) h' (fun _ ↦ 1) from funext hpt]
  exact hN

end
end ShiftLimits.MovingSigns
