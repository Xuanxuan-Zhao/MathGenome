import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PhaseClass
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Core
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PAClosure
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.UrysohnsLemma

open Filter MeasureTheory
open scoped BigOperators ComplexConjugate

namespace ArithmeticShiftLaws

noncomputable section

private abbrev Row := ℕ → ℕ → ℂ

private def meanError (N : ℕ → ℕ) (S T : Row) (j : ℕ) : ℝ :=
  prefixAverage (N j) (fun n => ‖S j n - T j n‖)

private theorem average_mono (m : ℕ) {f g : ℕ → ℝ}
    (h : ∀ n ∈ Finset.Icc 1 m, f n ≤ g n) :
    prefixAverage m f ≤ prefixAverage m g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum h) (Nat.cast_nonneg _)

private theorem average_const {m : ℕ} (hm : 0 < m) (a : ℝ) :
    prefixAverage m (fun _ => a) = a := by
  have h : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  simp [prefixAverage, CoreSpec.prefixAverage, h, mul_comm]

private theorem average_linear (m : ℕ) (a b : ℝ) (f g : ℕ → ℝ) :
    prefixAverage m (fun n => a * f n + b * g n) =
      a * prefixAverage m f + b * prefixAverage m g := by
  simp only [prefixAverage, CoreSpec.prefixAverage, Finset.sum_add_distrib,
    ← Finset.mul_sum, add_div, mul_div_assoc]

private theorem error_nonneg (N : ℕ → ℕ) (S T : Row) (j : ℕ) : 0 ≤ meanError N S T j :=
  div_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (Nat.cast_nonneg _)

private theorem error_limsup_le (N : ℕ → ℕ) (S T : Row) {a : ℝ}
    (h : ∀ᶠ j in atTop, meanError N S T j ≤ a) :
    limsup (meanError N S T) atTop ≤ a :=
  limsup_le_of_le (isCoboundedUnder_le_of_le atTop (error_nonneg N S T)) h

private theorem error_eventually_lt (N : ℕ → ℕ) (S T : Row) {a : ℝ}
    (hb : IsBoundedUnder (· ≤ ·) atTop (meanError N S T))
    (h : limsup (meanError N S T) atTop < a) :
    ∀ᶠ j in atTop, meanError N S T j < a :=
  eventually_lt_of_limsup_lt h hb

private theorem error_le_two (N : ℕ → ℕ) (S T U V W Z : Row) (a b : ℝ) (j : ℕ)
    (h : ∀ n : ℕ, 0 < n → ‖S j n - T j n‖ ≤ a * ‖U j n - V j n‖ + b * ‖W j n - Z j n‖) :
    meanError N S T j ≤ a * meanError N U V j + b * meanError N W Z j := by
  rw [meanError, meanError, meanError, ← average_linear]
  exact average_mono _ fun n hn => h n (Finset.mem_Icc.mp hn).1

private theorem error_le_const (N : ℕ → ℕ) (hN : IsCutoffSequence N) (S T : Row)
    (a : ℝ) (j : ℕ) (h : ∀ n : ℕ, 0 < n → ‖S j n - T j n‖ ≤ a) :
    meanError N S T j ≤ a := by
  rw [← average_const (hN.1 j) a, meanError]
  exact average_mono _ fun n hn => h n (Finset.mem_Icc.mp hn).1

private theorem error_triangle (N : ℕ → ℕ) (S T U : Row) (j : ℕ) :
    meanError N S U j ≤ meanError N S T j + meanError N T U j := by
  simpa [meanError] using
    (calc
      prefixAverage (N j) (fun n => ‖S j n - U j n‖) ≤
          prefixAverage (N j) (fun n => 1 * ‖S j n - T j n‖ + 1 * ‖T j n - U j n‖) :=
        average_mono _ (fun n _ => by simpa [dist_eq_norm] using dist_triangle (S j n) (T j n) (U j n))
      _ = _ := average_linear _ _ _ _ _)

private def phaseSum {ι : Type} [Fintype ι] (c : ℕ → ι → ℂ)
    (v : ℕ → ι → Phase) : Row :=
  fun j n => ∑ i, c j i * (v j i n : ℂ)

private theorem phaseSum_bound {ι : Type} [Fintype ι] (c : ℕ → ι → ℂ)
    (v : ℕ → ι → Phase) (B : ℝ) (hc : ∀ j i, ‖c j i‖ ≤ B) (j n : ℕ) :
    ‖phaseSum c v j n‖ ≤ (Fintype.card ι : ℝ) * B :=
  (norm_sum_le _ _).trans (by
    simpa only [norm_mul, Circle.norm_coe, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      using Finset.sum_le_sum (s := (Finset.univ : Finset ι)) (fun i _ => hc j i))

private theorem phaseSum_one : IsMultiplicative (fun _ => (1 : Circle)) :=
  ⟨rfl, fun _ _ _ _ _ => (one_mul _).symm⟩

/-- Pad by zero coefficients and identity phases to obtain a single bound on the size
of the family and the coefficient moduli. -/
private theorem pack_phaseSum {ι : Type} [Fintype ι] (c : ℕ → ι → ℂ)
    (v : ℕ → ι → Phase) (B : ℝ) (hc : ∀ j i, ‖c j i‖ ≤ B)
    (hv : ∀ j i, IsMultiplicative (v j i)) :
    ∃ (M : ℕ) (d : ℕ → Fin M → ℂ) (w : ℕ → Fin M → Phase),
      (∀ j i, ‖d j i‖ ≤ (M : ℝ)) ∧ (∀ j i, IsMultiplicative (w j i)) ∧
      phaseSum d w = phaseSum c v := by
  classical
  obtain ⟨L, hL⟩ := exists_nat_gt B
  let k := Fintype.card ι
  let e : ι ≃ Fin k := Fintype.equivFin ι
  let d : ℕ → Fin (k + L) → ℂ := fun j => Fin.addCases (c j ∘ e.symm) (fun _ => 0)
  let w : ℕ → Fin (k + L) → Phase := fun j =>
    Fin.addCases (v j ∘ e.symm) (fun _ _ => 1)
  have hLM : (L : ℝ) ≤ ((k + L : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left L k
  refine ⟨k + L, d, w, ?_, ?_, ?_⟩
  · intro j i
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i
    · simpa [d] using (hc j (e.symm a)).trans (hL.le.trans hLM)
    · simpa only [d, Fin.addCases_right, norm_zero] using
        (Nat.cast_nonneg (k + L) : (0 : ℝ) ≤ ((k + L : ℕ) : ℝ))
  · intro j i
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i
    · simpa [w] using hv j (e.symm a)
    · simpa [w] using phaseSum_one
  · funext j n
    simp only [phaseSum, Fin.sum_univ_add, d, w, Fin.addCases_left, Fin.addCases_right,
      Function.comp_apply, zero_mul, Finset.sum_const_zero, add_zero]
    exact e.symm.sum_comp (fun i => c j i * (v j i n : ℂ))

private theorem pa_of_eventual (N : ℕ → ℕ) (T : Row) (hT : IsUniformlyBounded T)
    (h : ∀ ε : ℝ, 0 < ε →
      ∃ (ι : Type) (inst : Fintype ι) (c : ℕ → ι → ℂ) (v : ℕ → ι → Phase) (B : ℝ),
        (∀ j i, ‖c j i‖ ≤ B) ∧ (∀ j i, IsMultiplicative (v j i)) ∧
        (∀ᶠ j in atTop, meanError N T (@phaseSum ι inst c v) j ≤ ε)) :
    IsPhaseApproximable N T := by
  refine ⟨hT, fun ε hε => ?_⟩
  obtain ⟨ι, inst, c, v, B, hc, hv, herr⟩ := h (ε / 2) (by positivity)
  let _ := inst
  obtain ⟨M, d, w, hd, hw, heq⟩ := pack_phaseSum c v B hc hv
  refine ⟨M, d, w, hd, hw, ?_⟩
  change limsup (meanError N T (phaseSum d w)) atTop < ε
  rw [heq]
  exact (error_limsup_le N T (phaseSum c v) herr).trans_lt (by linarith)

private theorem pa_eventual {N : ℕ → ℕ} {T : Row} (hN : IsCutoffSequence N) (hT : IsPhaseApproximable N T)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (M : ℕ) (c : ℕ → Fin M → ℂ) (v : ℕ → Fin M → Phase),
      (∀ j i, ‖c j i‖ ≤ (M : ℝ)) ∧ (∀ j i, IsMultiplicative (v j i)) ∧
      (∀ᶠ j in atTop, meanError N T (phaseSum c v) j < ε) := by
  obtain ⟨M, c, v, hc, hv, herr⟩ := hT.2 ε hε
  obtain ⟨B, hB⟩ := hT.1
  have hb : IsBoundedUnder (· ≤ ·) atTop (meanError N T (phaseSum c v)) :=
    ⟨B + (M : ℝ) * M, eventually_map.mpr (Eventually.of_forall fun j =>
      error_le_const N hN T (phaseSum c v) _ j (fun n hn =>
        (norm_sub_le _ _).trans (add_le_add (hB j n hn)
          (by simpa using phaseSum_bound c v M hc j n))))⟩
  exact ⟨M, c, v, hc, hv, error_eventually_lt N T (phaseSum c v) hb herr⟩

private theorem pa_const (N : ℕ → ℕ) (z : ℂ) :
    IsPhaseApproximable N (fun _ _ => z) := by
  refine pa_of_eventual N _ ⟨‖z‖, fun _ _ _ => le_rfl⟩ fun ε hε => ?_
  refine ⟨Fin 1, inferInstance, fun _ _ => z, fun _ _ _ => 1, ‖z‖,
    fun _ _ => le_rfl, fun _ _ => phaseSum_one, Eventually.of_forall fun j => ?_⟩
  simpa [meanError, phaseSum, prefixAverage, CoreSpec.prefixAverage] using hε.le

theorem phaseApproximable_add : PAClosureSpec.phaseApproximable_addStatement := by
  intro N hN S T hS hT
  obtain ⟨B, hB⟩ := hS.1
  obtain ⟨C, hC⟩ := hT.1
  refine pa_of_eventual N _ ⟨B + C, fun j n hn =>
    (norm_add_le _ _).trans (add_le_add (hB j n hn) (hC j n hn))⟩ fun ε hε => ?_
  obtain ⟨k, c, v, hc, hv, he⟩ := pa_eventual hN hS (ε / 2) (by positivity)
  obtain ⟨l, d, w, hd, hw, hf⟩ := pa_eventual hN hT (ε / 2) (by positivity)
  refine ⟨Fin k ⊕ Fin l, inferInstance, fun j => Sum.elim (c j) (d j),
    fun j => Sum.elim (v j) (w j), max (k : ℝ) l, ?_, ?_, ?_⟩
  · rintro j (i | i)
    · exact (hc j i).trans (le_max_left _ _)
    · exact (hd j i).trans (le_max_right _ _)
  · rintro j (i | i)
    · exact hv j i
    · exact hw j i
  · filter_upwards [he, hf] with j hej hfj
    have h := error_le_two N (fun j n => S j n + T j n)
      (fun j n => phaseSum c v j n + phaseSum d w j n)
      S (phaseSum c v) T (phaseSum d w) 1 1 j (fun n _ => by
        rw [add_sub_add_comm]
        simpa using norm_add_le (S j n - phaseSum c v j n) (T j n - phaseSum d w j n))
    have hsum : phaseSum (fun j => Sum.elim (c j) (d j)) (fun j => Sum.elim (v j) (w j)) =
        (fun j n => phaseSum c v j n + phaseSum d w j n) := by
      funext j n
      simp [phaseSum, Fintype.sum_sum_type]
    rw [hsum]
    linarith

theorem phaseApproximable_smul : PAClosureSpec.phaseApproximable_smulStatement := by
  intro N hN a T hT
  obtain ⟨B, hB⟩ := hT.1
  refine pa_of_eventual N _ ⟨‖a‖ * B, fun j n hn => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hB j n hn) (norm_nonneg _)⟩ fun ε hε => ?_
  have hpos : 0 < ‖a‖ + 1 := by positivity
  obtain ⟨M, c, v, hc, hv, he⟩ := pa_eventual hN hT (ε / (‖a‖ + 1)) (by positivity)
  refine ⟨Fin M, inferInstance, fun j i => a * c j i, v, ‖a‖ * M,
    fun j i => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hc j i) (norm_nonneg _),
    hv, ?_⟩
  filter_upwards [he] with j hej
  have hs : phaseSum (fun j i => a * c j i) v = (fun j n => a * phaseSum c v j n) := by
    funext j n
    simp [phaseSum, Finset.mul_sum, mul_assoc]
  rw [hs]
  have h := error_le_two N (fun j n => a * T j n) (fun j n => a * phaseSum c v j n)
    T (phaseSum c v) T T ‖a‖ 0 j (fun n _ => by rw [← mul_sub, norm_mul, zero_mul, add_zero])
  have hj := (lt_div_iff₀ hpos).mp hej
  have hn := error_nonneg N T (phaseSum c v) j
  simp only [zero_mul, add_zero] at h
  nlinarith

theorem phaseApproximable_linearCombination :
    PAClosureSpec.phaseApproximable_linearCombinationStatement := by
  intro N hN k a T hT
  induction k with
  | zero =>
    simpa using pa_const N 0
  | succ k ih =>
    simp only [Fin.sum_univ_succ]
    exact phaseApproximable_add N hN _ _ (phaseApproximable_smul N hN _ _ (hT 0))
      (ih (fun i => a i.succ) (fun i => T i.succ) (fun i => hT i.succ))

theorem phaseApproximable_conj : PAClosureSpec.phaseApproximable_conjStatement := by
  intro N hN T hT
  obtain ⟨B, hB⟩ := hT.1
  refine pa_of_eventual N _ ⟨B, fun j n hn => by simpa using hB j n hn⟩ fun ε hε => ?_
  obtain ⟨M, c, v, hc, hv, he⟩ := pa_eventual hN hT ε hε
  refine ⟨Fin M, inferInstance, fun j i => conj (c j i), fun j i n => (v j i n)⁻¹,
    (M : ℝ), fun j i => by simpa using hc j i, ?_, ?_⟩
  · intro j i
    refine ⟨by simp only [(hv j i).1, inv_one], fun m n hm hn hmn => ?_⟩
    simp only [(hv j i).2 m n hm hn hmn, mul_inv]
  · have hs : phaseSum (fun j i => conj (c j i)) (fun j i n => (v j i n)⁻¹) =
        (fun j n => conj (phaseSum c v j n)) := by
      funext j n
      simp only [phaseSum, Circle.coe_inv_eq_conj, map_sum, map_mul]
    rw [hs]
    filter_upwards [he] with j hj
    simpa only [meanError, ← map_sub, Complex.norm_conj] using hj.le

theorem phaseApproximable_mul : PAClosureSpec.phaseApproximable_mulStatement := by
  intro N hN S T hS hT
  obtain ⟨B, hB⟩ := hS.1
  obtain ⟨C, hC⟩ := hT.1
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 1 Nat.one_pos)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 1 Nat.one_pos)
  refine pa_of_eventual N _ ⟨B * C, fun j n hn => by
    rw [norm_mul]
    exact mul_le_mul (hB j n hn) (hC j n hn) (norm_nonneg _) hB0⟩ fun ε hε => ?_
  -- First select the approximation to S. Its coefficient bound controls the
  -- tolerance needed for T, uniformly in the row index.
  obtain ⟨k, c, v, hc, hv, he⟩ := pa_eventual hN hS (ε / 2 / (C + 1)) (by positivity)
  let D := (k : ℝ) * k
  have hD0 : 0 ≤ D := by dsimp [D]; positivity
  have hcd : ∀ j n, ‖phaseSum c v j n‖ ≤ D := fun j n => by
    simpa [D] using phaseSum_bound c v k hc j n
  obtain ⟨l, d, w, hd, hw, hf⟩ := pa_eventual hN hT (ε / 2 / (D + 1)) (by positivity)
  refine ⟨Fin k × Fin l, inferInstance, fun j i => c j i.1 * d j i.2,
    fun j i n => v j i.1 n * w j i.2 n, (k : ℝ) * l, ?_, ?_, ?_⟩
  · intro j i
    rw [norm_mul]
    exact mul_le_mul (hc j i.1) (hd j i.2) (norm_nonneg _) (Nat.cast_nonneg _)
  · intro j i
    refine ⟨by simp only [(hv j i.1).1, (hw j i.2).1, mul_one], fun m n hm hn hmn => ?_⟩
    simp only [(hv j i.1).2 m n hm hn hmn, (hw j i.2).2 m n hm hn hmn]
    ac_rfl
  · have hs : phaseSum (fun j (i : Fin k × Fin l) => c j i.1 * d j i.2)
        (fun j i n => v j i.1 n * w j i.2 n) =
          (fun j n => phaseSum c v j n * phaseSum d w j n) := by
      funext j n
      simp only [phaseSum, Fintype.sum_prod_type, Circle.coe_mul, Fintype.sum_mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ac_rfl
    rw [hs]
    filter_upwards [he, hf] with j hej hfj
    have h := error_le_two N (fun j n => S j n * T j n)
      (fun j n => phaseSum c v j n * phaseSum d w j n)
      S (phaseSum c v) T (phaseSum d w) C D j (fun n hn => by
        calc
          ‖S j n * T j n - phaseSum c v j n * phaseSum d w j n‖ =
            ‖(S j n - phaseSum c v j n) * T j n +
              phaseSum c v j n * (T j n - phaseSum d w j n)‖ := by congr 1; ring
          _ ≤ _ := (norm_add_le _ _).trans (by
            rw [norm_mul, norm_mul]
            exact add_le_add (by
              rw [mul_comm C]
              exact mul_le_mul_of_nonneg_left (hC j n hn) (norm_nonneg _)) (by
              exact mul_le_mul_of_nonneg_right (hcd j n) (norm_nonneg _))))
    have ha := (lt_div_iff₀ (show 0 < C + 1 by positivity)).mp hej
    have hb := (lt_div_iff₀ (show 0 < D + 1 by positivity)).mp hfj
    have hn := error_nonneg N S (phaseSum c v) j
    have hm := error_nonneg N T (phaseSum d w) j
    nlinarith

theorem phaseApproximable_of_meanApprox : PAClosureSpec.phaseApproximable_of_meanApproxStatement := by
  intro N hN T hT h
  refine pa_of_eventual N T hT fun ε hε => ?_
  obtain ⟨S, hS, hTS⟩ := h (ε / 2) (by positivity)
  obtain ⟨M, c, v, hc, hv, he⟩ := pa_eventual hN hS (ε / 2) (by positivity)
  obtain ⟨B, hB⟩ := hT
  obtain ⟨C, hC⟩ := hS.1
  have hb : IsBoundedUnder (· ≤ ·) atTop (meanError N T S) :=
    ⟨B + C, eventually_map.mpr (Eventually.of_forall fun j =>
      error_le_const N hN T S _ j (fun n hn =>
        (norm_sub_le _ _).trans (add_le_add (hB j n hn) (hC j n hn))))⟩
  refine ⟨Fin M, inferInstance, c, v, M, hc, hv, ?_⟩
  filter_upwards [error_eventually_lt N T S hb hTS, he] with j hj hk
  have ht := error_triangle N T S (phaseSum c v) j
  linarith

private theorem meanError_le_tail (N : ℕ → ℕ) (hN : IsCutoffSequence N)
    (S T : Row) (j : ℕ) (A : Set ℕ) (B : ℝ)
    (hB : ∀ n, ‖S j n - T j n‖ ≤ B)
    (hEq : ∀ n ∉ A, S j n = T j n) :
    meanError N S T j ≤ B * (uniformPrefix (N j) (hN.1 j) : Measure ℕ).real A := by
  classical
  let μ : Measure ℕ := uniformPrefix (N j) (hN.1 j)
  have hA : MeasurableSet A := MeasurableSet.of_discrete
  have hi : Integrable (A.indicator (fun _ => B)) μ := (integrable_const B).indicator hA
  rw [meanError, prefixAverage_eq_integral (N j) (hN.1 j)]
  change (∫ n, ‖S j n - T j n‖ ∂μ) ≤ B * μ.real A
  calc
    _ ≤ ∫ n, A.indicator (fun _ => B) n ∂μ := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hi
      exact Eventually.of_forall fun n => by
        by_cases hn : n ∈ A
        · simpa [Set.indicator_of_mem hn] using hB n
        · simp [Set.indicator_of_notMem hn, hEq n hn]
    _ = _ := by rw [integral_indicator_const B hA, smul_eq_mul, mul_comm]

private theorem real_tail_le (N : ℕ → ℕ) (hN : IsCutoffSequence N)
    {X : Row} (hX : IsTight N hN X) (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, ∀ j, (uniformPrefix (N j) (hN.1 j) : Measure ℕ).real
      {n | K < ‖X j n‖} ≤ δ := by
  obtain ⟨K, hK⟩ := hX δ hδ
  refine ⟨K, fun j => ?_⟩
  exact (ENNReal.toReal_ofReal hδ.le) ▸
    ENNReal.toReal_mono ENNReal.ofReal_ne_top (hK j).le

private theorem joint_tail_le (N : ℕ → ℕ) (hN : IsCutoffSequence N)
    (k : ℕ) (X : Fin k → Row) (hX : ∀ i, IsTight N hN (X i))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ j, (uniformPrefix (N j) (hN.1 j) : Measure ℕ).real
      (⋃ i, {n | K < ‖X i j n‖}) ≤ δ := by
  classical
  have hden : 0 < (k : ℝ) + 1 := by positivity
  choose R hR using fun i => real_tail_le N hN (hX i) (δ / ((k : ℝ) + 1)) (by positivity)
  let K := 1 + ∑ i, |R i|
  have hK i : R i ≤ K :=
    (le_abs_self _).trans (by
      have hs : |R i| ≤ ∑ a : Fin k, |R a| :=
        Finset.single_le_sum (fun a _ => abs_nonneg (R a)) (Finset.mem_univ i)
      dsimp [K]
      linarith)
  refine ⟨K, by dsimp [K]; positivity, fun j => ?_⟩
  calc
    _ ≤ ∑ i : Fin k, (uniformPrefix (N j) (hN.1 j) : Measure ℕ).real
          {n | K < ‖X i j n‖} := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : Fin k, δ / ((k : ℝ) + 1) := Finset.sum_le_sum fun i _ =>
      (measureReal_mono (fun _ hn => (hK i).trans_lt hn)).trans (hR i j)
    _ ≤ δ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_div_assoc, div_le_iff₀ hden]
      nlinarith

/-- Radial retraction onto a closed ball, so tests on the ball give bounded tests on ℂ. -/
private def clip (K : ℝ) (hK : 0 < K) : C(ℂ, Metric.closedBall (0 : ℂ) K) := by
  let d : ℂ → ℝ := fun z => max 1 (‖z‖ / K)
  have hd (z : ℂ) : 0 < d z := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨fun z => ⟨(d z)⁻¹ • z, ?_⟩, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (hd z)), inv_mul_eq_div, div_le_iff₀ (hd z)]
    have hz := (div_le_iff₀ hK).mp (le_max_right 1 (‖z‖ / K))
    simpa [d, mul_comm K] using hz
  · apply Continuous.subtype_mk
    have hd' : Continuous d := continuous_const.max (continuous_norm.div_const K)
    exact (hd'.inv₀ (fun z => (hd z).ne')).smul continuous_id

private theorem clip_eq (K : ℝ) (hK : 0 < K) (z : ℂ) (hz : ‖z‖ ≤ K) :
    ((clip K hK z : Metric.closedBall (0 : ℂ) K) : ℂ) = z := by
  change (max 1 (‖z‖ / K))⁻¹ • z = z
  have h : ‖z‖ / K ≤ 1 := (div_le_iff₀ hK).mpr (by simpa using hz)
  rw [max_eq_left h, inv_one, one_smul]

/-- Approximate on a compact domain by the star algebra generated by the given tests. -/
private theorem pa_continuous_of_separatesPoints {E : Type} [TopologicalSpace E] [CompactSpace E]
    (N : ℕ → ℕ) (hN : IsCutoffSequence N) (Y : ℕ → ℕ → E)
    (generators : Set C(E, ℂ))
    (hpa : ∀ g ∈ generators, IsPhaseApproximable N (fun j n => g (Y j n)))
    (hsep : ∀ x y : E, x ≠ y → ∃ g ∈ generators, g x ≠ g y)
    (f : C(E, ℂ)) : IsPhaseApproximable N (fun j n => f (Y j n)) := by
  let A : StarSubalgebra ℂ C(E, ℂ) :=
    { carrier := {g | IsPhaseApproximable N (fun j n => g (Y j n))}
      zero_mem' := pa_const N 0
      one_mem' := pa_const N 1
      add_mem' := fun h₁ h₂ => phaseApproximable_add N hN _ _ h₁ h₂
      mul_mem' := fun h₁ h₂ => phaseApproximable_mul N hN _ _ h₁ h₂
      algebraMap_mem' := fun a => by
        change IsPhaseApproximable N (fun j n => algebraMap ℂ C(E, ℂ) a (Y j n))
        simpa [algebraMap_apply] using pa_const N a
      star_mem' := fun {g} hg => phaseApproximable_conj N hN (fun j n => g (Y j n)) hg }
  let G := StarAlgebra.adjoin ℂ generators
  have hGA : G ≤ A := StarAlgebra.adjoin_le hpa
  have hG : G.SeparatesPoints := fun x y hxy => by
    obtain ⟨g, hg, hgn⟩ := hsep x y hxy
    exact ⟨g, ⟨g, StarAlgebra.subset_adjoin ℂ generators hg, rfl⟩, hgn⟩
  have hdense := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints G hG
  have hf : f ∈ closure (G : Set C(E, ℂ)) := by
    change f ∈ G.topologicalClosure
    rw [hdense]
    trivial
  refine phaseApproximable_of_meanApprox N hN _ ⟨‖f‖, fun j n _ => ?_⟩ ?_
  · simpa using (BoundedContinuousFunction.mkOfCompact f).norm_coe_le_norm (Y j n)
  · intro ε hε
    obtain ⟨g, hg, hdist⟩ := Metric.mem_closure_iff.mp hf (ε / 2) (by positivity)
    refine ⟨fun j n => g (Y j n), hGA hg, ?_⟩
    apply (error_limsup_le N _ _ (a := ε / 2) (Eventually.of_forall fun j =>
      error_le_const N hN _ _ _ j fun n _ => ?_)).trans_lt (by linarith)
    have hp : ‖(f - g) (Y j n)‖ ≤ ‖f - g‖ := by
      simpa only [BoundedContinuousFunction.mkOfCompact_apply,
        BoundedContinuousFunction.norm_mkOfCompact] using
        (BoundedContinuousFunction.mkOfCompact (f - g)).norm_coe_le_norm (Y j n)
    exact hp.trans (by simpa [dist_eq_norm] using hdist.le)

theorem phaseApproximationTests_pi : PAClosureSpec.phaseApproximationTests_piStatement := by
  intro N hN k X hX ψ
  let B := 2 * ‖ψ‖
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine phaseApproximable_of_meanApprox N hN _ ⟨‖ψ‖, fun j n _ =>
    ψ.norm_coe_le_norm _⟩ fun ε hε => ?_
  obtain ⟨K, hK, htail⟩ := joint_tail_le N hN k X (fun i => (hX i).1)
    (ε / 2 / (B + 1)) (by positivity)
  let D := Metric.closedBall (0 : ℂ) K
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let Y : ℕ → ℕ → (Fin k → D) := fun j n i => clip K hK (X i j n)
  let f : C(Fin k → D, ℂ) :=
    ⟨fun x => ψ (fun i => x i), ψ.continuous.comp (continuous_pi fun i =>
      continuous_subtype_val.comp (continuous_apply i))⟩
  let coordinate (i : Fin k) : C(Fin k → D, ℂ) :=
    ⟨fun x => x i, continuous_subtype_val.comp (continuous_apply i)⟩
  refine ⟨fun j n => f (Y j n),
    pa_continuous_of_separatesPoints N hN Y (Set.range coordinate) ?_ ?_ f, ?_⟩
  · rintro _ ⟨i, rfl⟩
    let b : BoundedContinuousFunction D ℂ :=
      BoundedContinuousFunction.mkOfCompact ⟨Subtype.val, continuous_subtype_val⟩
    exact (hX i).2 (b.compContinuous (clip K hK))
  · intro x y hxy
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! h
      exact hxy (funext h)
    exact ⟨coordinate i, ⟨i, rfl⟩, fun h => hi (Subtype.ext h)⟩
  · apply (error_limsup_le N _ _ (a := ε / 2) (Eventually.of_forall fun j => ?_)).trans_lt
      (by linarith)
    let A : Set ℕ := ⋃ i, {n | K < ‖X i j n‖}
    calc
      _ ≤ B * (uniformPrefix (N j) (hN.1 j) : Measure ℕ).real A :=
        meanError_le_tail N hN _ _ j A B
          (fun n => (norm_sub_le _ _).trans (by
            dsimp [f, B]
            linarith [ψ.norm_coe_le_norm (fun i => X i j n),
              ψ.norm_coe_le_norm (fun i => (Y j n i : ℂ))]))
          (fun n hn => by
            change ψ (fun i => X i j n) = ψ (fun i => (Y j n i : ℂ))
            congr 1
            funext i
            exact (clip_eq K hK _ (le_of_not_gt fun hi =>
              hn (Set.mem_iUnion.mpr ⟨i, hi⟩))).symm)
      _ ≤ B * (ε / 2 / (B + 1)) := mul_le_mul_of_nonneg_left (htail j) hB
      _ ≤ ε / 2 := by
        rw [← mul_div_assoc, div_le_iff₀ (show 0 < B + 1 by positivity)]
        nlinarith

theorem phaseApproximationTests_of_compactSupport :
    PAClosureSpec.phaseApproximationTests_of_compactSupportStatement := by
  intro N hN X hX h ψ
  let B := 2 * ‖ψ‖
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine phaseApproximable_of_meanApprox N hN _ ⟨‖ψ‖, fun j n _ =>
    ψ.norm_coe_le_norm _⟩ fun ε hε => ?_
  obtain ⟨K, htail⟩ := real_tail_le N hN hX (ε / 2 / (B + 1)) (by positivity)
  obtain ⟨g, hg, _, hgs, hgr⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_closedBall (0 : ℂ) K) isClosed_empty (Set.disjoint_empty _)
  let φ : C(ℂ, ℂ) :=
    ⟨fun z => (g z : ℂ) * ψ z, (Complex.continuous_ofReal.comp g.continuous).mul ψ.continuous⟩
  have hφ : HasCompactSupport φ :=
    (hgs.comp_left (g := Complex.ofReal) Complex.ofReal_zero).mul_right
  refine ⟨fun j n => φ (X j n), h φ hφ, ?_⟩
  apply (error_limsup_le N _ _ (a := ε / 2) (Eventually.of_forall fun j => ?_)).trans_lt
    (by linarith)
  let A : Set ℕ := {n | K < ‖X j n‖}
  have hφB z : ‖φ z‖ ≤ ‖ψ‖ := by
    change ‖(g z : ℂ) * ψ z‖ ≤ ‖ψ‖
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hgr z).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hgr z).2).trans (ψ.norm_coe_le_norm z)
  calc
    _ ≤ B * (uniformPrefix (N j) (hN.1 j) : Measure ℕ).real A :=
      meanError_le_tail N hN _ _ j A B
        (fun n => (norm_sub_le _ _).trans (by
          dsimp [B]; linarith [ψ.norm_coe_le_norm (X j n), hφB (X j n)]))
        (fun n hn => by
          have hz : X j n ∈ Metric.closedBall (0 : ℂ) K := by
            simpa [Metric.mem_closedBall, dist_zero_right] using
              (le_of_not_gt hn : ‖X j n‖ ≤ K)
          change ψ (X j n) = (g (X j n) : ℂ) * ψ (X j n)
          rw [hg hz]
          simp)
    _ ≤ B * (ε / 2 / (B + 1)) := mul_le_mul_of_nonneg_left (htail j) hB
    _ ≤ ε / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ (show 0 < B + 1 by positivity)]
      nlinarith

theorem phaseApproximationTests_of_onePoint :
    PAClosureSpec.phaseApproximationTests_of_onePointStatement := by
  intro N hN X hX h
  refine phaseApproximationTests_of_compactSupport N hN X hX fun ψ hψ => ?_
  have hzero : ∀ᶠ z in coclosedCompact ℂ, ψ z = 0 :=
    Filter.Eventually.mono
      (hψ.isCompact.compl_mem_coclosedCompact_of_isClosed isClosed_closure)
      (fun _ hz => image_eq_zero_of_notMem_tsupport hz)
  let φ := OnePoint.continuousMapMk ψ 0 ((tendsto_congr' hzero).2 tendsto_const_nhds)
  exact h φ

end
end ArithmeticShiftLaws
