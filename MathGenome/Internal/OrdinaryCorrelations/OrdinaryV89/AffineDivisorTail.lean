import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineAbsTail
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.WindowDefs
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineDivisorTail
import Mathlib.Algebra.BigOperators.Intervals

open Filter
open scoped BigOperators

namespace OrdinaryV89

private noncomputable def reciprocalSum (f : ℕ → ℝ) (a b : ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f n / (n : ℝ)

private theorem reciprocalSum_mono (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    {a b c : ℝ} (hbc : b ≤ c) :
    reciprocalSum f a b ≤ reciprocalSum f a c := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.Ioc_subset_Ioc_right (Nat.floor_mono hbc)
  · exact fun n _ _ => div_nonneg (hf n) (Nat.cast_nonneg n)

/-- Bound a single dyadic interval by applying the prefix estimate after translation. -/
private theorem reciprocalSum_translate_dyadic
    (F : ℕ → ℝ) (hF : ∀ n, 0 ≤ F n) (T : ℝ) (hT : 0 ≤ T)
    (hprefix : ∀ y : ℝ, 0 ≤ y → (∑ n ∈ prefixIndices y, F n) ≤ y * T)
    (i : ℕ) {a : ℝ} (ha : 0 < a) (hi : (i : ℝ) ≤ a) :
    reciprocalSum (fun n => F (n + i)) a (2 * a) ≤ 3 * T := by
  let s := Finset.Ioc ⌊a⌋₊ ⌊2 * a⌋₊
  let shift : ℕ ↪ ℕ := ⟨fun n => n + i, fun _ _ h => Nat.add_right_cancel h⟩
  have hsub : s.map shift ⊆ prefixIndices (2 * a + i) := by
    rintro u hu
    obtain ⟨n, hn, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨hleft, hright⟩ := Finset.mem_Ioc.mp hn
    have hnpos : 0 < n := (Nat.zero_le _).trans_lt hleft
    change n + i ∈ prefixIndices (2 * a + i)
    apply (mem_prefixIndices _ _).mpr
    refine ⟨Nat.lt_of_lt_of_le hnpos (Nat.le_add_right n i), ?_⟩
    rw [Nat.cast_add]
    exact add_le_add ((Nat.le_floor_iff (by positivity)).mp hright) le_rfl
  calc
    reciprocalSum (fun n => F (n + i)) a (2 * a)
        ≤ ∑ n ∈ s, F (n + i) / a := by
      apply Finset.sum_le_sum
      intro n hn
      have hleft := (Finset.mem_Ioc.mp hn).1
      exact div_le_div_of_nonneg_left (hF _) ha
        ((Nat.floor_lt ha.le).mp hleft).le
    _ = (∑ n ∈ s.map shift, F n) / a := by
      simp only [div_eq_mul_inv, Finset.sum_mul, Finset.sum_map]
      rfl
    _ ≤ (∑ n ∈ prefixIndices (2 * a + i), F n) / a := by
      exact div_le_div_of_nonneg_right
        (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hF n)) ha.le
    _ ≤ ((2 * a + i) * T) / a :=
      div_le_div_of_nonneg_right (hprefix _ (by positivity)) ha.le
    _ ≤ 3 * T := by
      apply (div_le_iff₀ ha).mpr
      calc
        (2 * a + i) * T ≤ (2 * a + a) * T :=
          mul_le_mul_of_nonneg_right (add_le_add le_rfl hi) hT
        _ = 3 * T * a := by ring

private theorem reciprocalSum_translate_pow_two
    (F : ℕ → ℝ) (hF : ∀ n, 0 ≤ F n) (T : ℝ) (hT : 0 ≤ T)
    (hprefix : ∀ y : ℝ, 0 ≤ y → (∑ n ∈ prefixIndices y, F n) ≤ y * T)
    (i : ℕ) {x : ℝ} (hx : 0 < x) (hi : (i : ℝ) ≤ x) (k : ℕ) :
    reciprocalSum (fun n => F (n + i)) x (2 ^ k * x) ≤ (k : ℝ) * (3 * T) := by
  induction k with
  | zero => simp [reciprocalSum]
  | succ k ih =>
    let a : ℝ := 2 ^ k * x
    have hxa : x ≤ a := by
      simpa [a] using mul_le_mul_of_nonneg_right
        (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k)) hx.le
    have ha : 0 < a := hx.trans_le hxa
    have hright : (2 : ℝ) ^ (k + 1) * x = 2 * a := by
      rw [pow_succ]
      dsimp [a]
      ring
    rw [hright]
    have hsplit : reciprocalSum (fun n => F (n + i)) x (2 * a) =
        reciprocalSum (fun n => F (n + i)) x a +
          reciprocalSum (fun n => F (n + i)) a (2 * a) := by
      exact (Finset.sum_Ioc_consecutive _ (Nat.floor_mono hxa)
        (Nat.floor_mono (show a ≤ 2 * a by linarith))).symm
    rw [hsplit, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add ih (reciprocalSum_translate_dyadic F hF T hT hprefix i ha (hi.trans hxa))

/-- The shifted divisor tail has a uniformly bounded logarithmic limsup
(paper.tex, lines 3317–3329). -/
theorem limsup_logAverage_absoluteDivisorTail :
    AffineDivisorTailSpec.limsupLogAverageAbsoluteDivisorTailStatement := by
  intro w hw D hD i R hR
  let F := absoluteDivisorTail w D
  let T := ∑' d : ℕ, if D < d then ‖w d‖ / (d : ℝ) else 0
  have hF (n : ℕ) : 0 ≤ F n := Finset.sum_nonneg fun d _ => norm_nonneg (w d)
  have hT : 0 ≤ T := by
    apply tsum_nonneg
    intro d
    split <;> positivity
  have hprefix (y : ℝ) (hy : 0 ≤ y) : (∑ n ∈ prefixIndices y, F n) ≤ y * T := by
    obtain ⟨heq, hle⟩ := sum_absoluteDivisorTail w hw D hD y hy
    exact heq.le.trans hle
  have hRpos : 0 < R := by linarith
  have hlogR : 0 < log R := Real.log_pos (by linarith)
  have hlog2 : 0 < log 2 := Real.log_pos (by norm_num)
  let q := log R / log 2
  let k := ⌈q⌉₊
  have hq : 1 ≤ q := by
    apply (le_div_iff₀ hlog2).mpr
    simpa using (Real.log_le_log_iff (by norm_num : (0 : ℝ) < 2) hRpos).mpr hR
  have hRpow : R ≤ (2 : ℝ) ^ k := by
    apply (Real.log_le_log_iff hRpos (by positivity)).mp
    rw [Real.log_pow]
    exact (div_le_iff₀ hlog2).mp (Nat.le_ceil q)
  have hk : (k : ℝ) ≤ 2 * q := by
    have := Nat.ceil_lt_add_one (show 0 ≤ q by linarith)
    change (k : ℝ) < q + 1 at this
    linarith
  apply limsup_le_of_le
  · apply isCoboundedUnder_le_of_le (atTop : Filter ℝ) (x := 0)
    intro x
    rw [logAverage_mul x R hRpos.ne']
    exact div_nonneg (Finset.sum_nonneg (fun n _ => div_nonneg (hF _) (Nat.cast_nonneg n)))
      hlogR.le
  · filter_upwards [eventually_ge_atTop (max 1 (i : ℝ))] with x hx
    have hxpos : 0 < x := zero_lt_one.trans_le ((le_max_left _ _).trans hx)
    have hix : (i : ℝ) ≤ x := (le_max_right _ _).trans hx
    rw [logAverage_mul x R hRpos.ne']
    change reciprocalSum (fun n => F (n + i)) x (R * x) / log R ≤ (6 / log 2) * T
    apply (div_le_iff₀ hlogR).mpr
    calc
      reciprocalSum (fun n => F (n + i)) x (R * x)
          ≤ reciprocalSum (fun n => F (n + i)) x (2 ^ k * x) :=
        reciprocalSum_mono _ (fun n => hF (n + i))
          (mul_le_mul_of_nonneg_right hRpow hxpos.le)
      _ ≤ (k : ℝ) * (3 * T) :=
        reciprocalSum_translate_pow_two F hF T hT hprefix i hxpos hix k
      _ ≤ (2 * q) * (3 * T) := mul_le_mul_of_nonneg_right hk (by positivity)
      _ = (6 / log 2) * T * log R := by dsimp [q]; ring

end OrdinaryV89
