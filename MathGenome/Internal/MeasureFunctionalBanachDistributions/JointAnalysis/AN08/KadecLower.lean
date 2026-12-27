import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.KadecLower
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith

namespace JointAnalysis.AN08.KadecLower
open MeasureTheory Filter Finset
open scoped ENNReal unitInterval Topology RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private noncomputable def w (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

private lemma wp (n : ℕ) : 0 < w n := by unfold w; positivity

private lemma select (v : ℕ → H) (h : ∀ u : H, Tendsto (fun n => ⟪u, v n⟫) atTop (𝓝 0))
    {c : ℝ} (hc : 0 < c) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ i j, i ≠ j →
      |⟪v (k i), v (k j)⟫| ≤ c * w i * w j := by
  -- Track two increasing indices. The first sets the tolerance before choosing the second.
  let R (x y : ℕ × ℕ) := x.1 < y.1 ∧ x.2 < y.2 ∧
    |⟪v x.2, v y.2⟫| ≤ c * w x.1 * w y.1
  have step : ∀ s : Finset (ℕ × ℕ), (∀ x ∈ s, True) → ∃ y, True ∧ ∀ x ∈ s, R x y := by
    intro s _
    obtain ⟨m, hm⟩ := (s.image Prod.fst).exists_nat_subset_range
    have he : ∀ᶠ n in atTop, ∀ x ∈ s, R x (m,n) := by
      refine (eventually_all_finset s).mpr ?_
      intro x hx
      have ht := (h (v x.2)).abs
      rw [abs_zero] at ht
      filter_upwards [eventually_gt_atTop x.2,
        ht.eventually (gt_mem_nhds (mul_pos (mul_pos hc (wp x.1)) (wp m)))] with n hn hn'
      exact ⟨mem_range.mp (hm (mem_image_of_mem _ hx)), hn, le_of_lt hn'⟩
    obtain ⟨n, hn⟩ := he.exists
    exact ⟨(m,n), trivial, hn⟩
  obtain ⟨f, _, hf⟩ := exists_seq_of_forall_finset_exists (fun _ => True) R step
  have hm : StrictMono (fun i => (f i).1) := fun i j hij => (hf i j hij).1
  have hw (i : ℕ) : w (f i).1 ≤ w i :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (hm.id_le i)
  have aux (i j : ℕ) (hij : i < j) :
      |⟪v (f i).2, v (f j).2⟫| ≤ c * w i * w j :=
    (hf i j hij).2.2.trans (mul_le_mul (mul_le_mul_of_nonneg_left (hw i) hc.le)
      (hw j) (wp _).le (mul_pos hc (wp i)).le)
  refine ⟨fun i => (f i).2, fun i j hij => (hf i j hij).2.1, ?_⟩
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact aux i j hlt
  · rw [real_inner_comm, mul_right_comm]
    exact aux j i hgt

private lemma estimate (v : ℕ → H) {b : ℝ} (hb : 0 < b) (hv : ∀ n, b ≤ ‖v n‖)
    (h : ∀ i j, i ≠ j → |⟪v i, v j⟫| ≤ b ^ 2 / 8 * w i * w j)
    (s : Finset ℕ) (a : ℕ → ℝ) :
    b / 2 * Real.sqrt (∑ i ∈ s, a i ^ 2) ≤ ‖∑ i ∈ s, a i • v i‖ := by
  let A := ∑ i ∈ s, a i ^ 2
  have hA : 0 ≤ A := sum_nonneg fun i _ => sq_nonneg _
  have ha (i) (hi : i ∈ s) : a i ^ 2 ≤ A :=
    single_le_sum (f := fun j => a j ^ 2) (fun j _ => sq_nonneg _) hi
  -- Every coefficient product is bounded by A, and the weights sum to at most two.
  let C := A * (b ^ 2 / 8)
  have hc : 0 ≤ C := by unfold C; positivity
  have pt (i) (hi : i ∈ s) (j) (hj : j ∈ s) :
      (if j = i then b ^ 2 * a i ^ 2 else 0) ≤
        ⟪a i • v i, a j • v j⟫ + C * w i * w j := by
    rw [real_inner_smul_left, real_inner_smul_right]
    split
    · rename_i he
      subst j
      rw [real_inner_self_eq_norm_sq]
      apply le_add_of_le_of_nonneg _ (mul_nonneg (mul_nonneg hc (wp i).le) (wp i).le)
      have ht := mul_le_mul_of_nonneg_right ((sq_le_sq₀ hb.le (norm_nonneg _)).mpr (hv i))
        (sq_nonneg (a i))
      linarith
    · rename_i he
      have hp : |a i * a j| ≤ A := by
        rw [abs_le]
        constructor <;> nlinarith [ha i hi, ha j hj, sq_nonneg (a i - a j), sq_nonneg (a i + a j)]
      have ht := mul_le_mul hp (h i j (Ne.symm he)) (abs_nonneg _) hA
      rw [← abs_mul, abs_le] at ht
      unfold C
      linarith [ht.1]
  have total := sum_le_sum fun i hi => sum_le_sum fun j hj => pt i hi j hj
  have diag (i) (hi : i ∈ s) :
      (∑ j ∈ s, if j = i then b ^ 2 * a i ^ 2 else 0) = b ^ 2 * a i ^ 2 := by simp [hi]
  rw [sum_congr rfl diag, ← mul_sum] at total
  simp only [sum_add_distrib, ← inner_sum, ← sum_inner, real_inner_self_eq_norm_sq,
    ← mul_sum, ← sum_mul] at total
  have hw : (∑ i ∈ s, w i) ≤ 2 :=
    (summable_geometric_two.sum_le_tsum s (fun i _ => (wp i).le)).trans_eq
      hasSum_geometric_two.tsum_eq
  have hw0 : 0 ≤ ∑ i ∈ s, w i := sum_nonneg fun i _ => (wp i).le
  have err := mul_le_mul_of_nonneg_left ((sq_le_sq₀ hw0 (by norm_num)).mpr hw) hc
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  rw [mul_pow, Real.sq_sqrt hA]
  unfold C at err total
  unfold A at err total
  linarith [mul_nonneg (sq_nonneg b) hA]

theorem lower : Spec.lower := by
  intro p hp _
  let _ : Fact (1 ≤ p) := ⟨le_trans one_le_two hp.le⟩
  intro x _ hx b hb hv
  let T : Lp ℝ p (volume : Measure I) →ₗ[ℝ] Lp ℝ 2 (volume : Measure I) :=
    { toFun := intoTwo hp.le
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have bound (f : Lp ℝ p (volume : Measure I)) : ‖T f‖ ≤ 1 * ‖f‖ := by
    rw [one_mul, Lp.norm_def, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
      (eLpNorm_le_eLpNorm_of_exponent_le hp.le (f := ⇑f))
  let J := T.mkContinuous 1 bound
  have hw (u : Lp ℝ 2 (volume : Measure I)) :
      Tendsto (fun n => ⟪u, J (x n)⟫) atTop (𝓝 0) :=
    hx ((innerSL ℝ u).comp J)
  obtain ⟨k, hk, h⟩ := select (fun n => J (x n)) hw (c := b ^ 2 / 8) (by positivity)
  exact ⟨k, hk, estimate (fun i => J (x (k i))) hb (fun i => hv (k i)) h⟩

end JointAnalysis.AN08.KadecLower
