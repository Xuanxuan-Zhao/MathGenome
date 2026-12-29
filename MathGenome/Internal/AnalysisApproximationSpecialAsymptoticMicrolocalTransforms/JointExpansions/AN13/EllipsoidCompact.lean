import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.RCLike.Lemmas

open Filter Topology
namespace JointExpansions.AN13
universe u v

private theorem compactCoefficients (𝕜 : Type u) [RCLike 𝕜] (ι : Type) :
    IsCompact {x : ι → 𝕜 | Summable (fun j => ‖x j‖ ^ 2) ∧ (∑' j, ‖x j‖ ^ 2) ≤ 1} := by
  have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  have box : IsCompact {x : ι → 𝕜 | ∀ i, x i ∈ Metric.closedBall (0 : 𝕜) 1} :=
    isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  apply box.of_isClosed_subset
  · have eq : {x : ι → 𝕜 | Summable (fun j => ‖x j‖ ^ 2) ∧ (∑' j, ‖x j‖ ^ 2) ≤ 1} =
        ⋂ t : Finset ι, {x : ι → 𝕜 | ∑ i ∈ t, ‖x i‖ ^ 2 ≤ 1} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h t => (h.1.sum_le_tsum t (fun _ _ => sq_nonneg _)).trans h.2,
        fun h => ⟨summable_of_sum_le (fun _ => sq_nonneg _) h,
          Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) h⟩⟩
    rw [eq]
    exact isClosed_iInter fun t => isClosed_le (by fun_prop) continuous_const
  · intro x hx i
    have h := (hx.1.sum_le_tsum {i} (fun _ _ => sq_nonneg _)).trans hx.2
    rw [Metric.mem_closedBall, dist_zero_right]
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    simpa using h

private theorem compactDiagonal (𝕜 : Type u) {H : Type v} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    {ι : Type} (e : ι → H) (a : ι → ℝ) (he : Orthonormal 𝕜 e) (ha : ∀ j, 0 ≤ a j)
    (s : ℕ → Finset ι) (b : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n) (hl : Tendsto b atTop (𝓝 0))
    (hs : ∀ n j, j ∉ s n → a j ≤ b n) :
    let B := {x : ι → 𝕜 | Summable (fun j => ‖x j‖ ^ 2) ∧ (∑' j, ‖x j‖ ^ 2) ≤ 1}
    let f := fun (x : ι → 𝕜) (j : ι) => ((a j : 𝕜) * x j) • e j
    (∀ x ∈ B, Summable (f x) ∧ ∀ N : ℕ,
      ‖(∑' j, f x j) - (∑ j ∈ s N, f x j)‖ ≤ b N) ∧
    IsCompact ((fun x => ∑' j, f x j) '' B) := by
  classical
  intro B f
  have finiteBound (x) (hx : x ∈ B) (n) (t : Finset ι) (ht : Disjoint t (s n)) :
      ‖∑ j ∈ t, f x j‖ ≤ b n := by
    apply (sq_le_sq₀ (norm_nonneg _) (hb n)).mp
    let c := fun j => (a j : 𝕜) * x j
    have hn : ‖∑ j ∈ t, f x j‖ ^ 2 = ∑ j ∈ t, ‖c j‖ ^ 2 := by
      change ‖∑ j ∈ t, c j • e j‖ ^ 2 = _
      rw [@InnerProductSpace.norm_sq_eq_re_inner 𝕜 H, he.inner_sum c c t, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [RCLike.conj_mul]
      norm_cast
    rw [hn]
    calc
      _ ≤ ∑ j ∈ t, b n ^ 2 * ‖x j‖ ^ 2 := by
        refine Finset.sum_le_sum fun j hj => ?_
        simp only [c, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (ha j), mul_pow]
        exact mul_le_mul_of_nonneg_right
          ((sq_le_sq₀ (ha j) (hb n)).mpr (hs n j (Finset.disjoint_left.mp ht hj)))
          (sq_nonneg _)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_of_le_one_right (sq_nonneg _)
          ((hx.1.sum_le_tsum t (fun _ _ => sq_nonneg _)).trans hx.2)
  have conv (x) (hx : x ∈ B) : Summable (f x) := by
    refine summable_iff_vanishing_norm.mpr fun ε hε => ?_
    obtain ⟨n, hn⟩ := (hl.eventually (gt_mem_nhds hε)).exists
    exact ⟨s n, fun t ht => (finiteBound x hx n t ht).trans_lt hn⟩
  have tail (x) (hx : x ∈ B) (n) :
      ‖(∑' j, f x j) - (∑ j ∈ s n, f x j)‖ ≤ b n := by
    apply le_of_tendsto ((conv x hx).hasSum.sub_const (∑ j ∈ s n, f x j)).norm
    filter_upwards [eventually_ge_atTop (s n)] with t ht
    change ‖(∑ j ∈ t, f x j) - _‖ ≤ _
    rw [← Finset.sum_sdiff ht, add_sub_cancel_right]
    exact finiteBound x hx n _ (Finset.disjoint_left.mpr fun _ hj =>
      (Finset.mem_sdiff.mp hj).2)
  refine ⟨fun x hx => ⟨conv x hx, tail x hx⟩, (compactCoefficients 𝕜 ι).image_of_continuousOn ?_⟩
  have hu : TendstoUniformlyOn (fun n x => ∑ j ∈ s n, f x j)
      (fun x => ∑' j, f x j) atTop B := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [hl.eventually (gt_mem_nhds hε)] with n hn x hx
    rw [dist_eq_norm]
    exact (tail x hx n).trans_lt hn
  apply hu.continuousOn
  exact Frequently.of_forall fun n => Continuous.continuousOn (by unfold f; fun_prop)

theorem ellipsoidCompact :
  ∀ (𝕜 : Type u) (H : Type v) [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (e : ℕ → H) (a : ℕ → ℝ),
    Orthonormal 𝕜 e → (∀ j, 0 ≤ a j) → Antitone a → Tendsto a atTop (𝓝 0) →
    let B := {x : ℕ → 𝕜 | Summable (fun j => ‖x j‖ ^ 2) ∧ (∑' j, ‖x j‖ ^ 2) ≤ 1}
    let f := fun (x : ℕ → 𝕜) (j : ℕ) => ((a j : 𝕜) * x j) • e j
    (∀ x ∈ B, Summable (f x) ∧ ∀ N : ℕ,
      ‖(∑' j, f x j) - (∑ j ∈ Finset.range N, f x j)‖ ≤
        a N) ∧
    IsCompact ((fun x => ∑' j, f x j) '' B) := by
  intro 𝕜 H _ _ _ _ e a he ha hm hl
  exact compactDiagonal 𝕜 e a he ha Finset.range a ha hl
    (fun n j hj => hm (le_of_not_gt (mt Finset.mem_range.mpr hj)))

theorem finiteEllipsoidCompact :
  ∀ (𝕜 : Type u) (H : Type v) [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (m : ℕ) (e : Fin m → H) (a : Fin m → ℝ),
    Orthonormal 𝕜 e → (∀ j, 0 ≤ a j) → Antitone a →
    let B := {x : Fin m → 𝕜 | Summable (fun j => ‖x j‖ ^ 2) ∧ (∑' j, ‖x j‖ ^ 2) ≤ 1}
    let f := fun (x : Fin m → 𝕜) (j : Fin m) => ((a j : 𝕜) * x j) • e j
    (∀ x ∈ B, Summable (f x) ∧ ∀ N : ℕ,
      ‖(∑' j, f x j) - (∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < N), f x j)‖ ≤
        if h : N < m then a ⟨N, h⟩ else 0) ∧
    IsCompact ((fun x => ∑' j, f x j) '' B) := by
  intro 𝕜 H _ _ _ _ m e a he ha hm
  let b := fun n : ℕ => if h : n < m then a ⟨n, h⟩ else 0
  refine compactDiagonal 𝕜 e a he ha
    (fun n => Finset.univ.filter (fun j : Fin m => j.val < n)) b ?_ ?_ ?_
  · intro n
    unfold b
    split
    · exact ha _
    · exact le_rfl
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop m] with n hn
    simp [b, Nat.not_lt.mpr hn]
  · intro n j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
    rw [show b n = a ⟨n, lt_of_le_of_lt hj j.isLt⟩ from dif_pos _]
    exact hm (Fin.le_def.mpr hj)

end JointExpansions.AN13
