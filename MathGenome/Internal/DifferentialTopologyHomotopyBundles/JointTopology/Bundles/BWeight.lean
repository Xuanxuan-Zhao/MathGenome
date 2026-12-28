import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace JointTopology.Bundles
open Finset Function
universe u
variable {X : Type u} (t : ℕ → X → ℝ)

private theorem cut_pos (n : ℕ) : 0 < weightCut n := by
  unfold weightCut
  positivity

private theorem cut_sum (n : ℕ) :
    ∑ i ∈ range n, weightCut i = 1 / 4 - 2 * weightCut n := by
  induction n with
  | zero => norm_num [weightCut]
  | succ n ih =>
    rw [sum_range_succ, ih]
    unfold weightCut
    rw [show n + 1 + 3 = n + 3 + 1 by omega, pow_succ]
    ring

private noncomputable def partialD (n : ℕ) (x : X) : ℝ := ∑ i ∈ range n, reducedWeight t i x

private theorem exceeds (x : X) (hf : (support fun n => t n x).Finite)
    (hs : ∑ᶠ n, t n x = 1) : ∃ n, 1 / 2 < partialD t n x := by
  obtain ⟨m, hm⟩ := hf.bddAbove
  let n := m + 1
  have hsub : (support fun i => t i x) ⊆ (range n : Finset ℕ) :=
    fun _ hi => mem_range.mpr (Nat.lt_succ_of_le (hm hi))
  rw [finsum_eq_sum_of_support_subset _ hsub] at hs
  have h : ∑ i ∈ range n, (t i x - weightCut i) ≤ partialD t n x :=
    sum_le_sum fun _ _ => le_max_right _ _
  rw [sum_sub_distrib, hs, cut_sum] at h
  exact ⟨n, by linarith [cut_pos n]⟩

private theorem tail_zero {n i : ℕ} {x : X} (h : 1 / 2 < partialD t n x)
    (hi : n ≤ i) : partitionWeight t i x = 0 := by
  have hm : partialD t n x ≤ partialD t i x :=
    sum_le_sum_of_subset_of_nonneg (range_mono hi) fun _ _ _ => le_max_left _ _
  have hz : 1 / 2 - partialD t i x ≤ 0 := sub_nonpos.mpr (h.le.trans hm)
  change 2 * min (reducedWeight t i x) (max 0 (1 / 2 - partialD t i x)) = 0
  rw [max_eq_left hz, min_eq_right (show 0 ≤ reducedWeight t i x from le_max_left _ _), mul_zero]

private theorem truncate_step (a b : ℝ) (hb : 0 ≤ b) :
    2 * min (1/2) a + 2 * min b (max 0 (1/2 - a)) = 2 * min (1/2) (a+b) := by
  simp only [min_def, max_def]
  split_ifs <;> linarith

private theorem truncated (n : ℕ) (x : X) :
    ∑ i ∈ range n, partitionWeight t i x = 2 * min (1/2) (partialD t n x) := by
  induction n with
  | zero => norm_num [partialD]
  | succ n ih =>
    rw [sum_range_succ, ih]
    unfold partialD
    rw [sum_range_succ]
    exact truncate_step _ _ (le_max_left _ _)

theorem weightPartition : Expected.weightPartition.{u} := by
  intro X inst t ht _hn hf hs
  have hd (i : ℕ) : Continuous (reducedWeight t i) :=
    continuous_const.max ((ht i).sub continuous_const)
  have hp (n : ℕ) : Continuous (partialD t n) :=
    continuous_finsetSum (range n) (fun i _ => hd i)
  let f : ℕ → C(X, ℝ) := fun i =>
    ⟨partitionWeight t i, continuous_const.mul ((hd i).min
      (continuous_const.max (continuous_const.sub (hp i))))⟩
  have hlf : LocallyFinite (fun i => support (f i)) := by
    intro x
    obtain ⟨n, hn⟩ := exceeds t x (hf x) (hs x)
    refine ⟨{y | 1 / 2 < partialD t n y},
      (isOpen_lt continuous_const (hp n)).mem_nhds hn, (Set.finite_lt_nat n).subset ?_⟩
    rintro i ⟨y, hy, hy'⟩
    exact lt_of_not_ge fun hi => hy (tail_zero t hy' hi)
  have hsum (x : X) : ∑ᶠ i, f i x = 1 := by
    obtain ⟨n, hn⟩ := exceeds t x (hf x) (hs x)
    have hsub : (support fun i => f i x) ⊆ (range n : Finset ℕ) :=
      fun _ hi => mem_range.mpr (lt_of_not_ge fun h => hi (tail_zero t hn h))
    rw [finsum_eq_sum_of_support_subset _ hsub]
    change ∑ i ∈ range n, partitionWeight t i x = 1
    rw [truncated, min_eq_left hn.le]
    norm_num
  have hnn : 0 ≤ f := by
    intro i x
    change 0 ≤ partitionWeight t i x
    exact mul_nonneg (by norm_num) (le_min (le_max_left _ _) (le_max_left _ _))
  let ρ : PartitionOfUnity ℕ X Set.univ :=
    ⟨f, hlf, hnn, fun x _ => hsum x, fun x => (hsum x).le⟩
  have hclosed (i : ℕ) : tsupport (ρ i) ⊆ {x | weightCut i ≤ t i x} := by
    apply closure_minimal _ (isClosed_le continuous_const (ht i))
    intro x hx
    change weightCut i ≤ t i x
    by_contra! h
    apply hx
    change partitionWeight t i x = 0
    unfold partitionWeight reducedWeight
    rw [max_eq_left (sub_nonpos.mpr h.le), min_eq_left (le_max_left _ _), mul_zero]
  exact ⟨ρ, fun _ _ => rfl, hclosed, fun i _ hx => lt_of_lt_of_le (cut_pos i) (hclosed i hx)⟩

end JointTopology.Bundles
