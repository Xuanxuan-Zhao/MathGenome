import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.DenseInverse
import Mathlib.Analysis.SpecificLimits.Basic

open Filter Topology TopologicalSpace
namespace FourVolumes.AN05

section
variable {X : ℕ → Type*} [∀ i, Zero (X i)] (f : ∀ i, X (i+1) → X i)

/-- Downward substitution from a prescribed last entry. -/
private def row : (n : ℕ) → X n → ∀ i, X i
  | 0, x => Function.update (fun _ => 0) 0 x
  | n+1, x => Function.update (row n (f n x)) (n+1) x

private lemma row_last (n : ℕ) (x : X n) : row f n x n = x := by
  cases n <;> simp [row]

private lemma row_prev (n : ℕ) (x : X (n+1)) (i : ℕ) (hi : i ≤ n) :
    row f (n+1) x i = row f n (f n x) i := by
  rw [row, Function.update_of_ne (by omega : i ≠ n+1)]

private lemma row_eq (n : ℕ) (x : X n) (i : ℕ) (hi : i < n) :
    row f n x i = f i (row f n x (i+1)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [row_prev f n x i (by omega)]
    by_cases e : i = n
    · subst i
      rw [row_last, row_last]
    rw [row_prev f n x (i+1) (by omega)]
    exact ih _ (by omega)

private lemma row_cont [∀ i, TopologicalSpace (X i)] (hf : ∀ i, Continuous (f i))
    (n i : ℕ) (hi : i ≤ n) : Continuous (fun x => row f n x i) := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := by omega
    simp only [row_last]
    exact continuous_id
  | succ n ih =>
    by_cases e : i = n+1
    · subst i
      simp only [row_last]
      exact continuous_id
    have h : i ≤ n := by omega
    simp only [row_prev f n _ i h]
    exact (ih h).comp (hf n)

variable [∀ i, MetricSpace (X i)] [∀ i, CompleteSpace (X i)]

private lemma solveNear (hf : ∀ i, Continuous (f i)) (hd : ∀ i, DenseRange (f i))
    (j : ℕ) (x : X j) {C : ℝ} (hC : 0 < C) :
    ∃ b : ∀ i, X i, (∀ i, b i = f i (b (i+1))) ∧ dist x (b j) ≤ C := by
  have step (n : ℕ) (y : X (j+n)) : ∃ z : X (j+n+1), ∀ i ≤ j+n,
      dist (row f (j+n) y i) (row f (j+n+1) z i) ≤ C / 2 / 2 ^ n := by
    have near : ∀ᶠ w in 𝓝 y, ∀ i ∈ Set.Iic (j+n),
        dist (row f (j+n) y i) (row f (j+n) w i) ≤ C / 2 / 2 ^ n := by
      apply (eventually_all_finite (Set.finite_Iic _)).2
      intro i hi
      have ht := (continuous_const.dist (row_cont f hf (j+n) i hi) :
        Continuous (fun w => dist (row f (j+n) y i) (row f (j+n) w i)))
      apply (ht.continuousAt.eventually (ge_mem_nhds _))
      simp only [dist_self]
      positivity
    obtain ⟨_, hw, z, rfl⟩ := mem_closure_iff_nhds.mp (hd (j+n) y) _ near
    refine ⟨z, fun i hi => ?_⟩
    rw [row_prev f _ _ i hi]
    exact hw i hi
  choose nextVal hnext using step
  let v : (n : ℕ) → X (j+n) := Nat.rec (motive := fun n => X (j+n)) x nextVal
  let u (i n : ℕ) := row f (j+n) (v n) i
  have bound (i n : ℕ) (hi : i ≤ j+n) :
      dist (u i n) (u i (n+1)) ≤ C / 2 / 2 ^ n := hnext n (v n) i hi
  have conv (i : ℕ) : ∃ a, Tendsto (u i) atTop (𝓝 a) := by
    have hc : CauchySeq (fun n => u i (n+i)) := by
      apply cauchySeq_of_le_geometric_two (C := C)
      intro n
      rw [show n+1+i = n+i+1 by omega]
      exact (bound i (n+i) (by omega)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ (by norm_num) (by omega)))
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hc
    exact ⟨a, (tendsto_add_atTop_iff_nat i).mp ha⟩
  choose b hb using conv
  refine ⟨b, ?_, ?_⟩
  · intro i
    apply tendsto_nhds_unique_of_eventuallyEq (hb i) ((hf i).continuousAt.tendsto.comp (hb (i+1)))
    filter_upwards [eventually_gt_atTop i] with n hn
    exact row_eq f (j+n) (v n) i (by omega)
  · have h := dist_le_of_le_geometric_two_of_tendsto₀
      (fun n => bound j n (by omega)) (hb j)
    have h0 : u j 0 = x := row_last f j x
    rwa [h0] at h
end

theorem denseInverse : DenseInverseSpec := by
  intro X _ _ _ _ r hr hd
  let := fun i => upgradeIsCompletelyMetrizable (X i)
  constructor
  · intro a
    let f (i : ℕ) (y : X (i+1)) := a i + r i y
    have hf (i : ℕ) : Continuous (f i) := continuous_const.add (hr i)
    have hfd (i : ℕ) : DenseRange (f i) := by
      have ht : Continuous (fun z : X i => a i + z) := continuous_const.add continuous_id
      have hs : Function.Surjective (fun z : X i => a i + z) :=
        fun y => ⟨-a i + y, add_neg_cancel_left _ _⟩
      exact hs.denseRange.comp (hd i) ht
    obtain ⟨b, hb, _⟩ := solveNear f hf hfd 0 0 zero_lt_one
    refine ⟨b, funext fun i => ?_⟩
    exact sub_eq_iff_eq_add.mpr (hb i)
  · intro j
    apply Metric.denseRange_iff.mpr
    intro x ε hε
    obtain ⟨b, hb, h⟩ := solveNear r hr hd j x (half_pos hε)
    exact ⟨⟨b, hb⟩, h.trans_lt (half_lt_self hε)⟩

end FourVolumes.AN05
