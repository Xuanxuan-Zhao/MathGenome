import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.SeminormMetric

open Filter Topology ExpandedFA.P1
namespace JointAnalysis.AN07.SeminormMetric
open SeminormMetricSpec
variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (p : ℕ → Seminorm 𝕜 E)

private noncomputable abbrev w (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n + 1)

private lemma wp (n : ℕ) : 0 < w n := by unfold w; positivity

private lemma wu (n : ℕ) : w n ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

private lemma term_le (x y : E) (n : ℕ) :
    w n * min 1 (p n (x - y)) ≤ distance p x y := by
  apply le_ciSup _ n
  use 1
  rintro _ ⟨k, rfl⟩
  exact (mul_le_of_le_one_right (wp k).le (min_le_left _ _)).trans (wu k)

private lemma small_coord (x y : E) (n : ℕ) (ε : ℝ)
    (h : distance p x y < w n * min 1 ε) : p n (x - y) < ε := by
  have h' := lt_of_mul_lt_mul_left ((term_le p x y n).trans_lt h) (wp n).le
  exact ((min_lt_iff.mp h').resolve_left (not_lt_of_ge (min_le_left _ _))).trans_le (min_le_right _ _)

private lemma triangle (x y z : E) :
    distance p x z ≤ distance p x y + distance p y z := by
  apply ciSup_le
  intro n
  refine le_trans ?_ (add_le_add (term_le p x y n) (term_le p y z n))
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (wp n).le
  have h := map_add_le_add (p n) (x-y) (y-z)
  rw [sub_add_sub_cancel] at h
  have h₁ := apply_nonneg (p n) (x-y)
  have h₂ := apply_nonneg (p n) (y-z)
  rw [min_def, min_def, min_def]
  split_ifs <;> linarith

private lemma invariant (x y z : E) :
    distance p (x + z) (y + z) = distance p x y := by
  simp only [distance, add_sub_add_right_eq_sub]

private noncomputable abbrev metric (hs : ∀ x, x ≠ 0 → ∃ n, p n x ≠ 0) : MetricSpace E where
  dist := distance p
  dist_self x := by simp [distance]
  dist_comm x y := by
    unfold distance
    exact iSup_congr fun n => by rw [map_sub_rev (p n) x y]
  dist_triangle := triangle p
  eq_of_dist_eq_zero := by
    intro x y h
    change distance p x y = 0 at h
    by_contra hne
    obtain ⟨n, hn⟩ := hs _ (sub_ne_zero.mpr hne)
    have hpos := lt_of_le_of_ne (apply_nonneg (p n) (x-y)) (Ne.symm hn)
    exact (mul_pos (wp n) (lt_min zero_lt_one hpos)).not_ge ((term_le p x y n).trans h.le)

private lemma small_distance (hm : Monotone p) {ε : ℝ} (he : 0 < ε) :
    ∃ N, ∀ x y, p N (x - y) < ε / 2 → distance p x y < ε := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (half_pos he)))
  refine ⟨N, fun x y h => lt_of_le_of_lt (ciSup_le fun n => ?_) (half_lt_self he)⟩
  change w n * min 1 (p n (x-y)) ≤ ε / 2
  rcases le_total n N with hn | hn
  · have hn' := Seminorm.le_def.mp (hm hn) (x-y)
    exact (mul_le_of_le_one_left (le_min zero_le_one (apply_nonneg _ _)) (wu n)).trans
      ((min_le_right _ _).trans (hn'.trans h.le))
  · exact (mul_le_of_le_one_right (wp n).le (min_le_left _ _)).trans
      (hN (n+1) (Nat.le_succ_of_le hn)).le

private lemma compatible [t : TopologicalSpace E] (hp : WithSeminorms p)
    (hm : Monotone p) (hs : ∀ x, x ≠ 0 → ∃ n, p n x ≠ 0) :
    (metric p hs).toUniformSpace.toTopologicalSpace = t := by
  apply TopologicalSpace.ext_iff_nhds.mpr
  intro x
  have conv (f : Filter E) := hp.tendsto_nhds (f := f) (@id E) x
  let := metric p hs
  apply le_antisymm
  · apply tendsto_id'.mp
    apply (conv _).mpr
    intro n ε he
    have h := (Metric.tendsto_nhds.mp (tendsto_id (x := @nhds E (metric p hs).toUniformSpace.toTopologicalSpace x))) _
      (mul_pos (wp n) (lt_min zero_lt_one he))
    exact h.mono fun y hy => small_coord p y x n ε hy
  · apply tendsto_id'.mp
    apply Metric.tendsto_nhds.mpr
    intro ε he
    obtain ⟨N, hN⟩ := small_distance p hm he
    exact ((conv _).mp tendsto_id N _ (half_pos he)).mono fun y hy => hN y x hy

theorem metricResult : MetricResult := by
  intro 𝕜 E _ _ _ t p hp hm hs
  let := hp.isTopologicalAddGroup
  let : MetricSpace E := (metric p hs).replaceTopology (compatible p hp hm hs).symm
  have hd : ∀ x y z : E, dist (x + z) (y + z) = dist x y := invariant p
  let : NormedAddCommGroup E :=
    { ‹AddCommGroup E›, ‹MetricSpace E› with
      norm := fun x => dist x 0
      dist_eq := by
        intro x y
        change dist x y = dist (-x + y) 0
        rw [← hd x y (-x), add_neg_cancel, add_comm y, dist_comm] }
  exact ⟨‹MetricSpace E›, rfl, IsUniformAddGroup.rightUniformSpace_eq.symm,
    fun x y => ⟨rfl, hd x y⟩⟩

private lemma late {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (P : ι → ι → Prop) :
    (∀ᶠ a : ι × ι in atTop, P a.1 a.2) ↔ ∃ i, ∀ j ≥ i, ∀ k ≥ i, P j k := by
  rw [eventually_atTop_prod_self]
  exact exists_congr fun _ => ⟨fun h j hj k hk => h j k hj hk,
    fun h j k hj hk => h j hj k hk⟩

theorem netTests : NetTests := by
  intro 𝕜 E ι _ _ _ _ _ _ _ p hp u
  constructor
  · intro x
    rw [hp.tendsto_nhds]
    apply forall_congr'
    intro n
    rw [Metric.tendsto_nhds]
    simp only [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (apply_nonneg (p n) _)]
  · let v : ι × ι → E := fun a => u a.1 - u a.2
    have hv : CauchyNet u ↔ Tendsto v atTop (𝓝 0) := by
      rw [tendsto_def]
      exact forall₂_congr fun U _ => (late fun j k => u j - u k ∈ U).symm
    rw [hv, hp.tendsto_nhds]
    simp only [sub_zero]
    exact forall₃_congr fun n ε _ => late fun j k => p n (u j - u k) < ε

end JointAnalysis.AN07.SeminormMetric
