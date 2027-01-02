import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.PathLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PC2D1.TOP01.PathLimit
open PathMesh Set Filter Topology
open scoped unitInterval
universe u
noncomputable section
variable {X : Type u} [MetricSpace X] {r : ℝ} {δ : ℕ → ℝ}
  {a b : X} {g : ℕ → Grid X}

private lemma tail_eq (r : ℝ) (n : ℕ) : tail r n = r / 4 / 2^n := by
  unfold tail
  rw [← tsum_geometric_two' (r / 4 / 2^n)]
  apply tsum_congr
  intro j
  unfold error
  rw [pow_add, pow_add]
  ring

private lemma tail_zero (r : ℝ) : Tendsto (tail r) atTop (𝓝 0) := by
  simp_rw [funext (tail_eq r)]
  exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))

private lemma split_tail (r : ℝ) (n : ℕ) :
    tail r n = error r n + tail r (n+1) := by
  rw [tail_eq, tail_eq, error, pow_add, pow_succ]
  ring

private def idx (G : Grid X) (t : I) := ⌊(t : ℝ) * G.count⌋₊
private def approx (g : ℕ → Grid X) (t : I) (n : ℕ) := (g n).value (idx (g n) t)

omit [MetricSpace X] in
private lemma idx_le (G : Grid X) (t : I) : idx G t ≤ G.count :=
  Nat.floor_le_of_le (mul_le_of_le_one_left (by positivity) t.property.2)

omit [MetricSpace X] in
private lemma bounds {G : Grid X} (h : 0 < G.count) (t : I) :
    G.point (idx G t) ≤ (t : ℝ) ∧ (t : ℝ) < G.point (idx G t + 1) := by
  have hp : (0 : ℝ) < G.count := by exact_mod_cast h
  unfold Grid.point idx
  rw [div_le_iff₀ hp, lt_div_iff₀ hp, Nat.cast_add, Nat.cast_one]
  exact ⟨Nat.floor_le (mul_nonneg t.property.1 hp.le), Nat.lt_floor_add_one _⟩

omit [MetricSpace X] in
private lemma idx_at {G : Grid X} (h : 0 < G.count) {t : I} {i : ℕ}
    (ht : (t : ℝ) = G.point i) : idx G t = i := by
  have hp : (0 : ℝ) < G.count := by exact_mod_cast h
  rw [idx, ht, Grid.point, div_mul_cancel₀ _ hp.ne', Nat.floor_natCast]

private lemma near_child (M : Mesh r δ a b g) (n i : ℕ) (hi : i < (g n).count)
    (t : I) (ht : (t : ℝ) ∈ Icc ((g n).point i) ((g n).point (i+1))) :
    dist (approx g t (n+1)) ((g n).value i) < error r n ∧
    dist (approx g t (n+1)) ((g n).value (i+1)) < error r n := by
  obtain ⟨k, S⟩ := M.step n
  have hp : (0 : ℝ) < (g (n+1)).count := by exact_mod_cast (M.level (n+1)).positive
  obtain ⟨hl, hu⟩ := ht
  rw [← (S.fixed i hi.le).1, Grid.point, div_le_iff₀ hp] at hl
  rw [← (S.fixed (i+1) hi).1, Grid.point, le_div_iff₀ hp, Nat.succ_mul] at hu
  have lo := Nat.le_floor hl
  have up := Nat.floor_le_of_le hu
  unfold approx idx
  generalize ⌊(t : ℝ) * (g (n+1)).count⌋₊ = j at *
  have H := S.near i hi (j-i*k) (by omega)
  rwa [Nat.add_sub_of_le lo] at H

private lemma fixed_step (M : Mesh r δ a b g) (n i : ℕ) (hi : i ≤ (g n).count)
    (t : I) (ht : (t : ℝ) = (g n).point i) :
    approx g t (n+1) = (g n).value i := by
  obtain ⟨k, S⟩ := M.step n
  rw [approx, idx_at (M.level (n+1)).positive (ht.trans (S.fixed i hi).1.symm),
    (S.fixed i hi).2]

private lemma step_dist (hr : 0 < r) (M : Mesh r δ a b g) (t : I) (n : ℕ) :
    dist (approx g t n) (approx g t (n+1)) ≤ error r n := by
  have h := bounds (M.level n).positive t
  rcases (idx_le (g n) t).eq_or_lt with e|l
  · have ht : (t : ℝ) = (g n).point (idx (g n) t) := by
      refine le_antisymm ?_ h.1
      have hp := (M.level n).positive
      rw [e, Grid.point, div_self (by positivity)]
      exact t.property.2
    rw [fixed_step M n _ e.le t ht, approx, dist_self, error]
    positivity
  · rw [dist_comm]
    exact (near_child M n _ l t ⟨h.1, h.2.le⟩).1.le

private lemma limit_exists [CompleteSpace X] (hr : 0 < r) (M : Mesh r δ a b g) (t : I) :
    ∃ x, Tendsto (approx g t) atTop (𝓝 x) ∧
      ∀ n, dist x (approx g t n) ≤ tail r n := by
  have bound (n m : ℕ) (h : n ≤ m) :
      dist (approx g t n) (approx g t m) + tail r m ≤ tail r n := by
    induction m, h using Nat.le_induction with
    | base => simp
    | succ m _ ih =>
      linarith [dist_triangle (approx g t n) (approx g t m) (approx g t (m+1)),
        step_dist hr M t m, split_tail r m]
  have weak (n m : ℕ) (h : n ≤ m) :
      dist (approx g t n) (approx g t m) ≤ tail r n := by
    have hp : 0 ≤ tail r m := by rw [tail_eq]; positivity
    linarith [bound n m h]
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_tendsto_0' _ weak (tail_zero r))
  refine ⟨x, hx, fun n => ?_⟩
  rw [dist_comm]
  exact le_of_tendsto (tendsto_const_nhds.dist hx) (eventually_atTop.2 ⟨n, weak n⟩)

private lemma stable (M : Mesh r δ a b g) (n i : ℕ) (hi : i ≤ (g n).count)
    (t : I) (ht : (t : ℝ) = (g n).point i) (m : ℕ) (hm : n ≤ m) :
    approx g t m = (g n).value i := by
  induction m, hm using Nat.le_induction with
  | base => rw [approx, idx_at (M.level n).positive ht]
  | succ m _ ih =>
    have aux : ∃ j, j ≤ (g m).count ∧ (t : ℝ) = (g m).point j := by
      clear ih
      induction m, ‹n ≤ m› using Nat.le_induction with
      | base => exact ⟨i, hi, ht⟩
      | succ l _ ih =>
        obtain ⟨j, hj, e⟩ := ih
        obtain ⟨k, S⟩ := M.step l
        exact ⟨j*k, S.count ▸ Nat.mul_le_mul_right k hj, e.trans (S.fixed j hj).1.symm⟩
    obtain ⟨j, hj, e⟩ := aux
    rw [fixed_step M m j hj t e]
    rwa [approx, idx_at (M.level m).positive e] at ih

private lemma dense_grid (M : Mesh r δ a b g) : Dense (endpoints g) := by
  apply Metric.dense_iff.mpr
  intro t ε he
  obtain ⟨n, hn⟩ := ((tail_zero 4).eventually (gt_mem_nhds he)).exists
  rw [tail_eq, show (4:ℝ)/4 = 1 by norm_num] at hn
  have hp : (0 : ℝ) < (g n).count := by exact_mod_cast (M.level n).positive
  obtain ⟨lo, up⟩ := bounds (M.level n).positive t
  have hn' := (M.level n).width.2.trans_lt hn
  let s : I := ⟨(g n).point (idx (g n) t),
    by exact ⟨by unfold Grid.point; positivity, lo.trans t.property.2⟩⟩
  refine ⟨s, ?_, n, idx (g n) t, idx_le _ _, rfl⟩
  change dist ((g n).point (idx (g n) t)) (t : ℝ) < ε
  rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr lo)]
  rw [Grid.point, Nat.cast_add, Nat.cast_one, add_div] at up
  unfold Grid.point
  linarith

private lemma cell_bound (M : Mesh r δ a b g) (f : I → X)
    (hf : ∀ t n, dist (f t) (approx g t n) ≤ tail r n)
    (n i : ℕ) (hi : i < (g n).count) (t : I)
    (ht : (t : ℝ) ∈ Icc ((g n).point i) ((g n).point (i+1))) :
    dist (f t) ((g n).value i) ≤ tail r n ∧
    dist (f t) ((g n).value (i+1)) ≤ tail r n := by
  obtain ⟨hl, hu⟩ := near_child M n i hi t ht
  rw [split_tail]
  constructor
  · exact (dist_triangle _ (approx g t (n+1)) _).trans
      ((add_le_add (hf t (n+1)) hl.le).trans_eq (add_comm _ _))
  · exact (dist_triangle _ (approx g t (n+1)) _).trans
      ((add_le_add (hf t (n+1)) hu.le).trans_eq (add_comm _ _))

private lemma close_ordered (M : Mesh r δ a b g) (f : I → X)
    (hf : ∀ t n, dist (f t) (approx g t n) ≤ tail r n)
    (n : ℕ) (s t : I) (hst : (s : ℝ) ≤ t)
    (h : dist s t < 1 / ((g n).count : ℝ)) :
    dist (f s) (f t) ≤ 2 * tail r n := by
  have hp : (0 : ℝ) < (g n).count := by exact_mod_cast (M.level n).positive
  have le : idx (g n) s ≤ idx (g n) t :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right hst hp.le)
  have upper : idx (g n) t ≤ idx (g n) s + 1 := by
    change dist (s : ℝ) (t : ℝ) < _ at h
    rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst),
      lt_div_iff₀ hp, sub_mul] at h
    have ht : (idx (g n) t : ℝ) ≤ (t : ℝ) * (g n).count :=
      Nat.floor_le (mul_nonneg t.property.1 hp.le)
    have hs : (s : ℝ) * (g n).count < (idx (g n) s : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hcast : (idx (g n) t : ℝ) < ((idx (g n) s + 2 : ℕ) : ℝ) := by
      push_cast
      linarith
    exact Nat.le_of_lt_succ (by exact_mod_cast hcast)
  rw [two_mul]
  refine (dist_triangle_right _ _ (approx g t n)).trans (add_le_add ?_ (hf t n))
  rcases le.eq_or_lt with e|l
  · unfold approx
    rw [← e]
    exact hf s n
  · have hi := l.trans_le (idx_le (g n) t)
    have B := bounds (M.level n).positive s
    unfold approx
    rw [show idx (g n) t = idx (g n) s + 1 by omega]
    exact (cell_bound M f hf n _ hi s ⟨B.1, B.2.le⟩).2

theorem exists_path : expected.{u} := by
  intro X instMetric instComplete r δ a b g hr M
  choose f hlim hf using limit_exists hr M
  have fixed (n i : ℕ) (hi : i ≤ (g n).count) (t : I)
      (ht : (t : ℝ) = (g n).point i) : f t = (g n).value i :=
    tendsto_nhds_unique_of_eventuallyEq (hlim t) tendsto_const_nhds
      (eventually_atTop.2 ⟨n, stable M n i hi t ht⟩)
  have close (n : ℕ) (s t : I) (h : dist s t < 1 / ((g n).count : ℝ)) :
      dist (f s) (f t) ≤ 2 * tail r n := by
    rcases le_total (s : ℝ) (t : ℝ) with hst|hts
    · exact close_ordered M f hf n s t hst h
    · rw [dist_comm] at h ⊢
      exact close_ordered M f hf n t s hts h
  have uc : UniformContinuous f := by
    apply Metric.uniformContinuous_iff.mpr
    intro ε he
    obtain ⟨n, hn⟩ := ((tail_zero r).eventually (gt_mem_nhds (half_pos he))).exists
    exact ⟨_, (M.level n).width.1, fun s t h =>
      (close n s t h).trans_lt (by linarith)⟩
  have left : f 0 = a :=
    (fixed 0 0 (Nat.zero_le _) 0 (by simp [Grid.point])).trans (M.level 0).left
  have right : f 1 = b := by
    have hp := (M.level 0).positive
    exact (fixed 0 _ le_rfl 1 (by simp [Grid.point, div_self (by positivity :
      ((g 0).count : ℝ) ≠ 0)])).trans (M.level 0).right
  let p : Path a b := ⟨⟨f, uc.continuous⟩, left, right⟩
  have ball (t : I) : dist (f t) a ≤ r / 4 := by
    have B := cell_bound M f hf 0 0 (M.level 0).positive t (by
      simp [Grid.point, M.start])
    simpa [tail_eq, (M.level 0).left] using B.1
  refine ⟨dense_grid M, p, uc.comp uniformContinuous_subtype_val, fixed,
    cell_bound M f hf, close, ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact ball t
  · apply Metric.diam_le_of_forall_dist_le (by positivity)
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
    change dist (f s) (f t) ≤ r / 2
    linarith [dist_triangle_right (f s) (f t) a, ball s, ball t]

end
end PC2D1.TOP01.PathLimit
