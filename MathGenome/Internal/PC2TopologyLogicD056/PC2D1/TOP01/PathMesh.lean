import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.PathMesh
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.G1_6
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.G3_3
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace PC2D1.TOP01.PathMesh
universe u
variable {X : Type u} [MetricSpace X]
open Metric

private theorem threshold_exists (X : Type u) [MetricSpace X] [CompactSpace X]
    [LocallyConnectedSpace X] {ε : ℝ} (he : 0 < ε) : ∃ d, Threshold X ε d := by
  have localCover (x : X) : ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsConnected U ∧ diam U < ε := by
    obtain ⟨U, ⟨ho, hx, hc⟩, hs⟩ :=
      (locallyConnectedSpace_iff_hasBasis_isOpen_isConnected.mp
        (inferInstance : LocallyConnectedSpace X) x).mem_iff.mp
          (ball_mem_nhds x (show 0 < ε/3 by positivity))
    have hu : U ⊆ ball x (ε/3) := hs
    refine ⟨U, ho, hx, hc, ?_⟩
    exact ((diam_mono hu isBounded_ball).trans (diam_ball (by positivity))).trans_lt (by linarith)
  choose U hU using localCover
  obtain ⟨d, hd, h⟩ := lebesgueNumber U ⟨fun x => ⟨x, (hU x).2.1⟩, fun x => (hU x).1⟩
  refine ⟨min d ε, lt_min hd he, min_le_right _ _, ?_⟩
  intro x y hxy
  obtain ⟨i, hi⟩ := h {x,y} ⟨x, by simp⟩ (by
    rw [diam_pair]
    exact hxy.trans_le (min_le_left _ _))
  exact ⟨U i, (hU i).1, (hU i).2.2.1, (hU i).2.2.2, hi (by simp), hi (by simp)⟩

private theorem padded [CompactSpace X] {ε d t : ℝ} (hd : Threshold X ε d)
    (ht : 0 < t) (x y : X) (hxy : dist x y < d) :
    ∃ (m : ℕ) (f : ℕ → X), f 0 = x ∧ (∀ j ≥ m, f j = y) ∧
      (∀ j, dist (f j) (f (j+1)) < t) ∧
      ∀ j, dist (f j) x < ε ∧ dist (f j) y < ε := by
  obtain ⟨U, _, hc, hu, hx, hy⟩ := hd.2.2 x y hxy
  let b : U := ⟨y, hy⟩
  obtain ⟨l, h₀, h₁, hl⟩ := finiteChains hc ht ⟨x,hx⟩ b
  rw [List.head?_eq_getElem?] at h₀
  rw [List.getLast?_eq_getElem?] at h₁
  let f (j : ℕ) : U := l[j]?.getD b
  have last (j : ℕ) (hj : l.length - 1 ≤ j) : f j = b := by
    by_cases h : l.length ≤ j
    · simp [f, List.getElem?_eq_none h]
    · rw [show j = l.length - 1 by omega]
      simp [f, h₁]
  refine ⟨l.length - 1, fun j => (f j).val, by simp [f, h₀],
    fun j hj => congrArg Subtype.val (last j hj), ?_, ?_⟩
  · intro j
    change dist (f j) (f (j+1)) < t
    by_cases hj : j+1 < l.length
    · simpa [f, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (show j < l.length by omega)]
        using List.isChain_iff_getElem.mp hl j hj
    · rw [last j (by omega), last (j+1) (by omega), dist_self]
      exact ht
  · intro j
    have hb := isCompact_univ.isBounded.subset (Set.subset_univ U)
    exact ⟨(dist_le_diam_of_mem hb (f j).property hx).trans_lt hu,
      (dist_le_diam_of_mem hb (f j).property hy).trans_lt hu⟩

private theorem refine_level [CompactSpace X] {δ : ℕ → ℝ} {a b : X}
    {n : ℕ} {g : Grid X} {ε : ℝ} (hd : Threshold X ε (δ n))
    (ht : 0 < δ (n+1)) (hg : Level δ a b n g) :
    ∃ h : Grid X, Level δ a b (n+1) h ∧ ∃ k, Subdivision ε g h k := by
  let y (i : ℕ) := if i < g.count then g.value (i+1) else g.value i
  have close (i : ℕ) : dist (g.value i) (y i) < δ n := by
    unfold y
    split
    · exact hg.close i ‹_›
    · rw [dist_self]
      exact hd.1
  choose m f hf using fun i => padded hd ht _ _ (close i)
  let k := (Finset.range g.count).sup m + 2
  have hk : 2 ≤ k := Nat.le_add_left _ _
  have kp : 0 < k := by omega
  let h : Grid X := ⟨g.count*k, fun p => f (p/k) (p%k)⟩
  have inside (i j : ℕ) (hj : j < k) : h.value (i*k+j) = f i j := by
    change f ((i*k+j)/k) ((i*k+j)%k) = _
    rw [Nat.mul_comm i k, Nat.mul_add_div kp, Nat.mul_add_mod,
      Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj, Nat.add_zero]
  have fixed (i : ℕ) : h.value (i*k) = g.value i := by
    simpa using (inside i 0 kp).trans (hf i).1
  have block (i : ℕ) (hi : i < g.count) (j : ℕ) (hj : j ≤ k) :
      h.value (i*k+j) = f i j := by
    rcases hj.eq_or_lt with rfl | hj'
    · have hm : m i ≤ k :=
        (Finset.le_sup (f := m) (Finset.mem_range.mpr hi)).trans (Nat.le_add_right _ _)
      rw [← Nat.succ_mul, fixed, (hf i).2.1 k hm]
      simp [y, hi]
    · exact inside i j hj'
  have gp := hg.positive
  have hp : 0 < h.count := Nat.mul_pos gp kp
  refine ⟨h, ⟨hp, ⟨by positivity, ?_⟩, ?_, ?_, ?_⟩, k, hk, rfl, ?_, ?_⟩
  · have low : (2:ℝ)^n ≤ g.count := by
      by_contra! hlt
      exact (not_lt_of_ge hg.width.2) (one_div_lt_one_div_of_lt (by positivity) hlt)
    apply one_div_le_one_div_of_le (by positivity)
    change (2:ℝ)^(n+1) ≤ (↑(g.count*k) : ℝ)
    rw [pow_succ, Nat.cast_mul]
    exact mul_le_mul low (by exact_mod_cast hk) (by norm_num) (by positivity)
  · simpa using (fixed 0).trans hg.left
  · exact (fixed g.count).trans hg.right
  · intro p hp'
    have hi := (Nat.div_lt_iff_lt_mul kp).mpr (show p < g.count*k from hp')
    have hj := Nat.mod_lt p kp
    have H := (hf (p/k)).2.2.1 (p%k)
    rw [← block _ hi _ hj.le, ← block _ hi _ (Nat.succ_le_of_lt hj),
      Nat.add_succ, Nat.div_add_mod'] at H
    exact H
  · intro i _
    refine ⟨?_, fixed i⟩
    simp only [Grid.point, h, Nat.cast_mul]
    field_simp
  · intro i hi j hj
    rw [block i hi j hj]
    simpa [y, hi] using (hf i).2.2.2 j

/-- The grids use a common subdivision factor at each level, by padding
each finite chain with copies of its terminal point. -/
theorem exists_mesh : expected.{u} := by
  intro X instMetric instCompact instLocal r hr
  choose δ hd using fun n => threshold_exists X (ε := error r n) (by
    unfold error
    positivity)
  refine ⟨δ, hd, ?_⟩
  intro a b hab
  let base : Grid X := ⟨1, fun i => if i = 0 then a else b⟩
  have init : Level δ a b 0 base := by
    refine ⟨Nat.zero_lt_one, by simp [base], rfl, rfl, ?_⟩
    intro i hi
    change i < 1 at hi
    rw [show i = 0 by omega]
    exact hab
  let L (n : ℕ) := {g : Grid X // Level δ a b n g}
  have nextGrid (n : ℕ) (g : L n) :
      ∃ h : L (n+1), ∃ k, Subdivision (error r n) g.val h.val k := by
    obtain ⟨h, hh, step⟩ := refine_level (hd n) (hd (n+1)).1 g.property
    exact ⟨⟨h, hh⟩, step⟩
  let seq : ∀ n, L n := Nat.rec (motive := L) ⟨base, init⟩
    (fun n g => (nextGrid n g).choose)
  exact ⟨fun n => (seq n).val, rfl, fun n => (seq n).property,
    fun n => (nextGrid n (seq n)).choose_spec⟩

end PC2D1.TOP01.PathMesh
