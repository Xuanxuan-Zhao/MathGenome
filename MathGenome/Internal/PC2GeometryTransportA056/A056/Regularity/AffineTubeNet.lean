import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AffineTubeNet
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.PlaneData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Metric Set MeasureTheory Module
open scoped ENNReal
namespace A056

/-- Compare disjoint balls about projected points with one enclosing ball.
The indices can be arbitrary representatives of the projected points. -/
private theorem tubePacking {F ι : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (p : ι → F) (s : Finset ι) {δ r : ℝ}
    (hd : 0 < δ) (hdr : δ ≤ r)
    (hb : ∀ x ∈ s, ‖p x‖ < r)
    (hs : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → δ + δ ≤ dist (p x) (p y)) :
    (s.card : ℝ) * δ ^ finrank ℝ F ≤ (2 * r) ^ finrank ℝ F := by
  borelize F
  let μ : Measure F := Measure.addHaar
  have hr : 0 < 2 * r := by linarith
  have D : (s : Set ι).PairwiseDisjoint (fun x => ball (p x) δ) := by
    intro x hx y hy hxy
    exact ball_disjoint_ball (hs x hx y hy hxy)
  have sub : (⋃ x ∈ s, ball (p x) δ) ⊆ ball (0 : F) (2 * r) := by
    refine iUnion₂_subset fun x hx => ball_subset_ball' ?_
    rw [dist_zero_right]
    linarith [hb x hx]
  have h : (s.card : ℝ≥0∞) * ENNReal.ofReal (δ ^ finrank ℝ F) * μ (ball 0 1) ≤
      ENNReal.ofReal ((2 * r) ^ finrank ℝ F) * μ (ball 0 1) := by
    have h' := measure_mono (μ := μ) sub
    rw [measure_biUnion_finset D (fun _ _ => measurableSet_ball)] at h'
    simpa only [μ.addHaar_ball_of_pos _ hd, μ.addHaar_ball_of_pos _ hr,
      Finset.sum_const, nsmul_eq_mul, mul_assoc] using h'
  have h' := (ENNReal.mul_le_mul_iff_left
    (measure_ball_pos μ (0 : F) zero_lt_one).ne' measure_ball_lt_top.ne).1 h
  simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hd.le _)] using
    ENNReal.toReal_le_of_le_ofReal (pow_nonneg hr.le _) h'

private theorem tubeNetAux {F ι : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (p : ι → F) (S : Set ι) {δ r : ℝ}
    (hd : 0 < δ) (hdr : δ ≤ r) (hb : ∀ x ∈ S, ‖p x‖ < r) :
    ∃ s : Finset ι, (↑s : Set ι) ⊆ S ∧
      (s.card : ℝ) ≤ (2 * r / δ) ^ finrank ℝ F ∧
      ∀ x ∈ S, ∃ y ∈ s, dist (p x) (p y) < δ + δ := by
  classical
  let good (s : Finset ι) := (↑s : Set ι) ⊆ S ∧
    ∀ x ∈ s, ∀ y ∈ s, x ≠ y → δ + δ ≤ dist (p x) (p y)
  have bound (s : Finset ι) (hs : good s) :
      (s.card : ℝ) ≤ (2 * r / δ) ^ finrank ℝ F := by
    rw [div_pow, le_div_iff₀ (pow_pos hd _)]
    exact tubePacking p s hd hdr (fun x hx => hb x (hs.1 hx)) hs.2
  let C := {n : ℕ | ∃ s : Finset ι, good s ∧ s.card = n}
  have hC : C.Nonempty := ⟨0, ∅, by simp [good]⟩
  have hB : BddAbove C := by
    obtain ⟨n, hn⟩ := exists_nat_gt ((2 * r / δ) ^ finrank ℝ F)
    refine ⟨n, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact_mod_cast (bound s hs).trans hn.le
  obtain ⟨s, hs, he⟩ := Nat.sSup_mem hC hB
  refine ⟨s, hs.1, bound s hs, ?_⟩
  intro x hx
  by_contra! h
  have hxs : x ∉ s := by
    intro hxs
    have := h x hxs
    rw [dist_self] at this
    linarith
  have hi : good (insert x s) := by
    constructor
    · simpa only [Finset.coe_insert] using Set.insert_subset hx hs.1
    intro y hyi z hzi hyz
    rcases Finset.mem_insert.mp hyi with rfl | hy <;>
      rcases Finset.mem_insert.mp hzi with rfl | hz
    · exact (hyz rfl).elim
    · exact h z hz
    · rw [dist_comm]
      exact h y hy
    · exact hs.2 y hy z hz hyz
  have hle : (insert x s : Finset ι).card ≤ sSup C :=
    le_csSup hB ⟨_, hi, rfl⟩
  rw [Finset.card_insert_of_notMem hxs, he] at hle
  exact Nat.not_succ_le_self _ hle
theorem affineTubeNet :
  ∀ {N k : ℕ} (A : Set (E N)) (a b : E N) (V : G N k) {r η : ℝ},
    0 < r → 0 < η → η < 1 / 16 →
    (∀ x ∈ A ∩ Metric.ball a r, ‖perpProj V (x - b)‖ < η * r) →
    ∃ s : Finset (E N), (↑s : Set (E N)) ⊆ A ∩ Metric.ball a r ∧
      (s.card : ℝ) ≤ 16 ^ N / (4 * η) ^ k ∧
      (k = 0 → s.card ≤ 1) ∧
      ∀ x ∈ A ∩ Metric.ball a r, ∃ y ∈ s, dist x y < 4 * η * r := by
  intro N k A a b V r η hr hη hsmall ht
  let p : E N → V.val.range := fun x => ⟨V.val (x - a), x - a, rfl⟩
  have hb : ∀ x ∈ A ∩ ball a r, ‖p x‖ < r := by
    intro x hx
    change ‖V.val (x - a)‖ < r
    rw [plane_projection]
    apply lt_of_le_of_lt ((planeSubspace V).norm_starProjection_apply_le _)
    rw [← dist_eq_norm]
    exact hx.2
  obtain ⟨s, hs, hc, hcov⟩ := tubeNetAux p _ (mul_pos hη hr)
    (mul_le_of_le_one_left hr.le (by linarith : η ≤ 1)) hb
  rw [V.property.2] at hc
  refine ⟨s, hs, hc.trans ?_, ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity), ← mul_pow]
    have eq : 2 * r / (η * r) * (4 * η) = 8 := by
      field_simp
      <;> ring
    rw [eq]
    exact (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8) (by norm_num : (8 : ℝ) ≤ 16) k).trans
      (pow_le_pow_right₀ (by norm_num) (plane_dim_le V))
  · intro hk
    rw [hk, pow_zero] at hc
    exact_mod_cast hc
  intro x hx
  obtain ⟨y, hy, hxy⟩ := hcov x hx
  refine ⟨y, hy, ?_⟩
  change dist (V.val (x - a)) (V.val (y - a)) < _ at hxy
  rw [dist_eq_norm, ← map_sub, sub_sub_sub_cancel_right] at hxy
  have hn := norm_sub_le (perpProj V (x - b)) (perpProj V (y - b))
  rw [← map_sub, sub_sub_sub_cancel_right] at hn
  have he : V.val (x - y) + perpProj V (x - y) = x - y := by
    change V.val (x - y) + (x - y - V.val (x - y)) = _
    exact add_sub_cancel _ _
  have htri := norm_add_le (V.val (x - y)) (perpProj V (x - y))
  rw [he] at htri
  rw [dist_eq_norm]
  linarith [ht x hx, ht y (hs hy)]

end A056
