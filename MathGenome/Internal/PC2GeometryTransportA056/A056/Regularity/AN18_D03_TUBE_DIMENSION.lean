import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_D03_TUBE_DIMENSION
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AffineTubeNet
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C01_HAUSDORFF

open Metric Filter MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal NNReal Topology
namespace A056

private theorem refineBalls {N : ℕ} {A : Set (E N)} {r₀ q M : ℝ}
    (hr : 0 < r₀) (hq : 0 < q) (hq1 : q < 1) (hM : 0 ≤ M)
    (step : ∀ a ∈ A, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∃ t : Finset (E N), (↑t : Set (E N)) ⊆ A ∧ (t.card : ℝ) ≤ M ∧
        ∀ x ∈ A ∩ ball a r, ∃ y ∈ t, dist x y < q * r)
    (a : E N) (ha : a ∈ A) (n : ℕ) :
    ∃ s : Finset (E N), (↑s : Set (E N)) ⊆ A ∧ (s.card : ℝ) ≤ M ^ n ∧
      ∀ x ∈ A ∩ ball a r₀, ∃ y ∈ s, dist x y < q ^ n * r₀ := by
  classical
  induction n with
  | zero =>
    refine ⟨{a}, by simpa using ha, by simp, fun x hx => ⟨a, by simp, ?_⟩⟩
    simpa using (mem_ball.mp hx.2)
  | succ n ih =>
    obtain ⟨s, hs, hc, hv⟩ := ih
    have aux := fun y (hy : y ∈ s) => step y (hs hy) (q ^ n * r₀) (by positivity)
      (mul_le_of_le_one_left hr.le (pow_le_one₀ hq.le hq1.le))
    choose! t ht hcard hcov using aux
    refine ⟨s.biUnion t, ?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨y, hy, hz⟩ := Finset.mem_biUnion.mp hz
      exact ht y hy hz
    · calc
        _ ≤ ((∑ y ∈ s, (t y).card : ℕ) : ℝ) := by exact_mod_cast Finset.card_biUnion_le
        _ = ∑ y ∈ s, ((t y).card : ℝ) := by simp
        _ ≤ ∑ _y ∈ s, M := Finset.sum_le_sum hcard
        _ = (s.card : ℝ) * M := by simp
        _ ≤ M ^ (n+1) := by rw [pow_succ]; exact mul_le_mul_of_nonneg_right hc hM
    · intro x hx
      obtain ⟨y, hy, hxy⟩ := hv x hx
      obtain ⟨z, hz, hxz⟩ := hcov y hy x ⟨hx.1, hxy⟩
      exact ⟨z, Finset.mem_biUnion.mpr ⟨y, hy, hz⟩, by rwa [pow_succ', mul_assoc]⟩

private theorem criticalFactor {q C : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (hC : 0 < C) (k : ℕ) :
    C / q ^ k * q ^ ((k : ℝ) + Real.log C / |Real.log q|) ≤ 1 := by
  have hl := Real.log_neg hq hq1
  apply (Real.log_le_log_iff (by positivity) zero_lt_one).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_div hC.ne' (by positivity),
    Real.log_pow, Real.log_rpow hq, Real.log_one, abs_of_neg hl]
  have h := div_mul_cancel₀ (Real.log C) (neg_ne_zero.mpr hl.ne)
  linarith

private theorem localBound {N : ℕ} {S : Set (E N)} {r q M d : ℝ}
    (hr : 0 < r) (hq : 0 < q) (hq1 : q < 1) (hM : 0 ≤ M)
    (hd : 0 ≤ d) (hfactor : M * q ^ d ≤ 1)
    (s : ℕ → Finset (E N)) (hc : ∀ n, ((s n).card : ℝ) ≤ M ^ n)
    (hv : ∀ n, ∀ x ∈ S, ∃ y ∈ s n, dist x y < q ^ n * r) :
    dimH S ≤ ENNReal.ofReal d := by
  rw [ENNReal.ofReal_eq_coe_nnreal hd]
  apply dimH_le_of_hausdorffMeasure_ne_top
  suffices μH[d] S ≤ ENNReal.ofReal ((2 * r) ^ d) from
    (this.trans_lt ENNReal.ofReal_lt_top).ne
  let D := fun n : ℕ => q ^ n * (2 * r)
  have hlim : Tendsto (fun n => ENNReal.ofReal (D n)) atTop (𝓝 0) := by
    simpa [D] using ENNReal.tendsto_ofReal
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1).mul_const (2 * r))
  let U := fun (n : ℕ) (y : ↥(s n)) => ball y.val (q ^ n * r)
  have hu (n : ℕ) (y : ↥(s n)) : ediam (U n y) ≤ ENNReal.ofReal (D n) := by
    apply ediam_le_of_forall_dist_le
    intro x hx z hz
    unfold D
    change dist x y.val < q ^ n * r at hx
    change dist z y.val < q ^ n * r at hz
    linarith [dist_triangle_right x z y.val]
  have hcov (n : ℕ) : S ⊆ ⋃ y, U n y := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := hv n x hx
    exact mem_iUnion.mpr ⟨⟨y, hy⟩, hxy⟩
  refine (hausdorffMeasure_le_liminf_sum d S _ hlim U (Eventually.of_forall hu)
    (Eventually.of_forall hcov)).trans ?_
  refine liminf_le_of_frequently_le ?_
  apply Eventually.frequently
  apply Eventually.of_forall
  intro n
  have hD : 0 ≤ D n := by unfold D; positivity
  calc
    _ ≤ ∑ _y : ↥(s n), ENNReal.ofReal (D n) ^ d :=
      Finset.sum_le_sum fun y _ => ENNReal.rpow_le_rpow (hu n y) hd
    _ = ENNReal.ofReal (((s n).card : ℝ) * D n ^ d) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg (s n).card), ENNReal.ofReal_natCast,
        ENNReal.ofReal_rpow_of_nonneg hD hd]
      simp
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      refine (mul_le_mul_of_nonneg_right (hc n) (Real.rpow_nonneg hD d)).trans ?_
      unfold D
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul hq.le,
        mul_comm (n : ℝ) d, Real.rpow_mul_natCast hq.le, ← mul_assoc, ← mul_pow]
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) hfactor)

theorem tubeDimension :
  ∀ {N k : ℕ} (A : Set (E N)) {r₀ η : ℝ},
    0 < r₀ → 0 < η → η < 1 / 16 →
    (∀ a ∈ A, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∃ (b : E N) (V : G N k), ∀ x ∈ A ∩ ball a r, ‖perpProj V (x - b)‖ < η * r) →
    dimH A ≤ ENNReal.ofReal ((k : ℝ) + Real.log (16 ^ N) / |Real.log (4 * η)|) := by
  intro N k A r₀ η hr hη hsmall ht
  have hq : 0 < 4 * η := by positivity
  have hq1 : 4 * η < 1 := by linarith
  have hd : 0 ≤ (k : ℝ) + Real.log (16 ^ N) / |Real.log (4 * η)| :=
    add_nonneg (Nat.cast_nonneg _) (div_nonneg
      (Real.log_nonneg (one_le_pow₀ (by norm_num))) (abs_nonneg _))
  by_contra! h
  obtain ⟨a, ha, hlocal⟩ := exists_mem_nhdsWithin_lt_dimH_of_lt_dimH h
  apply (hlocal _ (inter_mem_nhdsWithin A (ball_mem_nhds a hr))).not_ge
  have hM : 0 ≤ (16 : ℝ) ^ N / (4 * η) ^ k := by positivity
  have step : ∀ a ∈ A, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∃ t : Finset (E N), (↑t : Set (E N)) ⊆ A ∧ (t.card : ℝ) ≤ 16 ^ N / (4 * η) ^ k ∧
        ∀ x ∈ A ∩ ball a r, ∃ y ∈ t, dist x y < 4 * η * r := by
    intro a ha r hp hle
    obtain ⟨b, V, hV⟩ := ht a ha r hp hle
    obtain ⟨t, hs, hc, -, hv⟩ := affineTubeNet A a b V hp hη hsmall hV
    exact Exists.intro t (And.intro (hs.trans inter_subset_left) (And.intro hc hv))
  choose s _hs hc hv using refineBalls hr hq hq1 hM step a ha
  exact localBound hr hq hq1 hM hd (criticalFactor hq hq1 (by positivity) k) s hc hv

end A056
