import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.OrthantCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open MeasureTheory Filter Metric Set
open scoped Real Topology ENNReal

noncomputable section
namespace JointExpansions.AN19
variable {n : ℕ} {d : ℝ}
private abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

private def strip (d : ℝ) (j : ℕ) : Set ℝ :=
  Ioo (-(d * (j + 1))) (d * (j + 1)) \ Ioo (-(d * j)) (d * j)

private lemma strip_volume (hd : 0 < d) (j : ℕ) :
    volume (strip d j) = ENNReal.ofReal (2*d) := by
  have h : d * j ≤ d * ((j : ℝ) + 1) := by linarith
  unfold strip
  rw [measure_sdiff (Ioo_subset_Ioo (neg_le_neg h) h) measurableSet_Ioo.nullMeasurableSet
    (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top), Real.volume_Ioo, Real.volume_Ioo,
    ← ENNReal.ofReal_sub _ (by linarith [show 0 ≤ d * j by positivity])]
  congr 1
  ring

private def cell (d : ℝ) (k : Fin n → ℕ) : Set (Space n) :=
  WithLp.ofLp ⁻¹' univ.pi (fun i => strip d (k i))

private lemma box_meas (d : ℝ) (k : Fin n → ℕ) :
    MeasurableSet (univ.pi fun i => strip d (k i)) :=
  MeasurableSet.pi (to_countable _) fun _ _ => measurableSet_Ioo.diff measurableSet_Ioo

private lemma mem_cell {x : Space n} {k : Fin n → ℕ} :
    x ∈ cell d k ↔ ∀ i, d * k i ≤ |x i| ∧ |x i| < d * ((k i : ℝ) + 1) := by
  simp only [cell, mem_preimage, Set.mem_pi, mem_univ, forall_const, strip, Set.mem_sdiff,
    mem_Ioo, ← abs_lt, not_lt, and_comm]

private lemma index_eq (hd : 0 < d) {x : Space n} {k : Fin n → ℕ} (hx : x ∈ cell d k) :
    k = fun i => ⌊|x i| / d⌋₊ := by
  funext i
  obtain ⟨a,b⟩ := mem_cell.mp hx i
  exact (Nat.floor_eq_iff (by positivity : 0 ≤ |x i| / d) |>.mpr
    ⟨(le_div_iff₀' hd).mpr a, (div_lt_iff₀' hd).mpr b⟩).symm

private lemma union_volume (hd : 0 < d) (s : Set (Fin n → ℕ)) (hs : s.Finite) :
    volume (⋃ k ∈ s, cell d k) = ENNReal.ofReal ((2*d)^n * s.ncard) := by
  classical
  have mp := PiLp.volume_preserving_ofLp (Fin n)
  have hc (k : Fin n → ℕ) : volume (cell d k) = ENNReal.ofReal (2*d)^n := by
    unfold cell
    rw [mp.measure_preimage (box_meas d k).nullMeasurableSet, volume_pi, Measure.pi_pi]
    simp [strip_volume hd]
  have hdj : (↑hs.toFinset : Set (Fin n → ℕ)).PairwiseDisjoint (cell d) := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun x hi hj => hij ((index_eq hd hi).trans (index_eq hd hj).symm)
  conv => lhs; rw [← hs.coe_toFinset]; simp only [Finset.mem_coe]
  rw [ncard_eq_toFinset_card s hs, measure_biUnion_finset hdj
    (fun k _ => mp.measurable (box_meas d k)), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by positivity)]
  simp [hc, mul_comm]

private lemma radial_error (hd : 0 < d) (b : Bool) {x : Space n} {k : Fin n → ℕ}
    (hx : x ∈ cell d k) :
    |‖x‖ - ‖cubeFrequency b d k‖| ≤ Real.sqrt n * d := by
  let y : Space n := WithLp.toLp 2 fun i => |x i|
  have hy : ‖x‖ = ‖y‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [EuclideanSpace.norm_sq_eq, y, Real.norm_eq_abs]
  rw [hy]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (by positivity)]
  calc
    _ ≤ ∑ _ : Fin n, d^2 := by
      apply Finset.sum_le_sum
      intro i _
      apply (sq_le_sq₀ (norm_nonneg _) hd.le).mpr
      change ‖|x i| - d * ((k i : ℝ) + if b then 1 else 0)‖ ≤ d
      obtain ⟨a,c⟩ := mem_cell.mp hx i
      rw [Real.norm_eq_abs, abs_le]
      cases b <;> simp <;> constructor <;> linarith
    _ = _ := by simp

private lemma upper {b c : Bool} {v E : ℝ} {k : Fin n → ℕ}
    (hk : k ∈ cubeModes n b c d v E) :
    ‖cubeFrequency b d k‖ ≤ Real.sqrt (max (E-v) 0) := by
  apply (Real.le_sqrt (norm_nonneg _) (le_max_right _ _)).mpr
  apply le_trans _ (le_max_left _ _)
  cases c <;> simp [cubeModes] at hk <;> linarith

lemma cubeModes_finite (n : ℕ) (b c : Bool) (hd : 0 < d) (v E : ℝ) :
    (cubeModes n b c d v E).Finite := by
  let N := ⌊Real.sqrt (max (E-v) 0) / d⌋₊
  apply (finite_range (fun j : Fin n → Fin (N+1) => fun i => (j i).val)).subset
  intro k hk
  have h (i : Fin n) : k i ≤ N := by
    apply Nat.le_floor
    apply (le_div_iff₀' hd).mpr
    refine le_trans ?_ ((PiLp.norm_apply_le _ i).trans (upper hk))
    change d * k i ≤ ‖d * ((k i : ℝ) + if b then 1 else 0)‖
    rw [Real.norm_eq_abs]
    apply le_trans _ (le_abs_self _)
    cases b <;> simp
    linarith
  exact ⟨fun i => ⟨k i, Nat.lt_succ_of_le (h i)⟩, rfl⟩

private lemma ball_real (hn : 1 ≤ n) {r : ℝ} (hr : 0 ≤ r) :
    (volume (ball (0 : Space n) r)).toReal = unitBallVolume n * r^n := by
  have : NeZero n := ⟨by omega⟩
  rw [Measure.addHaar_ball volume _ hr, finrank_euclideanSpace, Fintype.card_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), mul_comm]
  rfl

private lemma sandwich (hn : 1 ≤ n) (hd : 0 < d) (v E : ℝ) (b c : Bool) :
    let R := Real.sqrt (max (E-v) 0)
    let A := (2*d)^n * (cubeModes n b c d v E).ncard
    unitBallVolume n * (max (R - Real.sqrt n * d) 0)^n ≤ A ∧
      A ≤ unitBallVolume n * (R + Real.sqrt n * d + d)^n := by
  intro R A
  let s := cubeModes n b c d v E
  let U := ⋃ k ∈ s, cell d k
  have hu : volume U = ENNReal.ofReal A :=
    union_volume hd s (cubeModes_finite n b c hd v E)
  have hA : (volume U).toReal = A := by
    rw [hu, ENNReal.toReal_ofReal (by unfold A; positivity)]
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  rw [← ball_real hn (le_max_right _ _), ← ball_real hn (by positivity : 0 ≤ R + Real.sqrt n * d + d),
    ← hA]
  constructor
  · apply ENNReal.toReal_mono (by rw [hu]; exact ENNReal.ofReal_ne_top)
    apply measure_mono
    intro x hx
    rw [mem_ball, dist_zero_right, lt_max_iff] at hx
    have h := hx.resolve_right (not_lt.mpr (norm_nonneg _))
    let k := fun i => ⌊|x i| / d⌋₊
    have hcell : x ∈ cell d k := by
      apply mem_cell.mpr
      intro i
      exact ⟨(le_div_iff₀' hd).mp (Nat.floor_le (by positivity)),
        (div_lt_iff₀' hd).mp (Nat.lt_floor_add_one _)⟩
    refine mem_iUnion₂.mpr ⟨k, ?_, hcell⟩
    have hlt : ‖cubeFrequency b d k‖ < R := by
      linarith [(abs_le.mp (radial_error hd b hcell)).1]
    have hs := (Real.lt_sqrt (norm_nonneg _)).mp hlt
    have hv := (lt_max_iff.mp hs).resolve_right (not_lt.mpr (sq_nonneg _))
    cases c <;> simp [s, cubeModes] <;> linarith
  · apply ENNReal.toReal_mono measure_ball_lt_top.ne
    apply measure_mono
    intro x hx
    obtain ⟨k,hk,hcell⟩ := mem_iUnion₂.mp hx
    rw [mem_ball, dist_zero_right]
    have hk' : ‖cubeFrequency b d k‖ ≤ R := upper hk
    linarith [(abs_le.mp (radial_error hd b hcell)).2]

theorem orthantCount : orthantCountSpec := by
  intro n hn ℓ hℓ E v b c
  let R := Real.sqrt (max (E-v) 0)
  let D := fun h : ℝ => π * h / ℓ
  let A := fun h => (2 * D h)^n * (cubeModes n b c (D h) v E).ncard
  have hD : Tendsto D (𝓝[>] 0) (𝓝 0) := by
    have ht : Continuous D := by unfold D; fun_prop
    simpa [D] using (ht.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have he : Tendsto (fun h => Real.sqrt n * D h) (𝓝[>] 0) (𝓝 0) := by
    simpa using hD.const_mul (Real.sqrt n)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hlo : Tendsto (fun h => max (R - Real.sqrt n * D h) 0) (𝓝[>] 0) (𝓝 R) := by
    simpa [max_eq_left hR] using
      ((tendsto_const_nhds (x := R)).sub he).max (tendsto_const_nhds (x := (0 : ℝ)))
  have hhi : Tendsto (fun h => R + Real.sqrt n * D h + D h) (𝓝[>] 0) (𝓝 R) := by
    simpa using ((tendsto_const_nhds (x := R)).add he).add hD
  have hb : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < D h := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    have : 0 < h := hh
    unfold D
    positivity
  have ha : Tendsto A (𝓝[>] 0) (𝓝 (unitBallVolume n * R^n)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      ((hlo.pow n).const_mul (unitBallVolume n)) ((hhi.pow n).const_mul (unitBallVolume n))
    · exact hb.mono fun h hh => (sandwich hn hh v E b c).1
    · exact hb.mono fun h hh => (sandwich hn hh v E b c).2
  rw [mul_assoc (ℓ^n)]
  apply (ha.const_mul (ℓ^n)).congr'
  filter_upwards with h
  dsimp only [A, D]
  rw [← mul_assoc, ← mul_pow, show ℓ * (2 * (π * h / ℓ)) = 2 * π * h by field_simp]

end JointExpansions.AN19
