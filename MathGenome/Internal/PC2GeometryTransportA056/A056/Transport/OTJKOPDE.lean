import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C06_09
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTJKOCompactness
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTFPTests
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTJKOPDE
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
open MeasureTheory Filter Set Topology
open scoped ContDiff
namespace A056.OT.JKO

private def sample (τ : ℝ) (b : ℕ → ℝ) (s : ℝ) := b ⌊s / τ⌋₊

private lemma sample_meas (τ : ℝ) (b : ℕ → ℝ) : Measurable (sample τ b) :=
  (measurable_of_countable b).comp (measurable_id.div_const τ).nat_floor

private lemma sample_int {τ C : ℝ} {b : ℕ → ℝ} (hb : ∀ i, ‖b i‖ ≤ C)
    (s t : ℝ) : IntervalIntegrable (sample τ b) volume s t := by
  rw [intervalIntegrable_iff, uIoc]
  exact (integrable_const C).mono' (sample_meas τ b).aestronglyMeasurable
    (Eventually.of_forall fun x => hb _)

private lemma mesh_error {τ C D : ℝ} (hp : 0 < τ) (a b p : ℕ → ℝ)
    (hb : ∀ i, ‖b i‖ ≤ C)
    (h : ∀ i, |a (i+1) - a i - τ * b i| ≤ D * p i) (k : ℕ) :
    |a k - a 0 - (∫ s in (0:ℝ)..(k:ℝ)*τ, sample τ b s)| ≤
      D * ∑ i ∈ Finset.range k, p i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hl : (k:ℝ)*τ ≤ ((k:ℝ)+1)*τ := by linarith
    have he : (∫ s in (k:ℝ)*τ..((k:ℝ)+1)*τ, sample τ b s) = τ * b k := by
      calc
        _ = ∫ _s in (k:ℝ)*τ..((k:ℝ)+1)*τ, b k := by
          apply intervalIntegral.integral_congr_Ioo_of_le hl
          intro s hs
          have hs0 := (mul_nonneg (Nat.cast_nonneg k) hp.le).trans hs.1.le
          exact congrArg b ((Nat.floor_eq_iff (div_nonneg hs0 hp.le)).2
            ⟨(le_div_iff₀ hp).2 hs.1.le, (div_lt_iff₀ hp).2 hs.2⟩)
        _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [Nat.cast_succ, ← intervalIntegral.integral_add_adjacent_intervals
      (sample_int (τ := τ) hb 0 ((k:ℝ)*τ)) (sample_int hb _ _), he,
      Finset.sum_range_succ, mul_add]
    convert (abs_add_le _ _).trans (add_le_add ih (h k)) using 2
    ring

private lemma time_error {τ C D t : ℝ} (hp : 0 < τ) (ht : 0 ≤ t)
    (a b p : ℕ → ℝ) (hb : ∀ i, ‖b i‖ ≤ C)
    (h : ∀ i, |a (i+1) - a i - τ * b i| ≤ D * p i) :
    |a ⌊t / τ⌋₊ - a 0 - (∫ s in (0:ℝ)..t, sample τ b s)| ≤
      D * (∑ i ∈ Finset.range ⌊t / τ⌋₊, p i) + C * τ := by
  let r := (⌊t / τ⌋₊ : ℝ) * τ
  have hr : r ≤ t := (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg ht hp.le))
  have hd : |t-r| ≤ τ := by
    rw [abs_of_nonneg (sub_nonneg.mpr hr)]
    have hu := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (t / τ))
    unfold r
    linarith
  have he : |∫ s in r..t, sample τ b s| ≤ C * τ := by
    rw [← Real.norm_eq_abs]
    exact (intervalIntegral.norm_integral_le_of_norm_le_const (fun s _ => hb _)).trans
      (mul_le_mul_of_nonneg_left hd ((norm_nonneg _).trans (hb 0)))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (sample_int (τ := τ) hb 0 r) (sample_int hb _ _), ← sub_sub]
  exact (abs_sub _ _).trans (add_le_add (mesh_error hp a b p hb h _) he)

open private genReg from MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTFPTests

variable {n : ℕ} {V : E n → ℝ} {m : Law n} {τ : ℕ → ℝ} {μ : ℕ → ℕ → Law n}
    {g : ℝ → ProbabilityMeasure (E n)}

private def mean (f : E n → ℝ) (q : ProbabilityMeasure (E n)) :=
  ∫ x, f x ∂(q : Measure (E n))

private lemma narrow_mean {f : E n → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    {q : ℕ → ProbabilityMeasure (E n)} {p : ProbabilityMeasure (E n)}
    (h : Tendsto q atTop (𝓝 p)) :
    Tendsto (fun j => mean f (q j)) atTop (𝓝 (mean f p)) := by
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hf
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h
    (BoundedContinuousFunction.ofNormedAddCommGroup f hf C hC)

private lemma limit_cont (h : ∀ j, IsSequence V (τ j) m (μ j)) (hτ : Tendsto τ atTop (𝓝 0))
    (hg : ∀ t : ℝ, 0 ≤ t → Tendsto (fun j => (curve (τ j) (μ j) t).law) atTop (𝓝 (g t))) :
    ContinuousOn g (Ici 0) := by
  obtain ⟨u, q, hu, hq, he⟩ := curve_subsequence h hτ
  apply hq.congr
  intro t ht
  apply tendsto_nhds_unique ((hg t ht).comp hu.tendsto_atTop)
  apply narrow_of_bl
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [he t ε hε] with j hj
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (blDist_nonneg _ _)]
  exact hj t ⟨ht, le_rfl⟩

private lemma shifted (h : ∀ j, IsSequence V (τ j) m (μ j)) (hτ : Tendsto τ atTop (𝓝 0))
    (hg : ∀ t : ℝ, 0 ≤ t → Tendsto (fun j => (curve (τ j) (μ j) t).law) atTop (𝓝 (g t)))
    (s : ℝ) (hs : 0 ≤ s) :
    Tendsto (fun j => (μ j (⌊s / τ j⌋₊ + 1)).law) atTop (𝓝 (g s)) := by
  obtain ⟨_, C, _, _, hb⟩ := curve_bounds (V := V) (m := m) (s+1) (by linarith)
  have hu := ((hτ.add hτ).sqrt.const_mul C).add (bl_of_narrow (hg s hs))
  simp only [add_zero, Real.sqrt_zero, mul_zero] at hu
  apply narrow_of_bl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun j => blDist_nonneg _ _) ?_
  filter_upwards [hτ.eventually (gt_mem_nhds zero_lt_one)] with j hj
  have hp := (h j).1.2.2.1
  have he : μ j (⌊s / τ j⌋₊ + 1) = curve (τ j) (μ j) (s + τ j) := by
    rw [curve, add_div, div_self hp.ne', Nat.floor_add_one (div_nonneg hs hp.le)]
  rw [he]
  refine (blDist_triangle _ _ _).trans (add_le_add ?_ le_rfl)
  have hd := (hb (h j) (s + τ j) ⟨by linarith, by linarith⟩).2 s ⟨hs, by linarith⟩
  rw [add_sub_cancel_left, abs_of_pos hp] at hd
  exact (bl_le_wp_two _ _).trans hd

private lemma time_limit {b : ℕ → ℕ → ℝ} {f : ℝ → ℝ} {C t : ℝ} (ht : 0 ≤ t)
    (hb : ∀ j i, ‖b j i‖ ≤ C)
    (hl : ∀ s : ℝ, 0 ≤ s → Tendsto (fun j => sample (τ j) (b j) s) atTop (𝓝 (f s))) :
    Tendsto (fun j => ∫ s in (0:ℝ)..t, sample (τ j) (b j) s) atTop
      (𝓝 (∫ s in (0:ℝ)..t, f s)) := by
  simp only [intervalIntegral.integral_of_le ht]
  refine tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun j => (sample_meas _ _).aestronglyMeasurable) (integrable_const _)
    (fun j => Eventually.of_forall fun s => hb j _) ?_
  exact ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => hl s hs.1.le

private lemma fp_error {δ t C : ℝ} {q : ℕ → Law n} (h : IsSequence V δ m q)
    (ht : 0 ≤ t) {φ : E n → ℝ} (hf : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hb : ∀ i : ℕ, ‖mean (fpGenerator V φ) (q (i+1)).law‖ ≤ C) :
    |mean φ (curve δ q t).law - mean φ m.law -
      (∫ s in (0:ℝ)..t, sample δ (fun i => mean (fpGenerator V φ) (q (i+1)).law) s)| ≤
      (⨆ x, ‖fderiv ℝ (fderiv ℝ φ) x‖) * δ * action δ q ⌊t / δ⌋₊ + C * δ := by
  have hp := h.1.2.2.1
  let H := ⨆ x, ‖fderiv ℝ (fderiv ℝ φ) x‖
  have he := time_error (D := H * δ) hp ht (fun i => mean φ (q i).law)
    (fun i => mean (fpGenerator V φ) (q (i+1)).law)
    (fun i => penalty δ (q i) (q (i+1))) hb (by
      intro i
      refine (discreteFP h i φ hf hc).trans (le_of_eq ?_)
      rw [penalty, wp_symm (q (i+1)) (q i)]
      unfold H
      field_simp)
  rw [h.2.1] at he
  exact he

private lemma integrated (h : ∀ j, IsSequence V (τ j) m (μ j)) (hτ : Tendsto τ atTop (𝓝 0))
    (hg : ∀ t : ℝ, 0 ≤ t → Tendsto (fun j => (curve (τ j) (μ j) t).law) atTop (𝓝 (g t)))
    (φ : E n → ℝ) (hf : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (t : ℝ) (ht : 0 ≤ t) :
    mean φ (g t) - mean φ (g 0) = ∫ s in (0:ℝ)..t, mean (fpGenerator V φ) (g s) := by
  obtain ⟨hd,hs⟩ := genReg (h 0).1.2.1 hf hc
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuous hd
  let b := fun j i : ℕ => mean (fpGenerator V φ) (μ j (i+1)).law
  have hb : ∀ j i, ‖b j i‖ ≤ C := by
    intro j i
    unfold b mean
    refine (norm_integral_le_of_norm_le_const (Eventually.of_forall hC)).trans ?_
    simp
  have hl := time_limit (τ := τ) (f := fun s => mean (fpGenerator V φ) (g s)) ht hb
    (fun s hs0 => narrow_mean hd hs (shifted h hτ hg s hs0))
  rw [(curve_limit_bounds h hg).1]
  have hleft := (((narrow_mean hf.continuous hc (hg t ht)).sub_const (mean φ m.law)).sub hl).abs
  let H := ⨆ x, ‖fderiv ℝ (fderiv ℝ φ) x‖
  let α := 1 / (8 * t)
  let B := if t = 0 then 0 else 2 * ((freeEnergy V m.law).toReal +
    2 * α * (secondMoment m.law).toReal + Real.log (gaussianMass n α).toReal)
  have hright := ((hτ.const_mul |H|).mul_const B).add (hτ.const_mul C)
  simp only [mul_zero, zero_mul, add_zero] at hright
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  apply le_of_tendsto_of_tendsto' hleft hright
  intro j
  have hp := (h j).1.2.2.1
  have he := (uniform_estimates (h j) t ⌊t / τ j⌋₊
    ((le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg ht hp.le)))).1
  refine (fp_error (h j) ht hf hc (hb j)).trans (add_le_add ?_ le_rfl)
  exact mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self H) hp.le) he.2 he.1
    (mul_nonneg (abs_nonneg H) hp.le)

theorem limitPDE : Spec.limitPDE := by
  intro n V m τ μ g h hτ hg
  have hi := integrated h hτ hg
  refine ⟨hi, ?_⟩
  rw [← (curve_limit_bounds h hg).1]
  exact (OTFPTests.equivalence (h 0).1.2.1 (limit_cont h hτ hg)).mpr hi

end A056.OT.JKO
