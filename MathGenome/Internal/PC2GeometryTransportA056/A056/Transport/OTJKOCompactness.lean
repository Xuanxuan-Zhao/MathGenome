import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTJKOCompactness
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C06_08
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTBLDistance
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTCurveCompactness
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C06_04
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTCostLSC
import Batteries.Tactic.OpenPrivate

open MeasureTheory Filter Set Topology
open scoped ENNReal
open private nonneg_bound from MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTCostLSC
open private finite from MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C06_04
open private compactMoment momentFinite potNonneg from MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTJKOExistence

namespace A056.OT.JKO
variable {n : ℕ} {V : E n → ℝ} {m : Law n}

private lemma moment_limit {p : ℕ → ProbabilityMeasure (E n)} {q : ProbabilityMeasure (E n)}
    {M : ℝ≥0∞} (h : Tendsto p atTop (𝓝 q)) (hb : ∀ i, secondMoment (p i) ≤ M) :
    secondMoment q ≤ M := by
  have hc : Continuous (fun x : E n => ENNReal.ofReal (‖x‖ ^ 2)) :=
    ENNReal.continuous_ofReal.comp (continuous_norm.pow 2)
  refine (nonneg_bound h hc.lowerSemicontinuous).trans ?_
  apply liminf_le_of_le (by isBoundedDefault)
  intro a ha
  obtain ⟨i, hi⟩ := ha.exists
  exact hi.trans (hb i)

theorem compact_moment_set : Spec.compact_moment_set := by
  intro n M hm
  apply isCompact_iff_isSeqCompact.mpr
  intro p hp
  let u : ℕ → Law n := fun i => ⟨p i, finite (p i) (lt_of_le_of_lt (hp i) hm)⟩
  obtain ⟨q, φ, hφ, hq⟩ := compactMoment u hm hp
  exact ⟨q.law, moment_limit hq (fun i => hp (φ i)), φ, hφ, hq⟩

private lemma mesh_le {τ t : ℝ} (hτ : 0 < τ) (ht : 0 ≤ t) :
    (⌊t / τ⌋₊ : ℝ) * τ ≤ t :=
  (le_div_iff₀ hτ).mp (Nat.floor_le (div_nonneg ht hτ.le))

private lemma ordered_increment {τ s t B : ℝ} (hτ : 0 < τ) (hst : s ≤ t)
    (μ : ℕ → Law n) (hb : action τ μ ⌊t / τ⌋₊ ≤ B) (ht : 0 ≤ t) :
    Wp (curve τ μ s) (curve τ μ t) ≤ Real.sqrt (2 * B) * Real.sqrt (|s-t| + τ) := by
  let i := ⌊s / τ⌋₊
  let k := ⌊t / τ⌋₊
  have hik : i ≤ k := Nat.floor_mono (div_le_div_of_nonneg_right hst hτ.le)
  let d := k - i
  have he : i + d = k := Nat.add_sub_of_le hik
  let u := fun j => μ (i + j)
  have ha : action τ μ i + action τ u d = action τ μ k := by
    conv_rhs => rw [← he, action, Finset.sum_range_add]
    simp only [action, u, Nat.add_assoc]
  have hn : ∀ (v : ℕ → Law n) l, 0 ≤ action τ v l :=
    fun v l => Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (by positivity)
  have hu : action τ u d ≤ B := (le_add_of_nonneg_left (hn μ i)).trans (ha.le.trans hb)
  have hB := (hn u d).trans hu
  have hd : (d : ℝ) * τ ≤ |s-t| + τ := by
    have hs : s < ((i : ℝ) + 1) * τ := (div_lt_iff₀ hτ).mp (Nat.lt_floor_add_one _)
    have hk : (k : ℝ) * τ ≤ t := mesh_le hτ ht
    rw [← he, Nat.cast_add] at hk
    rw [abs_of_nonpos (sub_nonpos.mpr hst)]
    linarith
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.le_sqrt_of_sq_le
  have hw := displacement_sq_le hτ u d
  simp only [u, Nat.add_zero, he] at hw
  refine hw.trans ?_
  calc
    _ ≤ 2 * (|s-t| + τ) * B := mul_le_mul (by linarith) hu (hn u d) (by positivity)
    _ = _ := by ring

theorem curve_bounds : Spec.curve_bounds := by
  intro n V m T _
  let α := 1 / (8 * T)
  let B := if T = 0 then 0 else 2 * ((freeEnergy V m.law).toReal +
    2 * α * (secondMoment m.law).toReal + Real.log (gaussianMass n α).toReal)
  let M := 2 * (secondMoment m.law).toReal + 4 * T * B
  refine ⟨ENNReal.ofReal M, Real.sqrt (2 * B), ENNReal.ofReal_lt_top,
    Real.sqrt_nonneg _, ?_⟩
  intro τ μ h t ht
  have hp := h.1.2.2.1
  have est := uniform_estimates h T _ ((mesh_le hp ht.1).trans ht.2)
  constructor
  · rw [← ENNReal.ofReal_toReal (momentFinite (curve τ μ t)).ne]
    exact ENNReal.ofReal_le_ofReal est.2
  intro s hs
  rcases le_total t s with hts | hst
  · exact ordered_increment hp hts μ
      (uniform_estimates h T _ ((mesh_le hp hs.1).trans hs.2)).1.2 hs.1
  · rw [wp_symm, abs_sub_comm]
    exact ordered_increment hp hst μ est.1.2 ht.1

private lemma iterate_energy {τ : ℝ} {μ : ℕ → Law n} (h : IsSequence V τ m μ)
    (k : ℕ) : freeEnergy V (μ k).law ≤ freeEnergy V m.law := by
  obtain ⟨g, he⟩ := energy_estimate h k
  have hp := h.1.2.2.1
  have ha : 0 ≤ action τ μ k :=
    Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (by positivity)
  rw [← EReal.coe_toReal g.2.2.2.2 g.2.2.2.1,
    ← EReal.coe_toReal h.1.2.2.2.2 h.1.2.2.2.1, EReal.coe_le_coe_iff]
  exact (le_add_of_nonneg_left ha).trans he

theorem curve_limit_bounds : Spec.curve_limit_bounds := by
  intro n V m τ μ g h hg
  have h0 := (h 0).1
  have localBound : ∀ T : ℝ, 0 ≤ T → ∃ M : ℝ≥0∞, M < ∞ ∧
      ∀ t ∈ Icc 0 T, ∀ j, secondMoment (curve (τ j) (μ j) t).law ≤ M := by
    intro T hT
    obtain ⟨M, _, hm, _, hb⟩ := curve_bounds (V := V) (m := m) T hT
    exact ⟨M, hm, fun t ht j => (hb (h j) t ht).1⟩
  refine ⟨?_, ?_, ?_⟩
  · have hz : ∀ j, curve (τ j) (μ j) 0 = m := by
      intro j
      simpa [curve] using (h j).2.1
    have hl := hg 0 le_rfl
    simp only [hz] at hl
    exact tendsto_nhds_unique hl tendsto_const_nhds
  · intro T hT
    obtain ⟨M, hm, hb⟩ := localBound T hT
    exact ⟨M, hm, fun t ht => moment_limit (hg t ht.1) (hb t ht)⟩
  intro t ht
  obtain ⟨M, hm, hb⟩ := localBound t ht
  have hu := hb t ⟨ht, le_rfl⟩
  have hl := hg t ht
  have hf := finite (g t) ((moment_limit hl hu).trans_lt hm)
  let p := fun j => (curve (τ j) (μ j) t).law
  have hv : potentialIntegral V (g t) ≤ liminf (fun j => potentialIntegral V (p j)) atTop :=
    integral_le_liminf (b := 0) hl
      (continuous_coe_real_ereal.comp h0.2.1.continuous).lowerSemicontinuous
      (fun x => EReal.coe_le_coe_iff.mpr (h0.1 x))
  have he := C06_04.entropy_le_liminf hl hm hu
  have hF : freeEnergy V (g t) ≤ freeEnergy V m.law := by
    have ls : freeEnergy V (g t) ≤ liminf (fun j => freeEnergy V (p j)) atTop :=
      (add_le_add he hv).trans EReal.le_liminf_add
    refine ls.trans (liminf_le_of_le (by isBoundedDefault) ?_)
    intro a ha
    obtain ⟨j, hj⟩ := ha.exists
    exact hj.trans (iterate_energy (h j) ⌊t / τ j⌋₊)
  refine ⟨hf, ?_, ?_, hF⟩
  · exact lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr (EReal.coe_ne_bot _))
      (entropy_lowerBound (g t) hf (α := 1) one_pos)
  · have hp : 0 ≤ potentialIntegral V (g t) := potNonneg h0.1 ⟨g t, hf⟩
    exact ((le_add_of_nonneg_right hp).trans hF).trans_lt (lt_top_iff_ne_top.mpr h0.2.2.2.2)

theorem curve_subsequence : Spec.curve_subsequence := by
  intro n V m τ μ h hτ
  let e := blEquiv (E n)
  have ec : Continuous e := by
    apply continuous_iff_seqContinuous.mpr
    intro p q hp
    exact narrow_of_bl (tendsto_iff_dist_tendsto_zero.mp hp)
  have ei : Continuous e.symm := by
    apply continuous_iff_seqContinuous.mpr
    intro p q hp
    exact tendsto_iff_dist_tendsto_zero.mpr (bl_of_narrow hp)
  let f := fun j t => e.symm (curve (τ j) (μ j) t).law
  have hc : ∀ T : ℝ, 0 < T → ∃ K : Set (BLProb (E n)), IsCompact K ∧
      ∀ j, ∀ t ∈ Icc 0 T, f j t ∈ K := by
    intro T ht
    obtain ⟨M, _, hm, _, hb⟩ := curve_bounds (V := V) (m := m) T ht.le
    refine ⟨_, (compact_moment_set n hm).image ei, ?_⟩
    exact fun j t hti => ⟨_, (hb (h j) t hti).1, rfl⟩
  have hd : ∀ T : ℝ, 0 < T → ∃ C : ℝ, ∀ j, ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T,
      dist (f j t) (f j s) ≤ C * Real.sqrt (|t - s| + 2 * τ j) := by
    intro T hT
    obtain ⟨_, C, _, hC, hb⟩ := curve_bounds (V := V) (m := m) T hT.le
    refine ⟨C, ?_⟩
    intro j t ht s hs
    have hj := (h j).1.2.2.1
    exact ((bl_le_wp_two _ _).trans ((hb (h j) t ht).2 s hs)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hC)
  obtain ⟨φ, g, hφ, hg, hu⟩ := A056.Transport.curveCompactness τ f
    (fun j => (h j).1.2.2.1) hτ hc hd
  let q := fun t => e (g t)
  have hl : ∀ t : ℝ, 0 ≤ t →
      Tendsto (fun j => (curve (τ (φ j)) (μ (φ j)) t).law) atTop (𝓝 (q t)) := by
    intro t ht
    exact (ec.tendsto _).comp ((hu t).tendsto_at (show t ∈ Icc 0 t from ⟨ht, le_rfl⟩))
  have hb := curve_limit_bounds (τ := τ ∘ φ) (μ := μ ∘ φ) (g := q) (fun j => h (φ j)) hl
  let u : ℝ → Law n := fun t => ⟨q (max t 0), (hb.2.2 _ (le_max_right t 0)).1⟩
  have he : ∀ t : ℝ, 0 ≤ t → (u t).law = q t := by
    intro t ht
    exact congrArg q (max_eq_left ht)
  refine ⟨φ, u, hφ, (ec.comp_continuousOn hg).congr (fun t ht => he t ht), ?_⟩
  intro T ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hu T) ε hε] with j hj
  intro t ht
  rw [he t ht.1, blDist_comm]
  exact hj t ht

end A056.OT.JKO
