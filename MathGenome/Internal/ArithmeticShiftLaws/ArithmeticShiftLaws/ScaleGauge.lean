import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ScaleGauge
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ScaleData
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Order.LeftRightNhds

namespace ArithmeticShiftLaws

open Filter Set
open scoped ComplexOrder ENNReal Pointwise Topology

noncomputable section

abbrev scaleTolerance := ScaleGaugeSpec.scaleTolerance
abbrev scaleEstimateAccurate := @ScaleGaugeSpec.scaleEstimateAccurate
abbrev scaleAccepted := @ScaleGaugeSpec.scaleAccepted
abbrev scalePhasePoints := @ScaleGaugeSpec.scalePhasePoints
abbrev scaleHull := @ScaleGaugeSpec.scaleHull
abbrev scaleGauge := @ScaleGaugeSpec.scaleGauge

variable {A : Type*} [CommRing A] [Algebra ℂ A]
variable {V : ℕ → A} {Q : Finset ℕ} {W : Subalgebra ℂ A} {m : ℕ}
variable (B : SupportedValueBasis V Q) (e : Fin m → W) (G : ℕ → W)
variable (estimate : ℕ → ℕ → ScaleForm A → ℝ)

private theorem scaleTolerance_pos (k : ℕ) : 0 < scaleTolerance k := by
  unfold scaleTolerance ScaleGaugeSpec.scaleTolerance
  positivity

private theorem scaleHull_eq_of_accurate {N k : ℕ}
    (h : scaleEstimateAccurate B e G estimate N k) :
    scaleHull B e G estimate N k = absConvexHull ℂ (scaleAccepted estimate N k) := by
  unfold scaleHull ScaleGaugeSpec.scaleHull
  rw [ite_eq_left h]

private theorem scaleSublevel_subset_hull (N k : ℕ) :
    {L | clippedScale B e G N L ≤ scaleTolerance k / 4} ⊆ scaleHull B e G estimate N k := by
  classical
  intro L hL
  change clippedScale B e G N L ≤ scaleTolerance k / 4 at hL
  by_cases h : scaleEstimateAccurate B e G estimate N k
  · rw [scaleHull_eq_of_accurate B e G estimate h]
    apply subset_absConvexHull
    have hL' := (abs_le.mp (h L)).2
    change estimate N k L ≤ scaleTolerance k / 2
    linarith
  · unfold scaleHull ScaleGaugeSpec.scaleHull
    rw [ite_eq_right h]
    exact subset_absConvexHull (Or.inr hL)

theorem scaleHull_mem_nhds : ScaleGaugeSpec.scaleHull_mem_nhdsStatement B e G estimate := by
  intro N k
  apply mem_of_superset _ (scaleSublevel_subset_hull B e G estimate N k)
  have h := (clippedScale_continuous B e G N).continuousAt
    (x := (0 : ScaleForm A))
  have hzero : clippedScale B e G N (0 : ScaleForm A) < scaleTolerance k / 4 := by
    erw [clippedScale_zero]
    exact div_pos (scaleTolerance_pos k) (by norm_num)
  exact h (Iic_mem_nhds hzero)

private theorem scaleHull_balanced_convex (N k : ℕ) :
    Balanced ℂ (scaleHull B e G estimate N k) ∧ Convex ℝ (scaleHull B e G estimate N k) := by
  unfold scaleHull ScaleGaugeSpec.scaleHull
  exact ⟨balanced_absConvexHull, convex_absConvexHull.lift ℝ⟩

private theorem scaleHull_absorbent (N k : ℕ) :
    Absorbent ℝ (scaleHull B e G estimate N k) := by
  let : ContinuousSMul ℝ (ScaleForm A) :=
    ⟨by
      change Continuous (fun p : ℝ × ScaleForm A => (p.1 : ℂ) • p.2)
      exact (Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd⟩
  exact absorbent_nhds_zero (scaleHull_mem_nhds B e G estimate N k)

theorem scaleGauge_isSeminorm : ScaleGaugeSpec.scaleGauge_isSeminormStatement B e G estimate := by
  intro N k
  obtain ⟨hb, hc⟩ := scaleHull_balanced_convex B e G estimate N k
  refine ⟨gaugeSeminorm hb hc (scaleHull_absorbent B e G estimate N k), fun L => ⟨rfl, ?_⟩⟩
  rfl

private theorem scaleHull_subset_convexHull_phase {N k : ℕ}
    (h : scaleEstimateAccurate B e G estimate N k) :
    scaleHull B e G estimate N k ⊆ convexHull ℝ (scalePhasePoints estimate N k) := by
  rw [scaleHull_eq_of_accurate B e G estimate h]
  erw [absConvexHull_eq_convexHull_balancedHull ℂ (s := scaleAccepted estimate N k)]
  apply convexHull_min _ ((convex_RCLike_iff_convex_real (K := ℂ)).mpr (convex_convexHull ..))
  intro L hL
  obtain ⟨c, hc, M, hM, rfl⟩ := mem_balancedHull_iff.mp hL
  by_cases hcz : c = 0
  · apply subset_convexHull ℝ
    exact Or.inl (by simp [hcz])
  let z : ℂ := (‖c‖ : ℂ)⁻¹ * c
  have hr : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hcz
  have hz : ‖z‖ = 1 := by
    simp only [z, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg c)]
    exact inv_mul_cancel₀ hr
  have hzmem : z • M ∈ convexHull ℝ (scalePhasePoints estimate N k) :=
    subset_convexHull ℝ _ (Or.inr ⟨z, hz, M, hM, rfl⟩)
  have h0mem : (0 : ScaleForm A) ∈ convexHull ℝ (scalePhasePoints estimate N k) :=
    subset_convexHull ℝ _ (Or.inl rfl)
  have heq : ‖c‖ • (z • M) = c • M := by
    rw [← algebraMap_smul ℂ ‖c‖ (z • M), smul_smul]
    change ((‖c‖ : ℂ) * ((‖c‖ : ℂ)⁻¹ * c)) • M = c • M
    rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr), one_mul]
  simpa only [smul_zero, zero_add, heq] using
    (convex_convexHull ℝ (scalePhasePoints estimate N k)) h0mem hzmem
      (sub_nonneg.mpr hc) (norm_nonneg c) (sub_add_cancel 1 ‖c‖)

theorem scaleHull_convexCombination :
    ScaleGaugeSpec.scaleHull_convexCombinationStatement B e G estimate := by
  intro _ N k h L hL
  let : FiniteDimensional ℂ (ScaleForm A) :=
    inferInstanceAs (FiniteDimensional ℂ (Module.Dual ℂ A))
  let : FiniteDimensional ℝ (ScaleForm A) :=
    FiniteDimensional.trans ℝ ℂ (ScaleForm A)
  obtain ⟨ι, inst, z, w, hz, hind, hw, hsum, heq⟩ :=
    eq_pos_convex_span_of_mem_convexHull (scaleHull_subset_convexHull_phase B e G estimate h hL)
  have hcard : Fintype.card ι ≤ Module.finrank ℝ (ScaleForm A) + 1 :=
    hind.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  exact ⟨ι, inst, z, w, hcard, hz, hind, hw, hsum, heq⟩

private theorem clippedScale_sum_le {ι : Type*} (s : Finset ι)
    (N : ℕ) (L : ι → ScaleForm A) :
    clippedScale B e G N (∑ i ∈ s, L i) ≤ ∑ i ∈ s, clippedScale B e G N (L i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    erw [Finset.sum_empty, clippedScale_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    erw [Finset.sum_insert hi]
    exact (clippedScale_add_le B e G N _ _).trans (add_le_add_right ih _)

theorem scaleHull_bounds : ScaleGaugeSpec.scaleHull_boundsStatement B e G estimate := by
  intro _ N k h
  refine ⟨scaleHull_eq_of_accurate B e G estimate h, scaleSublevel_subset_hull B e G estimate N k, ?_⟩
  intro L hL
  obtain ⟨ι, inst, z, w, hcard, hz, _, hw, hsum, heq⟩ :=
    scaleHull_convexCombination B e G estimate N k h L hL
  have hτ : 0 < scaleTolerance k := scaleTolerance_pos k
  have hzle (i : ι) : clippedScale B e G N (z i) ≤ 3 * scaleTolerance k / 4 := by
    rcases hz (mem_range_self i) with h0 | ⟨c, hc, M, hM, hEq⟩
    · rw [h0]
      erw [clippedScale_zero]
      positivity
    · rw [← hEq]
      erw [clippedScale_smul_eq B e G N M c hc]
      have hM' := (abs_le.mp (h M)).1
      change estimate N k M ≤ scaleTolerance k / 2 at hM
      linarith
  have hwle (i : ι) : w i ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ => (hw j).le) (Finset.mem_univ i)
  change clippedScale B e G N L ≤
    (Module.finrank ℝ (ScaleForm A) + 1 : ℕ) * (3 * scaleTolerance k / 4)
  rw [← heq]
  calc
    _ ≤ ∑ i, clippedScale B e G N (w i • z i) := clippedScale_sum_le B e G _ N _
    _ ≤ ∑ _ : ι, 3 * scaleTolerance k / 4 := by
      apply Finset.sum_le_sum
      intro i _
      have hnorm : ‖(w i : ℂ)‖ ≤ 1 := by
        simpa only [Complex.norm_real, Real.norm_of_nonneg (hw i).le] using hwle i
      change clippedScale B e G N ((w i : ℂ) • z i) ≤ _
      exact (clippedScale_smul_le B e G N (z i) _ hnorm).trans (hzle i)
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

theorem scaleGauge_finite_limsup_iff :
    ScaleGaugeSpec.scaleGauge_finite_limsup_iffStatement B e G estimate := by
  intro N L k
  let u (j : ℕ) := scaleGauge B e G estimate (N j) k (L j)
  change limsup (fun j => ENNReal.ofReal (u j)) atTop < ⊤ ↔
    ∃ M : ℝ, ∀ᶠ j in atTop, u j ≤ M
  constructor
  · intro h
    let b := limsup (fun j => ENNReal.ofReal (u j)) atTop
    have hb : b < ENNReal.ofReal (b.toReal + 1) := by
      calc
        b = ENNReal.ofReal b.toReal := (ENNReal.ofReal_toReal h.ne).symm
        _ < ENNReal.ofReal (b.toReal + 1) :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_add_one _)
    refine ⟨b.toReal + 1, ?_⟩
    filter_upwards [eventually_lt_of_limsup_lt hb] with j hj
    exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hj).le
  · rintro ⟨M, hM⟩
    exact (limsup_le_of_le (h := hM.mono fun _ hj => ENNReal.ofReal_le_ofReal hj)).trans_lt
      ENNReal.ofReal_lt_top

theorem scaleGauge_criterion : ScaleGaugeSpec.scaleGauge_criterionStatement B e G estimate := by
  intro _ N L accurate
  let f (a : ℝ) := limsup
    (fun j => ENNReal.ofReal (clippedScale B e G (N j) (a • L j))) atTop
  change Tendsto f (𝓝[>] 0) (𝓝 0) ↔ _
  constructor
  · intro h k hk
    have hτ : 0 < scaleTolerance k / 4 := div_pos (scaleTolerance_pos k) (by norm_num)
    have hev : ∀ᶠ a : ℝ in 𝓝[>] 0, f a < ENNReal.ofReal (scaleTolerance k / 4) :=
      (tendsto_order.mp h).2 _ (ENNReal.ofReal_pos.mpr hτ)
    obtain ⟨a, ha, haf⟩ :=
      (eventually_mem_nhdsWithin.and hev : ∀ᶠ a : ℝ in 𝓝[>] 0, a ∈ Ioi 0 ∧
        f a < ENNReal.ofReal (scaleTolerance k / 4)).exists
    have hD := eventually_lt_of_limsup_lt (show limsup _ atTop < _ from haf)
    apply (scaleGauge_finite_limsup_iff B e G estimate N L k).mpr
    refine ⟨a⁻¹, ?_⟩
    filter_upwards [hD] with j hj
    have hm : a • L j ∈ scaleHull B e G estimate (N j) k :=
      scaleSublevel_subset_hull B e G estimate (N j) k
        ((ENNReal.ofReal_lt_ofReal_iff hτ).mp hj).le
    change gauge (scaleHull B e G estimate (N j) k) (L j) ≤ a⁻¹
    apply gauge_le_of_mem (inv_nonneg.mpr ha.le)
    refine ⟨a • L j, hm, ?_⟩
    change a⁻¹ • (a • L j) = L j
    rw [smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
  · intro h
    refine tendsto_order.mpr ⟨fun b hb => (not_lt_of_ge (zero_le : 0 ≤ b) hb).elim, ?_⟩
    intro b hb
    obtain ⟨b', hb'₀, hb'b⟩ := exists_between hb
    have hb't : b' ≠ ⊤ := (hb'b.trans_le le_top).ne
    have hε : 0 < b'.toReal := ENNReal.toReal_pos hb'₀.ne' hb't
    let K : ℝ := (Module.finrank ℝ (ScaleForm A) + 1 : ℕ)
    have hpow : Tendsto (fun k : ℕ => K * (3 * scaleTolerance k / 4)) atTop (𝓝 0) := by
      unfold scaleTolerance ScaleGaugeSpec.scaleTolerance
      have hh := tendsto_pow_atTop_nhds_zero_of_lt_one
        (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num)
      simpa only [mul_zero, zero_div] using
        (tendsto_const_nhds.mul ((tendsto_const_nhds.mul hh).div_const 4) :
          Tendsto (fun k : ℕ => K * (3 * (1 / 2 : ℝ) ^ k / 4)) atTop (𝓝 (K * (3 * 0 / 4))))
    obtain ⟨k, hk, hkε⟩ := ((eventually_gt_atTop 0).and
      ((tendsto_order.mp hpow).2 _ hε)).exists
    obtain ⟨M, hM⟩ := (scaleGauge_finite_limsup_iff B e G estimate N L k).mp (h k hk)
    let R := max M 1
    have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have haev : ∀ᶠ a : ℝ in 𝓝[>] 0, a ∈ Ioo 0 R⁻¹ :=
      (nhdsGT_basis (0 : ℝ)).mem_of_mem (inv_pos.mpr hR)
    filter_upwards [haev] with a ha
    have haR : a * R < 1 := by
      simpa only [div_eq_mul_inv, one_mul] using
        (lt_div_iff₀ hR).mp (show a < 1 / R by simpa only [one_div] using ha.2)
    have hbound : f a ≤ ENNReal.ofReal (K * (3 * scaleTolerance k / 4)) := by
      refine limsup_le_of_le (h := ?_)
      filter_upwards [accurate k hk, hM] with j hj he
      apply ENNReal.ofReal_le_ofReal
      have hc := (scaleHull_balanced_convex B e G estimate (N j) k).2
      have h0 := mem_of_mem_nhds (scaleHull_mem_nhds B e G estimate (N j) k)
      have hg : gauge (scaleHull B e G estimate (N j) k) (a • L j) < 1 := by
        change gauge (scaleHull B e G estimate (N j) k) ((a : ℂ) • L j) < 1
        rw [gauge_smul (scaleHull_balanced_convex B e G estimate (N j) k).1,
          Complex.norm_real, Real.norm_of_nonneg ha.1.le]
        exact (mul_le_mul_of_nonneg_left (he.trans (le_max_left _ _)) ha.1.le).trans_lt haR
      exact (scaleHull_bounds B e G estimate (N j) k hj).2.2
        (setOfPred_gauge_lt_one_subset_self hc h0 (scaleHull_absorbent B e G estimate (N j) k) hg)
    exact hbound.trans_lt ((ENNReal.ofReal_le_ofReal hkε.le).trans_lt
      ((ENNReal.ofReal_toReal hb't).trans_lt hb'b))

end

end ArithmeticShiftLaws
