import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CCount
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CEnergyDef
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CHistoryDef
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPuzzle
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Disk
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real

noncomputable section

open Set MeasureTheory
open Specs.YeChenExp.CCount

namespace YeChenExp

abbrev activeIntervalLags := Specs.YeChenExp.CCount.activeIntervalLags

abbrev ScaledShortIntervalMultiplicityBound :=
  Specs.YeChenExp.CCount.ScaledShortIntervalMultiplicityBound

private theorem mem_activeIntervalLags {c : ℂ} {Γ : Set ℂ} {x : ℂ}
    {q m lo hi t : ℕ} :
    t ∈ activeIntervalLags c Γ x q m lo hi ↔
      (lo ≤ t ∧ t ≤ hi) ∧ 0 ∈ lagPiece c Γ x q m t := by
  classical
  simp [activeIntervalLags, Specs.YeChenExp.CCount.activeIntervalLags]

theorem lagRadius_pos : lagRadius_pos_type := by
  intro c Γ x q m t hΓ hadm ht
  have hdef := hadm t ht
  obtain ⟨hdom, hsc, hproper⟩ := puzzlePiece_domain hΓ hdef
  have hmark : lagPoint c x q t ∈ lagPiece c Γ x q m t :=
    mem_connectedComponentIn hdef
  exact conformalRadius_pos (isRiemannComponent_of_domain hdom.2.1 hsc hproper hmark)

theorem shortIntervalMultiplicityBound_mono : shortIntervalMultiplicityBound_mono_type := by
  intro c Γ x q m lo hi lo' hi' η M hlo hhi h a b ha hab hb hshort z s hs
  exact h a b (hlo.trans ha) hab (hb.trans hhi) hshort z s hs

theorem scaledShortIntervalMultiplicityBound_standard :
    scaledShortIntervalMultiplicityBound_standard_type := by
  classical
  intro c Γ x q m lo hi η M
  simp only [Specs.YeChenExp.CCount.ScaledShortIntervalMultiplicityBound,
    Specs.YeChenExp.CCount.activeIntervalLags, Specs.YeChenExp.CEnergyDef.ShortIntervalMultiplicityBound,
    Specs.YeChenExp.CEnergyDef.intervalLagCount, Finset.filter_filter, and_assoc, and_left_comm,
    and_comm]

theorem shortIntervalMultiplicityBound_iff : shortIntervalMultiplicityBound_iff_type := by
  classical
  intro c Γ x q m lo hi η M hlo hM
  let S := activeIntervalLags c Γ x q m lo hi
  let y := lagPoint c x q
  let ρ := lagRadius c Γ x q m
  have greatest := shortIntervalMultiplicity_isGreatest η 0 S y ρ
  change ShortIntervalMultiplicityBound c Γ x q m lo hi η M ↔
    (shortIntervalMultiplicity η 0 S y ρ : ℝ) ≤ M
  refine (scaledShortIntervalMultiplicityBound_standard c Γ x q m lo hi η M).symm.trans ?_
  constructor
  · intro h
    obtain ⟨u, z, s, hu, hs, hcard⟩ := greatest.1
    let T := shortIntervalCluster η 0 S y ρ u z s
    change T.card = _ at hcard
    rw [← hcard]
    by_cases ht : T.Nonempty
    · let a := T.min' ht
      let b := T.max' ht
      have mem (t : ℕ) (hmem : t ∈ T) :
          t ∈ S ∧ u ≤ (t : ℝ) ∧ (t : ℝ) ≤ (1 + η) * u ∧
            ‖y t - z‖ ≤ 10 * s ∧ s ≤ ρ t ∧ ρ t ≤ 2 * s := by
        simpa [T, shortIntervalCluster, Specs.YeChenExp.CHistoryDef.shortIntervalCluster] using hmem
      have ha := mem a (T.min'_mem ht)
      have hb := mem b (T.max'_mem ht)
      have hp : 0 ≤ 1 + η := by
        by_contra! hn
        have hnonpos := mul_nonpos_of_nonpos_of_nonneg hn.le (zero_le_one.trans hu)
        linarith [ha.2.1, ha.2.2.1]
      have hshort : (b : ℝ) ≤ (1 + η) * (a : ℝ) :=
        hb.2.2.1.trans (mul_le_mul_of_nonneg_left ha.2.1 hp)
      have hbound := h a b (mem_activeIntervalLags.mp ha.1).1.1
        (T.min'_le b (T.max'_mem ht)) (mem_activeIntervalLags.mp hb.1).1.2 hshort z s hs
      refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) hbound
      intro t hmem
      have ht' := mem t hmem
      exact Finset.mem_filter.mpr ⟨mem_activeIntervalLags.mpr
        ⟨⟨T.min'_le t hmem, T.le_max' t hmem⟩, (mem_activeIntervalLags.mp ht'.1).2⟩,
        ht'.2.2.2⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp ht]
      simpa using hM
  · intro h a b ha _ hb hshort z s hs
    let u : ℝ := a
    have hu : 1 ≤ u := by
      dsimp [u]
      exact_mod_cast hlo.trans ha
    let T := shortIntervalCluster η 0 S y ρ u z s
    have hT : (T.card : ℝ) ≤ M :=
      (Nat.cast_le.mpr (greatest.2 ⟨u, z, s, hu, hs, rfl⟩)).trans h
    refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) hT
    intro t ht
    obtain ⟨ht₁, ht₂⟩ := Finset.mem_filter.mp ht
    obtain ⟨⟨hat, htb⟩, hactive⟩ := mem_activeIntervalLags.mp ht₁
    have hlow : u ≤ (t : ℝ) := by
      dsimp [u]
      exact_mod_cast hat
    have hhigh : (t : ℝ) ≤ (1 + η) * u :=
      (show (t : ℝ) ≤ (b : ℝ) by exact_mod_cast htb).trans hshort
    have htS : t ∈ S := mem_activeIntervalLags.mpr ⟨⟨ha.trans hat, htb.trans hb⟩, hactive⟩
    simpa [T, shortIntervalCluster, Specs.YeChenExp.CHistoryDef.shortIntervalCluster] using
      (show t ∈ S ∧ u ≤ (t : ℝ) ∧ (t : ℝ) ≤ (1 + η) * u ∧
        ‖y t - z‖ ≤ 10 * s ∧ s ≤ ρ t ∧ ρ t ≤ 2 * s from ⟨htS, hlow, hhigh, ht₂⟩)

theorem activeIntervalMultiplicity_empty : activeIntervalMultiplicity_empty_type := by
  intro c Γ x q m lo hi η h
  rw [h]
  exact shortIntervalMultiplicity_empty η 0 (lagPoint c x q) (lagRadius c Γ x q m)

private theorem planeArea_real_ball (z : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    planeArea.real (Metric.ball z r) = r ^ 2 * Real.pi := by
  simp [Measure.real, Complex.volume_ball, ENNReal.toReal_ofReal hr]

theorem shortIntervalMultiplicityBound_of_disjoint :
    shortIntervalMultiplicityBound_of_disjoint_type := by
  classical
  intro c Γ x q m lo hi d hd hdisj η
  apply (scaledShortIntervalMultiplicityBound_standard ..).mp
  intro a b ha _ hb _ z s hs
  let y := lagPoint c x q
  let ρ := lagRadius c Γ x q m
  let T := (activeIntervalLags c Γ x q m a b).filter fun t =>
    ‖y t - z‖ ≤ 10 * s ∧ s ≤ ρ t ∧ ρ t ≤ 2 * s
  change (T.card : ℝ) ≤ _
  let B (t : ℕ) := Metric.ball (y t) (d * s)
  have mem (t : ℕ) (ht : t ∈ T) :
      t ∈ activeIntervalLags c Γ x q m lo hi ∧ ‖y t - z‖ ≤ 10 * s ∧ s ≤ ρ t := by
    obtain ⟨hactive, hdist, hlow, _⟩ := Finset.mem_filter.mp ht
    obtain ⟨⟨hat, htb⟩, hzero⟩ := mem_activeIntervalLags.mp hactive
    exact ⟨mem_activeIntervalLags.mpr ⟨⟨ha.trans hat, htb.trans hb⟩, hzero⟩, hdist, hlow⟩
  have hpair : (↑T : Set ℕ).PairwiseDisjoint B := by
    intro i hi j hj hij
    have hsmall (t : ℕ) (ht : t ∈ T) : B t ⊆ disk (y t) (d * ρ t) :=
      Metric.ball_subset_ball (mul_le_mul_of_nonneg_left (mem t ht).2.2 hd.le)
    exact (hdisj (mem i hi).1 (mem j hj).1 hij).mono (hsmall i hi) (hsmall j hj)
  have hsub : (⋃ t ∈ T, B t) ⊆ Metric.ball z ((10 + d) * s) := by
    intro w hw
    simp only [mem_iUnion] at hw
    obtain ⟨t, ht, hwt⟩ := hw
    rw [Metric.mem_ball] at ⊢
    have hdist : dist (y t) z ≤ 10 * s := by
      rw [dist_eq_norm]
      exact (mem t ht).2.1
    have hw' : dist w (y t) < d * s := hwt
    linarith [dist_triangle w (y t) z]
  have hsum := measureReal_mono (μ := planeArea) hsub
    (measure_ball_lt_top (μ := planeArea)).ne
  rw [measureReal_biUnion_finset hpair (fun _ _ => measurableSet_ball)
    (fun _ _ => (measure_ball_lt_top (μ := planeArea)).ne)] at hsum
  have hds : 0 < d * s := mul_pos hd hs
  have hrs : 0 ≤ (10 + d) * s := by positivity
  simp only [B, planeArea_real_ball _ hds.le, planeArea_real_ball _ hrs,
    Finset.sum_const, nsmul_eq_mul] at hsum
  have hcancel := le_of_mul_le_mul_right
    (by simpa only [mul_assoc] using hsum :
      ((T.card : ℝ) * (d * s) ^ 2) * Real.pi ≤ ((10 + d) * s) ^ 2 * Real.pi)
    Real.pi_pos
  have hscaled : (T.card : ℝ) * (d * s) ^ 2 ≤ (((10 + d) / d) ^ 2) * (d * s) ^ 2 := by
    convert hcancel using 1
    field_simp
  exact le_of_mul_le_mul_right hscaled (by positivity)

/-- Use a fixed cover for the normalized centers and finitely many dyadic scales. -/
theorem scaledShortIntervalMultiplicityBound_change :
    scaledShortIntervalMultiplicityBound_change_type := by
  classical
  intro K K' α β hK _ hα hβ
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * β / α) (show (1 : ℝ) < 2 by norm_num)
  obtain ⟨W, hW, hcover⟩ := Metric.totallyBounded_iff.mp
    (isCompact_closedBall (0 : ℂ) K').totallyBounded (K * α) (mul_pos hK hα)
  let P := (Finset.range n) ×ˢ hW.toFinset
  refine ⟨P.card + 1, by omega, ?_⟩
  intro c Γ x q m lo hi η M ρ ρ' hM hcomp hbound a b ha hab hb hshort z s hs
  let y := lagPoint c x q
  let S := activeIntervalLags c Γ x q m a b
  let T := S.filter fun t => ‖y t - z‖ ≤ K' * s ∧ s ≤ ρ' t ∧ ρ' t ≤ 2 * s
  let scale (j : ℕ) : ℝ := α * s * 2 ^ j
  let center (w : ℂ) := z + w * (s : ℂ)
  let U (p : ℕ × ℂ) := S.filter fun t =>
    ‖y t - center p.2‖ ≤ K * scale p.1 ∧ scale p.1 ≤ ρ t ∧ ρ t ≤ 2 * scale p.1
  change (T.card : ℝ) ≤ _
  have hbase : 0 < α * s := mul_pos hα hs
  have hscale (j : ℕ) : 0 < scale j := by dsimp [scale]; positivity
  have hsubset : T ⊆ P.biUnion U := by
    intro t ht
    obtain ⟨htS, hdist, hlow, hupp⟩ := Finset.mem_filter.mp ht
    obtain ⟨⟨hat, htb⟩, hactive⟩ := mem_activeIntervalLags.mp htS
    obtain ⟨hl, hr⟩ := hcomp t (mem_activeIntervalLags.mpr
      ⟨⟨ha.trans hat, htb.trans hb⟩, hactive⟩)
    have hnormlo : 1 ≤ ρ t / (α * s) := by
      rw [le_div_iff₀ hbase, one_mul]
      exact (mul_le_mul_of_nonneg_left hlow hα.le).trans hl
    have hnormhi : ρ t / (α * s) ≤ 2 * β / α := by
      apply (div_le_div_iff₀ hbase hα).mpr
      calc
        ρ t * α ≤ (β * (2 * s)) * α :=
          mul_le_mul_of_nonneg_right (hr.trans (mul_le_mul_of_nonneg_left hupp hβ.le)) hα.le
        _ = (2 * β) * (α * s) := by ring
    obtain ⟨j, hjlo, hjhi⟩ := exists_nat_pow_near hnormlo (show (1 : ℝ) < 2 by norm_num)
    have hj : j < n := (pow_lt_pow_iff_right₀ (show (1 : ℝ) < 2 by norm_num)).mp
      (hjlo.trans_lt (hnormhi.trans_lt hn))
    have hsl : scale j ≤ ρ t := by
      change α * s * 2 ^ j ≤ ρ t
      rw [mul_comm (α * s)]
      exact (le_div_iff₀ hbase).mp hjlo
    have hsu : ρ t ≤ 2 * scale j := by
      have hh := (div_lt_iff₀ hbase).mp hjhi
      rw [pow_succ] at hh
      calc
        ρ t ≤ (2 ^ j * 2) * (α * s) := hh.le
        _ = 2 * scale j := by unfold scale; ring
    let v := (y t - z) / (s : ℂ)
    have hv : v ∈ Metric.closedBall (0 : ℂ) K' := by
      rw [Metric.mem_closedBall, dist_zero_right]
      dsimp [v]
      rwa [norm_div, Complex.norm_real, Real.norm_of_nonneg hs.le, div_le_iff₀ hs]
    have hvUnion := hcover hv
    simp only [mem_iUnion] at hvUnion
    obtain ⟨w, hw, hvw⟩ := hvUnion
    have hvw' : ‖v - w‖ ≤ K * α := by
      rw [Metric.mem_ball, dist_eq_norm] at hvw
      exact hvw.le
    have hscast : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    have htranslate : y t - center w = (v - w) * (s : ℂ) := by
      dsimp [center, v]
      rw [sub_mul, div_mul_cancel₀ _ hscast]
      ring
    have hd : ‖y t - center w‖ ≤ K * scale j := by
      rw [htranslate, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
      calc
        ‖v - w‖ * s ≤ (K * α) * s := mul_le_mul_of_nonneg_right hvw' hs.le
        _ = K * (α * s) := by ring
        _ ≤ K * scale j := mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_right hbase.le (one_le_pow₀ (by norm_num))) hK.le
    exact Finset.mem_biUnion.mpr
      ⟨(j, w), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hj, hW.mem_toFinset.mpr hw⟩,
        Finset.mem_filter.mpr ⟨htS, hd, hsl, hsu⟩⟩
  calc
    (T.card : ℝ) ≤ ((P.biUnion U).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsubset)
    _ ≤ ∑ p ∈ P, ((U p).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ P, M := Finset.sum_le_sum fun p _ =>
      hbound a b ha hab hb hshort (center p.2) (scale p.1) (hscale p.1)
    _ ≤ ((P.card + 1 : ℕ) : ℝ) * M := by
      simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hM

end YeChenExp
