import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Hardy.TentDecomposition
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Hardy.ConicalSquareDefinition
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Hardy.WhitneyPartition
import MathGenome.Internal.HarmonicAnalysis01.AN06.Maximal.Comparison
import MathGenome.Internal.HarmonicAnalysis01.AN06.Maximal.HardyLittlewood
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Order.Int.LeastGreatest

/-! Whitney decomposition of the dyadic tent layers in AN06-C06-09. -/

noncomputable section

open Set MeasureTheory Metric TopologicalSpace
open scoped ENNReal
open AN06.Maximal (centeredBallMaximal centeredBallMaximal_weak_one
  uncenteredBallMaximal_le_centered)
open ExpandedFA.PartIV.HardyWhitney (DyadicCube)

namespace FourierAN06.Hardy.TentDecomposition

open Whitney (Point halfOpenCube closedDilate star)
open ConicalSquareDefinition (UpperHalfSpace scaleVolume scaleMeasure cone coneSquare conicalSquare
  conicalSquare_sq measurable_conicalSquare isOpen_cone)
open Specs.FourierAN06.Hardy.TentDecomposition (Decomposition TentBallCriterion
  DensityOpenEstimates LayerEnergy LevelPacking ExistsDecomposition)

abbrev height := Specs.FourierAN06.Hardy.TentDecomposition.height
abbrev levelSet := @Specs.FourierAN06.Hardy.TentDecomposition.levelSet
abbrev densityOpen := @Specs.FourierAN06.Hardy.TentDecomposition.densityOpen
abbrev tent := @Specs.FourierAN06.Hardy.TentDecomposition.tent
abbrev layer := @Specs.FourierAN06.Hardy.TentDecomposition.layer
abbrev piece := @Specs.FourierAN06.Hardy.TentDecomposition.piece
abbrev conicalMass := @Specs.FourierAN06.Hardy.TentDecomposition.conicalMass
abbrev energy := @Specs.FourierAN06.Hardy.TentDecomposition.energy

variable {d : ℕ}

/-- A tent contains exactly the positive-scale balls in its base. -/
theorem tent_iff_ball_subset : TentBallCriterion := by
  intro d V z
  change ENNReal.ofReal z.2.val ≤ infEDist z.1 Vᶜ ↔ ball z.1 z.2.val ⊆ V
  simp_rw [le_infEDist, ENNReal.ofReal_le_iff_le_toReal (edist_ne_top _ _), ← dist_edist]
  constructor
  · intro h x hx
    by_contra hn
    exact (not_le_of_gt (mem_ball.mp hx)) (by simpa only [dist_comm z.1 x] using h x hn)
  · intro h x hx
    rw [dist_comm]
    exact le_of_not_gt fun hn => hx (h (mem_ball.mpr hn))

private theorem measurableSet_tent (V : Set (Point d)) : MeasurableSet (tent V) :=
  (isClosed_le (ENNReal.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd))
    (continuous_infEDist.comp (continuous_fst : Continuous (Prod.fst : UpperHalfSpace d → Point d)))
    ).measurableSet

private theorem densityOpen_iff {O : Set (Point d)} {x : Point d} :
    x ∈ densityOpen O ↔ ∃ c : Point d, ∃ r : ℝ, 0 < r ∧ x ∈ ball c r ∧
      (1 / 2 : ℝ≥0∞) < Specs.AN06.Maximal.ballAverage (O.indicator fun _ => (1 : ℝ)) c r := by
  change (1 / 2 : ℝ≥0∞) < (⨆ c, ⨆ r : ℝ, ⨆ (_ : 0 < r), ⨆ (_ : x ∈ ball c r), _) ↔ _
  simp only [lt_iSup_iff]
  aesop

private theorem isOpen_densityOpen (O : Set (Point d)) : IsOpen (densityOpen O) := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨c, r, hr, hxc, ha⟩ := densityOpen_iff.mp hx
  exact ⟨ball c r, fun _ hy => densityOpen_iff.mpr ⟨c, r, hr, hy, ha⟩, isOpen_ball, hxc⟩

private theorem monotone_densityOpen : Monotone (densityOpen (d := d)) := by
  intro U V hUV x hx
  obtain ⟨c, r, hr, hxc, ha⟩ := densityOpen_iff.mp hx
  refine densityOpen_iff.mpr ⟨c, r, hr, hxc, ha.trans_le ?_⟩
  apply ENNReal.div_le_div_right
  apply lintegral_mono
  intro y
  by_cases hy : y ∈ U
  · simp [indicator_of_mem hy, indicator_of_mem (hUV hy)]
  · simp [indicator_of_notMem hy]

private def weakConstant (d : ℕ) : ℝ≥0∞ :=
  (5 : ℝ≥0∞) ^ d / ENNReal.ofReal ((1 / 2 : ℝ) / (2 : ℝ) ^ d)

private theorem weakThreshold_pos (d : ℕ) : 0 < (1 / 2 : ℝ) / (2 : ℝ) ^ d := by positivity

private theorem weakConstant_pos (d : ℕ) : 0 < weakConstant d := by
  unfold weakConstant
  exact ENNReal.div_pos (by positivity : (5 : ℝ≥0∞) ^ d ≠ 0) ENNReal.ofReal_ne_top

private theorem weakConstant_lt_top (d : ℕ) : weakConstant d < ⊤ := by
  unfold weakConstant
  exact ENNReal.div_lt_top (by finiteness) (ne_of_gt (ENNReal.ofReal_pos.mpr (weakThreshold_pos d)))

private theorem volume_densityOpen_le (hd : 0 < d) (O : Set (Point d))
    (hO : MeasurableSet O) (hf : volume O < ⊤) :
    volume (densityOpen O) ≤ weakConstant d * volume O := by
  let a : ℝ := (1 / 2) / (2 : ℝ) ^ d
  let f : Point d → ℝ := O.indicator fun _ => 1
  have ha : 0 < a := weakThreshold_pos d
  have hi : Integrable f volume :=
    (integrableOn_const (C := (1 : ℝ)) hf.ne).integrable_indicator hO
  have ha' : ENNReal.ofReal a * (2 : ℝ≥0∞) ^ d = 1 / 2 := by
    dsimp [a]
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
      show ENNReal.ofReal 2 = 2 by norm_num, ENNReal.div_mul_cancel]
    · norm_num [ENNReal.ofReal_div_of_pos]
    · positivity
    · finiteness
  have hsub : densityOpen O ⊆ {x | ENNReal.ofReal a < centeredBallMaximal f x} := by
    intro x hx
    have h : (1 / 2 : ℝ≥0∞) < (2 : ℝ≥0∞) ^ d * centeredBallMaximal f x :=
      lt_of_lt_of_le hx (uncenteredBallMaximal_le_centered f x)
    change ENNReal.ofReal a < centeredBallMaximal f x
    by_contra! hh
    have hle := mul_le_mul_right hh (a := (2 : ℝ≥0∞) ^ d)
    rw [mul_comm ((2 : ℝ≥0∞) ^ d) (ENNReal.ofReal a), ha'] at hle
    exact (not_lt_of_ge hle) h
  have hnorm : (fun x => ‖f x‖) = f := by
    funext x
    by_cases hx : x ∈ O <;> simp [f, hx]
  calc
    volume (densityOpen O) ≤ _ := measure_mono hsub
    _ ≤ _ := centeredBallMaximal_weak_one d hd f hi a ha
    _ = _ := by
      rw [hnorm]
      change (5 : ℝ≥0∞) ^ d * ENNReal.ofReal (∫ x, O.indicator 1 x ∂volume) /
        ENNReal.ofReal a = _
      rw [integral_indicator_one hO, Measure.real,
        ENNReal.ofReal_toReal hf.ne, weakConstant, div_eq_mul_inv, div_eq_mul_inv]
      ac_rfl

/-- Open density enlargements are monotone and satisfy a dimension-only weak bound. -/
theorem densityOpen_estimates : DensityOpenEstimates := by
  intro d hd
  exact ⟨weakConstant d, weakConstant_pos d, weakConstant_lt_top d, isOpen_densityOpen,
    monotone_densityOpen, volume_densityOpen_le hd⟩

private theorem height_pos (k : ℤ) : 0 < height k := ENNReal.ofReal_pos.mpr (by positivity)

private theorem height_lt_top (k : ℤ) : height k < ⊤ := ENNReal.ofReal_lt_top

private theorem height_mono : Monotone height := by
  intro k l h
  exact ENNReal.ofReal_le_ofReal (zpow_le_zpow_right₀ (by norm_num) h)

private theorem height_succ (k : ℤ) : height (k + 1) = height k * 2 := by
  simp [height, Specs.FourierAN06.Hardy.TentDecomposition.height, zpow_add₀,
    ENNReal.ofReal_mul (show 0 ≤ (2 : ℝ) ^ k by positivity)]

private theorem measurableSet_levelSet {F : UpperHalfSpace d → ℂ} (hF : Measurable F) (k : ℤ) :
    MeasurableSet (levelSet F k) :=
  measurableSet_lt measurable_const (measurable_conicalSquare F hF)

private theorem antitone_levelSet (F : UpperHalfSpace d → ℂ) : Antitone (levelSet F) :=
  fun _ _ h _ hx => lt_of_le_of_lt (height_mono h) hx

private theorem antitone_bases (F : UpperHalfSpace d → ℂ) :
    Antitone (fun k => densityOpen (levelSet F k)) :=
  monotone_densityOpen.comp_antitone (antitone_levelSet F)

private theorem volume_levelSet_mul_le_mass {F : UpperHalfSpace d → ℂ} (hF : Measurable F)
    {p : ℝ} (hp : 0 < p) (k : ℤ) :
    height k ^ p * volume (levelSet F k) ≤ conicalMass p F := by
  have h := mul_meas_ge_le_lintegral (μ := (volume : Measure (Point d)))
    ((measurable_conicalSquare F hF).pow_const p) (height k ^ p)
  refine le_trans ?_ h
  gcongr
  exact fun x (hx : x ∈ levelSet F k) =>
    (ENNReal.rpow_lt_rpow (show height k < conicalSquare F x from hx) hp).le

private theorem volume_levelSet_lt_top {F : UpperHalfSpace d → ℂ} (hF : Measurable F)
    {p : ℝ} (hp : 0 < p) (hfin : conicalMass p F < ⊤) (k : ℤ) :
    volume (levelSet F k) < ⊤ := by
  have h := (volume_levelSet_mul_le_mass hF hp k).trans_lt hfin
  by_contra! hk
  rw [top_le_iff.mp hk, ENNReal.mul_top (by exact ne_of_gt (ENNReal.rpow_pos (height_pos k)
    (height_lt_top k).ne))] at h
  exact (lt_irrefl ⊤) h

private theorem volume_base_lt_top (hd : 0 < d) {F : UpperHalfSpace d → ℂ}
    (hF : Measurable F) {p : ℝ} (hp : 0 < p) (hfin : conicalMass p F < ⊤) (k : ℤ) :
    volume (densityOpen (levelSet F k)) < ⊤ :=
  (volume_densityOpen_le hd _ (measurableSet_levelSet hF k)
    (volume_levelSet_lt_top hF hp hfin k)).trans_lt
    (ENNReal.mul_lt_top (weakConstant_lt_top d) (volume_levelSet_lt_top hF hp hfin k))

private theorem exists_height_interval {s : ℝ≥0∞} (hs : 0 < s) (hfin : s < ⊤) :
    ∃ m : ℤ, height m ≤ s ∧ s < height (m + 1) := by
  have hs' := ENNReal.toReal_pos hs.ne' hfin.ne
  obtain ⟨m, hm, hm'⟩ := exists_mem_Ico_zpow hs' (show (1 : ℝ) < 2 by norm_num)
  refine ⟨m, ?_, ?_⟩
  · simpa only [height, Specs.FourierAN06.Hardy.TentDecomposition.height, ENNReal.ofReal_toReal hfin.ne]
      using ENNReal.ofReal_le_ofReal hm
  · rw [← ENNReal.ofReal_toReal hfin.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
      (by simpa [zpow_add₀ (show (2 : ℝ) ≠ 0 by norm_num), mul_comm] using hm')

private theorem exists_height_lt {s : ℝ≥0∞} (hs : 0 < s) : ∃ k : ℤ, height k < s := by
  by_cases htop : s = ⊤
  · exact ⟨0, htop ▸ height_lt_top 0⟩
  obtain ⟨m, hm, _⟩ := exists_height_interval hs (lt_top_iff_ne_top.mpr htop)
  refine ⟨m - 1, lt_of_lt_of_le ?_ hm⟩
  have hz : height (m - 1 + 1) = height m := by congr 1; omega
  rw [← hz, height_succ]
  exact by
    conv_lhs => rw [← mul_one (height (m - 1))]
    exact ENNReal.mul_lt_mul_right (height_pos _).ne' (height_lt_top _).ne (by norm_num)

private theorem height_shift (m : ℤ) (n : ℕ) :
    height (m - n) = height m * ((2 : ℝ≥0∞)⁻¹) ^ n := by
  unfold height Specs.FourierAN06.Hardy.TentDecomposition.height
  rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, div_eq_mul_inv,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_pow (by positivity), show ENNReal.ofReal 2 = 2 by norm_num, ENNReal.inv_pow]

private theorem geometric_level_bound {p : ℝ} (hp : 0 < p) (s : ℝ≥0∞) :
    (∑' k : ℤ, {k : ℤ | height k < s}.indicator (fun k => height k ^ p) k) ≤
      (1 - ((2 : ℝ≥0∞)⁻¹) ^ p)⁻¹ * s ^ p := by
  let q : ℝ≥0∞ := ((2 : ℝ≥0∞)⁻¹) ^ p
  have hq : q < 1 := by
    change ((2 : ℝ≥0∞)⁻¹) ^ p < 1
    rw [← ENNReal.one_rpow p]
    exact ENNReal.rpow_lt_rpow (by norm_num : (2 : ℝ≥0∞)⁻¹ < 1) hp
  by_cases hs : s = 0
  · simp [hs]
  by_cases htop : s = ⊤
  · simp [htop, ENNReal.top_rpow_of_pos hp]
  obtain ⟨m, hm, hm'⟩ := exists_height_interval (pos_iff_ne_zero.mpr hs) (lt_top_iff_ne_top.mpr htop)
  let e : ℕ ≃ Set.Iic m :=
    { toFun := fun n => ⟨m - (n : ℤ), by simp⟩
      invFun := fun k => (m - k.val).toNat
      left_inv := by intro n; simp
      right_inv := by
        intro k
        apply Subtype.ext
        have hk : k.val ≤ m := k.property
        change m - ((m - k.val).toNat : ℤ) = k.val
        omega }
  calc
    _ ≤ ∑' k : ℤ, (Set.Iic m).indicator (fun k => height k ^ p) k := by
      apply ENNReal.tsum_le_tsum
      intro k
      by_cases hk : k ∈ {k : ℤ | height k < s}
      · have hkm : k ≤ m := by
          by_contra! hn
          exact (not_lt_of_ge (height_mono (show m + 1 ≤ k by omega)))
            (lt_trans hk hm')
        rw [indicator_of_mem hk, indicator_of_mem (show k ∈ Iic m from hkm)]
      · rw [indicator_of_notMem hk]
        exact bot_le
    _ = ∑' n : ℕ, height m ^ p * q ^ n := by
      rw [← tsum_subtype, ← e.tsum_eq]
      refine tsum_congr fun n => ?_
      change height (m - n) ^ p = _
      rw [height_shift, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
      congr 1
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_comm,
        ENNReal.rpow_mul, ENNReal.rpow_natCast]
    _ = (1 - q)⁻¹ * height m ^ p := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, mul_comm]
    _ ≤ _ := mul_le_mul_right (ENNReal.rpow_le_rpow hm hp.le) _

/-- Sum the dyadic superlevel measures with the weights `2^(kp)`. -/
theorem level_packing : LevelPacking := by
  intro p hp
  let q : ℝ≥0∞ := ((2 : ℝ≥0∞)⁻¹) ^ p
  have hq : q < 1 := by
    change ((2 : ℝ≥0∞)⁻¹) ^ p < 1
    rw [← ENNReal.one_rpow p]
    exact ENNReal.rpow_lt_rpow (by norm_num : (2 : ℝ≥0∞)⁻¹ < 1) hp
  let B : ℝ≥0∞ := (1 - q)⁻¹
  refine ⟨B, ENNReal.inv_pos.mpr (ne_of_lt (lt_of_le_of_lt tsub_le_self (by simp))),
    ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hq), ?_⟩
  intro d F hF
  calc
    _ = ∑' k : ℤ, ∫⁻ x, (levelSet F k).indicator (fun _ => height k ^ p) x ∂volume := by
      simp_rw [lintegral_indicator_const (measurableSet_levelSet hF _)]
    _ = ∫⁻ x, ∑' k : ℤ, (levelSet F k).indicator (fun _ => height k ^ p) x ∂volume := by
      rw [lintegral_tsum (fun k => (measurable_const.indicator (measurableSet_levelSet hF k)).aemeasurable)]
    _ ≤ ∫⁻ x, B * conicalSquare F x ^ p ∂volume := by
      refine lintegral_mono fun x => ?_
      convert geometric_level_bound hp (conicalSquare F x) using 2
      ext k
      by_cases hk : height k < conicalSquare F x <;> simp [levelSet, Specs.FourierAN06.Hardy.TentDecomposition.levelSet, hk]
    _ = _ := lintegral_const_mul _ ((measurable_conicalSquare F hF).pow_const p)

private theorem volume_univ_eq_top (hd : 0 < d) : volume (univ : Set (Point d)) = ⊤ := by
  have h := (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (s := (univ : Set (Fin d → ℝ))) MeasurableSet.univ.nullMeasurableSet
  rw [preimage_univ, volume_pi, Measure.pi_univ] at h
  simpa only [Real.volume_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.top_pow (Nat.ne_of_gt hd)] using h

private theorem compl_nonempty_of_volume_lt_top (hd : 0 < d) {V : Set (Point d)}
    (hV : volume V < ⊤) : Vᶜ.Nonempty := by
  by_contra! h
  have he : V = univ := by
    apply eq_univ_of_forall
    intro x
    by_contra hx
    have hx' : x ∈ Vᶜ := hx
    rw [h] at hx'
    exact hx'
  exact hV.ne (he ▸ volume_univ_eq_top hd)

private theorem ballAverage_indicator (O : Set (Point d)) (hO : MeasurableSet O)
    (c : Point d) (r : ℝ) :
    Specs.AN06.Maximal.ballAverage (O.indicator fun _ => (1 : ℝ)) c r =
      volume (ball c r ∩ O) / volume (ball c r) := by
  unfold Specs.AN06.Maximal.ballAverage
  congr 1
  have hfun : (fun y : Point d => ‖O.indicator (fun _ => (1 : ℝ)) y‖ₑ) =
      O.indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext y
    by_cases hy : y ∈ O <;> simp [hy]
  rw [hfun, setLIntegral_indicator hO, setLIntegral_one, inter_comm]

private theorem half_ball_outside {O : Set (Point d)} (hO : MeasurableSet O)
    {c x : Point d} {r : ℝ} (hr : 0 < r) (hx : x ∈ ball c r) (hx' : x ∉ densityOpen O) :
    volume (ball c r) / 2 ≤ volume (ball c r \ O) := by
  have hvolPos : 0 < volume (ball c r) := isOpen_ball.measure_pos volume ⟨x, hx⟩
  have hvolFin : volume (ball c r) < ⊤ := measure_ball_lt_top
  have havg : Specs.AN06.Maximal.ballAverage (O.indicator fun _ => (1 : ℝ)) c r ≤ 1 / 2 :=
    le_of_not_gt fun hh => hx' (densityOpen_iff.mpr ⟨c, r, hr, hx, hh⟩)
  rw [ballAverage_indicator _ hO, ENNReal.div_le_iff hvolPos.ne' hvolFin.ne] at havg
  have heq : (1 / 2 : ℝ≥0∞) * volume (ball c r) = volume (ball c r) / 2 := by
    simp [div_eq_mul_inv, mul_comm]
  rw [heq] at havg
  calc
    volume (ball c r) / 2 = volume (ball c r) - volume (ball c r) / 2 :=
      (ENNReal.sub_half hvolFin.ne).symm
    _ ≤ volume (ball c r) - volume (ball c r ∩ O) := tsub_le_tsub_left havg _
    _ = volume (ball c r \ O) := by
      rw [← measure_sdiff_add_inter _ hO, ENNReal.add_sub_cancel_right
        ((measure_mono inter_subset_left).trans_lt hvolFin).ne]

private theorem scaleDensity_measurable (n : ℕ) :
    Measurable (fun t : Specs.FourierAN06.Hardy.RealHardyDefinitions.Scale =>
      ENNReal.ofReal ((t.val ^ n)⁻¹)) :=
  ((measurable_subtype_coe.pow_const n).inv).ennreal_ofReal

private theorem scaleMeasure_openPos (n : ℕ) : (scaleMeasure n).IsOpenPosMeasure := by
  let : scaleVolume.IsOpenPosMeasure :=
    Measure.IsOpenPosMeasure.comap volume
      (isOpen_Ioi (a := (0 : ℝ))).isOpenEmbedding_subtypeVal
  constructor
  intro U hU hUn
  change scaleVolume.withDensity (fun t => ENNReal.ofReal ((t.val ^ n)⁻¹)) U ≠ 0
  intro hzero
  have hzero' := (withDensity_apply_eq_zero (μ := scaleVolume) (scaleDensity_measurable n)).mp hzero
  have h : {t : Specs.FourierAN06.Hardy.RealHardyDefinitions.Scale |
      ENNReal.ofReal ((t.val ^ n)⁻¹) ≠ 0} = univ := by
    ext t
    simp only [mem_ofPred_eq, mem_univ, iff_true]
    exact (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos t.property n))).ne'
  rw [h, univ_inter] at hzero'
  exact hU.measure_ne_zero scaleVolume hUn hzero'

private theorem conicalSquare_pos_of_mem_ball {F : UpperHalfSpace d → ℂ} (hF : Continuous F)
    {z : UpperHalfSpace d} (hz : F z ≠ 0) {x : Point d} (hx : x ∈ ball z.1 z.2.val) :
    0 < conicalSquare F x := by
  let μ := (volume : Measure (Point d)).prod (scaleMeasure (d + 1))
  let : (scaleMeasure (d + 1)).IsOpenPosMeasure := scaleMeasure_openPos (d + 1)
  let U := cone x ∩ {w | F w ≠ 0}
  have hU : IsOpen U := (isOpen_cone x).inter (isOpen_ne_fun hF continuous_const)
  have hzU : z ∈ U := ⟨by simpa [cone, Specs.FourierAN06.Hardy.ConicalSquareDefinition.cone,
    dist_comm] using hx, hz⟩
  have hμU := hU.measure_pos μ ⟨z, hzU⟩
  have hq : 0 < coneSquare F x := by
    change 0 < ∫⁻ w in cone x, ‖F w‖ₑ ^ (2 : ℕ) ∂μ
    rw [lintegral_pos_iff_support (hF.measurable.enorm.pow_const 2)]
    have hsub : U ⊆ Function.support (fun w : UpperHalfSpace d => ‖F w‖ₑ ^ (2 : ℕ)) ∩ cone x := by
      intro w hw
      exact ⟨pow_ne_zero _ (by simpa using hw.2), hw.1⟩
    rw [Measure.restrict_apply (measurableSet_support (hF.measurable.enorm.pow_const 2))]
    exact hμU.trans_le (measure_mono hsub)
  exact ENNReal.rpow_pos_of_nonneg hq (by norm_num)

private theorem exists_tent_level {F : UpperHalfSpace d → ℂ} (hF : Continuous F)
    {z : UpperHalfSpace d} (hz : F z ≠ 0) :
    ∃ k : ℤ, z ∈ tent (densityOpen (levelSet F k)) := by
  let B := ball z.1 z.2.val
  have hBpos : 0 < volume B := isOpen_ball.measure_pos volume ⟨z.1, mem_ball_self z.2.property⟩
  have hBfin : volume B < ⊤ := measure_ball_lt_top
  have hcover : (⋃ k : ℤ, B ∩ levelSet F k) = B := by
    apply Subset.antisymm
    · exact iUnion_subset fun _ => inter_subset_left
    · intro x hx
      obtain ⟨k, hk⟩ := exists_height_lt (conicalSquare_pos_of_mem_ball hF hz hx)
      exact mem_iUnion.mpr ⟨k, hx, hk⟩
  have hanti : Antitone fun k : ℤ => B ∩ levelSet F k :=
    fun _ _ h => inter_subset_inter_right _ (antitone_levelSet F h)
  have hsup : volume B = ⨆ k : ℤ, volume (B ∩ levelSet F k) := by
    rw [← hanti.measure_iUnion, hcover]
  obtain ⟨k, hk⟩ := lt_iSup_iff.mp ((ENNReal.half_lt_self hBpos.ne' hBfin.ne).trans_eq hsup)
  have hAvg : (1 / 2 : ℝ≥0∞) <
      Specs.AN06.Maximal.ballAverage ((levelSet F k).indicator fun _ => (1 : ℝ)) z.1 z.2.val := by
    rw [ballAverage_indicator _ (measurableSet_levelSet hF.measurable k),
      ENNReal.lt_div_iff_mul_lt (Or.inl hBpos.ne') (Or.inl hBfin.ne)]
    simpa [B, div_eq_mul_inv, mul_comm] using hk
  refine ⟨k, (tent_iff_ball_subset z).mpr ?_⟩
  exact fun x hx => densityOpen_iff.mpr ⟨z.1, z.2.val, z.2.property, hx, hAvg⟩

private theorem antitone_tents (F : UpperHalfSpace d → ℂ) :
    Antitone (fun k => tent (densityOpen (levelSet F k))) := by
  intro k l hkl z hz
  exact (tent_iff_ball_subset z).mpr
    (((tent_iff_ball_subset z).mp hz).trans (antitone_bases F hkl))

private theorem exists_layer (hd : 0 < d) {F : UpperHalfSpace d → ℂ} (hF : Continuous F)
    {p : ℝ} (hp : 0 < p) (hmass : conicalMass p F < ⊤)
    {z : UpperHalfSpace d} (hz : F z ≠ 0) : ∃ k : ℤ, z ∈ layer F k := by
  let B := ball z.1 z.2.val
  have hBpos : 0 < volume B := isOpen_ball.measure_pos volume ⟨z.1, mem_ball_self z.2.property⟩
  obtain ⟨K, _, hKfin, hK⟩ := level_packing p hp
  have hsum : (∑' k : ℤ, height k ^ p * volume (densityOpen (levelSet F k))) < ⊤ := by
    calc
      _ ≤ ∑' k : ℤ, weakConstant d * (height k ^ p * volume (levelSet F k)) := by
        apply ENNReal.tsum_le_tsum
        intro k
        have hle := volume_densityOpen_le hd _ (measurableSet_levelSet hF.measurable k)
          (volume_levelSet_lt_top hF.measurable hp hmass k)
        exact (mul_le_mul_right hle _).trans_eq (by ac_rfl)
      _ ≤ weakConstant d * (K * conicalMass p F) := by
        rw [ENNReal.tsum_mul_left]
        exact mul_le_mul_right (hK F hF.measurable) _
      _ < ⊤ := ENNReal.mul_lt_top (weakConstant_lt_top d) (ENNReal.mul_lt_top hKfin hmass)
  have hhigh : ∃ k : ℤ, z ∉ tent (densityOpen (levelSet F k)) := by
    by_contra! hall
    have hterm (n : ℕ) :
        volume B ≤ height (n : ℤ) ^ p * volume (densityOpen (levelSet F n)) := by
      have hsub := (tent_iff_ball_subset z).mp (hall n)
      have hw : 1 ≤ height (n : ℤ) ^ p := by
        have h0 : height 0 = 1 := by norm_num [height, Specs.FourierAN06.Hardy.TentDecomposition.height]
        rw [← ENNReal.one_rpow p, ← h0]
        exact ENNReal.rpow_le_rpow (height_mono (by omega)) hp.le
      calc
        _ ≤ volume (densityOpen (levelSet F n)) := measure_mono hsub
        _ ≤ _ := le_mul_of_one_le_left' hw
    have hdiv : (∑' _ : ℕ, volume B) = ⊤ :=
      ENNReal.tsum_const_eq_top_of_ne_zero hBpos.ne'
    have hi : Function.Injective (fun n : ℕ => (n : ℤ)) := by
      intro a b h
      change (a : ℤ) = (b : ℤ) at h
      omega
    have hle :
        (∑' _ : ℕ, volume B) ≤ ∑' k : ℤ, height k ^ p * volume (densityOpen (levelSet F k)) :=
      (ENNReal.tsum_le_tsum hterm).trans
        (ENNReal.tsum_comp_le_tsum_of_injective hi
          (fun k => height k ^ p * volume (densityOpen (levelSet F k))))
    rw [hdiv] at hle
    exact hsum.not_ge hle
  obtain ⟨b, hb⟩ := hhigh
  have hanti := antitone_tents F
  obtain ⟨k, hk, hkmax⟩ := Int.exists_greatest_of_bdd
    (P := fun k => z ∈ tent (densityOpen (levelSet F k)))
    ⟨b, fun j hj => le_of_not_gt fun hjb => hb (hanti hjb.le hj)⟩
    (exists_tent_level hF hz)
  exact ⟨k, hk, fun h => by have := hkmax (k + 1) h; omega⟩

private abbrev upperMeasure (d n : ℕ) : Measure (UpperHalfSpace d) :=
  (volume : Measure (Point d)).prod (scaleMeasure n)

private theorem volume_ball_scale (x : Point d) {t : ℝ} (ht : 0 < t) :
    volume (ball x t) = ENNReal.ofReal t ^ d * volume (ball (0 : Point d) 1) := by
  conv_lhs => rw [← mul_one t]
  rw [Measure.addHaar_ball_mul_of_pos volume x ht 1, finrank_euclideanSpace,
    Fintype.card_fin, ENNReal.ofReal_pow ht.le, Measure.addHaar_ball_center volume (0 : Point d)]

private theorem lintegral_scale_weight (g : UpperHalfSpace d → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ z, (ENNReal.ofReal z.2.val) ^ d * g z ∂upperMeasure d (d + 1)) =
      ∫⁻ z, g z ∂upperMeasure d 1 := by
  have hw : Measurable (fun z : UpperHalfSpace d => ENNReal.ofReal z.2.val ^ d * g z) :=
    ((measurable_subtype_coe.comp measurable_snd).ennreal_ofReal.pow_const d).mul hg
  rw [lintegral_prod_symm' _ hw, lintegral_prod_symm' _ hg]
  change (∫⁻ t, (∫⁻ y, ENNReal.ofReal t.val ^ d * g (y, t) ∂volume)
    ∂(scaleVolume.withDensity fun t => ENNReal.ofReal ((t.val ^ (d + 1))⁻¹))) =
      ∫⁻ t, (∫⁻ y, g (y, t) ∂volume)
        ∂(scaleVolume.withDensity fun t => ENNReal.ofReal ((t.val ^ 1)⁻¹))
  rw [lintegral_withDensity_eq_lintegral_mul scaleVolume (scaleDensity_measurable (d + 1))
      hw.lintegral_prod_left',
    lintegral_withDensity_eq_lintegral_mul scaleVolume (scaleDensity_measurable 1)
      hg.lintegral_prod_left']
  refine lintegral_congr fun t => ?_
  simp only [Pi.mul_apply, pow_one]
  have hgt : Measurable (fun y : Point d => g (y, t)) := hg.comp measurable_prodMk_right
  have he :
      (∫⁻ y : Point d, ENNReal.ofReal t.val ^ d * g (y, t) ∂volume) =
        ENNReal.ofReal t.val ^ d * ∫⁻ y : Point d, g (y, t) ∂volume :=
    lintegral_const_mul _ hgt
  rw [he]
  rw [← mul_assoc, ← ENNReal.ofReal_pow t.property.le,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg t.property.le _))]
  congr 2
  rw [pow_succ]
  field_simp [ne_of_gt t.property]

private def ballConstant (d : ℕ) : ℝ≥0∞ := volume (ball (0 : Point d) 1) / 2

private theorem ballConstant_pos (d : ℕ) : 0 < ballConstant d :=
  ENNReal.half_pos (isOpen_ball.measure_ne_zero volume ⟨0, mem_ball_self one_pos⟩)

private theorem ballConstant_lt_top (d : ℕ) : ballConstant d < ⊤ :=
  ENNReal.half_le_self.trans_lt measure_ball_lt_top

private theorem height_succ_sq (k : ℤ) : height (k + 1) ^ (2 : ℕ) = 4 * height k ^ (2 : ℕ) := by
  rw [height_succ, mul_pow, mul_comm]
  norm_num

/-- Integrate the cone over the portion of each contributing ball outside the next level. -/
theorem layer_energy : LayerEnergy := by
  intro d _
  let c := ballConstant d
  refine ⟨c⁻¹ * 4, ?_, ?_, ?_⟩
  · exact CanonicallyOrderedAdd.mul_pos.mpr
      ⟨ENNReal.inv_pos.mpr (ballConstant_lt_top d).ne, by norm_num⟩
  · exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (ballConstant_pos d)) (by norm_num)
  intro F hF _ _ _ k P D hP hD hPL hPD
  let O := levelSet F (k + 1)
  let E := D \ O
  have hO : MeasurableSet O := measurableSet_levelSet hF (k + 1)
  have hE : MeasurableSet E := hD.diff hO
  let H : UpperHalfSpace d → ℝ≥0∞ := P.indicator (fun z => ‖F z‖ₑ ^ (2 : ℕ))
  have hH : Measurable H := (hF.enorm.pow_const 2).indicator hP
  let R : Set (Point d × UpperHalfSpace d) := {u | u.1 ∈ E ∧ u.2 ∈ cone u.1}
  have hR : MeasurableSet R := by
    exact (hE.preimage measurable_fst).inter
      ((isOpen_lt ((continuous_fst.comp continuous_snd).dist continuous_fst)
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).measurableSet)
  let K : Point d × UpperHalfSpace d → ℝ≥0∞ := R.indicator (fun u => H u.2)
  have hK : Measurable K := (hH.comp measurable_snd).indicator hR
  have hslice (z : UpperHalfSpace d) :
      c * (ENNReal.ofReal z.2.val ^ d * H z) ≤ ∫⁻ x, K (x, z) ∂volume := by
    by_cases hz : z ∈ P
    · have hzL := hPL hz
      have hnot : ¬ball z.1 z.2.val ⊆ densityOpen O :=
        fun hs => hzL.2 ((tent_iff_ball_subset z).mpr hs)
      obtain ⟨x, hx, hx'⟩ := not_subset.mp hnot
      have hout := half_ball_outside hO z.2.property hx hx'
      have heq : (fun x => K (x, z)) =
          (ball z.1 z.2.val \ O).indicator (fun _ => H z) := by
        funext x
        have hxiff : (x, z) ∈ R ↔ x ∈ ball z.1 z.2.val \ O := by
          change (x ∈ E ∧ dist z.1 x < z.2.val) ↔ x ∈ ball z.1 z.2.val \ O
          rw [dist_comm z.1 x, ← mem_ball]
          exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hPD z hz h.1, h.2⟩, h.1⟩⟩
        by_cases hx : x ∈ ball z.1 z.2.val \ O
        · exact (indicator_of_mem (hxiff.mpr hx) _).trans (indicator_of_mem hx (fun _ => H z)).symm
        · exact (indicator_of_notMem (fun h => hx (hxiff.mp h)) _).trans
            (indicator_of_notMem hx _).symm
      rw [heq, lintegral_indicator_const (isOpen_ball.measurableSet.diff hO)]
      calc
        _ = H z * (volume (ball z.1 z.2.val) / 2) := by
          dsimp only [c, ballConstant]
          rw [volume_ball_scale z.1 z.2.property, div_eq_mul_inv, div_eq_mul_inv]
          ac_rfl
        _ ≤ _ := mul_le_mul_right hout _
    · rw [show H z = 0 from indicator_of_notMem hz _, mul_zero, mul_zero]
      exact bot_le
  have hbase (x : Point d) :
      (∫⁻ z, K (x, z) ∂upperMeasure d (d + 1)) ≤
        E.indicator (fun _ => height (k + 1) ^ (2 : ℕ)) x := by
    by_cases hx : x ∈ E
    · rw [indicator_of_mem hx]
      have hs : conicalSquare F x ≤ height (k + 1) := le_of_not_gt hx.2
      calc
        _ ≤ coneSquare F x := by
          change _ ≤ ∫⁻ z in cone x, ‖F z‖ₑ ^ (2 : ℕ) ∂upperMeasure d (d + 1)
          rw [← lintegral_indicator (isOpen_cone x).measurableSet]
          apply lintegral_mono
          intro z
          change K (x, z) ≤ _
          by_cases hz : z ∈ cone x
          · have hRz : (x, z) ∈ R := ⟨hx, hz⟩
            rw [show K (x, z) = H z from indicator_of_mem hRz _, indicator_of_mem hz]
            exact indicator_le_self' (fun _ _ => bot_le) _
          · rw [show K (x, z) = 0 from indicator_of_notMem (fun h : (x, z) ∈ R => hz h.2) _]
            exact bot_le
        _ ≤ _ := by rw [← conicalSquare_sq F x]; exact pow_le_pow_left' hs _
    · rw [indicator_of_notMem hx]
      have hzero (z : UpperHalfSpace d) : K (x, z) = 0 :=
        indicator_of_notMem (fun h : (x, z) ∈ R => hx h.1) _
      simp [hzero]
  have htotal : c * energy F P ≤ height (k + 1) ^ (2 : ℕ) * volume D := by
    calc
      _ = ∫⁻ z, c * (ENNReal.ofReal z.2.val ^ d * H z) ∂upperMeasure d (d + 1) := by
        have hw : Measurable (fun z : UpperHalfSpace d => ENNReal.ofReal z.2.val ^ d * H z) :=
          ((measurable_subtype_coe.comp measurable_snd).ennreal_ofReal.pow_const d).mul hH
        rw [lintegral_const_mul _ hw, lintegral_scale_weight H hH]
        congr 1
        exact (lintegral_indicator hP _).symm
      _ ≤ ∫⁻ z, (∫⁻ x, K (x, z) ∂volume) ∂upperMeasure d (d + 1) := lintegral_mono hslice
      _ = ∫⁻ x, (∫⁻ z, K (x, z) ∂upperMeasure d (d + 1)) ∂volume := by
        rw [← lintegral_prod_symm' K hK, lintegral_prod K hK.aemeasurable]
      _ ≤ ∫⁻ x, E.indicator (fun _ => height (k + 1) ^ (2 : ℕ)) x ∂volume :=
        lintegral_mono hbase
      _ ≤ _ := by
        rw [lintegral_indicator_const hE]
        exact mul_le_mul_right (measure_mono sdiff_subset) _
  have hle := mul_le_mul_right htotal c⁻¹
  rw [← mul_assoc, ENNReal.inv_mul_cancel (ballConstant_pos d).ne' (ballConstant_lt_top d).ne,
    one_mul, height_succ_sq] at hle
  simpa only [mul_assoc] using hle

private theorem isClosed_closedDilate (Q : DyadicCube d) (L : ℝ) :
    IsClosed (closedDilate Q L) :=
  isClosed_closedBall.preimage (PiLp.continuous_ofLp 2 (fun _ : Fin d => ℝ))

private theorem volume_closedDilate (Q : DyadicCube d) {L : ℝ} (hL : 0 ≤ L) :
    volume (closedDilate Q L) = ENNReal.ofReal L ^ d * ENNReal.ofReal Q.side ^ d := by
  have hr : 0 ≤ L * Q.side / 2 := by positivity [Q.side_pos]
  change volume (WithLp.ofLp ⁻¹' closedBall Q.center (L * Q.side / 2)) = _
  rw [(PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    isClosed_closedBall.measurableSet.nullMeasurableSet,
    Real.volume_pi_closedBall Q.center hr, Fintype.card_fin,
    show 2 * (L * Q.side / 2) = L * Q.side by ring,
    ENNReal.ofReal_pow (mul_nonneg hL Q.side_pos.le), ENNReal.ofReal_mul hL, mul_pow]

private theorem ball_subset_closedDilate (Q : DyadicCube d) {C t : ℝ}
    {y : Point d} (hy : y ∈ halfOpenCube Q) (ht : t ≤ C * Q.side) :
    ball y t ⊆ closedDilate Q (9 / 8 + 2 * C) := by
  have hy' := Whitney.halfOpenCube_subset_star Q hy
  change dist (WithLp.ofLp y) Q.center ≤ (9 / 8) * Q.side / 2 at hy'
  intro x hx
  have hxy : dist (WithLp.ofLp x) (WithLp.ofLp y) ≤ dist x y := by
    rw [dist_pi_le_iff dist_nonneg]
    exact PiLp.dist_apply_le x y
  change dist (WithLp.ofLp x) Q.center ≤ (9 / 8 + 2 * C) * Q.side / 2
  have hx' := mem_ball.mp hx
  calc
    _ ≤ dist (WithLp.ofLp x) (WithLp.ofLp y) + dist (WithLp.ofLp y) Q.center := dist_triangle _ _ _
    _ ≤ C * Q.side + (9 / 8) * Q.side / 2 := add_le_add (hxy.trans (hx'.le.trans ht)) hy'
    _ = _ := by ring

private theorem layer_disjoint {F : UpperHalfSpace d → ℂ}
    (hanti : Antitone fun k => tent (densityOpen (levelSet F k))) :
    Pairwise (fun k j => Disjoint (layer F k) (layer F j)) := by
  have hlt : ∀ k j : ℤ, k < j → Disjoint (layer F k) (layer F j) := by
    intro k j h
    refine Set.disjoint_left.mpr fun z hz hw => hz.2 ?_
    exact hanti (show k + 1 ≤ j by omega) hw.1
  intro k j h
  rcases lt_or_gt_of_ne h with h | h
  · exact hlt k j h
  · exact (hlt j k h).symm

/-- The Whitney subdivision covers the nonzero data with disjoint pieces of bounded energy. -/
theorem exists_decomposition : ExistsDecomposition := by
  classical
  intro d hd
  obtain ⟨c, C, b, D, N, hc, hC, hb, hD, hN, W, hW, _⟩ := Whitney.exists_partition d hd
  obtain ⟨Ae, hAe, hAeFin, hEnergy⟩ := layer_energy d hd
  let L : ℝ := 9 / 8 + 2 * C
  have hL : 1 ≤ L := by dsimp [L]; linarith
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  let A := weakConstant d + Ae * ENNReal.ofReal L ^ d
  have hABase : weakConstant d ≤ A := le_add_right (le_refl _)
  have hAEnergy : Ae * ENNReal.ofReal L ^ d ≤ A := le_add_left (le_refl _)
  refine ⟨L, A, hL, (weakConstant_pos d).trans_le hABase,
    ENNReal.add_lt_top.mpr ⟨weakConstant_lt_top d, ENNReal.mul_lt_top hAeFin (by finiteness)⟩, ?_⟩
  intro p hp _
  obtain ⟨Bp, hBp, hBpFin, hPacking⟩ := level_packing p hp
  refine ⟨weakConstant d * Bp, CanonicallyOrderedAdd.mul_pos.mpr ⟨weakConstant_pos d, hBp⟩,
    ENNReal.mul_lt_top (weakConstant_lt_top d) hBpFin, ?_⟩
  intro F hF hm
  let V : ℤ → Set (Point d) := fun k => densityOpen (levelSet F k)
  have hOpen (k : ℤ) : IsOpen (V k) := isOpen_densityOpen _
  have hFinite (k : ℤ) : volume (V k) < ⊤ := volume_base_lt_top hd hF.measurable hp hm k
  have hComp (k : ℤ) : (V k)ᶜ.Nonempty := compl_nonempty_of_volume_lt_top hd (hFinite k)
  have hChoice (k : ℤ) :
      ∃ cubes : Set (DyadicCube d), cubes.Countable ∧
        (⋃ I : cubes, halfOpenCube I.val) = V k ∧
        (cubes.Pairwise fun I J => Disjoint (halfOpenCube I) (halfOpenCube J)) ∧
        (∀ I : cubes, MeasurableSet (halfOpenCube I.val)) ∧
        (∀ I : cubes, volume (halfOpenCube I.val) = ENNReal.ofReal I.val.side ^ d) ∧
        (∀ (I : cubes) (y : Point d), y ∈ halfOpenCube I.val →
          infDist y (V k)ᶜ ≤ C * I.val.side) := by
    by_cases hpos : 0 < volume (V k)
    · let U : Whitney.EligibleOpen d := ⟨⟨V k, hOpen k⟩, hpos, hFinite k⟩
      let P := hW U
      exact ⟨(W U).cubes, P.countable, P.cover, P.disjoint, P.measurable, P.volume_cube,
        fun I y hy => (P.distance I y (Whitney.halfOpenCube_subset_star _ hy)).2⟩
    · have hEmpty : V k = ∅ := by
        by_contra hne
        exact hpos ((hOpen k).measure_pos volume (nonempty_iff_ne_empty.mpr hne))
      refine ⟨∅, countable_empty, ?_, ?_, ?_, ?_, ?_⟩
      · simp [hEmpty]
      · exact fun _ h => False.elim h
      all_goals exact fun I => False.elim I.property
  choose cubes hCount hCover hDisj hMeas hVol hDist using hChoice
  have hAnti := antitone_tents F
  have hCenter (k : ℤ) (z : UpperHalfSpace d) (hz : z ∈ layer F k) : z.1 ∈ V k :=
    (tent_iff_ball_subset z).mp hz.1 (mem_ball_self z.2.property)
  have hPieceMeas (k : ℤ) (I : cubes k) : MeasurableSet (piece F k I.val) :=
    ((measurableSet_tent (V k)).diff (measurableSet_tent (V (k + 1)))).inter
      ((hMeas k I).preimage measurable_fst)
  have hFoot (k : ℤ) (I : cubes k) (z : UpperHalfSpace d) (hz : z ∈ piece F k I.val) :
      ball z.1 z.2.val ⊆ closedDilate I.val L := by
    have ht : z.2.val ≤ infDist z.1 (V k)ᶜ :=
      (ENNReal.ofReal_le_iff_le_toReal (infEDist_ne_top (hComp k))).mp hz.1.1
    exact ball_subset_closedDilate I.val hz.2 (ht.trans (hDist k I _ hz.2))
  have hBaseVol (k : ℤ) : volume (V k) ≤ weakConstant d * volume (levelSet F k) :=
    volume_densityOpen_le hd _ (measurableSet_levelSet hF.measurable k)
      (volume_levelSet_lt_top hF.measurable hp hm k)
  refine ⟨cubes, ⟨hOpen, antitone_bases F, ?_, hCount, hCover, hDisj, hMeas, ?_, ?_, ?_, ?_,
    hFoot, ?_, ?_⟩⟩
  · exact fun k => (hBaseVol k).trans (mul_le_mul_left hABase _)
  · intro k
    apply Subset.antisymm (iUnion_subset fun _ => inter_subset_left)
    intro z hz
    have h := hCenter k z hz
    rw [← hCover k, mem_iUnion] at h
    obtain ⟨I, hI⟩ := h
    exact mem_iUnion.mpr ⟨I, hz, hI⟩
  · exact fun i => hPieceMeas i.1 i.2
  · rintro ⟨k, I⟩ ⟨j, J⟩ hij
    by_cases he : k = j
    · subst j
      have hne : I.val ≠ J.val := fun h => hij (by rw [Subtype.ext h])
      exact Set.disjoint_left.mpr fun z hz hz' =>
        Set.disjoint_left.mp (hDisj k I.property J.property hne) hz.2 hz'.2
    · exact (layer_disjoint hAnti he).mono inter_subset_left inter_subset_left
  · intro z hz
    obtain ⟨k, hk⟩ := exists_layer hd hF hp hm hz
    have h := hCenter k z hk
    rw [← hCover k, mem_iUnion] at h
    obtain ⟨I, hI⟩ := h
    exact ⟨k, I, hk, hI⟩
  · intro k I
    have h := hEnergy F hF.measurable hp hm k (piece F k I.val) (closedDilate I.val L)
      (hPieceMeas k I) (isClosed_closedDilate I.val L).measurableSet inter_subset_left (hFoot k I)
    calc
      _ ≤ Ae * height k ^ (2 : ℕ) * volume (closedDilate I.val L) := h
      _ = (Ae * ENNReal.ofReal L ^ d) * height k ^ (2 : ℕ) * volume (halfOpenCube I.val) := by
        rw [volume_closedDilate _ hL0, hVol k I]
        ac_rfl
      _ ≤ _ := mul_le_mul_left (mul_le_mul_left hAEnergy _) _
  · have hsum (k : ℤ) : (∑' I : cubes k, volume (halfOpenCube I.val)) = volume (V k) := by
      let : Countable (cubes k) := (hCount k).to_subtype
      rw [← hCover k, measure_iUnion _ (hMeas k)]
      exact fun I J h => hDisj k I.property J.property (fun he => h (Subtype.ext he))
    calc
      _ = ∑' k : ℤ, height k ^ p * volume (V k) := by
        simp_rw [ENNReal.tsum_mul_left, hsum]
      _ ≤ weakConstant d * ∑' k : ℤ, height k ^ p * volume (levelSet F k) := by
        rw [← ENNReal.tsum_mul_left]
        apply ENNReal.tsum_le_tsum
        intro k
        exact (mul_le_mul_right (hBaseVol k) _).trans_eq (by ac_rfl)
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_right (hPacking F hF.measurable) _

end FourierAN06.Hardy.TentDecomposition
