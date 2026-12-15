import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MCoefficients
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MRadialInequality
import Mathlib.Algebra.Order.GroupWithZero.OrderIso
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.MeasureTheory.Measure.WithDensity

set_option autoImplicit false

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology Function

namespace Geo05.MRadialInequality

open Specs.Geo05.MRadialInequality
open MDistortion

/-- A positive atom would yield uncountably many atoms by dilation. -/
theorem singleton_null : singleton_nullType := by
  intro ν _ K N hN hν r hr
  have hr' : 0 < r := hr.1
  by_contra hn
  have hcount : {x : ℝ | 0 < ν {x}}.Countable := by
    simpa only [id_eq, ofPred_eq_eq_singleton] using
      (Measure.countable_meas_level_set_pos (μ := ν) (g := id) measurable_id)
  have hpre := hcount.preimage (f := fun t : ℝ => t * r)
    (fun _ _ h => mul_right_cancel₀ hr'.ne' h)
  have hsub : Ioo (0 : ℝ) 1 ⊆ (fun t => t * r) ⁻¹' {x | 0 < ν {x}} := by
    intro t ht
    have hbound := hν r r t hr.1 le_rfl hr.2 ht.1 ht.2
    have hpow : 0 < tau K N t r ^ N :=
      ENNReal.rpow_pos (MCoefficients.tau_pos_finite K N t r hN ht.1 ht.2 hr.1.le hr.2).1
        (MCoefficients.tau_pos_finite K N t r hN ht.1 ht.2 hr.1.le hr.2).2.ne
    have heq : (⨅ u : Icc r r, Specs.Geo05.MDistortion.tauValue K N t u ^ N) =
        tau K N t r ^ N := by
      refine le_antisymm (iInf_le _ (⟨r, le_rfl, le_rfl⟩ : Icc r r)) (le_iInf fun u => ?_)
      have hu : (u : ℝ) = r := le_antisymm u.2.2 u.2.1
      simp only [hu]
      rfl
    rw [heq, Icc_self, Icc_self] at hbound
    exact (ENNReal.mul_pos hpow.ne' hn).trans_le hbound
  have hz : volume (Ioo (0 : ℝ) 1) = 0 := (hpre.mono hsub).measure_zero volume
  simp [Real.volume_Ioo] at hz

private theorem isOpen_radialRange (K N : ℝ) : IsOpen (radialRange K N) :=
  isOpen_Ioi.inter (isOpen_lt ENNReal.continuous_ofReal continuous_const)

private def weight (K N t : ℝ) (u : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (t * w K N (t * u) / w K N u)

private theorem weight_measurable {K N t : ℝ} (hN : 1 < N) :
    Measurable (weight K N t) := by
  have hw := (MCoefficients.w_continuous K N hN).measurable
  exact (measurable_const.mul (hw.comp (measurable_const.mul measurable_id)) |>.div hw).ennreal_ofReal

private theorem weight_continuousAt {K N t u : ℝ} (hN : 1 < N) (hu : u ∈ radialRange K N) :
    ContinuousAt (weight K N t) u := by
  have hw := MCoefficients.w_continuous K N hN
  exact ENNReal.continuous_ofReal.continuousAt.comp
    ((continuous_const.continuousAt.mul (hw.continuousAt.comp
      (continuous_const.mul continuous_id).continuousAt)).div hw.continuousAt
        (MCoefficients.w_pos K N u hu.1 hu.2).ne')

private def gridLeft (n : ℕ) (i : ℤ) : ℝ := i / (n + 1)

private def gridRight (n : ℕ) (i : ℤ) : ℝ := (i + 1 : ℝ) / (n + 1)

private theorem grid_cell {n : ℕ} {i : ℤ} :
    Ioc (gridLeft n i) (gridRight n i) =
      (fun x : ℝ => x * (n + 1)) ⁻¹' Ioc (i : ℝ) (i + 1) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  ext x
  exact and_congr (div_lt_iff₀ hn) (le_div_iff₀ hn)

private theorem grid_pairwise (n : ℕ) :
    Pairwise (Disjoint on fun i : ℤ => Ioc (gridLeft n i) (gridRight n i)) := by
  intro i j hij
  change Disjoint (Ioc (gridLeft n i) (gridRight n i)) (Ioc (gridLeft n j) (gridRight n j))
  rw [grid_cell, grid_cell]
  exact (pairwise_disjoint_Ioc_intCast ℝ hij).preimage _

private theorem grid_cover (n : ℕ) (x : ℝ) :
    ∃ i : ℤ, x ∈ Ioc (gridLeft n i) (gridRight n i) := by
  have hx : x * (n + 1 : ℝ) ∈ ⋃ i : ℤ, Ioc (i : ℝ) (i + 1) := by
    rw [iUnion_Ioc_intCast]
    trivial
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  exact ⟨i, grid_cell.symm ▸ hi⟩

private theorem grid_diam {n : ℕ} {i : ℤ} {x y : ℝ}
    (hx : x ∈ Icc (gridLeft n i) (gridRight n i))
    (hy : y ∈ Icc (gridLeft n i) (gridRight n i)) :
    dist y x ≤ 1 / (n + 1 : ℝ) := by
  have hwidth : gridRight n i - gridLeft n i = 1 / (n + 1 : ℝ) := by
    rw [gridRight, gridLeft, ← sub_div, add_sub_cancel_left]
  rw [Real.dist_eq, abs_le, ← hwidth]
  exact ⟨by linarith only [hx.2, hy.1], by linarith only [hx.1, hy.2]⟩

/-- Interval infima bound the integral over an open set by using successively finer grids.
Only grid cells whose closed hull lies in the open set are included. -/
private theorem lintegral_open_le_of_interval {ν μ : Measure ℝ} {U : Set ℝ}
    {f : ℝ → ℝ≥0∞} (hU : IsOpen U) (hf : ∀ x ∈ U, ContinuousAt f x)
    (hinterval : ∀ a b : ℝ, a ≤ b → Icc a b ⊆ U →
      (⨅ u : Icc a b, f u) * ν (Ioc a b) ≤ μ (Ioc a b)) :
    (∫⁻ u in U, f u ∂ν) ≤ μ U := by
  let J (n : ℕ) := {i : ℤ // Icc (gridLeft n i) (gridRight n i) ⊆ U}
  let cell (n : ℕ) (i : J n) := Ioc (gridLeft n i) (gridRight n i)
  let coeff (n : ℕ) (i : J n) := ⨅ u : Icc (gridLeft n i) (gridRight n i), f u
  let term (n : ℕ) (i : J n) := (cell n i).indicator (fun _ => coeff n i)
  let approx (n : ℕ) (x : ℝ) := ∑' i : J n, term n i x
  have hm (n : ℕ) (i : J n) : Measurable (term n i) :=
    measurable_const.indicator measurableSet_Ioc
  have happrox (n : ℕ) : (∫⁻ x, approx n x ∂ν) ≤ μ U := by
    have hd : Pairwise (Disjoint on cell n) :=
      fun i j hij => grid_pairwise n (fun he => hij (Subtype.ext he))
    rw [show (∫⁻ x, approx n x ∂ν) = ∫⁻ x, ∑' i : J n, term n i x ∂ν from rfl,
      lintegral_tsum (fun i => (hm n i).aemeasurable)]
    calc
      (∑' i : J n, ∫⁻ x, term n i x ∂ν) ≤ ∑' i : J n, μ (cell n i) := by
        refine ENNReal.tsum_le_tsum fun i => ?_
        change (∫⁻ x, (cell n i).indicator (fun _ => coeff n i) x ∂ν) ≤ _
        rw [lintegral_indicator_const measurableSet_Ioc]
        have hle : gridLeft n i ≤ gridRight n i := by
          exact div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
        exact hinterval _ _ hle i.property
      _ = μ (⋃ i : J n, cell n i) := (measure_iUnion hd fun _ => measurableSet_Ioc).symm
      _ ≤ μ U := measure_mono (iUnion_subset fun i => Ioc_subset_Icc_self.trans i.property)
  have hpoint (x : ℝ) : U.indicator f x ≤ liminf (fun n => approx n x) atTop := by
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx]
      by_contra! h
      obtain ⟨b, hb, hbf⟩ := exists_between h
      have hnear : U ∩ f ⁻¹' Ioi b ∈ 𝓝 x :=
        inter_mem (hU.mem_nhds hx) ((hf x hx).preimage_mem_nhds (isOpen_Ioi.mem_nhds hbf))
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnear
      obtain ⟨m, hmε⟩ := exists_nat_one_div_lt hε
      have hevent : ∀ᶠ n : ℕ in atTop, b ≤ approx n x := by
        filter_upwards [eventually_ge_atTop m] with n hmn
        obtain ⟨i, hi⟩ := grid_cover n x
        have hsmall : (1 : ℝ) / (n + 1) < ε :=
          lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hmn)) hmε
        have hcell : Icc (gridLeft n i) (gridRight n i) ⊆ U ∩ f ⁻¹' Ioi b := by
          intro y hy
          exact hball ((grid_diam (Ioc_subset_Icc_self hi) hy).trans_lt hsmall)
        let j : J n := ⟨i, hcell.trans inter_subset_left⟩
        have hj : x ∈ cell n j := hi
        calc
          b ≤ coeff n j := le_iInf fun y => (hcell y.property).2.le
          _ = term n j x := (indicator_of_mem hj (fun _ => coeff n j)).symm
          _ ≤ approx n x := ENNReal.le_tsum (f := fun i => term n i x) j
      exact (not_le_of_gt hb) (le_liminf_of_le (by isBoundedDefault) hevent)
    · rw [indicator_of_notMem hx]
      exact zero_le
  rw [← lintegral_indicator hU.measurableSet]
  calc
    (∫⁻ x, U.indicator f x ∂ν) ≤ ∫⁻ x, liminf (fun n => approx n x) atTop ∂ν :=
      lintegral_mono hpoint
    _ ≤ liminf (fun n => ∫⁻ x, approx n x ∂ν) atTop :=
      lintegral_liminf_le fun n => Measurable.tsum (hm n)
    _ ≤ μ U := by
      refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
      obtain ⟨n, hn⟩ := hb.exists
      exact hn.trans (happrox n)

/-- The closed-interval estimate extends to every Borel set in the open radial range. -/
theorem measure_dilation : measure_dilationType := by
  intro ν _ K N t hN ht ht' hν E _ hE
  let e := OrderIso.mulLeft₀ t ht
  let d := e.toHomeomorph.toMeasurableEquiv
  let μ := ν.map d.symm
  let _ : IsFiniteMeasure μ := Measure.isFiniteMeasure_map ν d.symm
  have hmap (A : Set ℝ) : μ A = ν (e '' A) := by
    rw [show μ A = (ν.map d.symm) A from rfl, d.symm.map_apply]
    congr 1
    exact (e.toEquiv.image_eq_preimage_symm A).symm
  have hinterval (a b : ℝ) (hab : a ≤ b) (hsub : Icc a b ⊆ radialRange K N) :
      (⨅ u : Icc a b, weight K N t u) * ν (Ioc a b) ≤ μ (Ioc a b) := by
    have ha := hsub (left_mem_Icc.mpr hab)
    have hb := hsub (right_mem_Icc.mpr hab)
    have hta : t * a ∈ radialRange K N :=
      ⟨mul_pos ht ha.1, (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left ha.1.le ht'.le)).trans_lt ha.2⟩
    have hi : (⨅ u : Icc a b, weight K N t u) =
        ⨅ u : Icc a b, Specs.Geo05.MDistortion.tauValue K N t u ^ N := by
      congr 1
      funext u
      exact (MCoefficients.tau_rpow_ennreal K N t u hN ht ht'
        (hsub u.property).1 (hsub u.property).2).symm
    rw [hi, hmap, e.image_Ioc, measure_congr (Ioc_ae_eq_Icc' (singleton_null ν K N hN hν a ha))]
    change _ ≤ ν (Ioc (t * a) (t * b))
    rw [measure_congr (Ioc_ae_eq_Icc' (singleton_null ν K N hN hν (t * a) hta))]
    exact hν a b t ha.1 hab hb.2 ht ht'
  suffices h : (∫⁻ u in E, weight K N t u ∂ν) ≤ μ E by
    rw [hmap] at h
    exact h
  rw [E.measure_eq_iInf_isOpen μ]
  refine le_iInf fun U => le_iInf fun hEU => le_iInf fun hU => ?_
  have hsub : E ⊆ U ∩ radialRange K N := subset_inter hEU hE
  calc
    (∫⁻ u in E, weight K N t u ∂ν) ≤ ∫⁻ u in U ∩ radialRange K N, weight K N t u ∂ν :=
      lintegral_mono_set hsub
    _ ≤ μ (U ∩ radialRange K N) :=
      lintegral_open_le_of_interval (hU.inter (isOpen_radialRange K N))
        (fun _ hu => weight_continuousAt hN hu.2)
        (fun a b hab hs => hinterval a b hab (hs.trans inter_subset_right))
    _ ≤ μ U := measure_mono inter_subset_left

/-- The dilated weighted radial law is dominated by the original law on Borel tests. -/
theorem lintegral_dilation : lintegral_dilationType := by
  intro ν _ K N t hN ht ht' hν h hh
  let R := radialRange K N
  have hR : MeasurableSet R := (isOpen_radialRange K N).measurableSet
  let f := weight K N t
  let scale : ℝ → ℝ := fun u => t * u
  have hscale : Measurable scale := measurable_const.mul measurable_id
  let weighted := (ν.restrict R).withDensity f
  have hdom : weighted.map scale ≤ ν := by
    refine Measure.le_iff.mpr fun A hA => ?_
    have hpre : MeasurableSet (scale ⁻¹' A) := hscale hA
    rw [Measure.map_apply hscale hA, withDensity_apply f hpre, Measure.restrict_restrict hpre]
    exact (measure_dilation ν K N t hN ht ht' hν _
      (hpre.inter hR) inter_subset_right).trans
        (measure_mono (image_subset_iff.mpr inter_subset_left))
  calc
    (∫⁻ u in R, h (t * u) * f u ∂ν) = ∫⁻ u, h (scale u) ∂weighted := by
      simpa only [weighted, Function.comp_apply, Pi.mul_apply, scale, mul_comm (f _)] using
        (lintegral_withDensity_eq_lintegral_mul (ν.restrict R)
          (show Measurable f from weight_measurable hN) (hh.comp hscale)).symm
    _ = ∫⁻ v, h v ∂weighted.map scale := (lintegral_map hh hscale).symm
    _ ≤ ∫⁻ v, h v ∂ν := lintegral_mono' hdom le_rfl

end Geo05.MRadialInequality
