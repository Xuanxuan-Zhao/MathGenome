import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTIncreasingCosts
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C02_01

open MeasureTheory Filter Topology
open scoped ENNReal
namespace A056.OT

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

private lemma cap_triangle {Z : Type*} [MetricSpace Z] (x y z : Z) :
    min 1 (edist x z) ≤ min 1 (edist x y) + min 1 (edist y z) := by
  rcases le_total 1 (edist x y) with h|h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans le_self_add
  rw [min_eq_right h]
  rcases le_total 1 (edist y z) with k|k
  · rw [min_eq_left k]
    exact (min_le_left _ _).trans le_add_self
  rw [min_eq_right k]
  exact (min_le_right _ _).trans (edist_triangle x y z)

private lemma tri (x y z : X × Y) :
    cappedProductDist x z ≤ cappedProductDist x y + cappedProductDist y z := by
  unfold cappedProductDist
  rw [add_add_add_comm]
  exact add_le_add (cap_triangle _ _ _) (cap_triangle _ _ _)

theorem costMinorant_bounds : Spec.costMinorant_bounds := by
  intro X Y _ _ c n
  refine ⟨fun _ => min_le_left _ _, ?_, ?_⟩
  · intro z w
    unfold costMinorant
    rw [← min_add_add_right, ENNReal.iInf_add]
    refine le_min ((min_le_left _ _).trans le_self_add) (le_iInf fun u => ?_)
    refine (min_le_right _ _).trans ((iInf_le _ u).trans ?_)
    rw [add_assoc, ← mul_add, add_comm (cappedProductDist w u)]
    exact add_le_add le_rfl (mul_le_mul_right (tri z w u) _)
  · intro h z
    simp [costMinorant, h]

private lemma monoMinor (c : X × Y → EReal) : Monotone (costMinorant c) := by
  intro n m h z
  have hn : (n : ℝ≥0∞) ≤ m := Nat.cast_le.mpr h
  exact min_le_min hn (iInf_mono fun w => add_le_add le_rfl (mul_le_mul_left hn _))

private lemma pointSup {c : X × Y → EReal} (hc : LowerSemicontinuous c) (z : X × Y) :
    (⨆ n, costMinorant c n z) = (c z).toENNReal := by
  apply le_antisymm
  · refine iSup_le fun n => (min_le_right _ _).trans ((iInf_le _ z).trans ?_)
    simp [cappedProductDist]
  have hf : LowerSemicontinuous (fun x => (c x).toENNReal) :=
    EReal.continuous_toENNReal.comp_lowerSemicontinuous hc
      (fun _ _ h => EReal.toENNReal_le_toENNReal h)
  apply le_of_forall_lt
  intro a ha
  obtain ⟨b, hab, hb⟩ := exists_between ha
  obtain ⟨r, hr, hs⟩ := EMetric.mem_nhds_iff.mp (hf z b hb)
  let d := min 1 r
  have hd : 0 < d := lt_min zero_lt_one hr
  have hd' : d ≠ ∞ := ((min_le_left _ _).trans_lt ENNReal.one_lt_top).ne
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (ENNReal.div_lt_top
    (hb.trans_le le_top).ne hd.ne').ne
  have hbn := (ENNReal.div_le_iff hd.ne' hd').mp hn.le
  refine hab.trans_le (le_iSup_of_le n (le_min (hbn.trans ?_) (le_iInf fun w => ?_)))
  · exact mul_le_of_le_one_right' (min_le_left _ _)
  by_cases hw : edist w z < r
  · exact (le_of_lt (hs hw)).trans le_self_add
  have hwd : d ≤ cappedProductDist z w := by
    rw [edist_comm, Prod.edist_eq, not_lt, le_max_iff] at hw
    exact hw.elim (fun h => (min_le_min le_rfl h).trans le_self_add)
      (fun h => (min_le_min le_rfl h).trans le_add_self)
  exact hbn.trans ((mul_le_mul_right hwd _).trans le_add_self)

private lemma castSup (f : ℕ → ℝ≥0∞) :
    (⨆ n, (f n : EReal)) = ((⨆ n, f n) : ℝ≥0∞) := by
  apply le_antisymm
  · exact iSup_le fun n => EReal.coe_ennreal_le_coe_ennreal_iff.mpr (le_iSup f n)
  let s := ⨆ n, (f n : EReal)
  have hs : 0 ≤ s := (EReal.coe_ennreal_nonneg (f 0)).trans (le_iSup (fun n => (f n : EReal)) 0)
  refine le_trans ?_ (EReal.coe_toENNReal hs).le
  apply EReal.coe_ennreal_le_coe_ennreal_iff.mpr
  refine iSup_le fun n => ?_
  simpa only [EReal.toENNReal_coe] using EReal.toENNReal_le_toENNReal
    (le_iSup (fun n => (f n : EReal)) n)

theorem minorantCost_increases : Spec.minorantCost_increases := by
  intro X Y _ _ c hc h0
  refine ⟨fun _ _ h z => EReal.coe_ennreal_le_coe_ennreal_iff.mpr (monoMinor c h z), fun z => ?_⟩
  unfold minorantCost
  rw [castSup, pointSup hc, EReal.coe_toENNReal (h0 z)]

private lemma lscMinor (c : X × Y → EReal) (n : ℕ) :
    LowerSemicontinuous (costMinorant c n) := by
  intro z t ht
  have hd : Continuous (cappedProductDist z) :=
    (continuous_const.min (continuous_const.edist continuous_fst)).add
      (continuous_const.min (continuous_const.edist continuous_snd))
  have hf : Continuous (fun w => t + n * cappedProductDist z w) := by
    apply continuous_const.add
    apply continuous_const.ennreal_mul hd
    · intro w
      exact .inr (ENNReal.add_ne_top.mpr
        ⟨((min_le_left _ _).trans_lt ENNReal.one_lt_top).ne,
         ((min_le_left _ _).trans_lt ENNReal.one_lt_top).ne⟩)
    · exact fun _ => .inr (ENNReal.natCast_ne_top n)
  have he : ∀ᶠ w in 𝓝 z, t + n * cappedProductDist z w < costMinorant c n z :=
    hf.continuousAt.eventually (gt_mem_nhds (by simpa [cappedProductDist] using ht))
  filter_upwards [he] with w hw
  exact lt_of_not_ge fun h => hw.not_ge
    ((costMinorant_bounds c n).2.1 z w |>.trans (add_le_add h le_rfl))

theorem minorantCost_lsc (c : X × Y → EReal) (n : ℕ) :
    LowerSemicontinuous (minorantCost c n) :=
  continuous_coe_ennreal_ereal.comp_lowerSemicontinuous (lscMinor c n)
    (fun _ _ h => EReal.coe_ennreal_le_coe_ennreal_iff.mpr h)

variable [MeasurableSpace X] [MeasurableSpace Y]

omit [MetricSpace X] [MetricSpace Y] in
private lemma planMono {c d : X × Y → EReal} (h : c ≤ d)
    (π : ProbabilityMeasure (X × Y)) : planCost c π ≤ planCost d π :=
  integral_mono_ae (Eventually.of_forall h)

omit [MetricSpace X] [MetricSpace Y] in
private lemma valueMono (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    {c d : X × Y → EReal} (h : c ≤ d) : kantorovich c μ ν ≤ kantorovich d μ ν :=
  iInf_mono fun π => iInf_mono fun _ => planMono h π

omit [MeasurableSpace X] [MeasurableSpace Y] in
private lemma nonnegMinor (c : X × Y → EReal) (n : ℕ) (z : X × Y) :
    ((0 : ℝ) : EReal) ≤ minorantCost c n z := by
  rw [EReal.coe_zero]
  exact EReal.coe_ennreal_nonneg _

private lemma planSup [TopologicalSpace.SeparableSpace X] [TopologicalSpace.SeparableSpace Y]
    [BorelSpace X] [BorelSpace Y] {c : X × Y → EReal}
    (hc : LowerSemicontinuous c) (h0 : ∀ z, 0 ≤ c z) (π : ProbabilityMeasure (X × Y)) :
    planCost c π = ⨆ n, planCost (minorantCost c n) π := by
  let ρ := (π : Measure (X × Y))
  have he (n : ℕ) : planCost (minorantCost c n) π =
      ((∫⁻ z, costMinorant c n z ∂ρ) : EReal) := by
    unfold planCost
    rw [integral_nonneg_part (f := minorantCost c n) (Eventually.of_forall (fun z => EReal.coe_ennreal_nonneg
      (costMinorant c n z)))]
    simp only [minorantCost, EReal.toENNReal_coe, ρ]
  simp_rw [he]
  unfold planCost
  rw [integral_nonneg_part (Eventually.of_forall h0), castSup,
    ← lintegral_iSup (μ := ρ) (fun n => (lscMinor c n).measurable) (monoMinor c)]
  simp_rw [pointSup hc]
  rfl

theorem kantorovich_minorantCost : Spec.kantorovich_minorantCost := by
  intro X Y _ _ _ _ _ _ _ _ _ _ _ _ μ ν c hc h0
  obtain ⟨hm, hs⟩ := minorantCost_increases hc h0
  refine ⟨fun _ _ h => valueMono μ ν (hm h), le_antisymm ?_ ?_⟩
  · refine iSup_le fun n => valueMono μ ν fun z => ?_
    exact (le_iSup (fun k => minorantCost c k z) n).trans_eq (hs z)
  choose p hp using fun n => exists_optimalPlan μ ν (minorantCost_lsc c n) (nonnegMinor c n)
  obtain ⟨π, hπ, φ, hφ, ht⟩ := (couplings_nonempty_seqCompact μ ν).2
    (x := p) (fun n => (hp n).1)
  refine (show kantorovich c μ ν ≤ planCost c π from iInf₂_le π hπ).trans ?_
  rw [planSup hc h0]
  refine iSup_le fun k => ?_
  refine (integral_le_liminf ht (minorantCost_lsc c k) (nonnegMinor c k)).trans
    ((liminf_le_limsup).trans (limsup_le_of_le (by isBoundedDefault) ?_))
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop k)] with j hj
  exact (planMono (hm hj) (p (φ j))).trans
    ((hp (φ j)).2.le.trans (le_iSup (fun n => kantorovich (minorantCost c n) μ ν) (φ j)))

end A056.OT
