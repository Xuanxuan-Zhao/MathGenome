import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.D03_09
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GIidEdges
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GCountingKernel
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GPoissonSample
import Mathlib.MeasureTheory.Function.FactorsThrough
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace A056
universe u
variable {d : ℕ} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {γ : ℝ≥0}
    {η : Ω → PointConfig d} {W : Set (E d)}
open private empirical empirical_meas empirical_sep separated_singleton count_meas from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GPoissonSample

private def empiricalConfig {m : ℕ} (x : Fin m → E d) : PointConfig d := by
  classical
  refine ⟨empirical x, fun B hB _ => ?_⟩
  let s := Finset.univ.filter fun i => x i ∈ B
  let e := Fintype.equivFin ↥s
  refine ⟨_, fun i => x (e.symm i), ?_⟩
  ext A hA
  rw [Measure.restrict_apply hA, empirical, Measure.finsetSum_apply, Measure.finsetSum_apply]
  refine Eq.trans (b := ∑ i ∈ s, Measure.dirac (x i) A) ?_ ?_
  · rw [show s = _ from rfl, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : x i ∈ B <;> simp [Measure.dirac_apply, Set.indicator, hi]
  · rw [← Finset.sum_attach]
    exact Fintype.sum_equiv e _ _ (by simp)

private def restrictConfig (ξ : PointConfig d) (hw : MeasurableSet W) : PointConfig d :=
  ⟨ξ.val.restrict W, fun A ha ba => by
    rw [Measure.restrict_restrict ha]
    exact ξ.property _ (ha.inter hw) (ba.subset Set.inter_subset_left)⟩

private lemma emp_edges {m : ℕ} (x : Fin m → E d) (hx : Function.Injective x)
    (hw : MeasurableSet W) (hb : Bornology.IsBounded W) (hm : ∀ i, x i ∈ W) (r : ℝ≥0) :
    halfEdgeIntegral (empiricalConfig x) W r = sampleEdgeCount x r := by
  classical
  rw [halfEdgeIntegral_eq _ hw hb (fun y _ => separated_singleton (empirical_sep hx) y)]
  have he : W ∩ pointSites (empiricalConfig x) = Set.range x := by
    ext y
    change (y ∈ W ∧ empirical x {y} ≠ 0) ↔ _
    rw [empirical, Measure.finsetSum_apply]
    constructor
    · intro h
      by_contra hn
      apply h.2
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Measure.dirac_apply, Set.indicator_of_notMem (fun hi : x i ∈ ({y} : Set (E d)) => hn ⟨i, hi⟩)]
    · rintro ⟨i,rfl⟩
      refine ⟨hm i, ne_of_gt (lt_of_lt_of_le ?_ (Finset.single_le_sum
        (f := fun j => Measure.dirac (x j) {x i}) (fun _ _ => bot_le) (Finset.mem_univ i)))⟩
      simp
  rw [windowEdgeCount, he, sampleEdgeCount]

private lemma edgeExtension (hw : MeasurableSet W) (r : ℝ≥0) :
    ∃ F : Measure (E d) → ℝ≥0∞, Measurable F ∧
      ∀ ξ : PointConfig d, F ξ.val = halfEdgeIntegral ξ W r := by
  obtain ⟨F,hF,he⟩ := Measurable.exists_eq_measurable_comp
    (f := (Subtype.val : PointConfig d → Measure (E d))) (measurable_halfEdgeIntegral hw r)
  exact ⟨F,hF,fun ξ => (congrFun he ξ).symm⟩

private def pairProb (ν : Measure (E d)) (r : ℝ≥0) : ℝ :=
  ∫ x, ∫ y, (if dist x y ≤ (r : ℝ) then (1 : ℝ) else 0) ∂ν ∂ν

private lemma conditional_edges (h : IsHomogeneousPoisson P γ η)
    (hw : MeasurableSet W) (hb : Bornology.IsBounded W)
    (hp : 0 < γ * (euclideanVolume d W).toNNReal) (r : ℝ≥0) (m : ℕ) :
    (∫⁻ w, halfEdgeIntegral (η w) W r ∂ProbabilityTheory.cond P {w | pointCount (η w) W = m}) =
    ENNReal.ofReal (pairProb (ProbabilityTheory.cond (euclideanVolume d) W) r / 2) *
      ((m : ℝ≥0∞) * ↑(m-1)) := by
  haveI : NeZero d := ⟨Nat.ne_of_gt h.1⟩
  let ν := ProbabilityTheory.cond (euclideanVolume d) W
  have hv : euclideanVolume d W ≠ 0 := by intro he; simp [he] at hp
  haveI : IsProbabilityMeasure ν := cond_isProbabilityMeasure_of_finite hv hb.measure_lt_top.ne
  haveI : NullSingletonClass ν := by
    constructor
    intro x
    unfold ν
    rw [cond_apply hw, measure_mono_null Set.inter_subset_right (measure_singleton x), mul_zero]
  let S := Measure.pi (fun _ : Fin m => ν)
  obtain ⟨hi, hint, he, _⟩ := iidEdges h.1 S ν (fun i : Fin m => fun x => x i)
    (iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id))
    (fun i => (measurePreserving_eval (fun _ : Fin m => ν) i).hasLaw) r
  obtain ⟨F,hF,hEq⟩ := edgeExtension hw r
  have hr (w : Ω) : halfEdgeIntegral (η w) W r = F ((η w).val.restrict W) := by
    change _ = F (restrictConfig (η w) hw).val
    rw [hEq]
    simp [halfEdgeIntegral, restrictConfig, Measure.restrict_restrict hw]
  have hu : ∀ᵐ y ∂ν, y ∈ W := ae_cond_mem hw
  have hall : ∀ᵐ x ∂S, ∀ i, x i ∈ W :=
    ae_all_iff.mpr fun i => Measure.tendsto_eval_ae_ae.eventually hu
  have heq : (fun x => F (empirical x)) =ᵐ[S] fun x => ENNReal.ofReal (sampleEdgeCount x r) := by
    filter_upwards [hi,hall] with x hx hmem
    change F (empiricalConfig x).val = _
    rw [hEq, emp_edges x hx hw hb hmem, ENNReal.ofReal_natCast]
  have law := (conditional_sample h hw hb hp m).2
  simp_rw [hr]
  rw [law.lintegral_comp hF.aemeasurable]
  change (∫⁻ z, F z ∂S.map empirical) = _
  rw [lintegral_map hF empirical_meas,
    lintegral_congr_ae heq, ← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ => Nat.cast_nonneg _), he]
  have hc : (m.choose 2 : ℝ) * pairProb ν r = (m : ℝ) * ↑(m-1) * (pairProb ν r / 2) := by
    have he' : 2 * (m.choose 2 : ℝ) = (m : ℝ) * ↑(m-1) := by
      exact_mod_cast (show 2 * m.choose 2 = m * (m-1) by
        rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd])
    rw [← he']; ring
  change ENNReal.ofReal ((m.choose 2 : ℝ) * pairProb ν r) = _
  rw [hc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, mul_comm]

private lemma total_edges (h : IsHomogeneousPoisson P γ η)
    (hw : MeasurableSet W) (hb : Bornology.IsBounded W)
    (hp : 0 < γ * (euclideanVolume d W).toNNReal) (r : ℝ≥0) :
    (∫⁻ w, halfEdgeIntegral (η w) W r ∂P) =
    ENNReal.ofReal (pairProb (ProbabilityTheory.cond (euclideanVolume d) W) r / 2) *
      ((γ : ℝ≥0∞) * euclideanVolume d W)^2 := by
  have := h.2.1
  let M := fun w => pointCount (η w) W
  let A := fun m => {w | M w = m}
  have hm (m) : MeasurableSet (A m) := count_meas h hw (measurableSet_singleton m)
  have hd : Pairwise (Function.onFun Disjoint A) := by
    intro m n hmn
    exact Set.disjoint_left.mpr fun w h1 h2 => hmn (Eq.trans (Eq.symm h1) h2)
  have hu : (⋃ m, A m) = Set.univ := by ext; simp [A]
  have split (f : Ω → ℝ≥0∞) : (∫⁻ w, f w ∂P) = ∑' m, ∫⁻ w in A m, f w ∂P := by
    rw [← lintegral_iUnion hm hd, hu, Measure.restrict_univ]
  rw [← factorial_moment h hw hb, split, split, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro m
  have eq := conditional_edges h hw hb hp r m
  rw [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul] at eq
  have e : (∫⁻ w in A m, (M w : ℝ≥0∞) * ↑(M w - 1) ∂P) =
      ((m : ℝ≥0∞) * ↑(m-1)) * P (A m) := by
    rw [← setLIntegral_const]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (hm m)] with w hw'
    rw [show M w = m from hw']
  rw [e, ← mul_assoc, ← eq, mul_comm _ (P (A m)), ← mul_assoc,
    ENNReal.mul_inv_cancel (conditional_sample h hw hb hp m).1 (measure_ne_top _ _), one_mul]

private lemma pair_window [NeZero d] (hw : MeasurableSet W) (r : ℝ≥0) :
    pairProb (ProbabilityTheory.cond (euclideanVolume d) W) r =
    ((euclideanVolume d W).toReal)⁻¹ * (((euclideanVolume d W).toReal)⁻¹ *
      ∫ x in W, (euclideanVolume d).real (W ∩ Metric.ball x (r : ℝ)) ∂euclideanVolume d) := by
  unfold pairProb ProbabilityTheory.cond
  simp only [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  congr 1
  rw [integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  have he : (fun y => if dist x y ≤ (r : ℝ) then (1 : ℝ) else 0) =ᵐ[(euclideanVolume d).restrict W]
      (Metric.ball x (r : ℝ)).indicator (fun _ => (1 : ℝ)) := by
    apply ae_restrict_of_ae
    have hn : ∀ᵐ y ∂euclideanVolume d, dist y x ≠ (r : ℝ) := by
      rw [ae_iff]; simp only [not_ne_iff]
      exact Measure.addHaar_sphere (euclideanVolume d) x _
    filter_upwards [hn] with y hy
    simp only [Set.indicator, Metric.mem_ball, dist_comm x y, le_iff_lt_or_eq, hy, or_false]
  rw [integral_congr_ae he, integral_indicator measurableSet_ball, Measure.restrict_restrict
    measurableSet_ball, Set.inter_comm, setIntegral_const, smul_eq_mul, mul_one]

private lemma empty_edges (h : IsHomogeneousPoisson P γ η)
    (hw : MeasurableSet W) (hb : Bornology.IsBounded W) (r : ℝ≥0)
    (hz : γ * (euclideanVolume d W).toNNReal = 0) :
    ∀ᵐ w ∂P, pointCount (η w) W = 0 ∧ windowEdgeCount (η w) W r = 0 := by
  have := h.2.1
  have hzero : ∀ᵐ w ∂P, pointCount (η w) W = 0 := by
    apply (mem_ae_iff_prob_eq_one
      (show MeasurableSet {w | pointCount (η w) W = 0} from
        count_meas h hw (measurableSet_singleton 0))).mpr
    rw [(h.2.2.2.1 W hw hb).measure_eq (p := fun x => x = 0) (measurableSet_singleton _), hz]
    change poissonMeasure 0 {0} = 1
    simp [poissonMeasure_singleton]
  filter_upwards [hzero, poisson_simple h] with w h0 hs
  refine ⟨h0, ?_⟩
  have he := pointCount_cast (η w) hw hb
  rw [h0, Nat.cast_zero] at he
  suffices (windowEdgeCount (η w) W r : ℝ≥0∞) = 0 by exact_mod_cast this
  rw [← halfEdgeIntegral_eq _ hw hb (fun x _ => hs x)]
  simp [halfEdgeIntegral, Measure.restrict_eq_zero.mpr he.symm]

namespace D03_09

theorem fixed : D03_09Spec.fixed.{u} := @iidEdges.{u}

theorem poisson : D03_09Spec.poisson.{u} := by
  intro d Ω _ P γ η h W hw hb r
  have : NeZero d := ⟨Nat.ne_of_gt h.1⟩
  have hz := empty_edges h hw hb r
  let C := fun w => (windowEdgeCount (η w) W r : ℝ)
  suffices Integrable C P ∧ (∫ w, C w ∂P) =
      (γ : ℝ)^2 / 2 * ∫ x in W,
        (euclideanVolume d).real (W ∩ Metric.ball x (r : ℝ)) ∂euclideanVolume d by
    refine ⟨this.1, this.2, hz, fun hr => this.2.trans ?_⟩
    simp [hr, Metric.ball_zero]
  by_cases hp : γ * (euclideanVolume d W).toNNReal = 0
  · have he : C =ᵐ[P] fun _ => 0 := by
      filter_upwards [hz hp] with w hh
      simp [C, hh.2]
    refine ⟨(integrable_zero _ _ _).congr he.symm, ?_⟩
    rw [integral_congr_ae he, integral_zero]
    rcases mul_eq_zero.mp hp with hg | hv
    · simp [hg]
    · have hv' : euclideanVolume d W = 0 := by
        rw [← ENNReal.coe_toNNReal hb.measure_lt_top.ne, hv]; rfl
      simp [Measure.restrict_eq_zero.mpr hv']
  let H := fun w => halfEdgeIntegral (η w) W r
  have hm : Measurable H := (measurable_halfEdgeIntegral hw r).comp h.2.2.1
  have he : H =ᵐ[P] fun w => (windowEdgeCount (η w) W r : ℝ≥0∞) := by
    filter_upwards [poisson_simple h] with w hs
    exact halfEdgeIntegral_eq _ hw hb (fun x _ => hs x) r
  have hc : (fun w => (H w).toReal) =ᵐ[P] C := by
    filter_upwards [he] with w hh
    simp [hh, C]
  have ht : ∀ᵐ w ∂P, H w < ∞ := by
    filter_upwards [he] with w hh
    simp [hh]
  have eq := total_edges h hw hb (pos_of_ne_zero hp) r
  have hf : (∫⁻ w, H w ∂P) ≠ ∞ := by
    unfold H
    rw [eq]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.pow_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hb.measure_lt_top.ne))
  refine ⟨(integrable_toReal_of_lintegral_ne_top hm.aemeasurable hf).congr hc, ?_⟩
  have hv : euclideanVolume d W ≠ 0 := by intro h0; simp [h0] at hp
  have hv' := ENNReal.toReal_ne_zero.mpr ⟨hv,hb.measure_lt_top.ne⟩
  have hn : 0 ≤ pairProb (ProbabilityTheory.cond (euclideanVolume d) W) r / 2 := by
    unfold pairProb
    apply div_nonneg _ (by norm_num)
    exact integral_nonneg fun _ => integral_nonneg fun _ => by split <;> norm_num
  rw [← integral_congr_ae hc, integral_toReal hm.aemeasurable ht]
  unfold H
  rw [eq, ENNReal.toReal_mul, ENNReal.toReal_ofReal hn, ENNReal.toReal_pow,
    ENNReal.toReal_mul, ENNReal.coe_toReal, pair_window hw]
  field_simp
  <;> ring

end D03_09
end A056
