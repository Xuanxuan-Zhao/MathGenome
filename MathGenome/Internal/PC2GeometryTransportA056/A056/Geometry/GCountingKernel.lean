import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GCountingKernel
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GPoissonData
import Mathlib.Probability.Kernel.MeasurableLIntegral
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.MeasureTheory.Function.Floor

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace A056
variable {d : ℕ} {α : Type*} [MeasurableSpace α] {ξ : α → PointConfig d}

private theorem measurable_sections (hξ : Measurable ξ) {s : Set (α × E d)}
    (hs : MeasurableSet s) :
    Measurable fun a => (ξ a).val (Prod.mk a ⁻¹' s) := by
  let B (n : ℕ) := Metric.closedBall (0 : E d) (n : ℝ)
  have hm (n) : MeasurableSet (B n) := measurableSet_closedBall
  let K (n : ℕ) : Kernel α (E d) := ⟨fun a => (ξ a).val.restrict (B n), by
    apply Measure.measurable_of_measurable_coe
    intro t ht
    simp only [Measure.restrict_apply ht]
    exact (Measure.measurable_coe (ht.inter (hm n))).comp
      (measurable_subtype_coe.comp hξ)⟩
  have hf (n) (a : α) : IsFiniteMeasure (K n a) := by
    constructor
    change (ξ a).val.restrict (B n) Set.univ < ∞
    rw [Measure.restrict_apply_univ, ← pointCount_cast _ (hm n) Metric.isBounded_closedBall]
    exact ENNReal.natCast_lt_top _
  have he (a : α) : (ξ a).val (Prod.mk a ⁻¹' s) = ⨆ n, K n a (Prod.mk a ⁻¹' s) := by
    change _ = ⨆ n, (ξ a).val.restrict (B n) _
    simp_rw [Measure.restrict_apply (measurable_prodMk_left hs)]
    have hmono : Monotone fun n => (Prod.mk a ⁻¹' s) ∩ B n :=
      fun _ _ h => Set.inter_subset_inter_right _ (Metric.closedBall_subset_closedBall (Nat.cast_le.mpr h))
    rw [← hmono.measure_iUnion, ← Set.inter_iUnion, show ⋃ n, B n = Set.univ from
      Metric.iUnion_closedBall_nat _, Set.inter_univ]
  simp_rw [he]
  exact .iSup fun n => Kernel.measurable_kernel_prodMk_left_of_finite hs (hf n)

theorem measurable_config_lintegral {f : α × E d → ℝ≥0∞} (hξ : Measurable ξ)
    (hf : Measurable f) : Measurable (fun a => ∫⁻ x, f (a, x) ∂(ξ a).val) := by
  refine Measurable.ennreal_induction (motive := fun g => Measurable (fun a => ∫⁻ x, g (a, x) ∂(ξ a).val)) ?_ ?_ ?_ hf
  · intro c s hs
    simp_rw [lintegral_indicator_const_comp measurable_prodMk_left hs]
    exact measurable_const.mul (measurable_sections hξ hs)
  · intro f g _ hf _ ih jh
    convert ih.add jh using 1
    funext a
    exact lintegral_add_left (show Measurable (fun x => f (a, x)) from hf.comp measurable_prodMk_left) _
  · intro f hf hm ih
    have h (a : α) : (∫⁻ x, ⨆ n, f n (a, x) ∂(ξ a).val) =
        ⨆ n, ∫⁻ x, f n (a, x) ∂(ξ a).val :=
      lintegral_iSup (fun n => (hf n).comp measurable_prodMk_left)
        (fun _ _ h x => hm h (a, x))
    simp_rw [h]
    exact .iSup ih

theorem measurable_ballCount (r : ℝ≥0) : Measurable (fun p : PointConfig d × E d =>
    pointCount p.1 (Metric.closedBall p.2 (r : ℝ))) := by
  have h : MeasurableSet {p : (PointConfig d × E d) × E d | dist p.2 p.1.2 ≤ (r : ℝ)} :=
    measurableSet_le (measurable_snd.dist measurable_fst.snd) measurable_const
  exact (measurable_sections (ξ := Prod.fst) measurable_fst h).ennreal_toReal.nat_floor

private theorem restrict_sites (η : PointConfig d) {W : Set (E d)}
    (hW : MeasurableSet W) (hb : Bornology.IsBounded W) :
    η.val.restrict W = η.val.restrict (W ∩ pointSites η) := by
  have h : ∀ᵐ x ∂η.val.restrict W, x ∈ pointSites η := by
    obtain ⟨n, x, hx⟩ := η.property W hW hb
    rw [ae_iff, hx, Measure.finsetSum_apply]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hm : x i ∈ pointSites η := by
      have hl : (1 : ℝ≥0∞) ≤ η.val.restrict W {x i} := by
        rw [hx, Measure.finsetSum_apply]
        exact le_trans (by simp : (1 : ℝ≥0∞) ≤ Measure.dirac (x i) {x i})
          (Finset.single_le_sum (f := fun j => Measure.dirac (x j) {x i})
            (fun _ _ => zero_le) hi)
      exact ne_of_gt (lt_of_lt_of_le zero_lt_one (hl.trans (Measure.restrict_apply_le _ _)))
    rw [Measure.dirac_apply, Set.indicator_of_notMem (by exact fun hn => hn hm)]
  have h' := Measure.restrict_eq_self_of_ae_mem ((ae_restrict_mem hW).and h :
    ∀ᵐ x ∂η.val.restrict W, x ∈ W ∩ pointSites η)
  change (η.val.restrict W).restrict (W ∩ pointSites η) = _ at h'
  rw [Measure.restrict_restrict_of_subset Set.inter_subset_left] at h'
  exact h'.symm

theorem mem_booleanCoverage_iff (η : PointConfig d) (r : ℝ≥0) (x : E d) :
    x ∈ booleanCoverage η r ↔ 1 ≤ pointCount η (Metric.closedBall x (r : ℝ)) := by
  let B := Metric.closedBall x (r : ℝ)
  have he := pointCount_cast η (W := B) measurableSet_closedBall Metric.isBounded_closedBall
  have hc : x ∈ booleanCoverage η r ↔ (B ∩ pointSites η).Nonempty := by
    simp only [booleanCoverage, Set.mem_iUnion, Set.Nonempty, Set.mem_inter_iff,
      B, Metric.mem_closedBall]
    exact ⟨fun ⟨y, hy, hd⟩ => ⟨y, by rwa [dist_comm], hy⟩,
      fun ⟨y, hd, hy⟩ => ⟨y, hy, by rwa [dist_comm]⟩⟩
  rw [hc, Nat.one_le_iff_ne_zero, ← Nat.cast_ne_zero (R := ℝ≥0∞), he]
  constructor
  · rintro ⟨y, hy, hs⟩ hz
    exact hs (measure_mono_null (Set.singleton_subset_iff.mpr hy) hz)
  · intro hn
    by_contra h
    apply hn
    rw [← Measure.restrict_apply_univ, restrict_sites η measurableSet_closedBall
      Metric.isBounded_closedBall, Set.not_nonempty_iff_eq_empty.mp h, Measure.restrict_apply_univ,
      measure_empty]

theorem measurableSet_booleanCoverage (r : ℝ≥0) :
    MeasurableSet {p : PointConfig d × E d | p.2 ∈ booleanCoverage p.1 r} := by
  simp_rw [mem_booleanCoverage_iff]
  exact measurableSet_le measurable_const (measurable_ballCount r)

theorem measurable_coverageIndicator (r : ℝ≥0) : Measurable
    (Set.indicator {p : PointConfig d × E d | p.2 ∈ booleanCoverage p.1 r}
      (fun _ => (1 : ℝ≥0∞))) :=
  measurable_const.indicator (measurableSet_booleanCoverage r)

private theorem measurable_config_window {f : α × E d → ℝ≥0∞} (hξ : Measurable ξ)
    {W : Set (E d)} (hW : MeasurableSet W) (hf : Measurable f) :
    Measurable (fun a => ∫⁻ x in W, f (a, x) ∂(ξ a).val) := by
  have hm := measurable_config_lintegral hξ (hf.indicator (measurable_snd hW))
  convert hm using 1
  funext a
  rw [← lintegral_indicator hW]
  congr 1

theorem measurable_halfEdgeIntegral {W : Set (E d)} (hW : MeasurableSet W) (r : ℝ≥0) :
    Measurable (fun η : PointConfig d => halfEdgeIntegral η W r) := by
  let s := {p : (PointConfig d × E d) × E d | p.1.2 ≠ p.2 ∧ dist p.1.2 p.2 ≤ (r : ℝ)}
  have hs : MeasurableSet s :=
    (measurableSet_eq_fun measurable_fst.snd measurable_snd).compl.inter
      (measurableSet_le (measurable_fst.snd.dist measurable_snd) measurable_const)
  have hi := measurable_config_window (ξ := Prod.fst) measurable_fst hW
    ((measurable_const (a := (1 : ℝ≥0∞))).indicator hs)
  have ho := measurable_config_window (ξ := id) measurable_id hW hi
  apply Measurable.div_const _ (2 : ℝ≥0∞)
  convert ho using 1
  funext η
  apply lintegral_congr
  intro x
  apply lintegral_congr
  intro y
  simp [Set.indicator, s]

private theorem integral_sites (η : PointConfig d) {W : Set (E d)}
    (hW : MeasurableSet W) (hb : Bornology.IsBounded W) (hs : ∀ x ∈ W, η.val {x} ≤ 1)
    [Fintype (W ∩ pointSites η : Set (E d))] (f : E d → ℝ≥0∞) :
    (∫⁻ x in W, f x ∂η.val) = ∑ x : ↥(W ∩ pointSites η), f x.val := by
  rw [restrict_sites η hW hb, lintegral_countable _ (finite_windowSites η hW hb).countable,
    tsum_fintype]
  refine Finset.sum_congr rfl fun x _ => ?_
  have he := pointCount_cast η (W := {x.val}) (measurableSet_singleton _) (Bornology.isBounded_singleton)
  have hn : pointCount η {x.val} ≠ 0 := by
    intro hz
    apply x.property.2
    rw [← he, hz, Nat.cast_zero]
  have hl : (1 : ℝ≥0∞) ≤ η.val {x.val} := by
    rw [← he]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  rw [le_antisymm (hs _ x.property.1) hl, mul_one]

theorem halfEdgeIntegral_eq (η : PointConfig d) {W : Set (E d)}
    (hW : MeasurableSet W) (hb : Bornology.IsBounded W) (hs : ∀ x ∈ W, η.val {x} ≤ 1)
    (r : ℝ≥0) : halfEdgeIntegral η W r = (windowEdgeCount η W r : ℝ≥0∞) := by
  classical
  let S := W ∩ pointSites η
  letI : Fintype S := (finite_windowSites η hW hb).fintype
  let G := geometricGraph S r
  have inner (x : S) :
      (∫⁻ y in W, Set.indicator {z | x.val ≠ z ∧ dist x.val z ≤ (r : ℝ)}
        (fun _ => (1 : ℝ≥0∞)) y ∂η.val) = (G.degree x : ℝ≥0∞) := by
    rw [integral_sites η hW hb hs, ← G.card_neighborFinset_eq_degree,
      G.neighborFinset_eq_filter, ← Finset.sum_boole]
    refine Finset.sum_congr rfl fun y _ => ?_
    have ha : G.Adj x y ↔ x.val ≠ y.val ∧ dist x.val y.val ≤ (r : ℝ) := by
      change (x ≠ y ∧ _) ↔ _
      rw [Ne, Subtype.ext_iff]
    simp only [Set.indicator, Set.mem_setOf_eq, ha]
  unfold halfEdgeIntegral
  rw [integral_sites η hW hb hs]
  have he : windowEdgeCount η W r = G.edgeFinset.card := by
    change G.edgeSet.ncard = _
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
  rw [he]
  change (∑ x : S, _) / 2 = _
  simp_rw [inner]
  rw [← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges, Nat.cast_mul, Nat.cast_ofNat,
    mul_comm, ENNReal.mul_div_cancel_right (by simp) (by simp)]

end A056
