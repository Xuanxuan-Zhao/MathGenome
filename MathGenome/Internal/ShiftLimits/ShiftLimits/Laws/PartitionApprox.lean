import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.PartitionApprox
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Order.Interval.Set.Union
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal Topology symmDiff

namespace ShiftLimits

open PartitionApproxSpec

theorem cylinderApproximation : cylinderApproximationStatement := by
  classical
  intro ι E _ μ s hs ε hε
  let C : Set (Set (∀ i, E i)) := {t | CylinderEvent t}
  have huniv : univ ∈ C := CylinderEvent.rectangle ⟨∅, fun _ => univ, by simp, by simp⟩
  have hring : IsSetRing C := by
    refine ⟨?_, fun _ _ h₁ h₂ => CylinderEvent.union h₁ h₂, ?_⟩
    · simpa [C] using (CylinderEvent.compl (s := univ) huniv)
    · intro a b ha hb
      simpa only [C, mem_ofPred_eq, compl_union, compl_compl, sdiff_eq] using
        (CylinderEvent.compl (CylinderEvent.union (CylinderEvent.compl ha) hb))
  have hgen : (inferInstance : MeasurableSpace (∀ i, E i)) = MeasurableSpace.generateFrom C := by
    apply le_antisymm
    · rw [← generateFrom_squareCylinders]
      exact MeasurableSpace.generateFrom_mono fun _ h => CylinderEvent.rectangle h
    · apply MeasurableSpace.generateFrom_le
      intro t ht
      change CylinderEvent t at ht
      induction ht with
      | rectangle h =>
        rcases h with ⟨H, A, hA, rfl⟩
        exact MeasurableSet.pi H.countable_toSet fun i _ => hA i (mem_univ i)
      | compl _ ih => exact ih.compl
      | union _ _ ih₁ ih₂ => exact ih₁.union ih₂
  exact exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := (μ : Measure _))
    hring ⟨{univ}, countable_singleton _, singleton_subset_iff.mpr huniv, by simp⟩ hgen hs hε

private theorem exists_fin_error_budget {b : ℕ} [NeZero b] {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ η : ℝ≥0∞, 0 < η ∧ (∑ _i : Fin b, η) < ε := by
  obtain ⟨ρ, hρ, hρε⟩ := exists_between hε
  have hb : (b : ℝ≥0∞) ≠ 0 := by simp [NeZero.ne b]
  refine ⟨ρ / b, ENNReal.div_pos hρ.ne' (by simp), ?_⟩
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm,
    ENNReal.div_mul_cancel hb (by simp)]
  exact hρε

private abbrev CoordinateTest {ι : Type*} (E : ι → Type*) [∀ i, MeasurableSpace (E i)] :=
  Σ i, {s : Set (E i) // MeasurableSet s}

private noncomputable def testBit {ι : Type*} {E : ι → Type*} [∀ i, MeasurableSpace (E i)]
    (a : CoordinateTest E) (x : ∀ i, E i) : Bool :=
  haveI := Classical.propDecidable
  decide (x a.1 ∈ a.2.val)

private noncomputable def coordinateBit {ι : Type*} {E : ι → Type*}
    [∀ i, MeasurableSpace (E i)] (a : CoordinateTest E) (i : ι) (z : E i) : Bool :=
  haveI := Classical.propDecidable
  if h : i = a.1 then decide (h ▸ z ∈ a.2.val) else false

private theorem cylinder_has_finite_tests {ι : Type*} {E : ι → Type*}
    [∀ i, MeasurableSpace (E i)] {s : Set (∀ i, E i)} (hs : CylinderEvent s) :
    ∃ (T : Finset (CoordinateTest E)) (p : (T → Bool) → Prop),
      ∀ x, x ∈ s ↔ p (fun a => testBit a x) := by
  classical
  induction hs with
  | rectangle h =>
    rcases h with ⟨H, A, hA, rfl⟩
    let a : H → CoordinateTest E := fun i => ⟨i, A i, hA i (mem_univ (i : ι))⟩
    let T := H.attach.image a
    have hin (i : H) : a i ∈ T := Finset.mem_image.mpr ⟨i, H.mem_attach i, rfl⟩
    refine ⟨T, fun bits => ∀ i : H, bits ⟨a i, hin i⟩ = true, ?_⟩
    intro x
    simp only [testBit, decide_eq_true_eq, Set.mem_pi]
    exact ⟨fun h i => h i i.property, fun h i hi => h ⟨i, hi⟩⟩
  | compl _ ih =>
    obtain ⟨T, p, hp⟩ := ih
    exact ⟨T, fun bits => ¬ p bits, fun x => not_congr (hp x)⟩
  | union _ _ ih₁ ih₂ =>
    obtain ⟨T₁, p₁, hp₁⟩ := ih₁
    obtain ⟨T₂, p₂, hp₂⟩ := ih₂
    refine ⟨T₁ ∪ T₂, fun bits =>
      p₁ (fun a => bits ⟨a, Finset.mem_union_left _ a.property⟩) ∨
      p₂ (fun a => bits ⟨a, Finset.mem_union_right _ a.property⟩), ?_⟩
    exact fun x => or_congr (hp₁ x) (hp₂ x)

private theorem measure_error_iUnion_lt {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {b : ℕ} {A : Fin b → Set Ω} {η ε : ℝ≥0∞}
    (h : ∀ i, μ (A i) < η) (hε : (∑ _i : Fin b, η) < ε) :
    μ (⋃ i, A i) < ε :=
  (measure_iUnion_fintype_le μ A).trans_lt <|
    (Finset.sum_le_sum fun i _ => (h i).le).trans_lt hε

/-- Decode overlapping tests by the first valid label, defaulting to zero. -/
private noncomputable def firstLabel {b : ℕ} [NeZero b] (p : Fin b → Prop) : Fin b :=
  haveI := Classical.propDecidable
  let labels := Finset.univ.filter p
  if h : labels.Nonempty then labels.min' h else 0

private theorem firstLabel_eq {b : ℕ} [NeZero b] {p : Fin b → Prop} {i : Fin b}
    (hi : p i) (uniq : ∀ j, p j → j = i) : firstLabel p = i := by
  classical
  have h : (Finset.univ.filter p).Nonempty :=
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  rw [firstLabel, dite_eq_left h]
  exact uniq _ (Finset.mem_filter.mp (Finset.min'_mem _ h)).2

theorem finiteCodingApproximation : finiteCodingApproximationStatement := by
  classical
  intro ι E _ μ b _ f hf ε hε
  obtain ⟨η, hη, hbudget⟩ := exists_fin_error_budget (b := b) hε
  choose A hA herr using fun i : Fin b =>
    cylinderApproximation μ (hf (measurableSet_singleton i)) hη
  choose T p hp using fun i => cylinder_has_finite_tests (hA i)
  let U := Finset.univ.biUnion T
  let H := U.image Sigma.fst
  let e := Fintype.equivFin U
  have hin (a : U) : a.val.1 ∈ H := Finset.mem_image.mpr ⟨a, a.property, rfl⟩
  have hT (i : Fin b) (a : T i) : a.val ∈ U :=
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, a.property⟩
  -- Quantize each factor by all tests on that factor, padding the other bits by false.
  let q (i : H) (z : E i) (j : Fin (Fintype.card U)) : Bool :=
    coordinateBit (e.symm j).val i z
  let decode (bits : H → Fin (Fintype.card U) → Bool) : Fin b :=
    firstLabel (fun i => p i (fun a : T i =>
      let a' : U := ⟨a, hT i a⟩
      bits ⟨a'.val.1, hin a'⟩ (e a')))
  have hq (i : H) : Measurable (q i) := by
    apply measurable_pi_iff.mpr
    intro j
    dsimp only [q, coordinateBit]
    split
    next h =>
      have hm : Measurable (fun z : E i => (h ▸ z : E (e.symm j).val.1)) := by
        generalize (e.symm j).val.1 = k at h ⊢
        subst k
        exact measurable_id
      have hs := (e.symm j).val.2.property.preimage hm
      apply measurable_to_countable'
      intro v
      cases v
      · convert hs.compl using 1
        ext z
        simp
      · convert hs using 1
        ext z
        simp
    next => exact measurable_const
  refine ⟨H, Fintype.card U, q, decode, hq, ?_⟩
  apply (measure_mono (t := ⋃ i : Fin b, A i ∆ (f ⁻¹' {i})) ?_).trans_lt
    (measure_error_iUnion_lt _ herr hbudget)
  intro x hx
  by_contra hxmem
  have heq (i : Fin b) : x ∈ A i ↔ f x = i := by
    have hn : x ∉ A i ∆ (f ⁻¹' {i}) := fun h => hxmem (mem_iUnion.mpr ⟨i, h⟩)
    simp only [Set.mem_symmDiff, mem_preimage, mem_singleton_iff] at hn
    tauto
  have hbits (i : Fin b) (a : T i) :
      q ⟨a.val.1, hin ⟨a, hT i a⟩⟩ (x a.val.1) (e ⟨a, hT i a⟩) = testBit a x := by
    simp only [q, Equiv.symm_apply_apply]
    simp [coordinateBit, testBit]
  apply hx
  unfold decode
  simp_rw [hbits]
  exact firstLabel_eq ((hp (f x) x).mp ((heq _).mpr rfl))
    (fun j hj => ((heq j).mp ((hp j x).mpr hj)).symm)

private theorem finite_partition_of_disjoint_cover {K : Type*} [MeasurableSpace K] {n : ℕ}
    (A : Fin n → Set K) (hm : ∀ i, MeasurableSet (A i))
    (hcover : ∀ x : K, ∃ i, x ∈ A i) (hdisj : Pairwise (Disjoint on A)) :
    ∃ q : K → Fin n, Measurable q ∧ ∀ i, q ⁻¹' {i} = A i := by
  classical
  let q (x : K) := (hcover x).choose
  have hq : ∀ i, q ⁻¹' {i} = A i := by
    intro i
    ext x
    have hx : x ∈ A (q x) := (hcover x).choose_spec
    simp only [mem_preimage, mem_singleton_iff]
    refine ⟨fun h => h ▸ hx, fun hi => ?_⟩
    by_contra h
    exact Set.disjoint_left.mp (hdisj h) hx hi
  exact ⟨q, measurable_to_countable' fun i => hq i ▸ hm i, hq⟩

theorem partitionAgreement : partitionAgreementStatement := by
  classical
  intro Ω K _ _ _ _ μ n q hq X Y hX hY hfront hXY
  let bad : Fin n → Set Ω := fun i => Y ⁻¹' frontier (q ⁻¹' {i})
  have hbad (i : Fin n) : (μ : Measure Ω) (bad i) = 0 := by
    rw [← Measure.map_apply hY isClosed_frontier.measurableSet]
    exact hfront i
  have hae : ∀ᵐ ω ∂(μ : Measure Ω), ∀ i : Fin n, ω ∉ bad i := by
    rw [ae_all_iff]
    exact fun i => ae_iff.mpr (by simpa using hbad i)
  -- Convert disagreement to a real-valued indicator so the subsequence criterion applies.
  let z (j : ℕ) (ω : Ω) : ℝ := if q (X j ω) ≠ q (Y ω) then 1 else 0
  have hz (j : ℕ) : AEStronglyMeasurable (z j) (μ : Measure Ω) := by
    apply Measurable.aestronglyMeasurable
    exact measurable_const.piecewise
      ((measurableSet_eq_fun (hq.comp (hX j)) (hq.comp hY)).compl) measurable_const
  have hconv : TendstoInMeasure (μ : Measure Ω) z atTop (fun _ => 0) := by
    apply (exists_seq_tendstoInMeasure_atTop_iff hz).mpr
    intro ns hns
    obtain ⟨ns', hns', hpoint⟩ := (hXY.comp hns.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨ns', hns', ?_⟩
    filter_upwards [hpoint, hae] with ω hpoint hω
    have hmem : Y ω ∈ interior (q ⁻¹' {q (Y ω)}) := by
      have hcl : Y ω ∈ closure (q ⁻¹' {q (Y ω)}) := subset_closure (by simp)
      exact Classical.byContradiction fun hi => hω _ ⟨hcl, hi⟩
    have hevent := hpoint.eventually (isOpen_interior.mem_nhds hmem)
    apply tendsto_const_nhds.congr'
    filter_upwards [hevent] with j hj
    have he : q (X (ns (ns' j)) ω) = q (Y ω) := (interior_subset (s := q ⁻¹' {q (Y ω)}) hj : _)
    simp [z, he]
  have heq (j : ℕ) : {ω | 1 ≤ edist (z j ω) (0 : ℝ)} = {ω | q (X j ω) ≠ q (Y ω)} := by
    ext ω
    by_cases h : q (X j ω) = q (Y ω) <;> simp [z, h, edist_dist]
  simpa only [heq] using hconv 1 (by norm_num)

private theorem frontier_sdiff_subset_union {K : Type*} [TopologicalSpace K] (s t : Set K) :
    frontier (s \ t) ⊆ frontier s ∪ frontier t := by
  rw [sdiff_eq]
  refine (frontier_inter_subset _ _).trans ?_
  rw [frontier_compl]
  exact union_subset_union inter_subset_left inter_subset_right

theorem fineNullPartition : fineNullPartitionStatement := by
  classical
  intro K _ _ _ _ μ δ hδ
  have hball (x : K) : ∃ r ∈ Ioo (0 : ℝ) (δ / 2),
      (μ : Measure K) (frontier (Metric.ball x r)) = 0 := by
    simpa only [Metric.thickening_singleton] using
      exists_null_frontier_thickening (μ : Measure K) {x} (half_pos hδ)
  choose r hr hnull using hball
  have hcover : (univ : Set K) ⊆ ⋃ x, Metric.ball x (r x) := fun x _ =>
    mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hr x).1⟩
  obtain ⟨H, hH⟩ := isCompact_univ.elim_finite_subcover _ (fun _ => Metric.isOpen_ball) hcover
  let e := Fintype.equivFin H
  let center (i : Fin (Fintype.card H)) : K := (e.symm i).val
  let B (i : Fin (Fintype.card H)) := Metric.ball (center i) (r (center i))
  let P (i : Fin (Fintype.card H)) := (Finset.univ.filter (· < i))
  let A (i : Fin (Fintype.card H)) := B i \ ⋃ j ∈ P i, B j
  have hc (x : K) : ∃ i, x ∈ A i := by
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hH (mem_univ x))
    let I := Finset.univ.filter fun i => x ∈ B i
    have hn : I.Nonempty := ⟨e ⟨y, hy⟩, by simpa [I, B, center] using hxy⟩
    let i := I.min' hn
    refine ⟨i, (Finset.mem_filter.mp (I.min'_mem hn)).2, ?_⟩
    rintro hm
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hm
    exact (not_lt_of_ge (I.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxj⟩)))
      (Finset.mem_filter.mp hj).2
  have hdis : Pairwise (Disjoint on A) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with h | h
    · exact hxj.2 (mem_iUnion₂.mpr ⟨i, by simp [P, h], hxi.1⟩)
    · exact hxi.2 (mem_iUnion₂.mpr ⟨j, by simp [P, h], hxj.1⟩)
  obtain ⟨q, hq, hfiber⟩ := finite_partition_of_disjoint_cover A
    (fun i => Metric.isOpen_ball.measurableSet.diff
      (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => Metric.isOpen_ball.measurableSet))
    hc hdis
  refine ⟨_, q, hq, fun i => ?_, fun x y he => ?_⟩
  · rw [hfiber]
    apply measure_mono_null (frontier_sdiff_subset_union _ _)
    apply measure_union_null (hnull (center i))
    apply measure_mono_null ((P i).frontier_biUnion_subset B)
    exact measure_iUnion_null_iff.mpr fun j => measure_iUnion_null_iff.mpr fun _ => hnull (center j)
  · have hx : x ∈ A (q x) := hfiber _ ▸ (show x ∈ q ⁻¹' {q x} by simp)
    have hy : y ∈ A (q x) := hfiber _ ▸ (show y ∈ q ⁻¹' {q x} by simp [he])
    have hx' := Metric.mem_ball.mp hx.1
    have hy' := Metric.mem_ball.mp hy.1
    have hr' := (hr (center (q x))).2
    calc
      dist x y ≤ dist x (center (q x)) + dist y (center (q x)) := dist_triangle_right _ _ _
      _ < δ := by linarith

theorem relabelFinePartition : relabelFinePartitionStatement := by
  classical
  intro K _ _ _ _ μ b _ f hf ε hε
  obtain ⟨η, hη, hbudget⟩ := exists_fin_error_budget (b := b) hε
  let A (i : Fin b) : Set K := f ⁻¹' {i}
  choose C hCA hCc hsmall using fun i : Fin b =>
    (hf (measurableSet_singleton i)).exists_isCompact_sdiff_lt
      (measure_ne_top (μ : Measure K) (A i)) hη.ne'
  have hsep (i j : Fin b) : ∃ d : ℝ, 0 < d ∧
      (i ≠ j → ∀ x ∈ C i, ∀ y ∈ C j, d < dist x y) := by
    by_cases hij : i = j
    · exact ⟨1, zero_lt_one, fun h => (h hij).elim⟩
    · have hd : Disjoint (C i) (C j) :=
        (Disjoint.preimage f (disjoint_singleton.mpr hij)).mono (hCA i) (hCA j)
      obtain ⟨d, hd, h⟩ := Metric.exists_pos_forall_lt_edist (hCc i) (hCc j).isClosed hd
      refine ⟨d, hd, fun _ x hx y hy => ?_⟩
      have h' := h x hx y hy
      rw [edist_dist, ENNReal.ofReal, ENNReal.coe_lt_coe] at h'
      change (d : ℝ) < (Real.toNNReal (dist x y) : ℝ) at h'
      rwa [Real.coe_toNNReal _ dist_nonneg] at h'
  choose d hd hsep using hsep
  let I : Finset (Fin b × Fin b) := Finset.univ
  have hI : I.Nonempty := ⟨(0, 0), Finset.mem_univ _⟩
  let δ := I.inf' hI fun a => d a.1 a.2
  have hδ : 0 < δ := (Finset.lt_inf'_iff _).mpr fun a _ => hd a.1 a.2
  have hδd (i j : Fin b) : δ ≤ d i j := Finset.inf'_le _ (Finset.mem_univ (i, j))
  refine ⟨δ, hδ, ?_⟩
  intro n q _ hmesh
  refine ⟨fun k => firstLabel (fun i => ∃ x ∈ C i, q x = k), ?_⟩
  apply (measure_mono (t := ⋃ i, A i \ C i) ?_).trans_lt
    (measure_error_iUnion_lt _ hsmall hbudget)
  intro x hx
  by_contra hm
  have hc : x ∈ C (f x) := by
    by_contra hn
    exact hm (mem_iUnion.mpr ⟨f x, by simp [A, hn]⟩)
  exact hx (firstLabel_eq ⟨x, hc, rfl⟩ (by
    rintro j ⟨y, hy, hyq⟩
    by_contra hij
    exact (hmesh y x hyq).not_gt ((hδd j (f x)).trans_lt (hsep j _ hij y hy x hc))))

private noncomputable def oneTurnCircle : AddCircle (1 : ℝ) ≃ₜ Circle :=
  AddCircle.homeomorphCircle one_ne_zero

private theorem oneTurnCircle_apply (x : ℝ) :
    oneTurnCircle (x : AddCircle (1 : ℝ)) = ProcessSpec.circleExp x := by
  rw [oneTurnCircle, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk,
    div_one, ProcessSpec.circleExp]

private theorem circleExp_injOn (t : ℝ) : InjOn ProcessSpec.circleExp (Ico t (t + 1)) := by
  intro x hx y hy h
  apply (AddCircle.coe_eq_coe_iff_of_mem_Ico hx hy).mp
  apply oneTurnCircle.injective
  simpa only [oneTurnCircle_apply] using h

private theorem circleExp_surjOn (t : ℝ) : SurjOn ProcessSpec.circleExp (Ico t (t + 1)) univ := by
  intro z _
  have hz : oneTurnCircle.symm z ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ico t (t + 1) := by
    rw [AddCircle.coe_image_Ico_eq]
    trivial
  obtain ⟨x, hx, he⟩ := hz
  exact ⟨x, hx, by rw [← oneTurnCircle_apply, he, oneTurnCircle.apply_symm_apply]⟩

private theorem circleExp_open : IsOpenMap ProcessSpec.circleExp := by
  have hop : IsOpenMap ((↑) : ℝ → AddCircle (1 : ℝ)) := by
    exact QuotientAddGroup.isOpenMap_coe
  simpa only [Function.comp_def, oneTurnCircle_apply] using oneTurnCircle.isOpenMap.comp hop

private theorem circleExp_continuous : Continuous ProcessSpec.circleExp :=
  Circle.exp.continuous.comp (continuous_const.mul continuous_id)

private theorem circleExp_arc_frontier (a b : ℝ) :
    frontier (ProcessSpec.circleExp '' Ico a b) ⊆
      {ProcessSpec.circleExp a, ProcessSpec.circleExp b} := by
  have hclosed : IsClosed (ProcessSpec.circleExp '' Icc a b) :=
    (isCompact_Icc.image circleExp_continuous).isClosed
  have hinter : ProcessSpec.circleExp '' Ioo a b ⊆
      interior (ProcessSpec.circleExp '' Ico a b) :=
    interior_maximal (image_mono Ioo_subset_Ico_self) (circleExp_open _ isOpen_Ioo)
  intro z hz
  obtain ⟨x, hx, rfl⟩ := closure_minimal (image_mono Ico_subset_Icc_self) hclosed hz.1
  by_cases ha : x = a
  · simp [ha]
  by_cases hb : x = b
  · simp [hb]
  exact (hz.2 (hinter ⟨x, ⟨lt_of_le_of_ne hx.1 (Ne.symm ha), lt_of_le_of_ne hx.2 hb⟩, rfl⟩)).elim

private theorem circleExp_arc_measurable (a b : ℝ) : MeasurableSet
    (ProcessSpec.circleExp '' Ico a b) := by
  by_cases hab : a < b
  · have he : Ico a b = insert a (Ioo a b) := by
      ext x
      simp only [mem_Ico, mem_insert_iff, mem_Ioo]
      constructor
      · rintro ⟨h₁, h₂⟩
        exact h₁.eq_or_lt.elim (fun h => Or.inl h.symm) fun h => Or.inr ⟨h, h₂⟩
      · rintro (rfl | ⟨h₁, h₂⟩)
        · exact ⟨le_rfl, hab⟩
        · exact ⟨h₁.le, h₂⟩
    rw [he, image_insert_eq]
    exact (circleExp_open _ isOpen_Ioo).measurableSet.insert _
  · rw [Ico_eq_empty_of_le (le_of_not_gt hab), image_empty]
    exact MeasurableSet.empty

/-- For each countable collection of endpoint offsets and marginal laws, the
exceptional translations in one turn form a countable set. -/
theorem countable_bad_circle_translations {J : Type*} [Countable J]
    (μ : J → ProbabilityMeasure Circle) (a : J → ℝ) :
    ({t : ℝ | ∃ j, (μ j : Measure Circle) {ProcessSpec.circleExp (t + a j)} ≠ 0} ∩
      Ico 0 1).Countable := by
  have hcount (j : J) :
      ({t : ℝ | (μ j : Measure Circle) {ProcessSpec.circleExp (t + a j)} ≠ 0} ∩
        Ico 0 1).Countable := by
    have hatoms : {z : Circle | (μ j : Measure Circle) {z} ≠ 0}.Countable := by
      simpa only [id_eq, ofPred_eq_eq_singleton, pos_iff_ne_zero] using
        Measure.countable_meas_level_set_pos (μ := (μ j : Measure Circle)) measurable_id
    refine MapsTo.countable_of_injOn (f := fun t => ProcessSpec.circleExp (t + a j))
      (fun _ ht => ht.1) ?_ hatoms
    intro x hx y hy he
    have hm (u) (hu : u ∈ Ico (0 : ℝ) 1) : u + a j ∈ Ico (a j) (a j + 1) :=
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
    exact add_right_cancel (circleExp_injOn (a j) (hm x hx.2) (hm y hy.2) he)
  refine (countable_iUnion hcount).mono ?_
  rintro t ⟨⟨j, hj⟩, ht⟩
  exact mem_iUnion.mpr ⟨j, hj, ht⟩

theorem fineCircleArcPartition : fineCircleArcPartitionStatement := by
  classical
  intro μ δ hδ
  obtain ⟨d, hd, hdmesh⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc : IsCompact (Icc (0 : ℝ) 2)).uniformContinuousOn_of_continuous
      circleExp_continuous.continuousOn) δ hδ
  obtain ⟨n, hn, hnmesh⟩ := Real.exists_nat_pos_inv_lt (lt_min hδ hd)
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let offset (i : Fin (n + 1)) : ℝ := (i : ℕ) / (n : ℝ)
  let bad := {t : ℝ | ∃ i : Fin (n + 1),
    (μ : Measure Circle) {ProcessSpec.circleExp (t + offset i)} ≠ 0} ∩ Ico 0 1
  have hbad : bad.Countable := countable_bad_circle_translations (fun _ => μ) offset
  have hnonempty : (Ico (0 : ℝ) 1 \ bad).Nonempty := by
    apply nonempty_of_measure_ne_zero (μ := volume)
    rw [measure_sdiff_null (hbad.measure_zero _), Real.volume_Ico]
    norm_num
  obtain ⟨t, ht, hgood⟩ := hnonempty
  have hnull (i : Fin (n + 1)) :
      (μ : Measure Circle) {ProcessSpec.circleExp (t + offset i)} = 0 := by
    by_contra hi
    exact hgood ⟨⟨i, hi⟩, ht⟩
  let a (k : ℕ) : ℝ := t + (k : ℝ) / (n : ℝ)
  let arc (i : Fin n) := ProcessSpec.circleExp '' Ico (a i.val) (a (i.val + 1))
  have ha : StrictMono a := fun k l h => add_lt_add_right
      (div_lt_div_of_pos_right (Nat.cast_lt.mpr h) hnR) _
  have ha0 : a 0 = t := by simp [a]
  have han : a n = t + 1 := by simp [a, hnR.ne']
  have hsub (i : Fin n) : Ico (a i.val) (a (i.val + 1)) ⊆ Ico t (t + 1) := by
    rw [← han, ← ha0]
    exact Ico_subset_Ico (ha.monotone (Nat.zero_le _)) (ha.monotone i.isLt)
  have hcov (z : Circle) : ∃ i, z ∈ arc i := by
    obtain ⟨u, hu, rfl⟩ := circleExp_surjOn t (mem_univ z)
    rw [← han, ← ha0] at hu
    obtain ⟨k, hk, hu'⟩ := mem_iUnion₂.mp (Ico_subset_biUnion_Ico n a hu)
    exact ⟨⟨k, Finset.mem_range.mp hk⟩, mem_image_of_mem _ hu'⟩
  have hdis : Pairwise (Disjoint on arc) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    rintro z ⟨u, hu, rfl⟩ ⟨v, hv, he⟩
    have huv := circleExp_injOn t (hsub j hv) (hsub i hu) he
    subst v
    rcases lt_or_gt_of_ne hij with h | h
    · exact hu.2.not_ge ((ha.monotone h).trans hv.1)
    · exact hv.2.not_ge ((ha.monotone h).trans hu.1)
  obtain ⟨q, hq, hqarc⟩ := finite_partition_of_disjoint_cover arc
    (fun i => circleExp_arc_measurable _ _) hcov hdis
  refine ⟨n, hn, t, q, hq, ?_, hnull, ?_, ?_⟩
  · intro i
    simpa only [arc, a, Nat.cast_add, Nat.cast_one] using hqarc i
  · intro i
    rw [hqarc]
    refine measure_mono_null (circleExp_arc_frontier _ _) ?_
    rw [← singleton_union]
    exact measure_union_null (hnull i.castSucc) (hnull ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
  · intro x y hxy
    have hx : x ∈ arc (q x) := hqarc _ ▸ (show x ∈ q ⁻¹' {q x} by simp)
    have hy : y ∈ arc (q x) := hqarc _ ▸ (show y ∈ q ⁻¹' {q x} by simp [hxy])
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨v, hv, rfl⟩ := hy
    have hglobal : Ico t (t + 1) ⊆ Icc 0 2 :=
      fun w hw => ⟨ht.1.trans hw.1, by linarith [hw.2, ht.2]⟩
    refine hdmesh u (hglobal (hsub _ hu)) v (hglobal (hsub _ hv)) ?_
    have hw (i : Fin n) : a (i.val + 1) - a i.val = (n : ℝ)⁻¹ := by
      simp [a, Nat.cast_add, add_div, one_div]
    rw [Real.dist_eq, abs_lt]
    have hwidth := hw (q (ProcessSpec.circleExp u))
    exact ⟨by linarith [hu.1, hv.2, hnmesh.trans_le (min_le_right δ d)],
      by linarith [hu.2, hv.1, hnmesh.trans_le (min_le_right δ d)]⟩

end ShiftLimits
