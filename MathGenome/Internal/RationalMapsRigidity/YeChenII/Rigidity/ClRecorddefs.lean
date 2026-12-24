import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClRecorddefs
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClBall

noncomputable section

open Set Filter Topology

namespace YeChenII

@[inherit_doc ClRecorddefsSpec.BasinPhase]
abbrev BasinPhase : ClRecorddefsSpec.BasinPhase_type :=
  @ClRecorddefsSpec.BasinPhase

@[inherit_doc ClRecorddefsSpec.BasinPhaseChart]
abbrev BasinPhaseChart : ClRecorddefsSpec.BasinPhaseChart_type :=
  @ClRecorddefsSpec.BasinPhaseChart

@[inherit_doc ClRecorddefsSpec.BasinPhaseChart.disk]
abbrev BasinPhaseChart.disk {n : ℕ} {U : Set (ParameterSpace n)}
    (L : BasinPhaseChart U) (b : ParameterSpace n) (r : ℝ) : Set S :=
  ClRecorddefsSpec.BasinPhaseChart.disk L b r

@[inherit_doc ClRecorddefsSpec.BasinPhaseChart.closedDisk]
abbrev BasinPhaseChart.closedDisk {n : ℕ} {U : Set (ParameterSpace n)}
    (L : BasinPhaseChart U) (b : ParameterSpace n) (r : ℝ) : Set S :=
  ClRecorddefsSpec.BasinPhaseChart.closedDisk L b r

@[inherit_doc ClRecorddefsSpec.nextBasinPhase]
abbrev nextBasinPhase : ClRecorddefsSpec.nextBasinPhase_type :=
  @ClRecorddefsSpec.nextBasinPhase

@[inherit_doc ClRecorddefsSpec.basinMultiplier]
abbrev basinMultiplier : ClRecorddefsSpec.basinMultiplier_type :=
  @ClRecorddefsSpec.basinMultiplier

@[inherit_doc ClRecorddefsSpec.BasinCoordinates]
abbrev BasinCoordinates : ClRecorddefsSpec.BasinCoordinates_type :=
  @ClRecorddefsSpec.BasinCoordinates

@[inherit_doc ClRecorddefsSpec.BasinCoordinates.domain]
abbrev BasinCoordinates.domain {d : ℕ} {B : ParameterBall d}
    (C : BasinCoordinates B) : Set (ParameterSpace (2 * d + 1)) :=
  ClRecorddefsSpec.BasinCoordinates.domain C

@[inherit_doc ClRecorddefsSpec.BasinCoordinates.rat]
abbrev BasinCoordinates.rat {d : ℕ} {B : ParameterBall d}
    (C : BasinCoordinates B) (b : C.domain) : Rat d :=
  ClRecorddefsSpec.BasinCoordinates.rat C b

@[inherit_doc ClRecorddefsSpec.BasinCoordinates.trappingSet]
abbrev BasinCoordinates.trappingSet {d : ℕ} {B : ParameterBall d}
    (C : BasinCoordinates B) (b : C.domain) : Set S :=
  ClRecorddefsSpec.BasinCoordinates.trappingSet C b

@[inherit_doc ClRecorddefsSpec.BasinCoordinates.criticalOrbit]
abbrev BasinCoordinates.criticalOrbit {d : ℕ} {B : ParameterBall d}
    (C : BasinCoordinates B) (b : C.domain) (i : Fin (2 * d - 2)) (m : ℕ) : S :=
  ClRecorddefsSpec.BasinCoordinates.criticalOrbit C b i m

@[inherit_doc ClRecorddefsSpec.BasinRecords]
abbrev BasinRecords : ClRecorddefsSpec.BasinRecords_type :=
  @ClRecorddefsSpec.BasinRecords

@[inherit_doc ClRecorddefsSpec.BasinRecords.record]
abbrev BasinRecords.record {d : ℕ} {B : ParameterBall d}
    (R : BasinRecords B) (b : R.toBasinCoordinates.domain) (i : ↥B.attracted) : ℂ :=
  ClRecorddefsSpec.BasinRecords.record R b i

@[inherit_doc ClRecorddefsSpec.BasinRecords.DataIndex]
abbrev BasinRecords.DataIndex {d : ℕ} {B : ParameterBall d}
    (R : BasinRecords B) : Type :=
  ClRecorddefsSpec.BasinRecords.DataIndex R

@[inherit_doc ClRecorddefsSpec.BasinRecords.dataAt]
abbrev BasinRecords.dataAt {d : ℕ} {B : ParameterBall d}
    (R : BasinRecords B) (b : R.toBasinCoordinates.domain) : R.DataIndex → ℂ :=
  ClRecorddefsSpec.BasinRecords.dataAt R b

@[inherit_doc ClRecorddefsSpec.BasinRecords.data]
abbrev BasinRecords.data {d : ℕ} {B : ParameterBall d}
    (R : BasinRecords B) (b : ParameterSpace (2 * d + 1)) : R.DataIndex → ℂ :=
  ClRecorddefsSpec.BasinRecords.data R b

@[inherit_doc ClRecorddefsSpec.ConstantBasinDataDisk]
abbrev ConstantBasinDataDisk : ClRecorddefsSpec.ConstantBasinDataDisk_type :=
  @ClRecorddefsSpec.ConstantBasinDataDisk

namespace BasinPhaseChart

variable {n : ℕ} {U : Set (ParameterSpace n)} (L : BasinPhaseChart U)

/-- Recover the phase disk from the forward coordinate on the chart source. -/
theorem mem_disk_iff {b : ParameterSpace n} {r : ℝ} {x : S}
    (ht : ∀ u ∈ Metric.closedBall 0 r, (b, u) ∈ L.chart.target) :
    x ∈ L.disk b r ↔ (b, x) ∈ L.chart.source ∧ (L.chart (b, x)).2 ∈ Metric.ball 0 r := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    have htarget := ht u (Metric.ball_subset_closedBall hu)
    have hsource := L.chart.map_target htarget
    have hinv := L.chart.right_inv htarget
    have hparameter : (L.chart.symm (b, u)).1 = b :=
      (L.parameter_fixed _ hsource).symm.trans (congrArg Prod.fst hinv)
    have hpair : (b, (L.chart.symm (b, u)).2) = L.chart.symm (b, u) :=
      Prod.ext hparameter.symm rfl
    rw [hpair]
    exact ⟨hsource, (congrArg Prod.snd hinv).symm ▸ hu⟩
  · rintro ⟨hs, hu⟩
    have hpair : (b, (L.chart (b, x)).2) = L.chart (b, x) :=
      Prod.ext (L.parameter_fixed _ hs).symm rfl
    refine ⟨_, hu, ?_⟩
    change (L.chart.symm (b, (L.chart (b, x)).2)).2 = x
    rw [hpair, L.chart.left_inv hs]

/-- The open coordinate disk is open in the sphere. -/
theorem isOpen_disk {b : ParameterSpace n} {r : ℝ}
    (ht : ∀ u ∈ Metric.closedBall 0 r, (b, u) ∈ L.chart.target) : IsOpen (L.disk b r) := by
  have heq : L.disk b r =
      (fun x : S => (b, x)) ⁻¹'
        (L.chart.source ∩ L.chart ⁻¹' (Prod.snd ⁻¹' Metric.ball 0 r)) := by
    ext x
    exact mem_disk_iff L ht
  rw [heq]
  exact (L.chart.isOpen_inter_preimage (Metric.isOpen_ball.preimage continuous_snd)).preimage
    (continuous_const.prodMk continuous_id)

/-- When the closed coordinate disk lies in the target, its inverse image is the
topological closure of the open phase disk. -/
theorem closure_disk {b : ParameterSpace n} {r : ℝ} (hr : 0 < r)
    (ht : ∀ u ∈ Metric.closedBall 0 r, (b, u) ∈ L.chart.target) :
    closure (L.disk b r) = L.closedDisk b r := by
  let g : ℂ → S := fun u => (L.chart.symm (b, u)).2
  have hg : ContinuousOn g (Metric.closedBall 0 r) :=
    (continuous_snd.comp_continuousOn L.chart.symm.continuousOn).comp
      (continuous_const.prodMk continuous_id).continuousOn ht
  change closure (g '' Metric.ball 0 r) = g '' Metric.closedBall 0 r
  apply Subset.antisymm
  · exact closure_minimal (image_mono Metric.ball_subset_closedBall)
      ((isCompact_closedBall (0 : ℂ) r).image_of_continuousOn hg).isClosed
  · rintro _ ⟨u, hu, rfl⟩
    have hcl : u ∈ closure (Metric.ball (0 : ℂ) r) := by
      rwa [closure_ball _ hr.ne']
    have hat : ContinuousAt g u := by
      apply ((continuous_snd.comp_continuousOn L.chart.symm.continuousOn).continuousAt
        (L.chart.open_target.mem_nhds (ht u hu))).comp
      exact (continuous_const.prodMk continuous_id).continuousAt
    exact mem_closure_image hat hcl

end BasinPhaseChart

namespace BasinCoordinates

variable {d : ℕ} {B : ParameterBall d}

/-- The trapping set is forward invariant under the marked rational map. -/
theorem mapsTo_trappingSet (C : BasinCoordinates B) (b : C.domain) :
    Set.MapsTo (C.rat b).val (C.trappingSet b) (C.trappingSet b) := by
  intro x hx
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
  have hj' := (BasinPhaseChart.mem_disk_iff (C.phaseChart j) (C.contains_closedBall b j)).mp hj
  have hc : x ∈ (C.phaseChart j).closedDisk b.val (C.phaseRadius j.1) :=
    Set.image_mono Metric.ball_subset_closedBall hj
  have ht := (C.transition b j x hc).self_of_nhds
  let k := nextBasinPhase B j
  refine Set.mem_iUnion.mpr ⟨k, (BasinPhaseChart.mem_disk_iff (C.phaseChart k)
    (C.contains_closedBall b k)).mpr ⟨ht.2.1, ?_⟩⟩
  rw [Metric.mem_ball, dist_zero_right]
  change ‖((C.phaseChart (ClRecorddefsSpec.nextBasinPhase B j)).chart
    (b.val, (ClBallSpec.ParameterBall.rat B ⟨b.val, C.subset_ball b.property⟩).val x)).2‖ <
      C.phaseRadius j.1
  rw [ht.2.2]
  have hv : ‖((C.phaseChart j).chart (b.val, x)).2‖ < C.phaseRadius j.1 := by
    simpa [Metric.mem_ball, dist_zero_right] using hj'.2
  split_ifs
  · rw [norm_mul]
    have hMultiplier := (C.multiplier_bounds b j.1).2
    exact (mul_le_of_le_one_left (norm_nonneg _) hMultiplier.le).trans_lt hv
  · simpa only [one_mul] using hv

end BasinCoordinates

namespace ConstantBasinDataDisk

variable {d : ℕ} {B : ParameterBall d} {R : BasinRecords B}
  {base : R.toBasinCoordinates.domain} (D : ConstantBasinDataDisk R base)

/-- The unrestricted data map agrees with the record and multiplier tuple on the disk. -/
theorem dataAt_eq {t : ℂ} (ht : t ∈ Metric.ball 0 D.radius) :
    R.dataAt ⟨D.parameter t, D.mapsTo ht⟩ = R.dataAt base := by
  simpa only [ClRecorddefsSpec.BasinRecords.data, dite_eq_left (D.mapsTo ht)] using D.constant_data t ht

/-- The data disk fixes every record, including the record used for normalization. -/
theorem record_eq {t : ℂ} (ht : t ∈ Metric.ball 0 D.radius) (i : ↥B.attracted) :
    R.record ⟨D.parameter t, D.mapsTo ht⟩ i = R.record base i := by
  by_cases hi : i = R.normalizationLabel (B.assignedCycle i)
  · obtain ⟨j, rfl⟩ : ∃ j, R.normalizationLabel j = i := ⟨B.assignedCycle i, hi.symm⟩
    exact (R.record_normalized ⟨D.parameter t, D.mapsTo ht⟩ j).trans
      (R.record_normalized base j).symm
  · exact congrFun (dataAt_eq D ht) (Sum.inl ⟨i, hi⟩)

/-- The multiplier of every marked attracting cycle is fixed along the disk. -/
theorem multiplier_eq {t : ℂ} (ht : t ∈ Metric.ball 0 D.radius) (j : Fin B.cycleCount) :
    basinMultiplier B ⟨D.parameter t, R.subset_ball (D.mapsTo ht)⟩ j =
      basinMultiplier B ⟨base.val, R.subset_ball base.property⟩ j :=
  congrFun (dataAt_eq D ht) (Sum.inr j)

end ConstantBasinDataDisk

end YeChenII
