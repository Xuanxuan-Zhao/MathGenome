import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CLift
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLiftLocal
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Area
import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Integral.IntegrableOn

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace YeChenExp.CLiftData

open Specs.YeChenExp.CLift
open Specs.YeChenExp.CLiftLocal (horizontalStretch)
open private relabelChart from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLiftLocal

theorem lift_local : lift_local_type := by
  intro M L _ d
  refine ⟨fun x y => endpoint_recovery d, ?_⟩
  intro x
  obtain ⟨V, K, _, hV1, _, hseg, hp, hF, hEq, _⟩ := local_stretch d x (d.chart x)
  let W := (d.chart x).J '' V
  let F := fun z => (d.chart x).J (horizontalStretch M (K z))
  have hW : IsOpen W := hp.2.1.1
  refine ⟨W, F, hW, ⟨1, hV1, (d.chart x).at_one⟩, hF, ?_⟩
  intro y hy hl
  refine ⟨hEq y hy hl, ?_⟩
  obtain ⟨V', K', _, hV'1, _, hseg', hp', _, _, hJac'⟩ :=
    local_stretch d y (d.chart y)
  let W' := (d.chart y).J '' V'
  let F' := fun z => (d.chart y).J (horizontalStretch M (K' z))
  have hy' : (y : ℂ) ∈ W' := ⟨1, hV'1, (d.chart y).at_one⟩
  -- Path uniqueness gives agreement on the open overlap, so their ambient derivatives agree.
  have hEq' : F =ᶠ[𝓝 (y : ℂ)] F' := by
    filter_upwards [hW.mem_nhds hy, hp'.2.1.1.mem_nhds hy'] with z hz hz'
    let c := relabelChart d.U d.G hl (d.chart y)
    have hK := hseg (K z) (hp.2.2.2.1 hz)
    have hK' := hseg' (K' z) (hp'.2.2.2.1 hz')
    exact conjugates_compatible d.one_lt (d.holomorphic (d.label x))
      (d.chart x) c (K z) (K' z) hK.1 hK'.1 hK.2 hK'.2
        ((hp.2.2.2.2.2 hz).trans (hp'.2.2.2.2.2 hz').symm)
  exact (congrArg ContinuousLinearMap.det hEq'.fderiv_eq).trans hJac'


private theorem disjoint_refinement {ι α : Type*} [Countable ι] [MeasurableSpace α]
    (μ : Measure α) (s : ι → Set α) (hs : ∀ i, NullMeasurableSet (s i) μ) :
    ∃ p : ι → Set α, (∀ i, p i ⊆ s i) ∧ (∀ i, NullMeasurableSet (p i) μ) ∧
      Pairwise (Disjoint on p) ∧ (⋃ i, p i) = ⋃ i, s i := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  let p (i : ι) := s i \ ⋃ j : {j // e j < e i}, s j
  refine ⟨p, fun _ => sdiff_subset, fun i => (hs i).diff (.iUnion fun j => hs j), ?_, ?_⟩
  · have hd (i j : ι) (h : e i < e j) : Disjoint (p i) (p j) := by
      refine Set.disjoint_left.mpr fun x hx hy => hy.2 ?_
      exact mem_iUnion.mpr ⟨⟨i, h⟩, hx.1⟩
    intro i j hij
    rcases lt_or_gt_of_ne (he.ne hij) with h | h
    · exact hd i j h
    · exact (hd j i h).symm
  · refine subset_antisymm (iUnion_mono fun i => sdiff_subset) ?_
    intro x hx
    obtain ⟨i, hi, hmin⟩ := (InvImage.wf e wellFounded_lt).has_min
      {i | x ∈ s i} (mem_iUnion.mp hx)
    refine mem_iUnion.mpr ⟨i, hi, ?_⟩
    rintro hj
    obtain ⟨j, hjs⟩ := mem_iUnion.mp hj
    exact hmin j hjs j.property

open Specs.YeChenExp.Base (planeArea Jac)

theorem lift_area : lift_area_type := by
  classical
  intro M L _ d B hlabel hB _ Ψ w
  have hM : 0 < M := zero_lt_one.trans d.one_lt
  have hinj : Injective (Specs.YeChenExp.CLiftDef.endpoint d) :=
    fun _ _ h => endpoint_recovery d (hlabel _ _ h) h
  have hΨinj : InjOn Ψ d.A := by
    intro x hx y hy h
    exact congrArg Subtype.val (hinj (by simpa only [Ψ, dite_eq_left hx, dite_eq_left hy] using h))
  have hΨrange : Ψ '' d.A = range (Specs.YeChenExp.CLiftDef.endpoint d) := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, by simp [Ψ, hx]⟩
    · rintro ⟨⟨x, hx⟩, rfl⟩
      exact ⟨x, hx, by simp [Ψ, hx]⟩
  choose W F hW hcenter hsmooth hchart using (lift_local d).2
  -- Take a countable subcover inside each label, then restrict the charts to their fibers.
  let fiber (l : L) := {x : d.A | d.label x = l}
  have hcover (l : L) := TopologicalSpace.countable_cover_nhdsWithin
    (s := fiber l) (f := fun x : d.A => Subtype.val ⁻¹' W x)
    (fun x _ => nhdsWithin_le_nhds (continuous_subtype_val.continuousAt.preimage_mem_nhds
      ((hW x).mem_nhds (hcenter x))))
  choose T hTsub hTcount hTcover using hcover
  let I : Set d.A := ⋃ l, T l
  have : Countable I := (Set.countable_iUnion hTcount).to_subtype
  let S (i : I) := {z : ℂ | ∃ hz : z ∈ d.A, d.label ⟨z, hz⟩ = d.label i.val} ∩ W i.val
  have hS (i : I) : NullMeasurableSet (S i) planeArea :=
    (d.measurable_fiber _).inter (hW i.val).measurableSet.nullMeasurableSet
  have hSall : (⋃ i, S i) = d.A := by
    refine subset_antisymm (iUnion_subset fun i z hz => hz.1.choose) ?_
    intro z hz
    let x : d.A := ⟨z, hz⟩
    obtain ⟨y, hy⟩ := mem_iUnion.mp (hTcover (d.label x) (show x ∈ fiber (d.label x) from rfl))
    obtain ⟨hyt, hzw⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨⟨y, mem_iUnion.mpr ⟨d.label x, hyt⟩⟩,
      ⟨⟨hz, (hTsub _ hyt).symm⟩, hzw⟩⟩
  obtain ⟨P, hPsub, hP, hPD, hPA⟩ := disjoint_refinement planeArea S hS
  rw [hSall] at hPA
  have hPW (i : I) : P i ⊆ W i.val := fun _ hz => (hPsub i hz).2
  have hPA' (i : I) : P i ⊆ d.A := fun z hz => hPA ▸ mem_iUnion.mpr ⟨i, hz⟩
  have hrep (i : I) (z : ℂ) (hz : z ∈ P i) :
      Ψ z = F i.val z ∧
      Jac (F i.val) z = M * ‖deriv (d.chart ⟨z, hPA' i hz⟩).J (M : ℂ) /
        deriv (d.chart ⟨z, hPA' i hz⟩).J 1‖ ^ 2 := by
    obtain ⟨ha, hl⟩ := (hPsub i hz).1
    simpa only [Ψ, dite_eq_left ha] using hchart i.val ⟨z, ha⟩ (hPW i hz) hl
  have hweight (i : I) (z : ℂ) (hz : z ∈ P i) :
      w z = ENNReal.ofReal (Jac (F i.val) z / M) := by
    rw [(hrep i z hz).2, mul_comm M, mul_div_cancel_right₀ _ hM.ne']
    simp only [w, dite_eq_left (hPA' i hz)]
  have hΨon (i : I) : AEMeasurable Ψ (planeArea.restrict (P i)) :=
    (((hsmooth i.val).continuousOn.mono (hPW i)).aemeasurable₀ (hP i)).congr
      ((ae_restrict_mem₀ (hP i)).mono fun z hz => (hrep i z hz).1.symm)
  have hwon (i : I) : AEMeasurable w (planeArea.restrict (P i)) := by
    have hc : ContinuousOn (Jac (F i.val)) (W i.val) :=
      ContinuousLinearMap.continuous_det.comp_continuousOn
        ((hsmooth i.val).continuousOn_fderiv_of_isOpen (hW i.val) (by simp))
    have hwc := ENNReal.continuous_ofReal.comp_continuousOn (hc.div_const M)
    exact ((hwc.mono (hPW i)).aemeasurable₀ (hP i)).congr
      ((ae_restrict_mem₀ (hP i)).mono fun z hz => (hweight i z hz).symm)
  have hΨA : AEMeasurable Ψ (planeArea.restrict d.A) := hPA ▸ AEMeasurable.iUnion hΨon
  have hwA : AEMeasurable w (planeArea.restrict d.A) := hPA ▸ AEMeasurable.iUnion hwon
  have hΨm : AEMeasurable Ψ planeArea := by
    rw [← (Measure.restrict_univ (μ := planeArea)), ← union_compl_self d.A, aemeasurable_union_iff]
    exact ⟨hΨA, (aemeasurable_const (b := 0)).congr ((ae_restrict_mem₀ d.measurable_A.compl).mono
      (fun z hz => by simp only [Ψ, dite_eq_right hz]))⟩
  have hwm : AEMeasurable w planeArea := by
    rw [← (Measure.restrict_univ (μ := planeArea)), ← union_compl_self d.A, aemeasurable_union_iff]
    exact ⟨hwA, (aemeasurable_const (b := 0)).congr ((ae_restrict_mem₀ d.measurable_A.compl).mono
      (fun z hz => by simp only [w, dite_eq_right hz]))⟩
  -- Within a piece, the derivative of its smooth representative supplies the area formula.
  have hchange (i : I) := area_substitution (P i) Ψ (fderiv ℝ (F i.val)) (hP i)
    (fun z hz => (((hsmooth i.val).differentiableOn (by simp)).differentiableAt
        ((hW i.val).mem_nhds (hPW i hz))).hasFDerivAt.hasFDerivWithinAt.congr'
          (fun y hy => (hrep i y hy).1) hz)
    (hΨinj.mono (hPA' i))
  have hIm (i : I) : NullMeasurableSet (Ψ '' P i) planeArea := (hchange i).1
  have hImage : (⋃ i, Ψ '' P i) = range (Specs.YeChenExp.CLiftDef.endpoint d) := by
    rw [← image_iUnion, hPA, hΨrange]
  refine ⟨hinj, hΨm, hImage ▸ NullMeasurableSet.iUnion hIm, hwm, ?_⟩
  have himD : Pairwise (Disjoint on fun i => Ψ '' P i) := by
    intro i j hij
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    have hxy := hΨinj (hPA' j hy) (hPA' i hx) he
    exact Set.disjoint_left.mp (hPD hij) hx (hxy ▸ hy)
  rw [← lintegral_const_mul'' _ hwA, ← hPA, lintegral_iUnion₀ hP hPD.aedisjoint]
  calc
    _ = ∑' i, planeArea (Ψ '' P i) := by
      apply tsum_congr
      intro i
      rw [← setLIntegral_one, (hchange i).2 (fun _ => 1)]
      apply setLIntegral_congr_fun₀ (hP i)
      intro z hz
      change ENNReal.ofReal M * w z = ENNReal.ofReal |Jac (F i.val) z| * 1
      rw [(hrep i z hz).2, abs_of_nonneg (mul_nonneg hM.le (sq_nonneg _)), mul_one,
        ENNReal.ofReal_mul hM.le]
      simp only [w, dite_eq_left (hPA' i hz)]
    _ = planeArea (range (Specs.YeChenExp.CLiftDef.endpoint d)) := by
      rw [← measure_iUnion₀ himD.aedisjoint hIm, hImage]
    _ ≤ planeArea B := measure_mono hB

end YeChenExp.CLiftData
