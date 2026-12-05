import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Hardy.WhitneyPartition
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.PartIV.HardyWhitney
import MathGenome.Internal.HarmonicAnalysis01.AN06.Geometry.Dyadic

open Set TopologicalSpace Filter MeasureTheory
open scoped Topology
open ExpandedFA.Distributions (Domain coordinateVector)
open ExpandedFA.PartIV.HardyWhitney (DyadicCube)

namespace FourierAN06.Hardy.Whitney

private abbrev coordinates (d : ℕ) : Point d ≃L[ℝ] Domain d :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)

private noncomputable def lower {d : ℕ} (Q : DyadicCube d) (i : Fin d) : ℝ :=
  Q.side * (Q.corner i : ℝ)

private noncomputable def upper {d : ℕ} (Q : DyadicCube d) (i : Fin d) : ℝ :=
  Q.side * ((Q.corner i : ℝ) + 1)

private def halfOpenCarrier {d : ℕ} (Q : DyadicCube d) : Set (Domain d) :=
  {x | ∀ i, lower Q i ≤ x i ∧ x i < upper Q i}

private theorem mem_carrier_iff {d : ℕ} (Q : DyadicCube d) (x : Domain d) :
    x ∈ Q.carrier ↔ ∀ i, lower Q i ≤ x i ∧ x i ≤ upper Q i := by
  rw [Q.carrier_eq_Icc, mem_Icc, Pi.le_def, Pi.le_def, ← forall_and]
  rfl

private theorem halfOpen_subset_carrier {d : ℕ} (Q : DyadicCube d) :
    halfOpenCarrier Q ⊆ Q.carrier := by
  intro x hx
  exact (mem_carrier_iff Q x).mpr fun i => ⟨(hx i).1, (hx i).2.le⟩

theorem mem_halfOpenCube {d : ℕ} (Q : DyadicCube d) (x : Point d) :
    x ∈ halfOpenCube Q ↔
      ∀ i, Q.side * (Q.corner i : ℝ) ≤ x i ∧
        x i < Q.side * ((Q.corner i : ℝ) + 1) :=
  AN06.Geometry.mem_standardDyadicCube (Q.level, Q.corner) x

theorem halfOpenCube_subset_star {d : ℕ} (Q : DyadicCube d) :
    halfOpenCube Q ⊆ star Q :=
  fun x hx => Q.carrier_subset_star
    (halfOpen_subset_carrier Q ((mem_halfOpenCube Q x).mp hx))

private def shift {d : ℕ} (x : Domain d) (t : ℝ) : Domain d := fun i => x i + t

private theorem continuous_shift {d : ℕ} (x : Domain d) : Continuous (shift x) :=
  continuous_pi fun _ => continuous_const.add continuous_id

private theorem shift_tendsto {d : ℕ} (x : Domain d) :
    Tendsto (shift x) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
  have h := (continuous_shift x).continuousAt (x := 0).tendsto
  have heq : shift x 0 = x := by ext i; simp [shift]
  rw [heq] at h
  exact h.mono_left nhdsWithin_le_nhds

private theorem eventually_shift_carrier {d : ℕ} (Q : DyadicCube d) (x : Domain d) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), shift x t ∈ Q.carrier → x ∈ halfOpenCarrier Q := by
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hlower : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ∀ i, x i < lower Q i → x i + t < lower Q i := by
    apply Filter.eventually_all.mpr
    intro i
    by_cases h : x i < lower Q i
    · have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < lower Q i - x i :=
        nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr h))
      exact ht.mono fun t ht _ => by linarith
    · exact Filter.Eventually.of_forall fun _ h' => (h h').elim
  filter_upwards [hpos, hlower] with t ht hl htQ
  intro i
  have hc := (mem_carrier_iff Q (shift x t)).mp htQ i
  change lower Q i ≤ x i + t ∧ x i + t ≤ upper Q i at hc
  exact ⟨le_of_not_gt fun h => (not_lt_of_ge hc.1) (hl i h), by linarith [hc.2]⟩

private theorem shift_mem_interior {d : ℕ} (Q : DyadicCube d) {x : Domain d}
    (hx : x ∈ halfOpenCarrier Q) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), shift x t ∈ interior Q.carrier := by
  let gap : Fin d → ℝ := fun i => upper Q i - x i
  have hgap (i : Fin d) : 0 < gap i := sub_pos.mpr (hx i).2
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, t < gap i :=
    Filter.eventually_all.mpr fun i => nhdsWithin_le_nhds (Iio_mem_nhds (hgap i))
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  let inner : Set (Domain d) := ⋂ i, {y | lower Q i < y i ∧ y i < upper Q i}
  have hopen : IsOpen inner :=
    isOpen_iInter_of_finite fun i =>
      (isOpen_lt continuous_const (continuous_apply i)).inter
        (isOpen_lt (continuous_apply i) continuous_const)
  have hsub : inner ⊆ Q.carrier := by
    intro y hy
    apply (mem_carrier_iff Q y).mpr
    intro i
    have hi : lower Q i < y i ∧ y i < upper Q i := mem_iInter.mp hy i
    exact ⟨hi.1.le, hi.2.le⟩
  filter_upwards [hpos, hsmall] with t ht hs
  apply interior_maximal hsub hopen
  apply mem_iInter.mpr
  intro i
  have hl := (hx i).1
  have hu : t < upper Q i - x i := hs i
  change lower Q i < x i + t ∧ x i + t < upper Q i
  exact ⟨by linarith, by linarith⟩

private theorem halfOpen_cover {d : ℕ} {U : Opens (Domain d)} {S : Set (DyadicCube d)}
    (hcover : (⋃ Q : S, Q.val.carrier) = U)
    (hlocal : LocallyFinite (fun Q : S => (Subtype.val : U → Domain d) ⁻¹' Q.val.star)) :
    (⋃ Q : S, halfOpenCarrier Q.val) = U := by
  apply Subset.antisymm
  · rw [← hcover]
    exact iUnion_mono fun Q => halfOpen_subset_carrier Q.val
  intro x hx
  obtain ⟨s, hs, hf⟩ := hlocal ⟨x, hx⟩
  obtain ⟨n, hn, hns⟩ := (mem_nhds_subtype (U : Set (Domain d)) ⟨x, hx⟩ s).mp hs
  have hstay : ∀ᶠ t in 𝓝[>] (0 : ℝ), shift x t ∈ n ∩ (U : Set (Domain d)) :=
    shift_tendsto x (inter_mem hn (U.isOpen.mem_nhds hx))
  have hround := hf.eventually_all.mpr fun Q _ => eventually_shift_carrier Q.val x
  obtain ⟨t, ht, hnear⟩ := (hstay.and hround).exists
  have htcover : shift x t ∈ ⋃ Q : S, Q.val.carrier := hcover ▸ ht.2
  obtain ⟨Q, hQ⟩ := mem_iUnion.mp htcover
  have hQnear : ((Subtype.val : U → Domain d) ⁻¹' Q.val.star ∩ s).Nonempty :=
    ⟨⟨shift x t, ht.2⟩, Q.val.carrier_subset_star hQ, hns ht.1⟩
  exact mem_iUnion.mpr ⟨Q, hnear Q hQnear hQ⟩

private theorem halfOpen_disjoint {d : ℕ} {S : Set (DyadicCube d)}
    (hdisj : S.Pairwise fun Q R => Disjoint (interior Q.carrier) (interior R.carrier)) :
    S.Pairwise fun Q R => Disjoint (halfOpenCarrier Q) (halfOpenCarrier R) := by
  intro Q hQ R hR hne
  apply Set.disjoint_left.mpr
  intro x hxQ hxR
  obtain ⟨t, htQ, htR⟩ := ((shift_mem_interior Q hxQ).and (shift_mem_interior R hxR)).exists
  exact Set.disjoint_left.mp (hdisj hQ hR hne) htQ htR

open ExpandedFA.PartIV.HardyWhitney
  (maximalCubes maximalCubes_geometry maximalCubes_nested complement_nonempty
    whitneyWeight whitneyWeight_nonneg whitneyWeight_tsupport whitneyWeight_sum
    whitneyWeight_lower coordinate_derivative_le_operator normalizedCutoff
    normalizedCutoff_derivative_bounds)

private def coordinateOpen {d : ℕ} (U : EligibleOpen d) :
    ExpandedFA.PartIV.HardyWhitney.EligibleOpen d := by
  let Ω : Opens (Domain d) :=
    ⟨(coordinates d).symm ⁻¹' (U.val : Set (Point d)),
      U.val.isOpen.preimage (coordinates d).symm.continuous⟩
  have hvol : volume (Ω : Set (Domain d)) = volume (U.val : Set (Point d)) :=
    (PiLp.volume_preserving_toLp (Fin d)).measure_preimage U.val.isOpen.measurableSet.nullMeasurableSet
  exact ⟨Ω, nonempty_of_measure_ne_zero (hvol.symm ▸ U.property.1.ne'),
    hvol.symm ▸ U.property.2⟩

private theorem coordinates_mem_open {d : ℕ} (U : EligibleOpen d) (x : Point d) :
    coordinates d x ∈ (coordinateOpen U).val ↔ x ∈ U.val := by
  change (coordinates d).symm (coordinates d x) ∈ U.val ↔ _
  rw [(coordinates d).symm_apply_apply]

private theorem star_inter_nonempty {d : ℕ} (R Q : DyadicCube d) :
    (star R ∩ star Q).Nonempty ↔ (R.star ∩ Q.star).Nonempty := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨coordinates d x, hx⟩
  · rintro ⟨y, hy⟩
    refine ⟨(coordinates d).symm y, ?_⟩
    change coordinates d ((coordinates d).symm y) ∈ R.star ∩ Q.star
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using hy

private noncomputable def distanceFactor (d : ℕ) : ℝ :=
  max 1 ‖(coordinates d).symm.toContinuousLinearMap‖

private theorem distanceFactor_pos (d : ℕ) : 0 < distanceFactor d :=
  zero_lt_one.trans_le (le_max_left _ _)

private theorem euclidean_distance_bounds {d : ℕ} (hd : 0 < d) (U : EligibleOpen d)
    (x : Point d) :
    Metric.infDist (coordinates d x) ((coordinateOpen U).val : Set (Domain d))ᶜ ≤
        Metric.infDist x (U.val : Set (Point d))ᶜ ∧
      Metric.infDist x (U.val : Set (Point d))ᶜ ≤
        distanceFactor d * Metric.infDist (coordinates d x)
          ((coordinateOpen U).val : Set (Domain d))ᶜ := by
  let Ω := coordinateOpen U
  have hΩ : ((Ω.val : Set (Domain d))ᶜ).Nonempty := complement_nonempty hd Ω.property.2
  have hU : ((U.val : Set (Point d))ᶜ).Nonempty := by
    obtain ⟨y, hy⟩ := hΩ
    exact ⟨(coordinates d).symm y, hy⟩
  constructor
  · apply (Metric.le_infDist hU).mpr
    intro y hy
    have hy' : coordinates d y ∈ ((Ω.val : Set (Domain d))ᶜ) :=
      fun hm => hy ((coordinates_mem_open U y).mp hm)
    have hxy : dist (coordinates d x) (coordinates d y) ≤ dist x y := by
      simpa only [PiLp.coe_continuousLinearEquiv, NNReal.coe_one, one_mul] using
        (PiLp.lipschitzWith_ofLp 2 (fun _ : Fin d => ℝ)).dist_le_mul x y
    exact (Metric.infDist_le_dist_of_mem hy').trans hxy
  · rw [mul_comm, ← div_le_iff₀ (distanceFactor_pos d)]
    apply (Metric.le_infDist hΩ).mpr
    intro y hy
    rw [div_le_iff₀ (distanceFactor_pos d), mul_comm]
    calc
      Metric.infDist x (U.val : Set (Point d))ᶜ ≤ dist x ((coordinates d).symm y) :=
        Metric.infDist_le_dist_of_mem (show (coordinates d).symm y ∈ (U.val : Set (Point d))ᶜ from hy)
      _ ≤ ‖(coordinates d).symm.toContinuousLinearMap‖ * dist (coordinates d x) y := by
        simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] using
          (coordinates d).symm.toContinuousLinearMap.dist_le_opNorm (coordinates d x) y
      _ ≤ distanceFactor d * dist (coordinates d x) y :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg

private noncomputable def partitionFor {d : ℕ} (hd : 0 < d) (U : EligibleOpen d) :
    Partition d where
  cubes := maximalCubes ((coordinateOpen U).val : Set (Domain d))
  weight Q := (whitneyWeight hd (coordinateOpen U) Q : Domain d → ℝ) ∘ coordinates d

set_option maxHeartbeats 600000 in
/-- The same Whitney construction on every eligible open set gives the
partition and the bounds for nested pairs in the Euclidean metric. -/
theorem exists_partition : Specs.FourierAN06.Hardy.Whitney.partitionType := by
  classical
  intro d hd
  obtain ⟨A, hApos, hA⟩ := normalizedCutoff_derivative_bounds d
  let C : ℝ := max 8 (distanceFactor d * 22)
  refine ⟨9, C, 1 / ((30 ^ d : ℕ) : ℝ), A, 30 ^ d, by norm_num,
    (by norm_num : (0 : ℝ) < 8).trans_le (le_max_left _ _),
    by positivity, hApos, by positivity, partitionFor hd, ?_, ?_⟩
  · intro U
    let Ω := coordinateOpen U
    let S := maximalCubes (Ω.val : Set (Domain d))
    have hG := maximalCubes_geometry hd Ω
    obtain ⟨hcover, hdisj, hins, hlocal, hover, _, hdist⟩ := hG
    refine
      { countable := inferInstance
        cover := ?_
        disjoint := ?_
        measurable := fun Q => AN06.Geometry.measurableSet_dyadicBox _
        volume_cube := ?_
        compact_inside := ?_
        locally_finite := ?_
        overlap := fun x => hover (coordinates d x)
        distance := ?_
        smooth := ?_
        support := ?_
        nonnegative := fun Q x => whitneyWeight_nonneg hd Ω Q (coordinates d x)
        unity := ?_
        positive_on_cube := ?_
        derivatives := ?_ }
    · have h := halfOpen_cover hcover hlocal
      ext x
      calc
        x ∈ (⋃ Q : S, halfOpenCube Q.val) ↔ coordinates d x ∈ ⋃ Q : S, halfOpenCarrier Q.val := by
          simp only [mem_iUnion]
          exact exists_congr fun Q => mem_halfOpenCube Q.val x
        _ ↔ coordinates d x ∈ (Ω.val : Set (Domain d)) := by rw [h]
        _ ↔ x ∈ (U.val : Set (Point d)) := coordinates_mem_open U x
    · have h := halfOpen_disjoint hdisj
      intro Q hQ R hR hne
      apply Set.disjoint_left.mpr
      intro x hxQ hxR
      exact Set.disjoint_left.mp (h hQ hR hne)
        ((mem_halfOpenCube Q x).mp hxQ) ((mem_halfOpenCube R x).mp hxR)
    · intro Q
      unfold halfOpenCube
      rw [AN06.Geometry.volume_dyadicBox]
      change (ENNReal.ofReal (1 * (2 : ℝ) ^ Q.val.level)) ^ d = _
      rw [one_mul, DyadicCube.side]
    · intro Q
      exact ⟨(coordinates d).toHomeomorph.isCompact_preimage.mpr (hins Q).1,
        fun x hx => (coordinates_mem_open U x).mp ((hins Q).2 hx)⟩
    · let f : U.val → Ω.val := fun x =>
        ⟨coordinates d x.1, (coordinates_mem_open U x.1).mpr x.2⟩
      have hf : Continuous f :=
        ((coordinates d).continuous.comp continuous_subtype_val).subtype_mk _
      change LocallyFinite (fun Q : S => f ⁻¹' ((Subtype.val : Ω.val → Domain d) ⁻¹' Q.val.star))
      exact hlocal.preimage_continuous hf
    · intro Q x hx
      have hQ := hdist Q.val Q.property (coordinates d x) hx
      have hdist' := euclidean_distance_bounds hd U x
      refine ⟨hQ.1.trans hdist'.1, hdist'.2.trans ?_⟩
      calc
        distanceFactor d * Metric.infDist (coordinates d x) (Ω.val : Set (Domain d))ᶜ ≤
            distanceFactor d * (22 * Q.val.side) :=
          mul_le_mul_of_nonneg_left hQ.2 (distanceFactor_pos d).le
        _ = (distanceFactor d * 22) * Q.val.side := by rw [mul_assoc]
        _ ≤ C * Q.val.side := mul_le_mul_of_nonneg_right (le_max_right _ _) Q.val.side_nonneg
    · intro Q
      exact (whitneyWeight hd Ω Q).contDiff.comp (coordinates d).contDiff
    · intro Q
      refine ⟨(whitneyWeight hd Ω Q).hasCompactSupport.comp_homeomorph
        (coordinates d).toHomeomorph, ?_⟩
      change tsupport ((whitneyWeight hd Ω Q : Domain d → ℝ) ∘ (coordinates d).toHomeomorph)
        ⊆ star Q.val
      rw [tsupport_comp_eq_preimage]
      exact preimage_mono (whitneyWeight_tsupport hd Ω Q)
    · intro x hx
      change HasSum (fun Q : S => whitneyWeight hd Ω Q (coordinates d x)) 1
      let f : S → ℝ := fun Q => whitneyWeight hd Ω Q (coordinates d x)
      have hfin : Function.HasFiniteSupport f := by
        apply (hover (coordinates d x)).1.subset
        intro Q hQ
        exact whitneyWeight_tsupport hd Ω Q (subset_tsupport _ hQ)
      have hsum : ∑ᶠ Q, f Q = 1 :=
        whitneyWeight_sum hd Ω _ ((coordinates_mem_open U x).mpr hx)
      have htsum : (∑' Q, f Q) = 1 := (tsum_eq_finsum hfin).trans hsum
      exact htsum ▸ (summable_of_hasFiniteSupport hfin).hasSum
    · intro Q x hx
      exact whitneyWeight_lower hd Ω Q (coordinates d x)
        (halfOpen_subset_carrier Q.val ((mem_halfOpenCube Q.val x).mp hx))
    · intro Q k a x
      let f : Domain d → ℝ := whitneyWeight hd Ω Q
      let L := (coordinates d).toContinuousLinearMap
      change ‖iteratedFDeriv ℝ k (f ∘ L) x (fun j => WithLp.toLp 2 (coordinateVector (a j)))‖ ≤ _
      rw [L.iteratedFDeriv_comp_right (whitneyWeight hd Ω Q).contDiff x (by simp)]
      exact (coordinate_derivative_le_operator f a (coordinates d x)).trans
        (hA Ω.val S (maximalCubes_geometry hd Ω) Q k (coordinates d x))
  · intro U V hVU
    have hs : ((coordinateOpen V).val : Set (Domain d)) ⊆ (coordinateOpen U).val :=
      fun _ hx => hVU hx
    obtain ⟨hside, hmeet⟩ := maximalCubes_nested hd (coordinateOpen U) (coordinateOpen V) hs
    refine ⟨?_, ?_⟩
    · intro R Q h
      exact (hside R Q ((star_inter_nonempty R.val Q.val).mp h)).1.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) Q.val.side_nonneg)
    · intro R
      let S := maximalCubes ((coordinateOpen U).val : Set (Domain d))
      change {Q : S | (star R.val ∩ star Q.val).Nonempty}.Finite ∧
        {Q : S | (star R.val ∩ star Q.val).Nonempty}.ncard ≤ 30 ^ d
      simp only [star_inter_nonempty]
      exact hmeet R

end FourierAN06.Hardy.Whitney
