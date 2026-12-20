import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Volume
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0109
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch04.Sard
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Integration.ClassicalIntegralIdentifications
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
noncomputable section

namespace Geo0702.Volume

open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.ModelData
  SmoothManifolds.TangentData SmoothManifolds.TangentBundleData
  SmoothManifolds.OrientationData SmoothManifolds.LocalIntegrationData
  SmoothManifolds.GlobalIntegrationData SmoothManifolds.MetricVolumeData
  SmoothManifolds.ExteriorData SmoothManifolds.FormPullbackData
open P202.MetricData MeasureTheory Set
open Specs.Geo0702.Core.Volume
open scoped Classical CompactlySupported ENNReal Topology

universe u
variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M}

abbrev density := @P202.VolumeData.density.{u}
abbrev integral := @P202.VolumeData.integral.{u}
abbrev measure := @measureValue.{u}

theorem density_coordinates : DensityCoordinates.{u} := Geo0701.C0109.density_coordinates
theorem volume_form_coordinates : VolumeFormCoordinates.{u} :=
  Geo0701.C0109.volume_form_coordinates
theorem chart_weight_formula : ChartWeightFormula.{u} :=
  P202.Geometry.RiemannianVolume.chart_weight_formula

theorem measure_regular : MeasureRegular.{u} := by
  intro n a M _ S g
  exact (P202.Geometry.RiemannianVolume.measure_representation_exists g).exists.choose_spec

theorem measure_unique : MeasureUnique.{u} := by
  intro n a M _ S g
  letI : MeasurableSpace M := borel M
  intro μ hreg hfin hint
  exact (P202.Geometry.RiemannianVolume.measure_representation_exists g).unique
    ⟨hreg, hfin, hint⟩ (measure_regular g)

theorem measure_chart : MeasureChart.{u} := by
  intro n a M _ S g
  letI : MeasurableSpace M := borel M
  obtain ⟨μ, hreg, hfin, hint, hchart⟩ :=
    P202.Geometry.RiemannianVolume.measure_chart_exists g
  rwa [measure_unique g μ hreg hfin hint] at hchart

open private chartEmbedding chartEmbedding_measurableEmbedding chartWeight chartWeight_continuous
  measure_chart_local from MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.RiemannianVolume

private theorem comap_null_iff_image_null {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {e : X → Y} (he : MeasurableEmbedding e) (μ : Measure Y) (A : Set X) :
    μ.comap e A = 0 ↔ μ (e '' A) = 0 := by
  have hi : ∀ s : Set X, MeasurableSet s → NullMeasurableSet (e '' s) μ :=
    fun s hs => (he.measurableSet_image.mpr hs).nullMeasurableSet
  refine ⟨Measure.measure_image_eq_zero_of_comap_eq_zero e μ he.injective hi, ?_⟩
  intro h
  let B := toMeasurable μ (e '' A)
  have hB : MeasurableSet B := measurableSet_toMeasurable _ _
  have hsub : A ⊆ e ⁻¹' B := fun p hp => subset_toMeasurable _ _ (mem_image_of_mem _ hp)
  apply measure_mono_null hsub
  rw [Measure.comap_preimage e μ he.injective he.measurable hi hB]
  exact measure_mono_null inter_subset_left ((measure_toMeasurable _).trans h)

theorem measure_chart_null : MeasureChartNull.{u} := by
  intro n a M _ S g
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  intro c hc A hA
  let K := (tangentStructure S).fiberCoordinates
  let B : Set c.source := Subtype.val ⁻¹' A
  have hB : (Subtype.val : c.source → M) '' B = A := by
    exact (Set.image_preimage_eq_inter_range).trans
      (by rw [Subtype.range_coe, inter_eq_left.mpr hA])
  have hEB : chartEmbedding c '' B = (fun p => (c p).val) '' A := by
    rw [← hB, image_image]
    rfl
  letI : (measure g).Regular := (measure_regular g).1
  let ν : Measure c.source := volume.comap (chartEmbedding c)
  let w : c.source → ℝ≥0∞ := fun p => ENNReal.ofReal (chartWeight g K c hc p)
  have hw : Measurable w := (chartWeight_continuous g K c hc).measurable.ennreal_ofReal
  have hw0 : ∀ᵐ p ∂ν, w p ≠ 0 := Filter.Eventually.of_forall fun p =>
    ne_of_gt (ENNReal.ofReal_pos.mpr (by
      rw [chartWeight, (P202.Geometry.RiemannianVolume.density_coordinates g K c hc p).1]
      exact (P202.Geometry.RiemannianVolume.density_coordinates g K c hc p).2))
  have hlocal : (measure g).comap (Subtype.val : c.source → M) = ν.withDensity w :=
    measure_chart_local g (measure g) (measure_regular g).2.2 K c hc
  have hSource := comap_null_iff_image_null
    (MeasurableEmbedding.subtype_coe c.open_source.measurableSet) (measure g) B
  rw [hB, hlocal] at hSource
  have hTarget := comap_null_iff_image_null (chartEmbedding_measurableEmbedding c) volume B
  rw [hEB] at hTarget
  have hnull : ν.withDensity w B = 0 ↔ ν B = 0 :=
    ⟨fun h => (withDensity_absolutelyContinuous' hw.aemeasurable hw0) h,
      fun h => (withDensity_absolutelyContinuous ν w) h⟩
  exact hSource.symm.trans (hnull.trans hTarget)

theorem measure_open_pos : MeasureOpenPos.{u} := by
  intro n a M _ S g
  letI : MeasurableSpace M := borel M
  intro U hU hne
  obtain ⟨p, hp⟩ := hne
  obtain ⟨c, hc, hpc⟩ := S.smoothStructure.property.1.1 p
  let W := c.target ∩ c.symm ⁻¹' U
  have hW : IsOpen W := c.symm.isOpen_inter_preimage hU
  have hneW : W.Nonempty := ⟨c p, c.map_source hpc, by
    change c.symm (c p) ∈ U
    rwa [c.left_inv hpc]⟩
  have hpos := SmoothManifolds.Sard.model_open_volume_pos hW hneW
  by_contra! h
  have hz : measure g (U ∩ c.source) = 0 :=
    measure_mono_null inter_subset_left (nonpos_iff_eq_zero.mp h)
  have hchart := (measure_chart_null g c hc _ inter_subset_right).mp hz
  have hsub : Subtype.val '' W ⊆ (fun p => (c p).val) '' (U ∩ c.source) := by
    rintro _ ⟨z, ⟨hz, hzU⟩, rfl⟩
    exact ⟨c.symm z, ⟨hzU, c.map_target hz⟩, congrArg Subtype.val (c.right_inv hz)⟩
  exact (ne_of_gt hpos) (measure_mono_null hsub hchart)

theorem measure_null : MeasureNull.{u} := by
  intro n a M _ S g
  letI : MeasurableSpace M := borel M
  letI : SecondCountableTopology M := S.topologicalManifold.secondCountable
  intro A
  change measure g A = 0 ↔
    ∀ c ∈ S.smoothStructure.val, volume ((fun p => (c p).val) '' (A ∩ c.source)) = 0
  refine ⟨fun h c hc => (measure_chart_null g c hc _ inter_subset_right).mp
    (measure_mono_null inter_subset_left h), ?_⟩
  intro h
  let C := ↥S.smoothStructure.val
  let U (c : C) : Set M := c.val.source
  have hcover : (Set.univ : Set M) ⊆ ⋃ c, U c := by
    intro p _
    obtain ⟨c, hc, hp⟩ := S.smoothStructure.property.1.1 p
    exact mem_iUnion.mpr ⟨⟨c, hc⟩, hp⟩
  obtain ⟨t, ht, hsub⟩ :=
    isLindelof_univ.elim_countable_subcover U (fun c => c.val.open_source) hcover
  letI : Countable t := ht.to_subtype
  have hzero (c : t) : measure g (A ∩ U c.val) = 0 :=
    (measure_chart_null g c.val.val c.val.property _ inter_subset_right).mpr
      (h c.val.val c.val.property)
  apply measure_mono_null (t := ⋃ c : t, A ∩ U c.val) _ (measure_iUnion_null hzero)
  intro p hp
  obtain ⟨c, hct, hpc⟩ := mem_iUnion₂.mp (hsub (mem_univ p))
  exact mem_iUnion.mpr ⟨⟨c, hct⟩, hp, hpc⟩

theorem eq_zero_of_integral_eq_zero : EqZeroOfIntegralEqZero.{u} := by
  intro n a M _ S g
  letI : MeasurableSpace M := borel M
  intro f hf hn hi hz p
  by_contra h
  have ho : IsOpen (Function.support f) := isOpen_ne_fun hf continuous_const
  have hp := measure_open_pos g _ ho ⟨p, h⟩
  exact (ne_of_gt ((integral_pos_iff_support_of_nonneg hn hi).mpr hp)) hz

theorem measure_zero_dimension : MeasureZeroDimension.{u} := by
  intro a M _ S g
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  letI : SecondCountableTopology M := S.topologicalManifold.secondCountable
  letI : DiscreteTopology M := SmoothManifolds.LocalIntegrationResults.zero_manifold_discrete S
  letI : Countable M := countable_of_Lindelof_of_discrete
  letI : (measure g).Regular := (measure_regular g).1
  apply Measure.ext_of_singleton
  intro p
  obtain ⟨c, hc, hp⟩ := S.smoothStructure.property.1.1 p
  let K := (tangentStructure S).fiberCoordinates
  let q : c.source := ⟨p, hp⟩
  have hlocal : (measure g).comap (Subtype.val : c.source → M) =
      (volume.comap (chartEmbedding c)).withDensity
        (fun r => ENNReal.ofReal (chartWeight g K c hc r)) :=
    measure_chart_local g (measure g) (measure_regular g).2.2 K c hc
  have hw : (fun r : c.source => ENNReal.ofReal (chartWeight g K c hc r)) = 1 := by
    funext r
    rw [chartWeight, (P202.Geometry.RiemannianVolume.density_coordinates g K c hc r).1]
    simp [Matrix.det_isEmpty]
  rw [hw, withDensity_one, SmoothManifolds.Sard.coordinate_volume_zero_eq_count] at hlocal
  have hs : ∀ {X Y : Type u} [MeasurableSpace X] [MeasurableSingletonClass X]
      [MeasurableSpace Y] {e : X → Y}, MeasurableEmbedding e →
      ∀ (ν : Measure Y) (x : X), ν.comap e {x} = ν {e x} := by
    intro X Y _ _ _ e he ν x
    rw [Measure.comap_apply e he.injective (fun s hs => he.measurableSet_image.mpr hs)
      ν (measurableSet_singleton x), image_singleton]
  rw [← hs (MeasurableEmbedding.subtype_coe c.open_source.measurableSet) (measure g) q,
    hlocal, ← SmoothManifolds.Sard.coordinate_volume_zero_eq_count]
  rw [Measure.comap_apply _ (chartEmbedding_measurableEmbedding c).injective
    (fun s h => (chartEmbedding_measurableEmbedding c).measurableSet_image.mpr h)
    volume (measurableSet_singleton q), image_singleton,
    SmoothManifolds.Sard.coordinate_volume_zero_eq_count]
  simp

open P202.VolumeData (volumeForm libraryMetric topFormBundle cotangentBundle chartIntegrand)

private theorem volumeForm_ne_zero (g : RiemannianMetric S) (o : Orientation S) (p : M) :
    (volumeForm g o).field p ≠ 0 := by
  obtain ⟨c, hc, hp⟩ := S.smoothStructure.property.1.1 p
  obtain ⟨s, hs, _⟩ := SmoothManifolds.LocalIntegrationResults.orientation_signs S o
  let K := (tangentStructure S).fiberCoordinates
  have hc' := SmoothManifolds.ClassicalIntegralResults.volume_topCoefficient (cotangentBundle S)
    (topFormBundle S) (libraryMetric g) o (volumeForm g o)
    (P202.Geometry.RiemannianVolume.volumeForm_normalization g o) s hs K c hc ⟨p, hp⟩
  have hpos := SmoothManifolds.MetricVolumeResults.metricMatrix_det_pos (libraryMetric g) K c hc ⟨p, hp⟩
  intro h
  rw [SmoothManifolds.ClassicalIntegralResults.topCoefficient_pairing, h] at hc'
  have hz : SmoothManifolds.OrientationData.pairing p 0 (SmoothManifolds.OrientationData.coordinateVector K c hc ⟨p, hp⟩) =
      0 := by simp [SmoothManifolds.OrientationData.pairing]
  rw [hz] at hc'
  exact (mul_ne_zero (SmoothManifolds.OrientationResults.signValue_ne_zero _) (Real.sqrt_pos.mpr hpos).ne')
    hc'.symm

private theorem coefficient_exists (g : RiemannianMetric S) (o : Orientation S)
    (ω : CompactTopForm S) (p : M) :
    ∃ r : ℝ, ω.field p = r • (volumeForm g o).field p := by
  obtain ⟨c, hc, hp⟩ := S.smoothStructure.property.1.1 p
  let K := (tangentStructure S).fiberCoordinates
  let L (α : Field S n) := topCoefficient K c hc p hp α
  have expand (α : Field S n) : α p = L α • coordinateTopForm K c hc ⟨p, hp⟩ := by
    rw [show L α = _ from SmoothManifolds.ClassicalIntegralResults.topCoefficient_pairing K c hc ⟨p, hp⟩ α]
    exact SmoothManifolds.MetricVolumeResults.topForm_expansion K c hc ⟨p, hp⟩ (α p)
  have hv : L (volumeForm g o).field ≠ 0 := by
    intro hz
    exact volumeForm_ne_zero g o p ((expand (volumeForm g o).field).trans (by simp [hz]))
  refine ⟨L ω.field / L (volumeForm g o).field, ?_⟩
  rw [expand ω.field, expand (volumeForm g o).field, smul_smul, div_mul_cancel₀ _ hv]

private def coefficient (g : RiemannianMetric S) (o : Orientation S) (ω : CompactTopForm S)
    (p : M) : ℝ := (coefficient_exists g o ω p).choose

private theorem coefficient_spec (g : RiemannianMetric S) (o : Orientation S)
    (ω : CompactTopForm S) (p : M) :
    ω.field p = coefficient g o ω p • (volumeForm g o).field p :=
  (coefficient_exists g o ω p).choose_spec

private theorem coefficient_support (g : RiemannianMetric S) (o : Orientation S)
    (ω : CompactTopForm S) : tsupport (coefficient g o ω) = sectionSupport ω.field := by
  apply congrArg closure
  ext p
  change (coefficient g o ω p ≠ 0) ↔ ω.field p ≠ 0
  rw [coefficient_spec]
  exact ⟨fun h => smul_ne_zero h (volumeForm_ne_zero g o p), fun h hz => h (by simp [hz])⟩

private theorem coefficient_continuous (g : RiemannianMetric S) (o : Orientation S)
    (ω : CompactTopForm S) : Continuous (coefficient g o ω) := by
  have hmetric := P202.Geometry.RiemannianVolume.volumeForm_normalization g o
  have hcont := SmoothManifolds.ClassicalIntegralResults.metric_volume_continuous (cotangentBundle S)
    (topFormBundle S) (libraryMetric g) o (volumeForm g o) hmetric
  obtain ⟨s, hs, _⟩ := SmoothManifolds.LocalIntegrationResults.orientation_signs S o
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨c, hc, hp⟩ := S.smoothStructure.property.1.1 p
  let K := (tangentStructure S).fiberCoordinates
  let L (α : Field S n) (q : c.source) := topCoefficient K c hc q.val q.property α
  have hnv (q : c.source) : L (volumeForm g o).field q ≠ 0 := by
    change topCoefficient K c hc q.val q.property (volumeForm g o).field ≠ 0
    rw [SmoothManifolds.ClassicalIntegralResults.volume_topCoefficient _ _ _ _ _ hmetric s hs]
    exact mul_ne_zero (SmoothManifolds.OrientationResults.signValue_ne_zero _)
      (Real.sqrt_pos.mpr (SmoothManifolds.MetricVolumeResults.metricMatrix_det_pos (libraryMetric g) K c hc q)).ne'
  have hrel (q : c.source) :
      coefficient g o ω q.val = L ω.field q / L (volumeForm g o).field q := by
    apply (eq_div_iff (hnv q)).mpr
    have hw : ω.field = fun y => coefficient g o ω y • (volumeForm g o).field y :=
      funext (coefficient_spec g o ω)
    change _ = topCoefficient K c hc q.val q.property ω.field
    rw [hw, SmoothManifolds.GlobalIntegrationResults.topCoefficient_weight]
  have hchart : Continuous (fun q : c.source => coefficient g o ω q.val) :=
    ((ω.continuous K c hc).div (hcont K c hc) hnv).congr (fun q => (hrel q).symm)
  apply ContinuousWithinAt.continuousAt _ (c.open_source.mem_nhds hp)
  exact (continuousOn_iff_continuous_domRestrict.mpr hchart) p hp

private def compactCoefficient (g : RiemannianMetric S) (o : Orientation S)
    (ω : CompactTopForm S) : C_c(M, ℝ) :=
  ⟨⟨coefficient g o ω, coefficient_continuous g o ω⟩, by
    change IsCompact (tsupport (coefficient g o ω))
    rw [coefficient_support]
    exact ω.compact_support⟩

private theorem coefficientIntegral_spec (g : RiemannianMetric S) (o : Orientation S) :
    IsIntegral o (fun ω => integral g (compactCoefficient g o ω)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro α β γ h
    have he : compactCoefficient g o γ = compactCoefficient g o α + compactCoefficient g o β := by
      ext p
      change coefficient g o γ p = coefficient g o α p + coefficient g o β p
      apply smul_left_injective ℝ (volumeForm_ne_zero g o p)
      dsimp only
      rw [add_smul, ← coefficient_spec, ← coefficient_spec, ← coefficient_spec, h]
      rfl
    dsimp only
    rw [he]
    exact P202.Geometry.RiemannianVolume.integral_add g _ _
  · intro r α β h
    have he : compactCoefficient g o β = r • compactCoefficient g o α := by
      ext p
      change coefficient g o β p = r * coefficient g o α p
      apply smul_left_injective ℝ (volumeForm_ne_zero g o p)
      dsimp only
      rw [mul_smul, ← coefficient_spec, ← coefficient_spec, h]
      rfl
    dsimp only
    rw [he]
    exact P202.Geometry.RiemannianVolume.integral_smul g r _
  · intro s hs K c hc ω hω
    have hsupport : tsupport (compactCoefficient g o ω) ⊆ c.source := by
      change tsupport (coefficient g o ω) ⊆ c.source
      rwa [coefficient_support]
    dsimp only
    refine (P202.Geometry.RiemannianVolume.integral_chart_sqrt g _ K c hc hsupport).trans ?_
    have hw : ω.field = fun y => coefficient g o ω y • (volumeForm g o).field y :=
      funext (coefficient_spec g o ω)
    unfold coordinateIntegral
    congr 1
    conv_rhs => rw [hw]
    have he := SmoothManifolds.ClassicalIntegralResults.scalar_volume_coefficient S (cotangentBundle S)
      (topFormBundle S) (libraryMetric g) o (volumeForm g o)
      (P202.Geometry.RiemannianVolume.volumeForm_normalization g o) s hs K c hc (coefficient g o ω)
    exact he.symm

theorem oriented_integral : OrientedIntegral.{u} := by
  intro n a M _ S g o ω
  letI : MeasurableSpace M := borel M
  let f := compactCoefficient g o ω
  have he := Geo06.OrientedIntegration.integral_unique S o
    (Specs.Geo06.OrientedIntegration.integralValue o)
    (fun η => integral g (compactCoefficient g o η))
    (Geo06.OrientedIntegration.integral_spec o) (coefficientIntegral_spec g o)
  have hi : Specs.Geo06.OrientedIntegration.integralValue o ω = integral g f :=
    congrFun he ω
  exact ⟨f, coefficient_spec g o ω, hi, hi.trans ((measure_regular g).2.2 f).symm⟩

theorem smooth_oriented_integral : SmoothOrientedIntegral.{u} := by
  intro n a M _ S g o ω hω
  let C := Specs.Geo0702.Euler.ExteriorCalculus.cotangentValue S
  let D := Specs.Geo0702.Euler.ExteriorCalculus.formBundleValue S n
  let K := (Specs.Geo0702.Euler.ExteriorCalculus.canonicalCalculusValue S).val
  let η : CompactTopForm S := ⟨ω.val,
    (Geo06.OrientedIntegration.continuous_top_form_iff C ω.val).mpr
      (SmoothManifolds.ExteriorDerivativeResults.regular_continuous C n ⊤ ω.val
        (SmoothManifolds.ExteriorDerivativeResults.smooth_regular C n D
          ω.val ⊤ ((K.mem_forms _ _).mp ω.property))), hω⟩
  exact oriented_integral g o η

end Geo0702.Volume
