import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.DensityDefs
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.DensityMeasure
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Metrizable.Urysohn
import Batteries.Tactic.OpenPrivate

open Set Filter MeasureTheory Module
open scoped Manifold ContDiff ENNReal Topology

set_option linter.unusedSectionVars false

namespace GeoEleven

noncomputable abbrev chartIntegral := @Specs.GeoEleven.DensityMeasure.chartIntegral
abbrev IsDensityMeasure := @Specs.GeoEleven.DensityMeasure.IsDensityMeasure

open private coordinateAbsDet_same from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.DensityDefs

section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]

local notation "𝕀" => 𝓘(ℝ, E)
local notation "φ" => extChartAt 𝕀

private noncomputable def chartInv (p : M) : E → M := by
  classical
  exact ((φ p).target).piecewise (φ p).symm (fun _ => p)

private theorem chartInv_eq {p : M} {y : E} (hy : y ∈ (φ p).target) :
    chartInv p y = (φ p).symm y := by
  classical
  exact piecewise_eq_of_mem _ _ _ hy

private theorem measurable_chartInv (p : M) : Measurable (chartInv (E := E) p) := by
  classical
  exact (continuousOn_extChartAt_symm (I := 𝕀) p).measurable_piecewise continuous_const.continuousOn
    (isOpen_extChartAt_target p).measurableSet

private theorem extChart_image_eq {p : M} {s : Set M} (hs : s ⊆ (φ p).source) :
    (φ p) '' s = chartInv p ⁻¹' s ∩ (φ p).target := by
  rw [(φ p).image_eq_target_inter_inv_preimage hs, inter_comm]
  ext y
  change ((φ p).symm y ∈ s ∧ y ∈ (φ p).target) ↔
    (chartInv p y ∈ s ∧ y ∈ (φ p).target)
  by_cases hy : y ∈ (φ p).target
  · rw [chartInv_eq hy]
  · simp only [hy, and_false]

private theorem measurable_extChart_image {p : M} {s : Set M}
    (hm : MeasurableSet s) (hs : s ⊆ (φ p).source) :
    MeasurableSet ((φ p) '' s) := by
  rw [extChart_image_eq hs]
  exact ((measurable_chartInv p) hm).inter (isOpen_extChartAt_target p).measurableSet

private theorem chartTransition_mdifferentiable {p q x : M}
    (hp : x ∈ (φ p).source) (hq : x ∈ (φ q).source) :
    MDifferentiableAt 𝕀 𝕀 ((φ q) ∘ (φ p).symm) ((φ p) x) := by
  have h₁ := (mdifferentiableOn_extChartAt_symm (I := 𝕀) (x := p)
    ((φ p) x) ((φ p).map_source hp)).mdifferentiableAt
      ((isOpen_extChartAt_target p).mem_nhds ((φ p).map_source hp))
  have h₂ := mdifferentiableAt_extChartAt (I := 𝕀) (x := q) (y := x) (by simpa using hq)
  exact h₂.comp_of_eq _ h₁ ((φ p).left_inv hp)

private theorem chartTransition_apply_frame {p q x : M}
    (hp : x ∈ (φ p).source) (hq : x ∈ (φ q).source)
    {ι : Type} (b : Basis ι ℝ E) (i : ι) :
    fderiv ℝ ((φ q) ∘ (φ p).symm) ((φ p) x) (b i) =
      mvfderiv 𝕀 (φ q) x (DensityField.chartFrame 𝕀 b hp i) := by
  have heq : (((φ q) ∘ (φ p).symm) ∘ (φ p)) =ᶠ[𝓝 x] (φ q) :=
    Filter.eventuallyEq_of_mem ((isOpen_extChartAt_source p).mem_nhds hp)
      (fun y hy => congrArg (φ q) ((φ p).left_inv hy))
  have hm := mvfderiv_comp_apply x (chartTransition_mdifferentiable hp hq)
    (mdifferentiableAt_extChartAt (I := 𝕀) (x := p) (y := x) (by simpa using hp)) (DensityField.chartFrame 𝕀 b hp i)
  have heq' : mvfderiv 𝕀 (((φ q) ∘ (φ p).symm) ∘ (φ p)) x =
      mvfderiv 𝕀 (φ q) x := by
    unfold mvfderiv
    rw [heq.mfderiv_eq]
    rfl
  have hframe : (mfderiv 𝕀 𝕀 (φ p) x) (DensityField.chartFrame 𝕀 b hp i) =
      (tangentSpaceCastModel 𝕀 ((φ p) x)).symm (b i) :=
    DensityField.mvfderiv_chartFrame b hp i
  rw [heq', mvfderiv_eq_fderiv, hframe] at hm
  exact hm.symm

private theorem chartCoefficient_transition (d : DensityField (M := M) 𝕀)
    {p q x : M} (hp : x ∈ (φ p).source) (hq : x ∈ (φ q).source)
    {ι : Type} [Fintype ι] (b : Basis ι ℝ E) :
    DensityField.chartCoefficient 𝕀 d b p x =
      |(fderiv ℝ ((φ q) ∘ (φ p).symm) ((φ p) x)).det| *
        DensityField.chartCoefficient 𝕀 d b q x := by
  classical
  rw [DensityField.chartCoefficient_of_mem d b hp,
    DensityField.chartCoefficient_of_mem d b hq,
    (d x).property.change (DensityField.chartFrame 𝕀 b hq) (DensityField.chartFrame 𝕀 b hp),
    coordinateAbsDet_same]
  congr 2
  change _ = LinearMap.det (fderiv ℝ ((φ q) ∘ (φ p).symm) ((φ p) x)).toLinearMap
  rw [← LinearMap.det_toMatrix b]
  congr 1
  ext i j
  rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
  have hlin :
      (DensityField.chartFrame 𝕀 b hq).repr =
        b.repr.comp (mvfderiv 𝕀 (φ q) x).toLinearMap := by
    apply (DensityField.chartFrame 𝕀 b hq).ext
    intro k
    change (DensityField.chartFrame 𝕀 b hq).repr (DensityField.chartFrame 𝕀 b hq k) =
      b.repr (mvfderiv 𝕀 (φ q) x (DensityField.chartFrame 𝕀 b hq k))
    rw [DensityField.mvfderiv_chartFrame, Basis.repr_self, Basis.repr_self]
  change _ = b.repr (fderiv ℝ ((φ q) ∘ (φ p).symm) ((φ p) x) (b j)) i
  rw [chartTransition_apply_frame hp hq b j]
  exact congrArg (fun L : TangentSpace 𝕀 x →ₗ[ℝ] ι →₀ ℝ =>
    L (DensityField.chartFrame 𝕀 b hp j) i) hlin

theorem chartIntegral_overlap :
    Specs.GeoEleven.DensityMeasure.chartIntegral_overlapStatement (E := E) (M := M) := by
  intro d p q s hs hp hq
  let T : E → E := (φ q) ∘ (φ p).symm
  have himage : T '' ((φ p) '' s) = (φ q) '' s := by
    rw [image_image]
    exact (Set.EqOn.image_eq fun x hx => congrArg (φ q) ((φ p).left_inv (hp hx)))
  have hinj : InjOn T ((φ p) '' s) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    change (φ q) ((φ p).symm ((φ p) x)) = (φ q) ((φ p).symm ((φ p) y)) at hxy
    rw [(φ p).left_inv (hp hx), (φ p).left_inv (hp hy)] at hxy
    exact congrArg (φ p) ((φ q).injOn (hq hx) (hq hy) hxy)
  have hderiv : ∀ y ∈ (φ p) '' s, HasFDerivWithinAt T (fderiv ℝ T y) ((φ p) '' s) y := by
    rintro _ ⟨x, hx, rfl⟩
    exact ((mdifferentiableAt_iff_differentiableAt.mp
      (chartTransition_mdifferentiable (hp hx) (hq hx))).hasFDerivAt).hasFDerivWithinAt
  unfold Specs.GeoEleven.DensityMeasure.chartIntegral
  rw [← himage, lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (Module.finBasis ℝ E).addHaar (measurable_extChart_image hs hp) hderiv hinj]
  refine setLIntegral_congr_fun (measurable_extChart_image hs hp) ?_
  rintro _ ⟨x, hx, rfl⟩
  change ENNReal.ofReal (DensityField.chartCoefficient 𝕀 d _ p ((φ p).symm ((φ p) x))) =
    ENNReal.ofReal |(fderiv ℝ T ((φ p) x)).det| *
       ENNReal.ofReal (DensityField.chartCoefficient 𝕀 d _ q ((φ q).symm ((φ q) ((φ p).symm ((φ p) x)))))
  rw [(φ p).left_inv (hp hx), (φ q).left_inv (hq hx),
    chartCoefficient_transition d (hp hx) (hq hx), ENNReal.ofReal_mul (abs_nonneg _)]

private noncomputable def chartMeasure {ι : Type} [Fintype ι] (b : Basis ι ℝ E)
    (d : DensityField (M := M) 𝕀) (p : M) : Measure M :=
  ((b.addHaar.withDensity (fun y =>
    ENNReal.ofReal (DensityField.chartCoefficient 𝕀 d b p ((φ p).symm y)))).restrict
      (φ p).target).map (chartInv p)

private theorem chartMeasure_apply {ι : Type} [Fintype ι] (b : Basis ι ℝ E)
    (d : DensityField (M := M) 𝕀) {p : M} {s : Set M}
    (hm : MeasurableSet s) (hs : s ⊆ (φ p).source) :
    chartMeasure b d p s = chartIntegral b d p s := by
  rw [chartMeasure, Measure.map_apply (measurable_chartInv p) hm,
    Measure.restrict_apply ((measurable_chartInv p) hm), ← extChart_image_eq hs,
    withDensity_apply _ (measurable_extChart_image hm hs)]
  rfl

private theorem chartSources_cover : ⋃ p : M, (φ p).source = univ :=
  eq_univ_of_forall fun x => mem_iUnion.mpr ⟨x, mem_extChartAt_source x⟩

theorem existsUnique_densityMeasure :
    Specs.GeoEleven.DensityMeasure.existsUnique_densityMeasureStatement (E := E) (M := M) := by
  intro d _ _
  classical
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨0, fun p => isEmptyElim p, fun μ _ => Subsingleton.elim μ 0⟩
  obtain ⟨p, hp⟩ := isLindelof_univ.indexed_countable_subcover
    (fun p : M => (φ p).source) isOpen_extChartAt_source (chartSources_cover.symm.subset)
  let U (i : ℕ) := (φ (p i)).source
  let V := disjointed U
  let b := Module.finBasis ℝ E
  have hVU (i : ℕ) : V i ⊆ U i := disjointed_subset U i
  have hVm : ∀ i, MeasurableSet (V i) :=
    MeasurableSet.disjointed fun i => (isOpen_extChartAt_source (p i)).measurableSet
  have hV : ⋃ i, V i = univ := by
    rw [show (⋃ i, V i) = ⋃ i, U i from iUnion_disjointed (f := U)]
    exact univ_subset_iff.mp hp
  let μ := Measure.sum fun i => (chartMeasure b d (p i)).restrict (V i)
  have hμ : IsDensityMeasure d μ := by
    intro q s hs hq
    change μ s = chartIntegral b d q s
    dsimp only [μ]
    rw [Measure.sum_apply _ hs, ← chartMeasure_apply b d hs hq]
    rw [← Measure.restrict_univ (μ := chartMeasure b d q)]
    rw [← hV, Measure.restrict_iUnion (disjoint_disjointed U) hVm, Measure.sum_apply _ hs]
    congr 1
    funext i
    rw [Measure.restrict_apply hs, Measure.restrict_apply hs,
      chartMeasure_apply b d (hs.inter (hVm i)) (inter_subset_right.trans (hVU i)),
      chartMeasure_apply b d (hs.inter (hVm i)) (inter_subset_left.trans hq)]
    exact chartIntegral_overlap d (p i) q (s ∩ V i) (hs.inter (hVm i))
      (inter_subset_right.trans (hVU i)) (inter_subset_left.trans hq)
  refine ⟨μ, hμ, fun ν hν => ?_⟩
  apply Measure.ext_of_iUnion_eq_univ (s := V) hV
  intro i
  ext s hs
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs,
    hν (p i) _ (hs.inter (hVm i)) (inter_subset_right.trans (hVU i)),
    hμ (p i) _ (hs.inter (hVm i)) (inter_subset_right.trans (hVU i))]

theorem densityMeasure_smul :
    Specs.GeoEleven.DensityMeasure.densityMeasure_smulStatement (E := E) (M := M) := by
  intro d u μ a ha hμ hu p s hs hp
  rw [Measure.smul_apply, smul_eq_mul, hμ p s hs hp]
  change ENNReal.ofReal a * chartIntegral (Module.finBasis ℝ E) d p s =
    chartIntegral (Module.finBasis ℝ E) u p s
  simp only [chartIntegral, Specs.GeoEleven.DensityMeasure.chartIntegral]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun (measurable_extChart_image hs hp) ?_
  rintro _ ⟨x, hx, rfl⟩
  dsimp only
  rw [(φ p).left_inv (hp hx), ← ENNReal.ofReal_mul ha.le,
]
  change ENNReal.ofReal (a * DensityField.chartCoefficient 𝕀 d _ p x) =
    ENNReal.ofReal (DensityField.chartCoefficient 𝕀 u _ p x)
  rw [DensityField.chartCoefficient_of_mem d _ (hp hx), DensityField.chartCoefficient_of_mem u _ (hp hx), hu]

private theorem chartCoefficient_continuousOn (d : DensityField (M := M) 𝕀)
    (hd : DensityField.IsSmooth 𝕀 d) (p : M) :
    ContinuousOn (fun y => DensityField.chartCoefficient 𝕀 d (Module.finBasis ℝ E) p
      ((φ p).symm y)) (φ p).target := by
  exact (hd p).continuousOn.comp (continuousOn_extChartAt_symm (I := 𝕀) p) (fun _ hy => (φ p).map_target hy)

theorem densityMeasure_regular :
    Specs.GeoEleven.DensityMeasure.densityMeasure_regularStatement (E := E) (M := M) := by
  intro d μ hd hpos hμ
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (H := E) (M := M)
  let b := Module.finBasis ℝ E
  have : IsLocallyFiniteMeasure μ := by
    constructor
    intro p
    obtain ⟨K, hK, hpK, hKp⟩ := exists_compact_subset (isOpen_extChartAt_source (I := 𝕀) p)
      (mem_extChartAt_source (I := 𝕀) p)
    refine ⟨K, mem_interior_iff_mem_nhds.mp hpK, ?_⟩
    rw [hμ p K hK.isClosed.measurableSet hKp]
    have himage := hK.image_of_continuousOn ((continuousOn_extChartAt (I := 𝕀) p).mono hKp)
    have ht : (φ p) '' K ⊆ (φ p).target := (image_mono hKp).trans (φ p).image_source_subset
    obtain ⟨C, hC⟩ := himage.bddAbove_image ((chartCoefficient_continuousOn d hd p).mono ht)
    change (∫⁻ y in (φ p) '' K, ENNReal.ofReal
      (DensityField.chartCoefficient 𝕀 d b p ((φ p).symm y)) ∂b.addHaar) < ⊤
    calc
      _ ≤ ∫⁻ _ in (φ p) '' K, ENNReal.ofReal C ∂b.addHaar := by
        apply setLIntegral_mono' himage.isClosed.measurableSet
        intro y hy
        exact ENNReal.ofReal_le_ofReal (hC (mem_image_of_mem _ hy))
      _ < _ := by
        rw [setLIntegral_const]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top himage.measure_lt_top
  refine ⟨inferInstance, inferInstance, fun s hs => hs.measure_lt_top, ?_⟩
  intro s hs hsne
  obtain ⟨p, hp⟩ := hsne
  let U := s ∩ (φ p).source
  have hUo : IsOpen U := hs.inter (isOpen_extChartAt_source p)
  have hUp : U ⊆ (φ p).source := inter_subset_right
  have hpU : p ∈ U := ⟨hp, mem_extChartAt_source p⟩
  apply lt_of_lt_of_le _ (measure_mono (inter_subset_left : U ⊆ s))
  rw [hμ p U hUo.measurableSet hUp]
  let V := (φ p) '' U
  have hVt : V ⊆ (φ p).target := (image_mono hUp).trans (φ p).image_source_subset
  have hVo : IsOpen V := by
    rw [show V = (φ p).target ∩ (φ p).symm ⁻¹' U from
      (φ p).image_eq_target_inter_inv_preimage hUp]
    exact (continuousOn_extChartAt_symm (I := 𝕀) p).isOpen_inter_preimage
      (isOpen_extChartAt_target p) hUo
  apply bot_lt_iff_ne_bot.mpr
  intro hz
  have hzero := (setLIntegral_eq_zero_iff' hVo.measurableSet
    ((ENNReal.continuous_ofReal.comp_continuousOn
      ((chartCoefficient_continuousOn d hd p).mono hVt)).aemeasurable hVo.measurableSet)).mp hz
  have hnull : b.addHaar V = 0 := by
    have hA : ∀ᵐ y ∂b.addHaar, y ∉ V := by
      filter_upwards [hzero] with y hy hyV
      obtain ⟨x, hx, rfl⟩ := hyV
      have he := hy (mem_image_of_mem _ hx)
      change ENNReal.ofReal (DensityField.chartCoefficient 𝕀 d b p ((φ p).symm ((φ p) x))) = 0 at he
      rw [(φ p).left_inv (hUp hx), DensityField.chartCoefficient_of_mem d b (hUp hx)] at he
      exact (ENNReal.ofReal_pos.mpr (hpos x (DensityField.chartFrame 𝕀 b (hUp hx)))).ne' he
    simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hA
  exact hVo.measure_ne_zero b.addHaar ⟨(φ p) p, mem_image_of_mem _ hpU⟩ hnull

private theorem chartIntegral_basis {ι κ : Type} [Fintype ι] [Fintype κ]
    (b : Basis ι ℝ E) (c : Basis κ ℝ E) (d : DensityField (M := M) 𝕀)
    {p : M} {s : Set M} (hs : MeasurableSet s) (hsp : s ⊆ (φ p).source) :
    chartIntegral b d p s = chartIntegral c d p s := by
  classical
  let e := Specs.GeoEleven.DensityDefs.frameEquiv c b
  let c' := c.reindex e
  have haar : b.addHaar = ENNReal.ofReal |b.det c'| • c'.addHaar := by
    have h := Measure.isAddLeftInvariant_eq_smul_of_innerRegular b.addHaar c'.addHaar
    have hc := congrArg (fun μ : Measure E => μ (parallelepiped c')) h
    change b.addHaar (parallelepiped c') =
      (b.addHaar.addHaarScalarFactor c'.addHaar • c'.addHaar) (parallelepiped c') at hc
    rw [Measure.coe_nnreal_smul_apply, c'.addHaar_self, mul_one, Measure.addHaar_parallelepiped] at hc
    rw [h, ← Measure.coe_nnreal_smul, ← hc]
  have hCoeff {x : M} (hx : x ∈ (φ p).source) :
      DensityField.chartCoefficient 𝕀 d c p x =
        |b.det c'| * DensityField.chartCoefficient 𝕀 d b p x := by
    let L := ((isInvertible_mfderiv_extChartAt hx).choose.trans
      (tangentSpaceCastModel 𝕀 ((φ p) x))).symm.toLinearEquiv
    rw [DensityField.chartCoefficient_of_mem d c hx, DensityField.chartCoefficient_of_mem d b hx]
    change (d x).val (c.map L) = _ * (d x).val (b.map L)
    have he : (c.map L).reindex e = c'.map L := by ext i; simp [c']
    rw [← (d x).property.reindex (c.map L) e, he, (d x).property.change (b.map L) (c'.map L),
      coordinateAbsDet_same]
    congr 2
    rw [Basis.det_apply, LinearMap.toMatrix_eq_basisToMatrix]
    congr 1
    ext i j
    simp [Basis.toMatrix_apply, Basis.map]
  simp only [chartIntegral, Specs.GeoEleven.DensityMeasure.chartIntegral]
  rw [haar, setLIntegral_smul_measure, smul_eq_mul, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp only [c', Basis.addHaar_reindex]
  refine setLIntegral_congr_fun (measurable_extChart_image hs hsp) ?_
  rintro _ ⟨x, hx, rfl⟩
  dsimp only
  change ENNReal.ofReal |b.det c'| * ENNReal.ofReal (DensityField.chartCoefficient 𝕀 d b p
      ((φ p).symm ((φ p) x))) =
    ENNReal.ofReal (DensityField.chartCoefficient 𝕀 d c p ((φ p).symm ((φ p) x)))
  rw [(φ p).left_inv (hsp hx), ← ENNReal.ofReal_mul (abs_nonneg _), hCoeff (hsp hx)]

private theorem chartMeasure_apply_inter {ι : Type} [Fintype ι] (b : Basis ι ℝ E)
    (d : DensityField (M := M) 𝕀) (p : M) {s : Set M} (hm : MeasurableSet s) :
    chartMeasure b d p s = chartIntegral b d p (s ∩ (φ p).source) := by
  rw [chartMeasure, Measure.map_apply (measurable_chartInv p) hm,
    Measure.restrict_apply ((measurable_chartInv p) hm)]
  have h : chartInv p ⁻¹' s ∩ (φ p).target = (φ p) '' (s ∩ (φ p).source) := by
    rw [extChart_image_eq inter_subset_right]
    ext y
    exact ⟨fun hy => ⟨⟨hy.1, chartInv_eq hy.2 ▸ (φ p).map_target hy.2⟩, hy.2⟩,
      fun hy => ⟨hy.1.1, hy.2⟩⟩
  rw [h, withDensity_apply _ (measurable_extChart_image
    (hm.inter (isOpen_extChartAt_source p).measurableSet) inter_subset_right)]
  rfl

private theorem densityMeasure_restrict {ι : Type} [Fintype ι] (b : Basis ι ℝ E)
    {d : DensityField (M := M) 𝕀} {μ : Measure M} (hμ : IsDensityMeasure d μ) (p : M) :
    μ.restrict (φ p).source = chartMeasure b d p := by
  ext s hs
  rw [Measure.restrict_apply hs, chartMeasure_apply_inter b d p hs,
    hμ p _ (hs.inter (isOpen_extChartAt_source p).measurableSet) inter_subset_right]
  exact chartIntegral_basis _ _ d (hs.inter (isOpen_extChartAt_source p).measurableSet)
    inter_subset_right

end

section Product

variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
  [MeasurableSpace M] [BorelSpace M] [MeasurableSpace N] [BorelSpace N]
  [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N]

local instance : ChartedSpace (E × F) (M × N) :=
  inferInstanceAs (ChartedSpace (ModelProd E F) (M × N))

local instance : IsManifold 𝓘(ℝ, E × F) ∞ (M × N) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, F)) M N

local notation "𝕀" => 𝓘(ℝ, E)
local notation "𝕁" => 𝓘(ℝ, F)
local notation "𝕂" => 𝓘(ℝ, E × F)

private theorem extChartAt_model_prod (p : M × N) :
    extChartAt 𝕂 p = (extChartAt 𝕀 p.1).prod (extChartAt 𝕁 p.2) := by
  rw [modelWithCornersSelf_prod, extChartAt_prod]

private noncomputable def modelDerivative {H K X Y : Type*}
    [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace H X] [ChartedSpace K Y]
    (A : ModelWithCorners ℝ E H) (B : ModelWithCorners ℝ F K)
    (f : X → Y) (x : X) : E →L[ℝ] F :=
  (tangentSpaceCastModel B (f x)).toContinuousLinearMap ∘L
    mfderiv A B f x ∘L (tangentSpaceCastModel A x).symm.toContinuousLinearMap

private theorem mvfderiv_extChartAt_prod {p x : M × N}
    (hx : x ∈ (extChartAt 𝕂 p).source) (w : E × F) :
    mvfderiv 𝕂 (extChartAt 𝕂 p) x w =
      (mvfderiv 𝕀 (extChartAt 𝕀 p.1) x.1 w.1,
       mvfderiv 𝕁 (extChartAt 𝕁 p.2) x.2 w.2) := by
  have hx' := hx
  rw [extChartAt_model_prod] at hx'
  have h₁ := mdifferentiableAt_extChartAt (I := 𝕀) (x := p.1) (y := x.1) (by simpa using hx'.1)
  have h₂ := mdifferentiableAt_extChartAt (I := 𝕁) (x := p.2) (y := x.2) (by simpa using hx'.2)
  have h := mfderiv_prodMap (p := x) h₁ h₂
  have hfun : ((extChartAt 𝕀 p.1).prod (extChartAt 𝕁 p.2) : M × N → E × F) =
      Prod.map (extChartAt 𝕀 p.1) (extChartAt 𝕁 p.2) := by
    funext z
    cases z
    rfl
  rw [extChartAt_model_prod, hfun]
  let f := Prod.map (extChartAt 𝕀 p.1) (extChartAt 𝕁 p.2)
  let selfChart : ChartedSpace (E × F) (E × F) := chartedSpaceSelf (E × F)
  have he :
      (modelDerivative 𝕂 𝕂 f x) w =
        mvfderiv 𝕂 f x w := by
    unfold modelDerivative mvfderiv
    rfl
  have h₃ : modelDerivative 𝕀 𝕀 (extChartAt 𝕀 p.1) x.1 w.1 =
      mvfderiv 𝕀 (extChartAt 𝕀 p.1) x.1 w.1 := rfl
  have h₄ : modelDerivative 𝕁 𝕁 (extChartAt 𝕁 p.2) x.2 w.2 =
      mvfderiv 𝕁 (extChartAt 𝕁 p.2) x.2 w.2 := rfl
  rw [← he, ← h₃, ← h₄]
  dsimp only [f]
  rw [modelWithCornersSelf_prod]
  rw [show selfChart = prodChartedSpace E E F F from (chartedSpaceSelf_prod (H := E) (H' := F)).symm]
  unfold modelDerivative
  rw [h]
  rfl

private theorem extChartAt_model_prod_mem_source {p x : M × N}
    (hx : x ∈ (extChartAt 𝕂 p).source) :
    x.1 ∈ (extChartAt 𝕀 p.1).source ∧ x.2 ∈ (extChartAt 𝕁 p.2).source := by
  rw [extChartAt_model_prod] at hx
  exact hx

private theorem chartFrame_prod {ι κ : Type} (b : Basis ι ℝ E) (c : Basis κ ℝ F)
    {p x : M × N} (hx : x ∈ (extChartAt 𝕂 p).source) :
    DensityField.chartFrame 𝕂 (b.prod c) hx =
      (DensityField.chartFrame 𝕀 b (extChartAt_model_prod_mem_source hx).1).prod
      (DensityField.chartFrame 𝕁 c (extChartAt_model_prod_mem_source hx).2) := by
  have hD : Function.Injective (mvfderiv 𝕂 (extChartAt 𝕂 p) x) := by
    unfold mvfderiv
    rw [← (isInvertible_mfderiv_extChartAt hx).choose_spec]
    exact (NormedSpace.fromTangentSpace _).injective.comp
      (isInvertible_mfderiv_extChartAt hx).choose.injective
  ext j
  apply hD
  rw [DensityField.mvfderiv_chartFrame]
  let B := DensityField.chartFrame 𝕀 b (extChartAt_model_prod_mem_source hx).1
  let C := DensityField.chartFrame 𝕁 c (extChartAt_model_prod_mem_source hx).2
  refine Eq.trans ?_ (mvfderiv_extChartAt_prod hx (show E × F from (B.prod C) j)).symm
  change (b.prod c) j = (mvfderiv 𝕀 (extChartAt 𝕀 p.1) x.1 ((B.prod C) j).1,
    mvfderiv 𝕁 (extChartAt 𝕁 p.2) x.2 ((B.prod C) j).2)
  cases j with
  | inl i =>
    apply Prod.ext
    · change ((b.prod c) (Sum.inl i)).1 = mvfderiv 𝕀 (extChartAt 𝕀 p.1) x.1
        ((B.prod C) (Sum.inl i)).1
      rw [Basis.prod_apply_inl_fst, Basis.prod_apply_inl_fst]
      exact (DensityField.mvfderiv_chartFrame b (extChartAt_model_prod_mem_source hx).1 i).symm
    · change ((b.prod c) (Sum.inl i)).2 = mvfderiv 𝕁 (extChartAt 𝕁 p.2) x.2
        ((B.prod C) (Sum.inl i)).2
      rw [Basis.prod_apply_inl_snd, Basis.prod_apply_inl_snd, map_zero]
  | inr i =>
    apply Prod.ext
    · change ((b.prod c) (Sum.inr i)).1 = mvfderiv 𝕀 (extChartAt 𝕀 p.1) x.1
        ((B.prod C) (Sum.inr i)).1
      rw [Basis.prod_apply_inr_fst, Basis.prod_apply_inr_fst, map_zero]
    · change ((b.prod c) (Sum.inr i)).2 = mvfderiv 𝕁 (extChartAt 𝕁 p.2) x.2
        ((B.prod C) (Sum.inr i)).2
      rw [Basis.prod_apply_inr_snd, Basis.prod_apply_inr_snd]
      exact (DensityField.mvfderiv_chartFrame c (extChartAt_model_prod_mem_source hx).2 i).symm

private theorem chartCoefficient_prod
    (d : DensityField (M := M) 𝕀) (u : DensityField (M := N) 𝕁)
    (v : DensityField (M := M × N) 𝕂)
    (hv : ∀ z, ((v z).val : FrameValues (TangentSpace 𝕂 z)) =
      (Density.productValues (d z.1) (u z.2) : FrameValues _))
    {ι κ : Type} [Fintype ι] [Fintype κ] (b : Basis ι ℝ E) (c : Basis κ ℝ F)
    {p x : M × N} (hx : x ∈ (extChartAt 𝕂 p).source) :
    DensityField.chartCoefficient 𝕂 v (b.prod c) p x =
      DensityField.chartCoefficient 𝕀 d b p.1 x.1 *
      DensityField.chartCoefficient 𝕁 u c p.2 x.2 := by
  have h := extChartAt_model_prod_mem_source hx
  rw [DensityField.chartCoefficient_of_mem v _ hx, chartFrame_prod,
    DensityField.chartCoefficient_of_mem d _ h.1, DensityField.chartCoefficient_of_mem u _ h.2]
  exact (congrArg (fun f : FrameValues (TangentSpace 𝕂 x) =>
    f ((DensityField.chartFrame 𝕀 b h.1).prod (DensityField.chartFrame 𝕁 c h.2))) (hv x)).trans
      (Density.product_apply (d x.1) (u x.2) _ _)

theorem densityMeasure_prod :
    Specs.GeoEleven.DensityMeasure.densityMeasure_prodStatement (E := E) (F := F) (M := M) (N := N) := by
  intro d u v μ ν hd hdp hu hup hμ hν hv p s hs hsp
  let b := Module.finBasis ℝ E
  let c := Module.finBasis ℝ F
  let U := (extChartAt 𝕀 p.1).target
  let V := (extChartAt 𝕁 p.2).target
  have hUV : (extChartAt 𝕂 p).target = U ×ˢ V := by rw [extChartAt_model_prod]; rfl
  have hsProd : (extChartAt 𝕂 p).source =
      (extChartAt 𝕀 p.1).source ×ˢ (extChartAt 𝕁 p.2).source := by
    rw [extChartAt_model_prod]; rfl
  let f (y : E) := ENNReal.ofReal
    (DensityField.chartCoefficient 𝕀 d b p.1 ((extChartAt 𝕀 p.1).symm y))
  let g (y : F) := ENNReal.ofReal
    (DensityField.chartCoefficient 𝕁 u c p.2 ((extChartAt 𝕁 p.2).symm y))
  let k (y : E × F) := ENNReal.ofReal
    (DensityField.chartCoefficient 𝕂 v (b.prod c) p ((extChartAt 𝕂 p).symm y))
  have hU : MeasurableSet U := (isOpen_extChartAt_target p.1).measurableSet
  have hV : MeasurableSet V := (isOpen_extChartAt_target p.2).measurableSet
  have hf : AEMeasurable f (b.addHaar.restrict U) :=
    (ENNReal.continuous_ofReal.comp_continuousOn (chartCoefficient_continuousOn d hd p.1)).aemeasurable hU
  have hg : AEMeasurable g (c.addHaar.restrict V) :=
    (ENNReal.continuous_ofReal.comp_continuousOn (chartCoefficient_continuousOn u hu p.2)).aemeasurable hV
  have hk : ∀ y ∈ U ×ˢ V, k y = f y.1 * g y.2 := by
    intro y hy
    have hyt : y ∈ (extChartAt 𝕂 p).target := hUV.symm ▸ hy
    have hyx := (extChartAt 𝕂 p).map_target hyt
    have he : (extChartAt 𝕂 p).symm y =
        ((extChartAt 𝕀 p.1).symm y.1, (extChartAt 𝕁 p.2).symm y.2) := by
      rw [extChartAt_model_prod]; rfl
    dsimp only [k, f, g]
    rw [chartCoefficient_prod d u v hv b c hyx, he, ENNReal.ofReal_mul]
    rw [DensityField.chartCoefficient_of_mem d b ((extChartAt 𝕀 p.1).map_target hy.1)]
    exact (hdp _ _).le
  have hcoord :
      ((b.addHaar.withDensity f).restrict U).prod ((c.addHaar.withDensity g).restrict V) =
        (((b.prod c).addHaar.withDensity k).restrict (U ×ˢ V)) := by
    rw [restrict_withDensity hU, restrict_withDensity hV, restrict_withDensity (hU.prod hV),
      prod_withDensity₀ hf hg, Measure.prod_restrict, Basis.prod_addHaar]
    exact withDensity_congr_ae ((ae_restrict_mem (hU.prod hV)).mono fun y hy => (hk y hy).symm)
  have hchart : (chartMeasure b d p.1).prod (chartMeasure c u p.2) =
      chartMeasure (b.prod c) v p := by
    change (((b.addHaar.withDensity f).restrict U).map (chartInv p.1)).prod
      (((c.addHaar.withDensity g).restrict V).map (chartInv p.2)) =
      (((b.prod c).addHaar.withDensity k).restrict (extChartAt 𝕂 p).target).map (chartInv p)
    rw [Measure.map_prod_map _ _ (measurable_chartInv p.1) (measurable_chartInv p.2), hcoord, hUV]
    apply Measure.map_congr
    filter_upwards [ae_restrict_mem (μ := (b.prod c).addHaar.withDensity k)
      (hU.prod hV)] with y hy
    have hyt : y ∈ (extChartAt 𝕂 p).target := hUV.symm ▸ hy
    change (chartInv p.1 y.1, chartInv p.2 y.2) = chartInv p y
    rw [chartInv_eq hy.1, chartInv_eq hy.2, chartInv_eq hyt, extChartAt_model_prod]
    rfl
  have : IsFiniteMeasureOnCompacts μ := (densityMeasure_regular d μ hd hdp hμ).1.toIsFiniteMeasureOnCompacts
  have : IsFiniteMeasureOnCompacts ν := (densityMeasure_regular u ν hu hup hν).1.toIsFiniteMeasureOnCompacts
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace F N
  have hrestrict : (μ.prod ν).restrict (extChartAt 𝕂 p).source =
      chartMeasure (b.prod c) v p := by
    rw [hsProd, ← Measure.prod_restrict, densityMeasure_restrict b hμ, densityMeasure_restrict c hν, hchart]
  change (μ.prod ν) s = chartIntegral (Module.finBasis ℝ (E × F)) v p s
  have hlocal : ((μ.prod ν).restrict (extChartAt 𝕂 p).source) s = (μ.prod ν) s := by
    rw [Measure.restrict_apply hs, inter_eq_left.mpr hsp]
  rw [← hlocal, hrestrict, chartMeasure_apply _ _ hs hsp]
  exact chartIntegral_basis _ _ v hs hsp

end Product

end GeoEleven
