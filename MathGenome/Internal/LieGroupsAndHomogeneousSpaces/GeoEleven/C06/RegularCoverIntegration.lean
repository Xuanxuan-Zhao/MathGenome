import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.LocalInverse
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.DensityChange
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.RegularCoverIntegration
import Mathlib.Topology.Compactness.Lindelof

open Set Filter MeasureTheory Module
open scoped ContDiff Manifold ENNReal Function

namespace GeoEleven

open Specs.GeoEleven.DensityDefs (absJacobianValue PositiveFieldValue SmoothFieldValue)
open Specs.GeoEleven.RegularCoverIntegration (regularCoverIntegrationType)
open private absJacobian_nonneg from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.DensityChange

set_option linter.unusedSectionVars false

section
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [CompactSpace N]
  [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]

local notation "𝕀" => 𝓘(ℝ, E)
local notation "𝕁" => 𝓘(ℝ, F)

private theorem invertible_of_injective
    (h : finrank ℝ E = finrank ℝ F) (q : M → N) (x : M)
    (hinj : Function.Injective (mfderiv 𝕀 𝕁 q x)) :
    (mfderiv 𝕀 𝕁 q x).IsInvertible := by
  let A := mfderiv 𝕀 𝕁 q x
  let e := A.toLinearMap.linearEquivOfInjective hinj h
  exact ⟨e.toContinuousLinearEquiv, ContinuousLinearMap.ext fun _ => rfl⟩

private theorem localHomeomorphWithForward
    {q : M → N} (hq : ContMDiff 𝕀 𝕁 ∞ q) {x : M}
    (hx : (mfderiv 𝕀 𝕁 q x).IsInvertible) :
    ∃ e : OpenPartialHomeomorph M N, x ∈ e.source ∧
      (e : M → N) = q ∧ ContMDiffOn 𝕁 𝕀 ∞ e.symm e.target := by
  have hbij : Function.Bijective (mfderiv 𝕀 𝕁 q x) := by
    obtain ⟨A, hA⟩ := hx
    rw [← hA]
    exact A.bijective
  obtain ⟨⟨e, hex, heq⟩, _⟩ := localInverse hq hbij
  let e' : OpenPartialHomeomorph M N :=
    { toPartialEquiv :=
        { toFun := q
          invFun := e.invFun
          source := e.source
          target := e.target
          map_source' := fun z hz => heq hz ▸ e.map_source' hz
          map_target' := e.map_target'
          left_inv' := fun z hz => by rw [heq hz]; exact e.left_inv' hz
          right_inv' := fun z hz => by rw [heq (e.map_target' hz)]; exact e.right_inv' hz }
      open_source := e.open_source
      open_target := e.open_target
      continuousOn_toFun := hq.continuous.continuousOn
      continuousOn_invFun := e.contMDiffOn_invFun.continuousOn }
  exact ⟨e', hex, rfl, e.contMDiffOn_invFun⟩

private theorem localSheets
    {q : M → N} (hq : ContMDiff 𝕀 𝕁 ∞ q) {y : N} {m : ℕ}
    (a : Fin m ≃ ↥(q ⁻¹' {y}))
    (hr : ∀ x, q x = y → (mfderiv 𝕀 𝕁 q x).IsInvertible)
    {R : Set N} (hR : IsOpen R) (hy : y ∈ R) :
    ∃ V : Set N, IsOpen V ∧ y ∈ V ∧ V ⊆ R ∧
      ∃ e : Fin m → OpenPartialHomeomorph M N, ∃ U : Fin m → Set M,
        (∀ i, (e i : M → N) = q ∧ ContMDiffOn 𝕁 𝕀 ∞ (e i).symm (e i).target) ∧
        (∀ i, IsOpen (U i) ∧ U i ⊆ (e i).source ∧ V ⊆ q '' U i) ∧
        Pairwise (Disjoint on U) ∧ q ⁻¹' V ⊆ ⋃ i, U i := by
  classical
  let x (i : Fin m) : M := a i
  have hx (i : Fin m) : q (x i) = y := (a i).property
  have hxi : Function.Injective x := fun _ _ h => a.injective (Subtype.ext h)
  choose e he using fun i => localHomeomorphWithForward hq (hr (x i) (hx i))
  obtain ⟨W, hW, hWd⟩ := (finite_range x).t2_separation
  let U (i : Fin m) := (e i).source ∩ W (x i)
  have hUo (i : Fin m) : IsOpen (U i) := (e i).open_source.inter (hW (x i)).2
  have hUx (i : Fin m) : x i ∈ U i := ⟨(he i).1, (hW (x i)).1⟩
  have hUd : Pairwise (Disjoint on U) := by
    intro i j hij
    exact (hWd (mem_range_self i) (mem_range_self j) (hxi.ne hij)).mono
      inter_subset_right inter_subset_right
  have hIo (i : Fin m) : IsOpen (q '' U i) := by
    rw [← (he i).2.1]
    exact (e i).isOpen_image_of_subset_source (hUo i) inter_subset_left
  let B := q '' (⋃ i, U i)ᶜ
  have hBc : IsClosed B :=
    ((isOpen_iUnion hUo).isClosed_compl.isCompact.image hq.continuous).isClosed
  have hyB : y ∉ B := by
    rintro ⟨z, hz, hzy⟩
    obtain ⟨i, hi⟩ := a.surjective ⟨z, hzy⟩
    have hiz : x i = z := congrArg Subtype.val hi
    exact hz (mem_iUnion.mpr ⟨i, hiz ▸ hUx i⟩)
  let V := (R ∩ ⋂ i, q '' U i) ∩ Bᶜ
  have hyI : y ∈ ⋂ i, q '' U i := mem_iInter.mpr fun i => ⟨x i, hUx i, hx i⟩
  refine ⟨V, (hR.inter (isOpen_iInter_of_finite hIo)).inter hBc.isOpen_compl,
    ⟨⟨hy, hyI⟩, hyB⟩, fun _ hz => hz.1.1, e, U, fun i => (he i).2,
    fun i => ⟨hUo i, inter_subset_left, fun z hz => mem_iInter.mp hz.1.2 i⟩, hUd, ?_⟩
  intro z hz
  by_contra h
  exact hz.2 ⟨z, h, rfl⟩

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
  [MeasurableSpace M] [BorelSpace M] [MeasurableSpace N] [BorelSpace N]

private theorem localWeightedMeasure
    (h : finrank ℝ E = finrank ℝ F) {q : M → N} (hq : ContMDiff 𝕀 𝕁 ∞ q)
    (d : DensityField (M := M) 𝕀) (u : DensityField (M := N) 𝕁)
    (μ : Measure M) (ν : Measure N)
    (hd : SmoothFieldValue 𝕀 d) (hu : SmoothFieldValue 𝕁 u)
    (hdp : PositiveFieldValue 𝕀 d) (hup : PositiveFieldValue 𝕁 u)
    (hμ : IsDensityMeasure d μ) (hν : IsDensityMeasure u ν)
    {m : ℕ} {V : Set N} (hV : MeasurableSet V)
    (e : Fin m → OpenPartialHomeomorph M N) (U : Fin m → Set M)
    (he : ∀ i, (e i : M → N) = q ∧ ContMDiffOn 𝕁 𝕀 ∞ (e i).symm (e i).target)
    (hU : ∀ i, IsOpen (U i) ∧ U i ⊆ (e i).source ∧ V ⊆ q '' U i)
    (hUd : Pairwise (Disjoint on U)) (hcov : q ⁻¹' V ⊆ ⋃ i, U i) :
    (Measure.map q (μ.withDensity (ENNReal.ofReal ∘ absJacobianValue 𝕀 𝕁 h q d u))).restrict V =
      ((m : ℝ≥0∞) • ν).restrict V := by
  apply (Measure.restrict_congr_meas hV).mpr
  intro s hs hsm
  rw [Measure.map_apply hq.continuous.measurable hsm, withDensity_apply _ (hsm.preimage hq.continuous.measurable)]
  let W (i : Fin m) := q ⁻¹' s ∩ U i
  have hWm (i : Fin m) : MeasurableSet (W i) :=
    (hsm.preimage hq.continuous.measurable).inter (hU i).1.measurableSet
  have hWd : Pairwise (Disjoint on W) :=
    fun _ _ hij => (hUd hij).mono inter_subset_right inter_subset_right
  have hWs : ⋃ i, W i = q ⁻¹' s := by
    rw [← inter_iUnion, inter_eq_left.mpr ((preimage_mono hs).trans hcov)]
  have hsheet (i : Fin m) : (∫⁻ x in W i, ENNReal.ofReal (absJacobianValue 𝕀 𝕁 h q d u x) ∂μ) = ν s := by
    have him : (e i) '' W i = s := by
      rw [(he i).1]
      refine subset_antisymm (fun _ ⟨x, hx, hx'⟩ => hx' ▸ hx.1) ?_
      intro z hz
      obtain ⟨x, hx, rfl⟩ := (hU i).2.2 (hs hz)
      exact ⟨x, ⟨hz, hx⟩, rfl⟩
    have hei : ContMDiffOn 𝕀 𝕁 ∞ (e i) (e i).source := by
      rw [(he i).1]
      exact hq.contMDiffOn
    have hchange := densityMeasure_image h (e i) d u μ ν hei (he i).2 hd hu hdp hup hμ hν
      (W i) (hWm i) (inter_subset_right.trans (hU i).2.1)
    rw [him, (he i).1] at hchange
    exact hchange.symm
  rw [← hWs, lintegral_iUnion hWm hWd]
  simp [hsheet, Measure.smul_apply, nsmul_eq_mul]

end

/-- The absolute Jacobian counts the sheets over the regular values. -/
theorem regularCoverIntegration : regularCoverIntegrationType := by
  intro E F M N _ _ _ _ _ _
    _ _ _ _ _ _
    _ _ _ _ _ _
    _ _ _ _ _ _ _ _
    h q d u μ ν m hq hd hu hdp hup hμ hν _hm
  dsimp only
  intro hfiber hsing hnull f hf
  classical
  let J := absJacobianValue 𝓘(ℝ, E) 𝓘(ℝ, F) h q d u
  let w := ENNReal.ofReal ∘ J
  let C := q '' {x | ¬ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) q x).IsInvertible}
  let ρ := Measure.map q (μ.withDensity w)
  let σ := (m : ℝ≥0∞) • ν
  have hJ : Continuous J := continuousOn_univ.mp <|
    absJacobian_continuousOn h q univ d u isOpen_univ hq.contMDiffOn hd hu hdp hup
  have hw : Measurable w := ENNReal.continuous_ofReal.measurable.comp hJ.measurable
  have hzero (x : M) : J x = 0 ↔ ¬ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) q x).IsInvertible := by
    rw [absJacobian_eq_zero_iff h q d u hdp hup x]
    constructor
    · intro hn hi
      obtain ⟨A, hA⟩ := hi
      exact hn (by rw [← hA]; exact A.injective)
    · exact mt (invertible_of_injective h q x)
  have hCc : IsClosed C := by
    change IsClosed (q '' {x | ¬ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) q x).IsInvertible})
    simp_rw [← hzero]
    exact ((isClosed_eq hJ continuous_const).isCompact.image hq.continuous).isClosed
  have hlocal (y : ↥(Cᶜ)) :
      ∃ V : Set N, IsOpen V ∧ (y : N) ∈ V ∧ V ⊆ Cᶜ ∧ ρ.restrict V = σ.restrict V := by
    obtain ⟨a⟩ := hfiber y y.property
    have hr (x : M) (hx : q x = y) : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) q x).IsInvertible :=
      not_not.mp (fun hs => y.property ⟨x, hs, hx⟩)
    obtain ⟨V, hVo, hyV, hVR, e, U, he, hU, hUd, hcov⟩ :=
      localSheets hq a.symm hr hCc.isOpen_compl y.property
    exact ⟨V, hVo, hyV, hVR,
      localWeightedMeasure h hq d u μ ν hd hu hdp hup hμ hν hVo.measurableSet e U he hU hUd hcov⟩
  choose V hVo hyV hVR hVeq using hlocal
  have hcover : Cᶜ ⊆ ⋃ y, V y := fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, hyV ⟨y, hy⟩⟩
  obtain ⟨s, hsc, hs⟩ := (HereditarilyLindelofSpace.isLindelof Cᶜ).elim_countable_subcover V hVo hcover
  have hUnion : (⋃ y ∈ s, V y) = Cᶜ :=
    subset_antisymm (iUnion₂_subset fun y _ => hVR y) hs
  have hRmeasure : ρ.restrict Cᶜ = σ.restrict Cᶜ := by
    rw [← hUnion, Measure.restrict_biUnion_congr hsc]
    exact fun y _ => hVeq y
  have hρC : ρ C = 0 := by
    change Measure.map q (μ.withDensity w) C = 0
    rw [Measure.map_apply hq.continuous.measurable hCc.measurableSet,
      withDensity_apply _ (hCc.measurableSet.preimage hq.continuous.measurable)]
    rw [setLIntegral_congr_fun (hCc.measurableSet.preimage hq.continuous.measurable)
      (g := fun _ => 0) (fun x hx => by
        change ENNReal.ofReal (J x) = 0
        rw [(hzero x).2 (hsing x hx), ENNReal.ofReal_zero])]
    simp
  have hσC : σ C = 0 := by
    change ((m : ℝ≥0∞) • ν) C = 0
    rw [Measure.smul_apply, hnull, smul_zero]
  have hCmeasure : ρ.restrict C = σ.restrict C := by
    rw [Measure.restrict_eq_zero.mpr hρC, Measure.restrict_eq_zero.mpr hσC]
  have h_eq : ρ = σ := by
    have heq : ρ.restrict (Cᶜ ∪ C) = σ.restrict (Cᶜ ∪ C) :=
      Measure.restrict_union_congr.mpr ⟨hRmeasure, hCmeasure⟩
    simpa only [compl_union_self, Measure.restrict_univ] using heq
  have hmap : (∫ y, f y ∂ρ) = ∫ x, f (q x) ∂μ.withDensity w :=
    integral_map hq.continuous.measurable.aemeasurable hf.measurable.aestronglyMeasurable
  have hwfin : ∀ᵐ x ∂μ, w x < ⊤ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hw hwfin] at hmap
  have hsmul (x : M) : (w x).toReal • f (q x) = f (q x) * (J x : ℂ) := by
    change (ENNReal.ofReal (J x)).toReal • f (q x) = _
    rw [ENNReal.toReal_ofReal (absJacobian_nonneg h q d u hdp hup x)]
    exact mul_comm (J x : ℂ) (f (q x))
  simp_rw [hsmul] at hmap
  rw [h_eq] at hmap
  rw [← hmap, integral_smul_measure]
  change (m : ℝ≥0∞).toReal • (∫ y, f y ∂ν) = _
  rw [ENNReal.toReal_natCast]
  change ((m : ℝ) : ℂ) * (∫ y, f y ∂ν) = _
  simp

end GeoEleven
