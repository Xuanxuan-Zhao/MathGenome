import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.DensityMeasure
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.CriticalValuesNull
import Mathlib.MeasureTheory.Function.Jacobian

open Set MeasureTheory
open scoped ContDiff Manifold ENNReal

namespace GeoEleven

private theorem measurableSet_inter_preimage_of_continuousOn
    {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {s : Set X} {t : Set Y} {f : X → Y} (hf : ContinuousOn f s)
    (hs : MeasurableSet s) (ht : MeasurableSet t) : MeasurableSet (s ∩ f ⁻¹' t) := by
  have h := (MeasurableEmbedding.subtype_coe hs).measurableSet_image.mpr
    (ht.preimage hf.domRestrict.measurable)
  convert h using 1
  ext x
  exact ⟨fun hx => ⟨⟨x, hx.1⟩, hx.2, rfl⟩, fun ⟨y, hy, hyx⟩ => hyx ▸ ⟨y.2, hy⟩⟩

section

variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
  [MeasurableSpace N] [BorelSpace N]

local notation "𝕀" => 𝓘(ℝ, E)
local notation "𝕁" => 𝓘(ℝ, F)
local notation "φ" => extChartAt 𝕀
local notation "ψ" => extChartAt 𝕁

private theorem densityMeasure_null_of_chart_image_null
    {d : DensityField (M := N) 𝕁} {μ : Measure N} (hμ : IsDensityMeasure d μ)
    {q : N} {s : Set N} (hs : s ⊆ (ψ q).source)
    (hn : (Module.finBasis ℝ F).addHaar ((ψ q) '' s) = 0) : μ s = 0 := by
  -- The image may be arbitrary. Pull a Borel null superset back into the chart.
  obtain ⟨t, hst, ht, ht₀⟩ := exists_measurable_superset_of_null hn
  let u := (ψ q).source ∩ (ψ q) ⁻¹' t
  have hu : MeasurableSet u :=
    measurableSet_inter_preimage_of_continuousOn (continuousOn_extChartAt (I := 𝕁) q)
      (isOpen_extChartAt_source q).measurableSet ht
  have hsu : s ⊆ u := fun x hx => ⟨hs hx, hst (mem_image_of_mem _ hx)⟩
  refine measure_mono_null hsu ?_
  have himage : (ψ q) '' u ⊆ t := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx.2
  rw [hμ q u hu inter_subset_left]
  unfold Specs.GeoEleven.DensityMeasure.chartIntegral
  rw [Measure.restrict_eq_zero.mpr (measure_mono_null himage ht₀), lintegral_zero_measure]

private theorem chart_criticalValues_null
    (e : F ≃L[ℝ] E) {f : M → N} (hf : ContMDiff 𝕀 𝕁 ∞ f)
    {d : DensityField (M := N) 𝕁} {μ : Measure N} (hμ : IsDensityMeasure d μ)
    (p : M) (q : N) :
    μ (f '' {x | x ∈ (φ p).source ∧ f x ∈ (ψ q).source ∧
      ¬ Function.Injective (mfderiv 𝕀 𝕁 f x)}) = 0 := by
  -- Reparametrize the source chart in the target model to use a single Haar measure.
  let a : F → M := (φ p).symm ∘ e
  let V : Set F := e ⁻¹' (φ p).target
  let U : Set F := V ∩ (f ∘ a) ⁻¹' (ψ q).source
  let g : F → F := (ψ q) ∘ (f ∘ a)
  have hV : IsOpen V := (isOpen_extChartAt_target p).preimage e.continuous
  have he : ContMDiff 𝕁 𝕀 ∞ (e : F → E) :=
    contMDiff_iff_contDiff.mpr e.toContinuousLinearMap.contDiff
  have ha : ContMDiffOn 𝕁 𝕀 ∞ a V :=
    (contMDiffOn_extChartAt_symm p).comp he.contMDiffOn (fun _ hz => hz)
  have hfa : ContMDiffOn 𝕁 𝕁 ∞ (f ∘ a) V := hf.comp_contMDiffOn ha
  have hU : IsOpen U :=
    hfa.continuousOn.isOpen_inter_preimage hV (isOpen_extChartAt_source q)
  have hg : ContDiffOn ℝ ∞ g U := by
    have hψ : ContMDiffOn 𝕁 𝕁 ∞ (ψ q) (ψ q).source := by
      simpa using (contMDiffOn_extChartAt (I := 𝕁) (x := q) (n := ∞))
    exact (hψ.comp (hfa.mono (show U ⊆ V from inter_subset_left))
      (fun _ hz => hz.2)).contDiffOn
  let C : Set F := U ∩ (fun z => (fderiv ℝ g z).det) ⁻¹' {0}
  have hC : MeasurableSet C :=
    measurableSet_inter_preimage_of_continuousOn
      (ContinuousLinearMap.continuous_det.comp_continuousOn
        (hg.continuousOn_fderiv_of_isOpen hU (by simp)))
        hU.measurableSet (measurableSet_singleton 0)
  let ν := (Module.finBasis ℝ F).addHaar
  have hgC : ν (g '' C) = 0 := by
    have hder (z : F) (hz : z ∈ C) : HasFDerivWithinAt g (fderiv ℝ g z) C z :=
      ((hg.differentiableOn (by simp) z hz.1).differentiableAt
        (hU.mem_nhds hz.1)).hasFDerivAt.hasFDerivWithinAt
    refine nonpos_iff_eq_zero.mp ((addHaar_image_le_lintegral_abs_det_fderiv ν hC hder).trans ?_)
    have hzero : (∫⁻ z in C, ENNReal.ofReal |(fderiv ℝ g z).det| ∂ν) = 0 := by
      rw [← lintegral_zero (μ := ν.restrict C)]
      apply setLIntegral_congr_fun hC
      intro z hz
      have hz₀ : (fderiv ℝ g z).det = 0 := hz.2
      simp [hz₀]
    exact hzero.le
  -- The derivative of the inverse source coordinates is onto the source tangent.
  have hdet {z : F} (hz : z ∈ U)
      (hcrit : ¬ Function.Injective (mfderiv 𝕀 𝕁 f (a z))) :
      (fderiv ℝ g z).det = 0 := by
    have hea := he.mdifferentiableAt (x := z) (by simp)
    have hinv := (mdifferentiableOn_extChartAt_symm (I := 𝕀) (x := p)
      (e z) hz.1).mdifferentiableAt ((isOpen_extChartAt_target p).mem_nhds hz.1)
    have ha' : MDifferentiableAt 𝕁 𝕀 a z := hinv.comp z hea
    have hf' := hf.mdifferentiableAt (x := a z) (by simp)
    have hq' := mdifferentiableAt_extChartAt (I := 𝕁) (x := q) (y := f (a z)) (by simpa using hz.2)
    have hes : Function.Surjective (mfderiv 𝕁 𝕀 (e : F → E) z) := by
      have hed : fderiv ℝ (e : F → E) z = e.toContinuousLinearMap :=
        e.toContinuousLinearMap.hasFDerivAt.fderiv
      rw [mfderiv_eq_fderiv, hed]
      exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) (e z)).symm.surjective.comp
        (e.surjective.comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).surjective)
    have his := isInvertible_mfderivWithin_extChartAt_symm (I := 𝕀) (x := p) (y := e z) hz.1
    simp only [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at his
    have has : Function.Surjective (mfderiv 𝕁 𝕀 a z) := by
      change Function.Surjective (mfderiv 𝕁 𝕀 ((φ p).symm ∘ e) z)
      rw [mfderiv_comp z hinv hea]
      exact his.surjective.comp hes
    change LinearMap.det (fderiv ℝ g z).toLinearMap = 0
    rw [LinearMap.det_eq_zero_iff_ker_ne_bot, ne_eq, LinearMap.ker_eq_bot]
    intro hi
    have hgi : Function.Injective (mfderiv 𝕁 𝕁 g z) := by
      rw [mfderiv_eq_fderiv]
      exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) (g z)).symm.injective.comp
        (hi.comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).injective)
    change Function.Injective (mfderiv 𝕁 𝕁 ((ψ q) ∘ (f ∘ a)) z) at hgi
    rw [mfderiv_comp z hq' (hf'.comp z ha'), mfderiv_comp z hf' ha'] at hgi
    apply hcrit
    intro u v huv
    obtain ⟨u', rfl⟩ := has u
    obtain ⟨v', rfl⟩ := has v
    exact congrArg (mfderiv 𝕁 𝕀 a z) (hgi (congrArg
      (mfderiv 𝕁 𝕁 (ψ q) (f (a z))) huv))
  apply densityMeasure_null_of_chart_image_null hμ (q := q)
  · rintro _ ⟨x, hx, rfl⟩
    exact hx.2.1
  · refine measure_mono_null ?_ hgC
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    let z := e.symm ((φ p) x)
    have hez : e z = (φ p) x := e.apply_symm_apply _
    have haz : a z = x := by
      change (φ p).symm (e z) = x
      rw [hez, (φ p).left_inv hx.1]
    have hz : z ∈ U := ⟨by
      change e z ∈ (φ p).target
      rw [hez]
      exact (φ p).map_source hx.1, by
      change f (a z) ∈ (ψ q).source
      rw [haz]
      exact hx.2.1⟩
    refine ⟨z, ⟨hz, hdet hz (haz.symm ▸ hx.2.2)⟩, ?_⟩
    exact congrArg ((ψ q) ∘ f) haz

end

/-- Critical values of a smooth map between equal-dimensional manifolds are null
for any measure given locally by density integration. -/
theorem criticalValues_null : Specs.GeoEleven.CriticalValuesNull.criticalValues_nullType := by
  intro E F M N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hdim f hf d μ hμ
  classical
  obtain ⟨e⟩ := FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq hdim.symm
  obtain ⟨P, hP, hPc⟩ := TopologicalSpace.countable_cover_nhds
    (fun p : M => (isOpen_extChartAt_source (I := 𝓘(ℝ, E)) p).mem_nhds
      (mem_extChartAt_source p))
  obtain ⟨Q, hQ, hQc⟩ := TopologicalSpace.countable_cover_nhds
    (fun q : N => (isOpen_extChartAt_source (I := 𝓘(ℝ, F)) q).mem_nhds
      (mem_extChartAt_source q))
  let S (p : M) (q : N) : Set N :=
    f '' {x | x ∈ (extChartAt 𝓘(ℝ, E) p).source ∧
      f x ∈ (extChartAt 𝓘(ℝ, F) q).source ∧
      ¬ Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x)}
  have hnull : μ (⋃ p ∈ P, ⋃ q ∈ Q, S p q) = 0 :=
    (measure_biUnion_null_iff hP).mpr fun p _ =>
      (measure_biUnion_null_iff hQ).mpr fun q _ => chart_criticalValues_null e hf hμ p q
  refine measure_mono_null ?_ hnull
  rintro _ ⟨x, hx, rfl⟩
  have hp : x ∈ ⋃ p ∈ P, (extChartAt 𝓘(ℝ, E) p).source := by rw [hPc]; trivial
  have hq : f x ∈ ⋃ q ∈ Q, (extChartAt 𝓘(ℝ, F) q).source := by rw [hQc]; trivial
  simp only [mem_iUnion] at hp hq ⊢
  obtain ⟨p, hpP, hpx⟩ := hp
  obtain ⟨q, hqQ, hqx⟩ := hq
  exact ⟨p, hpP, q, hqQ, x, ⟨hpx, hqx, hx⟩, rfl⟩

end GeoEleven
