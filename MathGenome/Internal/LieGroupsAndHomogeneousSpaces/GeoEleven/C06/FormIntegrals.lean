import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.FormIntegrals
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.Forms
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.SmoothParameterIntegral
import Batteries.Tactic.OpenPrivate

open Set Filter MeasureTheory
open scoped ContDiff Manifold Topology

set_option maxHeartbeats 1000000
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

namespace GeoEleven.Forms

open Specs.GeoEleven.FormIntegrals

noncomputable section

abbrev fiberCoordinates := @fiberCoordinatesValue
abbrev integralForm := @integralFormValue
abbrev HasPartialSmoothFormFamily := @HasPartialSmoothFormFamilyValue
abbrev IsSmoothFormFamily := @IsSmoothFormFamilyValue
abbrev formTimeMeasure := formTimeMeasureValue
abbrev integralTimeForm := @integralTimeFormValue

open private partialTaylor_of_ambient from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.SmoothParameterIntegral

theorem partialSmooth_of_jointExtensions : partialSmooth_of_jointExtensionsType := by
  intro P A X W _ _ _ _ _ _ _ f s hf p x hx
  obtain ⟨U, b, O, g, hU, hpU, hb, hO, hpx, hg, heq⟩ := hf p x hx
  obtain ⟨C, T, hC, hT, hpC, hxT, hCT⟩ := isOpen_prod_iff.mp hO _ _ hpx
  let U' := U ∩ b ⁻¹' C
  have hU' : IsOpen U' := hb.isOpen_inter_preimage hU hC
  have hmap : MapsTo (fun w : P × X => (b w.1, w.2)) (U' ×ˢ T) O :=
    fun w hw => hCT ⟨hw.1.2, hw.2⟩
  obtain ⟨D, hD⟩ := partialTaylor_of_ambient (hb.mono inter_subset_left) hO hg hmap
  exact ⟨U', T, fun r y => g (b r, y), D, hU', ⟨hpU, hpC⟩, hT, hxT, hD,
    fun r hr y hy => heq r hr.1 y hy.1 (hCT ⟨hr.2, hy.2⟩)⟩

theorem hasPartialSmoothFormFamily_of_isSmoothFormFamily :
    hasPartialSmoothFormFamily_of_isSmoothFormFamilyType := by
  intro P E H M A K V _ _ _ _ _ _ _ _ _ _ _ _ D I q η h x
  apply partialSmooth_of_jointExtensions (A := A)
  intro p z hz
  let c := extChartAt D p
  obtain ⟨O, g, hO, hcz, hg, heq, _⟩ := h p x (c p, z) ⟨mem_extChartAt_target p, hz⟩
  refine ⟨c.source, c, O, g, isOpen_extChartAt_source p, mem_extChartAt_source p,
    continuousOn_extChartAt p, hO, hcz, hg, ?_⟩
  intro r hr y hy hry
  have he := heq ⟨⟨c.map_source hr, hy⟩, hry⟩
  change g (c r, y) = coefficients I (η (c.symm (c r))) x y at he
  rwa [c.left_inv hr] at he

private theorem finiteDimensional_alternating {X V : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (q : ℕ) :
    FiniteDimensional ℝ (X [⋀^Fin q]→L[ℝ] V) := by
  let L : (X [⋀^Fin q]→L[ℝ] V) →ₗ[ℝ] MultilinearMap ℝ (fun _ : Fin q => X) V :=
    { toFun := fun f => f.toMultilinearMap
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact FiniteDimensional.of_injective L (fun f g h => ContinuousAlternatingMap.ext fun v =>
    congrArg (fun A : MultilinearMap ℝ (fun _ : Fin q => X) V => A v) h)

private theorem integrable_of_partialSmooth {P X W : Type*}
    [TopologicalSpace P] [CompactSpace P] [T2Space P] [MeasurableSpace P] [BorelSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {μ : Measure P} [IsFiniteMeasure μ] {s : Set X} {f : P → X → W}
    (hf : HasLocalPartialSmoothExtensions f s) {x : X} (hx : x ∈ s) :
    Integrable (fun p => f p x) μ := by
  have hc : Continuous (fun p => f p x) := by
    refine continuous_iff_continuousAt.mpr (fun p => ?_)
    obtain ⟨U, T, g, D, hU, hp, _, hxT, hD, heq⟩ := hf p x hx
    have hcon : ContinuousOn (fun r => D r x 0) U :=
      (hD.2 0).comp (continuous_id.prodMk continuous_const).continuousOn
        (fun r hr => ⟨hr, hxT⟩)
    have heq' : EqOn (fun r => continuousMultilinearCurryFin0 ℝ X W (D r x 0))
        (fun r => f r x) U :=
      fun r hr => ((hD.1 r hr).zero_eq x hxT).trans (heq r hr ⟨hx, hxT⟩)
    exact (((continuousMultilinearCurryFin0 ℝ X W).continuous.comp_continuousOn hcon).congr
      (fun r hr => (heq' hr).symm)).continuousAt (hU.mem_nhds hp)
  simpa only [IntegrableOn, Measure.restrict_univ] using
    hc.continuousOn.integrableOn_compact (μ := μ) isCompact_univ

section Manifold

variable {P E H M V : Type*}
  [MeasurableSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} {q : ℕ}

private theorem coefficients_center_comp [IsManifold I ∞ M] (η : Form (M := M) I q V) (x : M) :
    (coefficients I η x (extChartAt I x x)).compContinuousLinearMap
      (mvfderiv I (extChartAt I x) x) = η x := by
  let c := extChartAt I x
  apply ContinuousAlternatingMap.ext
  intro v
  change η (c.symm (c x)) (fun i => mfderivWithin 𝓘(ℝ, E) I c.symm (range I)
    (c x) (mvfderiv I c x (v i))) = η x v
  rw [c.left_inv (mem_extChartAt_source x)]
  congr 1
  funext i
  exact DFunLike.congr_fun
    (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := I)
      (mem_extChartAt_source x)) (v i)

private theorem fiberCoordinates_integral (μ : Measure P) (η : P → Form (M := M) I q V)
    (x : M) :
    fiberCoordinates I (integralForm I μ η) x = ∫ p, fiberCoordinates I (η p) x ∂μ := by
  ext v
  rfl

private theorem fiberCoordinates_injective (x : M) {η θ : Form (M := M) I q V}
    (h : fiberCoordinates I η x = fiberCoordinates I θ x) : η x = θ x := by
  apply ContinuousAlternatingMap.ext
  intro v
  exact DFunLike.congr_fun h (fun i => tangentSpaceCastModel I x (v i))

theorem integralForm_apply : integralForm_applyType := by
  intro P' E' H' M' V' _ _ _ _ _ _ _ _ _ I' q' _ μ η x v hi
  letI := finiteDimensional_alternating (X := E') (V := V') q'
  letI := FiniteDimensional.complete ℝ (E' [⋀^Fin q']→L[ℝ] V')
  let L := ContinuousAlternatingMap.apply ℝ E' V' (fun i => tangentSpaceCastModel I' x (v i))
  exact (L.integral_comp_comm hi).symm

theorem coefficients_integralForm : coefficients_integralFormType := by
  intro P' E' H' M' V' _ _ _ _ _ _ _ I' q' _ _ _ μ η x z h
  let c := extChartAt I' x
  let y := c.symm z
  letI := finiteDimensional_alternating (X := E') (V := V') q'
  letI := FiniteDimensional.complete ℝ (E' [⋀^Fin q']→L[ℝ] V')
  let L := ContinuousAlternatingMap.compContinuousLinearMapCLM (ι := Fin q') (F := V')
    ((tangentSpaceCastModel I' y).toContinuousLinearMap.comp
      ((mfderivWithin 𝓘(ℝ, E') I' c.symm (range I') z).comp
        (tangentSpaceCastModel 𝓘(ℝ, E') z).symm.toContinuousLinearMap))
  exact (L.integral_comp_comm h).symm

section Compact

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]

variable [TopologicalSpace P] [CompactSpace P] [T2Space P] [BorelSpace P]
  {μ : Measure P} [IsFiniteMeasure μ] [IsManifold I ∞ M]

private theorem integrable_fiberCoordinates {η : P → Form (M := M) I q V} (x : M)
    (h : Integrable (fun p => coefficients I (η p) x (extChartAt I x x)) μ) :
    Integrable (fun p => fiberCoordinates I (η p) x) μ := by
  let L := ContinuousAlternatingMap.compContinuousLinearMapCLM (ι := Fin q) (F := V)
    ((mvfderiv I (extChartAt I x) x).comp (tangentSpaceCastModel I x).symm.toContinuousLinearMap)
  refine (L.integrable_comp h).congr (Eventually.of_forall fun p => ?_)
  change (coefficients I (η p) x (extChartAt I x x)).compContinuousLinearMap _ = _
  change ((coefficients I (η p) x (extChartAt I x x)).compContinuousLinearMap
    (mvfderiv I (extChartAt I x) x)).compContinuousLinearMap
      (tangentSpaceCastModel I x).symm.toContinuousLinearMap = _
  rw [coefficients_center_comp]
  rfl

theorem integrable_formFamily : integrable_formFamilyType := by
  intro P' E' H' M' V' _ _ _ _ _ _ _ I' q' _ _ _ _ _ _ _ _ μ' _ η h x
  exact integrable_fiberCoordinates x (integrable_of_partialSmooth (h x) (mem_extChartAt_target x))

theorem integralForm_add : integralForm_addType := by
  intro P' E' H' M' V' _ _ _ _ _ _ _ I' q' _ _ _ _ _ _ _ _ μ' _ η θ hη hθ
  funext x
  apply fiberCoordinates_injective (η := integralForm I' μ' (η + θ))
    (θ := integralForm I' μ' η + integralForm I' μ' θ)
  rw [fiberCoordinates_integral]
  change (∫ p, fiberCoordinates I' (η p) x + fiberCoordinates I' (θ p) x ∂μ') = _
  rw [integral_add (integrable_formFamily hη x) (integrable_formFamily hθ x)]
  rfl

theorem integralForm_smul : integralForm_smulType := by
  intro P' E' H' M' V' _ _ _ _ _ _ _ I' q' _ μ' c η
  funext x
  apply fiberCoordinates_injective (η := integralForm I' μ' (c • η))
    (θ := c • integralForm I' μ' η)
  rw [fiberCoordinates_integral]
  change (∫ p, c • fiberCoordinates I' (η p) x ∂μ') = _
  rw [integral_smul]
  rfl

private theorem integrated_coefficients {η : P → Form (M := M) I q V}
    (hη : HasPartialSmoothFormFamily I η) (x : M) :
    EqOn (coefficients I (integralForm I μ η) x)
      (fun z => ∫ p, coefficients I (η p) x z ∂μ) (extChartAt I x).target := by
  intro z _
  exact coefficients_integralForm η x z (integrable_formFamily hη _)

theorem isSmooth_integralForm : isSmooth_integralFormType := by
  intro P' E' H' M' V' _ _ _ _ _ _ _ I' q' _ _ _ _ _ _ _ _ μ' _ η hη x z hz
  letI := finiteDimensional_alternating (X := E') (V := V') q'
  have hs := integral_contDiffOn_and_iteratedFDerivWithin μ'
    (a := fun _ => 1) (uniqueDiffOn_extChartAt_target x) (hη x) continuous_const
  obtain ⟨U, g, hU, hzU, hg, heq, _⟩ := hs.1 z hz
  have hagree := integrated_coefficients (μ := μ') hη x
  have h : EqOn g (coefficients I' (integralForm I' μ' η) x)
      ((extChartAt I' x).target ∩ U) :=
    fun w hw => (by simpa only [one_smul] using heq hw :
      g w = ∫ p, coefficients I' (η p) x w ∂μ').trans (hagree hw.1).symm
  exact ⟨U, g, hU, hzU, hg, h, h ⟨hz, hzU⟩⟩

theorem pullback_integralForm : pullback_integralFormType := by
  intro P' E' H' M' V' F K N _ _ _ _ _ _ _ I' q' _ _ _ _ _ _ _ _ μ' _ _ _ _ _ _ J f η hη
  funext x
  letI := finiteDimensional_alternating (X := E') (V := V') q'
  letI := FiniteDimensional.complete ℝ (E' [⋀^Fin q']→L[ℝ] V')
  let T := ContinuousAlternatingMap.compContinuousLinearMapCLM (ι := Fin q') (F := V')
    ((tangentSpaceCastModel I' (f x)).toContinuousLinearMap.comp
      ((mfderiv J I' f x).comp (tangentSpaceCastModel J x).symm.toContinuousLinearMap))
  apply fiberCoordinates_injective (I := J) (η := pullback J I' f (integralForm I' μ' η))
    (θ := integralForm J μ' (fun p => pullback J I' f (η p)))
  rw [fiberCoordinates_integral]
  exact (T.integral_comp_comm (integrable_formFamily hη (f x))).symm

private theorem integral_extDerivWithin {s : Set E} {z : E}
    {f : P → E → E [⋀^Fin q]→L[ℝ] V}
    (hs : UniqueDiffOn ℝ s) (hz : z ∈ s)
    (hf : HasLocalPartialSmoothExtensions f s) :
    Integrable (fun p => extDerivWithin (f p) s z) μ ∧
    extDerivWithin (fun y => ∫ p, f p y ∂μ) s z =
      ∫ p, extDerivWithin (f p) s z ∂μ := by
  let W := E [⋀^Fin q]→L[ℝ] V
  letI : FiniteDimensional ℝ W := finiteDimensional_alternating q
  let C := continuousMultilinearCurryFin1 ℝ E W
  let A := (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E V).comp
    C.toContinuousLinearEquiv.toContinuousLinearMap
  have hc (g : E → W) :
      C (iteratedFDerivWithin ℝ 1 g s z) = fderivWithin ℝ g s z := by
    ext x
    simp only [C, continuousMultilinearCurryFin1_apply,
      iteratedFDerivWithin_one_apply (hs z hz)]
    rfl
  have hA (g : E → W) :
      A (iteratedFDerivWithin ℝ 1 g s z) = extDerivWithin g s z := by
    change ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E V
      (C (iteratedFDerivWithin ℝ 1 g s z)) = _
    rw [hc]
    rfl
  obtain ⟨hi, he⟩ := (integral_contDiffOn_and_iteratedFDerivWithin μ
    (a := fun _ => 1) hs hf continuous_const).2.2 1 z hz
  simp only [one_smul] at hi he
  letI : CompleteSpace W := FiniteDimensional.complete ℝ W
  have hiA := A.integrable_comp hi
  simp only [hA] at hiA
  exact ⟨hiA, by rw [← hA, he, ← A.integral_comp_comm hi]; simp only [hA]⟩

theorem exteriorDerivative_integralForm : exteriorDerivative_integralFormType := by
  intro P' E' H' M' V' _ _ _ _ _ _ _ I' q' _ _ _ _ _ _ _ _ μ' _ η hη
  have step (x : M') :
      Integrable (fun p => fiberCoordinates I' (exteriorDerivative I' (η p)) x) μ' ∧
      fiberCoordinates I' (exteriorDerivative I' (integralForm I' μ' η)) x =
        ∫ p, fiberCoordinates I' (exteriorDerivative I' (η p)) x ∂μ' := by
    let c := extChartAt I' x
    have hz : c x ∈ c.target := mem_extChartAt_target x
    let L := ContinuousAlternatingMap.compContinuousLinearMapCLM (ι := Fin (q' + 1)) (F := V')
      ((mvfderiv I' c x).comp (tangentSpaceCastModel I' x).symm.toContinuousLinearMap)
    letI := finiteDimensional_alternating (X := E') (V := V') (q' + 1)
    letI := FiniteDimensional.complete ℝ (E' [⋀^Fin (q' + 1)]→L[ℝ] V')
    obtain ⟨hi, he⟩ := integral_extDerivWithin (μ := μ')
      (uniqueDiffOn_extChartAt_target x) hz (hη x)
    refine ⟨L.integrable_comp hi, ?_⟩
    change L (extDerivWithin (coefficients I' (integralForm I' μ' η) x) c.target (c x)) =
      ∫ p, L (extDerivWithin (coefficients I' (η p) x) c.target (c x)) ∂μ'
    rw [extDerivWithin_congr' (integrated_coefficients hη x) hz, he, L.integral_comp_comm hi]
  refine ⟨fun x => (step x).1, ?_⟩
  funext x
  apply fiberCoordinates_injective (η := exteriorDerivative I' (integralForm I' μ' η))
    (θ := integralForm I' μ' (fun p => exteriorDerivative I' (η p)))
  rw [fiberCoordinates_integral]
  exact (step x).2

theorem isSmoothFamily_integralForm : isSmoothFamily_integralFormType := by
  intro P' E' H' M' V' B L R _ _ _ _ _ _ _ I' q' _ _ _ _ _ _ _ _ μ' _ _ _ _ _ _ _ D η h b x z hz
  letI := finiteDimensional_alternating (X := E') (V := V') q'
  have hInt (r : R) (y : M') : Integrable (fun p => fiberCoordinates I' (η p r) y) μ' := by
    let a := extChartAt D r
    let c := extChartAt I' y
    have hpoint := integrable_of_partialSmooth (μ := μ') (h r y)
      (show (a r, c y) ∈ a.target ×ˢ c.target from
        ⟨mem_extChartAt_target r, mem_extChartAt_target y⟩)
    rw [a.left_inv (mem_extChartAt_source r)] at hpoint
    exact integrable_fiberCoordinates y hpoint
  have hs := integral_contDiffOn_and_iteratedFDerivWithin μ' (a := fun _ => 1)
    ((uniqueDiffOn_extChartAt_target b).prod (uniqueDiffOn_extChartAt_target x))
    (h b x) continuous_const
  obtain ⟨U, g, hU, hzU, hg, heq, _⟩ := hs.1 z hz
  have hagree : EqOn g
      (fun w : B × E' => coefficients I' (integralForm I' μ'
        (fun p => η p ((extChartAt D b).symm w.1))) x w.2)
      (((extChartAt D b).target ×ˢ (extChartAt I' x).target) ∩ U) := by
    intro w hw
    have he := coefficients_integralForm (fun p => η p ((extChartAt D b).symm w.1)) x w.2
      (hInt _ _)
    simpa only [one_smul, he] using heq hw
  exact ⟨U, g, hU, hzU, hg, hagree, hagree ⟨hz, hzU⟩⟩

end Compact
end Manifold

instance formTimeMeasureFinite : IsFiniteMeasure formTimeMeasure := by
  refine ⟨?_⟩
  unfold formTimeMeasure formTimeMeasureValue
  rw [Measure.comap_apply _ Subtype.val_injective
    (fun s hs => (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr hs)
    _ MeasurableSet.univ, image_univ, Subtype.range_coe, Real.volume_Icc]
  exact ENNReal.ofReal_lt_top

theorem integralTimeForm_apply : integralTimeForm_applyType := by
  intro E H M V _ _ _ _ _ _ _ I q η x
  change fiberCoordinates I (integralForm I formTimeMeasure (fun t : FormTime => η t)) x =
    ∫ t in (0 : ℝ)..1, fiberCoordinates I (η t) x
  rw [fiberCoordinates_integral, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc]
  exact integral_subtype_comap (μ := volume) (s := Icc (0 : ℝ) 1)
    measurableSet_Icc (fun t => fiberCoordinates I (η t) x)

theorem integralTimeForm_smooth_and_exteriorDerivative :
    integralTimeForm_smooth_and_exteriorDerivativeType := by
  intro E H M V _ _ _ _ _ _ _ I q _ _ _ η h
  exact ⟨isSmooth_integralForm (μ := formTimeMeasure) h,
    (exteriorDerivative_integralForm (μ := formTimeMeasure) h).2⟩

end
end GeoEleven.Forms
