import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ClassicalStokesFormulas
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OrdinaryStokes
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.FormContraction
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Integration.EmbeddedAtlas
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Integration.ClassicalFormulas

/-! Green, outward flux and curl/circulation with compact support on the
domain of the form. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace Geo06.ClassicalStokesFormulas

open Specs.Geo06.ClassicalStokesFormulas
open SmoothManifolds.ModelData SmoothManifolds.AtlasData
  SmoothManifolds.TangentData SmoothManifolds.TangentBundleData SmoothManifolds.DifferentialData
  SmoothManifolds.BundleOperationsData SmoothManifolds.ExteriorData
  SmoothManifolds.ExteriorDerivativeData SmoothManifolds.FormPullbackData
  SmoothManifolds.LocalIntegrationData SmoothManifolds.GlobalIntegrationData
  SmoothManifolds.BoundaryData SmoothManifolds.OrientationData
  SmoothManifolds.BoundaryOrientationData SmoothManifolds.MetricVolumeData
  SmoothManifolds.ClassicalIntegralData SmoothManifolds.ClassicalBoundaryData
  SmoothManifolds.ClassicalData SmoothManifolds.EmbeddedData Set MeasureTheory
open SmoothManifolds.ClassicalResults
open scoped Topology BigOperators Matrix

theorem standard_ambient_exists : standard_ambient_existsType :=
  SmoothManifolds.standardEuclidean_exists

theorem one_form_support : one_form_supportType := by
  intro n a M _ S J A
  apply congrArg closure
  ext p
  change euclideanOneForm S (fun q => (J q).toLinearMap) A p ≠ 0 ↔ A p ≠ 0
  apply not_congr
  constructor
  · intro hz
    funext i
    have he := SmoothManifolds.ClassicalIntegralResults.euclideanOneForm_apply S
      (fun q => (J q).toLinearMap) A p ((J p).symm (frame n i))
    rw [hz, map_zero, LinearMap.zero_apply] at he
    simpa [frame, Pi.single_apply] using he.symm
  · intro hz
    simp [euclideanOneForm, hz]

theorem flux_form_support : flux_form_supportType := by
  intro n a M _ S J X
  apply congrArg closure
  ext p
  change euclideanFluxForm S (fun q => (J q).toLinearMap) X p ≠ 0 ↔ X p ≠ 0
  apply not_congr
  constructor
  · intro hz
    funext i
    let v := fun j => (J p).symm (i.removeNth (frame (n+1)) j)
    have he := euclideanFluxForm_evaluate S (fun q => (J q).toLinearMap) X p v
    rw [hz, map_zero, zero_apply] at he
    have h : SmoothManifolds.ClassicalData.volume (n+1) (Fin.cons (X p) (i.removeNth (frame (n+1)))) = 0 := by
      simpa [v] using he.symm
    let X' : Euclidean (n+1) → Euclidean (n+1) := fun _ => X p
    have hi := flux_omitted_coefficient n X' (0 : Euclidean (n+1)) i
    change SmoothManifolds.ClassicalData.volume (n+1) (Fin.cons (X p) (i.removeNth (frame (n+1)))) =
      (-1 : ℝ)^i.val * X p i at hi
    rw [h] at hi
    exact (mul_eq_zero.mp hi.symm).resolve_left (pow_ne_zero _ (by norm_num))
  · intro hz
    simp [euclideanFluxForm, hz]

theorem flux_is_contraction : flux_is_contractionType := by
  intro n a M _ S C J X
  funext p
  letI := (SmoothManifolds.tangent_dimension S p).1
  apply (SmoothManifolds.ExteriorAlgebraResults.alternating_interpretation (TangentSpace S p) n).1
  ext v
  change evaluate (TangentSpace S p) n
      (Specs.Geo06.FormContraction.contractionValue C (fun q => (J q).symm (X q)) (n+1)
        (euclideanVolumeForm S (fun q => (J q).toLinearMap)) p) v =
    evaluate (TangentSpace S p) n (euclideanFluxForm S (fun q => (J q).toLinearMap) X p) v
  rw [Geo06.FormContraction.contraction_apply, euclideanVolumeForm_evaluate, euclideanFluxForm_evaluate]
  congr 1
  funext i
  exact Fin.cases ((J p).apply_symm_apply (X p)) (fun _ => rfl) i

open SmoothManifolds.ClassicalBoundaryResults SmoothManifolds.FrontierConstraints
open Specs.D13Unified.Ch21.Collar (realLift)

open scoped ContDiff in
theorem planar_boundary_winding : planar_boundary_windingType := by
  classical
  intro a T hT d S hd
  obtain ⟨B, J, K, o, b, ν, τ, w, hB, hJ, ho, hb, _, hτ, hw⟩ :=
    planar_boundary_unit_tangent T hT d S hd
  have hK (p : intrinsicBoundary S) := (hw p).1
  have hout (p : intrinsicBoundary S) := (hw p).2.2.1
  refine ⟨B, J, K, o, b, hB, hJ, ho, hb, hK, ?_⟩
  intro p hpcompact
  cases a with
  | euclidean =>
    have : False := by simpa only [SmoothManifolds.intrinsicBoundary_euclidean, mem_empty_iff_false] using p.property
    exact this.elim
  | halfSpace =>
    let j := fun q : intrinsicBoundary S => q.val.val
    let C := j '' connectedComponent p
    let : LocallyPathConnectedSpace (intrinsicBoundary S) :=
      SmoothManifolds.TopologicalManifold.locallyPathConnectedSpace B.topologicalManifold
    have hj : Topology.IsEmbedding j := Topology.IsEmbedding.subtypeVal.comp
      Topology.IsEmbedding.subtypeVal
    have hfront : range j = frontier d := by
      rw [← (SmoothManifolds.RegularDomains.regular_domain_inclusion_topology
        SmoothManifolds.RegularDomains.regular_domain_topology T d S
        (SmoothManifolds.intrinsicBoundary_euclidean T) hd).2]
      ext x
      exact ⟨fun ⟨q, hq⟩ => ⟨q.val, q.property, hq⟩,
        fun ⟨q, hq, heq⟩ => ⟨⟨q, hq⟩, heq⟩⟩
    have hCfront : C ⊆ frontier d := hfront ▸ image_subset_range j _
    have hother : IsClosed (frontier d \ C) := by
      rw [← hfront, ← image_compl_eq_range_sdiff_image hj.injective]
      apply hj.isInducing.isClosedMap (hfront.symm ▸ isClosed_frontier)
      exact isOpen_connectedComponent.isClosed_compl
    have hjemb := natural_boundary_embedding S T Subtype.val hd.2 B hB
    have hCcompact : IsCompact C := hpcompact.image hj.continuous
    have hCnonempty : C.Nonempty := ⟨j p, p, mem_connectedComponent, rfl⟩
    have hCconn : IsPreconnected C := isConnected_connectedComponent.isPreconnected.image _
      hj.continuous.continuousOn
    have hpre (x : C) : ∃ q : intrinsicBoundary S, q ∈ connectedComponent p ∧ j q = x.val :=
      x.property
    choose pre hpreMem hpreEq using hpre
    obtain ⟨F, hF, hFC⟩ := CompactSmoothExtension.smooth_extension_of_local C hCcompact
      (fun x => τ (pre x)) (by
        intro x
        obtain ⟨U, hU, hxU, G, hG, hGeq⟩ :=
          embedded_vector_local_extension B T hT j hjemb τ hτ (pre x)
        refine ⟨U, hU, hpreEq x ▸ hxU, G, hG, ?_⟩
        intro y hy
        simpa only [hpreEq y] using hGeq (pre y) ((hpreEq y).symm ▸ hy))
    have hFτ (q : intrinsicBoundary S) (hq : q ∈ connectedComponent p) : F (j q) = τ q := by
      let x : C := ⟨j q, q, hq, rfl⟩
      exact (hFC x).trans (congrArg τ (hj.injective (hpreEq x)))
    have hFreg : ∀ x ∈ C, F x ≠ 0 := by
      rintro _ ⟨q, hq, rfl⟩ hz
      have hunit := (hw q).2.2.2.2.1
      rw [← hFτ q hq, hz, zero_dotProduct] at hunit
      exact zero_ne_one hunit
    have hlocal : ∀ x ∈ C, ∃ (U : Set (Euclidean 2)) (f : Euclidean 2 → ℝ),
        IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ 1 f U ∧
        (∀ y ∈ U, y ∈ C ↔ f y = 0) ∧
        Function.Surjective (fderiv ℝ f x) ∧
        ∀ y ∈ U, y ∈ C → (fderiv ℝ f y) (F y) = 0 := by
      rintro _ ⟨q, hq, rfl⟩
      obtain ⟨U, f, hU, hqU, hf, heq, hreg⟩ :=
        regular_domain_frontier_local_equation T hT d S hd q (J q.val) (hJ q.val)
      let V := U \ (frontier d \ C)
      have hqC : j q ∈ C := ⟨q, hq, rfl⟩
      refine ⟨V, f, hU.sdiff hother, ⟨hqU, fun h => h.2 hqC⟩,
        (hf.mono sdiff_subset).of_le (by simp), ?_,
        scalar_linear_surjective_of_ne_zero _ (hreg _ hqU), ?_⟩
      · intro y hy
        rw [← heq y hy.1]
        exact ⟨fun h => hCfront h, fun h => Classical.byContradiction fun h' => hy.2 ⟨h, h'⟩⟩
      · rintro _ hy ⟨r, hr, rfl⟩
        rw [hFτ r hr, ← (hw r).2.2.2.2.2.1]
        exact boundary_tangent_annihilates_frontier_equation
          T hT d S hd B hB J hJ K hK hU f hf heq r hy.1 (w r)
    let e : Euclidean 2 ≃L[ℝ] (ℝ × ℝ) := (LinearEquiv.finTwoArrow ℝ ℝ).toContinuousLinearEquiv
    obtain ⟨l, γ, hl, hγ, htrace, hpath⟩ :=
      BoundaryParametrization.regular_embedded_loop_of_global_tangent_field
        e F (hF.of_le (by simp)) hCnonempty hCcompact hCconn hFreg hlocal
    change range γ = planeComplexEquiv '' C at htrace
    have hvel (t : ℝ) : ∃ (q : intrinsicBoundary S) (v : TangentSpace B q),
        q ∈ connectedComponent p ∧ realLift γ t = planeComplexEquiv (j q) ∧
        HasDerivAt (realLift γ) (planeComplexEquiv (J q.val (K q v))) t ∧
        IsPositive (b.val q) (exteriorPower.ιMulti ℝ 1 ![v]) := by
      obtain ⟨hmem, hder⟩ := hpath t
      change planeComplexEquiv.symm (realLift γ t) ∈ C at hmem
      obtain ⟨q, hq, heq⟩ := hmem
      have hpoint : realLift γ t = planeComplexEquiv (j q) := by
        rw [heq, planeComplexEquiv.apply_symm_apply]
      change HasDerivAt (fun s => planeComplexEquiv.symm (realLift γ s))
        (l • F (planeComplexEquiv.symm (realLift γ t))) t at hder
      have hd' : HasDerivAt (fun s => planeComplexEquiv.symm (realLift γ s))
          (l • F (j q)) t := by
        rw [heq]
        exact hder
      have hc := planeComplexEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hd'
      refine ⟨q, l • w q, hq, hpoint, ?_, ?_⟩
      · simpa only [map_smul, hFτ q hq, (hw q).2.2.2.2.2.1, Function.comp_def,
          ContinuousLinearEquiv.coe_coe, planeComplexEquiv.apply_symm_apply] using hc
      · have hscale : exteriorPower.ιMulti ℝ 1 ![l • w q] =
            l • exteriorPower.ιMulti ℝ 1 ![w q] := by
          apply (exteriorPower.oneEquiv ℝ (TangentSpace B q)).injective
          simp
        obtain ⟨hne, hray⟩ := (hw q).2.2.2.2.2.2
        rw [hscale, ← hray]
        exact (SmoothManifolds.OrientationResults.positive_iff_pos_smul _ hne _).mpr ⟨l, hl, rfl⟩
    refine ⟨γ, hγ, htrace, hvel, ?_⟩
    obtain ⟨q, v, _, hpoint, hder, hpos⟩ := hvel 0
    have hvelocity : ∃ (q : intrinsicBoundary S) (v : TangentSpace B q),
        γ (Specs.D13Unified.Ch21.Collar.q 0) = planeComplexEquiv q.val.val ∧
        deriv (realLift γ) 0 = planeComplexEquiv (J q.val (K q v)) ∧
        IsPositive (b.val q) (exteriorPower.ιMulti ℝ 1 ![v]) :=
      ⟨q, v, hpoint, hder.deriv, hpos⟩
    simpa only [htrace] using PlanarLoopBridge.regular_positive_boundary_loop_jordan
      T hT d S hd hd.1 B hB o b hb J hJ K hK ν hout ho C hCfront hother γ hγ htrace hvelocity

theorem green_compact_domain : green_compact_domainType :=
  SmoothManifolds.ClassicalResults.green_theorem

theorem green_theorem : green_theoremType := by
  classical
  intro a T hT d S hreg P Q hP hQ A f
  obtain ⟨C⟩ := Geo06.CotangentBundles.exists_cotangent S
  obtain ⟨D⟩ := Geo06.DifferentialForms.exists_formBundle C 2
  obtain ⟨B, J, K, o, b, hB, hJ, ho, hb, hleft⟩ :=
    SmoothManifolds.ClassicalBoundaryResults.planar_boundary_left T hT d S hreg
  obtain ⟨Cb⟩ := Geo06.CotangentBundles.exists_cotangent B
  have hK := fun p => (hleft p).1
  have hA : LocallyContDiffOn 1 d A := by
    apply SmoothManifolds.ClassicalIntegralResults.coefficientwise_local_extensions 1 Subtype.val
    intro i
    fin_cases i
    · exact hP
    · exact hQ
  let W := extendVector d A
  have hW : LocallyContDiffOn 1 d (fun p => W p.val) := by
    simpa only [W, extendVector_coe] using hA
  choose L F hL hF hJF using hJ
  have heJ : (fun p => (F p).toLinearMap.comp (L p)) = fun p => (J p).toLinearMap :=
    funext (fun p => (hJF p).symm)
  have hparam := SmoothManifolds.ClassicalIntegralResults.regular_domain_parametrizations T hT d S hreg
  let ω := euclideanOneForm S (fun p => (J p).toLinearMap) A
  have hω : IsRegularField C 1 1 ω := by
    rw [show ω = euclideanOneForm S (fun p => (F p).toLinearMap.comp (L p)) A by rw [heJ]]
    exact (SmoothManifolds.ClassicalIntegralResults.euclidean_oneform_regular S C Subtype.val hparam
      A hA T hT L hL F hF).1
  have hd := Geo06.ExteriorDerivative.chart_formula C 1 ω hω
  have hd' : HasExteriorDerivative C
      (euclideanOneForm S (fun p => (F p).toLinearMap.comp (L p)) (fun p => W p.val))
      (Specs.Geo06.ExteriorDerivative.exteriorDerivativeValue C 1 ω) := by
    simpa only [heJ, W, extendVector_coe] using hd
  have hformula := domain_green_derivative T hT d S hreg C L hL F hF W hW _ hd'
  rw [heJ] at hformula
  refine ⟨C, B, J, K, o, b, hB, fun p => ⟨L p, F p, hL p, hF p, hJF p⟩, ho, hb, hK,
    fun p => (hleft p).2, hformula, ?_⟩
  intro hcompact
  have hAc : IsCompact (sectionSupport A) := (one_form_support S J A) ▸ hcompact
  have hf : Continuous f :=
    local_extension_green_continuous d W (regular_domain_uniqueDiffOn T hT d S hreg) hW
  have hfc : IsCompact (sectionSupport f) := by
    refine hAc.of_isClosed_subset (show IsClosed (sectionSupport f) from isClosed_closure) ?_
    simpa only [f, W, extendVector_coe] using greenWithin_restriction_support d W
  have hpositive p v : IsPositive (o.val p) v ↔
      0 < pairing p (euclideanVolumeForm S (fun p => (F p).toLinearMap.comp (L p)) p) v := by
    rw [heJ, euclideanVolume_pairing]
    exact ho p v
  have hdvol : HasExteriorDerivative C ω
      (scalarVolume f (euclideanVolumeForm S (fun p => (F p).toLinearMap.comp (L p)))) := by
    rwa [heJ, ← hformula]
  obtain ⟨hi, hmain⟩ := domain_integral_from_derivative T hT d S hreg C D B Cb
    hB o b hb L hL F hF hpositive K hK ω hω hcompact f hf hdvol hfc
  refine ⟨hi, ?_⟩
  obtain ⟨η, β, hη, hβ, hηint, hβint⟩ := hmain _ _
    (Geo06.OrientedIntegration.integral_spec o) (Geo06.OrientedIntegration.integral_spec b)
  rw [heJ] at hη
  have hβfield := hβ.trans (pullback_euclideanOneForm S B Subtype.val K
    (fun p => (J p).toLinearMap) A)
  refine ⟨η, β, hη, hβfield, hηint, hβint, ?_⟩
  intro s hs Fb ι c hc ρ hρ
  rw [hβint, Geo06.OrientedIntegration.localization B b _
    (Geo06.OrientedIntegration.integral_spec b) s hs Fb c hc ρ β hρ]
  apply finsum_congr
  intro i
  have he : (fun p => ρ i p • β.field p) =
      euclideanOneForm B (fun p => (J p.val).toLinearMap.comp (K p))
        (fun p => ρ i p • A p.val) := by
    rw [hβfield]
    funext p
    apply (exteriorPower.oneEquiv ℝ (Module.Dual ℝ (TangentSpace B p))).injective
    simp only [map_smul, euclideanOneForm, LinearEquiv.apply_symm_apply,
      Finset.smul_sum, smul_smul, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
  rw [he, coordinateIntegral, SmoothManifolds.ClassicalIntegralResults.line_coefficient]

theorem divergence_theorem : divergence_theoremType := by
  classical
  intro n a T hT d S hreg X hX
  obtain ⟨C⟩ := Geo06.CotangentBundles.exists_cotangent S
  obtain ⟨D⟩ := Geo06.DifferentialForms.exists_formBundle C (n+1)
  obtain ⟨G, hd, hb⟩ := divergence_differential T hT d S hreg C X hX
  let J := fun p => (G.ambient p).toLinearMap
  let ω := euclideanFluxForm S J X
  let W := extendVector d X
  let f : d → ℝ := fun p => divergenceWithin d W p.val
  choose L F hL hF hJF using G.ambient_differential
  have heJ : (fun p => (F p).toLinearMap.comp (L p)) = J :=
    funext (fun p => (hJF p).symm)
  have hparam := SmoothManifolds.ClassicalIntegralResults.regular_domain_parametrizations T hT d S hreg
  have hω : IsRegularField C 1 n ω := by
    rw [show ω = euclideanFluxForm S (fun p => (F p).toLinearMap.comp (L p)) X by rw [heJ]]
    exact (SmoothManifolds.ClassicalIntegralResults.euclidean_flux_regular S C Subtype.val hparam
      X hX T hT L hL F hF).1
  have hformula := SmoothManifolds.ExteriorDerivativeResults.derivative_unique C n ω _ _
    (Geo06.ExteriorDerivative.chart_formula C n ω hω) hd
  refine ⟨C, G, hformula, hb, ?_⟩
  intro hcompact
  have hXc : IsCompact (sectionSupport X) := (flux_form_support S G.ambient X) ▸ hcompact
  have hW : LocallyContDiffOn 1 d (fun p => W p.val) := by
    simpa only [W, extendVector_coe] using hX
  have hf : Continuous f :=
    local_extension_divergence_continuous d W (regular_domain_uniqueDiffOn T hT d S hreg) hW
  have hfc : IsCompact (sectionSupport f) := by
    refine hXc.of_isClosed_subset (show IsClosed (sectionSupport f) from isClosed_closure) ?_
    simpa only [f, W, extendVector_coe] using divergenceWithin_restriction_support d W
  have hpositive p v : IsPositive (G.orientation.val p) v ↔
      0 < pairing p (euclideanVolumeForm S (fun p => (F p).toLinearMap.comp (L p)) p) v := by
    rw [heJ, euclideanVolume_pairing]
    exact G.standard p v
  have hdvol : HasExteriorDerivative C ω
      (scalarVolume f (euclideanVolumeForm S (fun p => (F p).toLinearMap.comp (L p)))) := by
    rw [heJ]
    exact hd
  obtain ⟨hi, hmain⟩ := domain_integral_from_derivative T hT d S hreg C D G.boundary
    G.cotangent G.natural G.orientation G.boundaryOrientation G.induced
    L hL F hF hpositive G.inclusion G.differential ω hω hcompact f hf hdvol hfc
  refine ⟨hi, ?_⟩
  obtain ⟨η, β, hη, hβ, hηint, hβint⟩ := hmain _ _
    (Geo06.OrientedIntegration.integral_spec G.orientation)
    (Geo06.OrientedIntegration.integral_spec G.boundaryOrientation)
  rw [heJ] at hη
  have heβ := hβ.trans hb
  refine ⟨η, β, hη, heβ, hηint, hβint, ?_⟩
  intro Fb ι c hc ρ hρ
  rw [hβint]
  exact metric_integral_localization G.cotangent G.formBundle G.metric G.boundaryOrientation
    G.area G.metric_area (fun p => (G.ambient p.val).toLinearMap.comp (G.inclusion p))
    (fun p v w => by rw [G.induced_metric]; rfl) (fun p => X p.val ⬝ᵥ G.normal p) β heβ _
    (Geo06.OrientedIntegration.integral_spec G.boundaryOrientation) Fb c hc ρ hρ

open SmoothManifolds.EmbeddedAtlasData SmoothManifolds.EmbeddedCalculusData
open SmoothManifolds.FiniteRegularityData

theorem induced_inclusion_embedding : induced_inclusion_embeddingType := by
  intro n N a M S hS T hT
  have hj := SmoothManifolds.EmbeddedAtlasResults.induced_fullRank S hS
  have hs := (SmoothManifolds.embedded_differential_exists S (ambientInclusion M) hj T hT).1
  have he : Topology.IsEmbedding (ambientInclusion M) :=
    (piCoordinates N).toHomeomorph.isEmbedding.comp Topology.IsEmbedding.subtypeVal
  refine ⟨hs, he.injective, ?_, he.toHomeomorph, fun _ => rfl⟩
  intro p
  obtain ⟨c, hc, hp⟩ := S.smoothStructure.property.1.1 p
  have hs1 := SmoothManifolds.manifoldContDiff_of_le (⊤ : ℕ∞) 1 _ _
    (ambientInclusion M) (by simp) hs
  apply ((SmoothManifolds.MapClasses.chart_invariants S T (ambientInclusion M) hs1 p
    c (euclideanChart N) hc hT hp (mem_univ _)).2.1).mpr
  have hraw : IsRawEmbeddedChart c := by
    change c ∈ {e | IsRawEmbeddedChart e}
    rwa [hS] at hc
  obtain ⟨V, H, hV, hpV, hH, heq, hinj⟩ := hraw p hp
  have hd := ((hH.contDiffAt (hV.mem_nhds hpV)).differentiableAt (by simp)).hasFDerivAt
  have hdc : chartDerivative c (euclideanChart N) (ambientInclusion M) p =
      fderiv ℝ H (c p).val :=
    SmoothManifolds.FiniteRegularity.coordinateDerivative_eq c _ p hp _ ⟨H, hd, heq⟩
  rwa [hdc]

theorem surface_stokes : surface_stokesType := by
  intro a M _ S T j hT hj o U hU hjU A hA
  obtain ⟨C⟩ := Geo06.CotangentBundles.exists_cotangent S
  obtain ⟨D⟩ := Geo06.DifferentialForms.exists_formBundle C 2
  obtain ⟨L, F, B, Cb, b, K, hL, hF, hB, hb, hK,
    g, vol, ν, hg, hvol, hνsmooth, hν, hcross, hd, heval, hstokes⟩ :=
    classical_surface_stokes S T j hT hj o C D U hU (fun p => hjU (mem_univ p)) A hA
  let J := fun p => (F p).toLinearMap.comp (L p)
  refine ⟨C, D, J, B, b, K, g, vol, ν, fun p => ⟨L p, F p, hL p, hF p, rfl⟩,
    hB, hb, hK, hg, hvol, hνsmooth, hν, hcross, hd, heval, ?_, ?_, ?_⟩
  · exact pullback_euclideanOneForm S B Subtype.val K J (fun p => A (j p))
  · intro p w
    rw [SmoothManifolds.ClassicalIntegralResults.evaluate_one, SmoothManifolds.ClassicalIntegralResults.euclideanOneForm_apply]
    rfl
  · intro hc
    exact hstokes (Or.inr hc) _ _
      (Geo06.OrientedIntegration.integral_spec o) (Geo06.OrientedIntegration.integral_spec b)

theorem green_form : green_formType := SmoothManifolds.ClassicalResults.green_form
theorem divergence_form : divergence_formType := SmoothManifolds.ClassicalResults.divergence_form
theorem curl_form : curl_formType := SmoothManifolds.ClassicalResults.curl_form

end Geo06.ClassicalStokesFormulas
