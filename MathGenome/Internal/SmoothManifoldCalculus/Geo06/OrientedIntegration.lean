import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OrientedIntegration
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.DifferentialForms
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Integration.Global

/-! The oriented integral on the intrinsic exterior cotangent fibers. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace Geo06.OrientedIntegration

open Specs.Geo06.OrientedIntegration
open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentBundleData
  SmoothManifolds.BundleOperationsData SmoothManifolds.CovectorData SmoothManifolds.ExteriorData
  SmoothManifolds.FormPullbackData
open SmoothManifolds.LocalIntegrationData (IsContinuousTopForm)
open SmoothManifolds.ExteriorDerivativeData (IsContinuousField)

universe u v

abbrev CompactTopForm : CompactTopFormType.{u} := @CompactTopFormValue
abbrev coordinateIntegral : coordinateIntegralType.{u} := @coordinateIntegralValue
abbrev IsIntegral : IsIntegralType.{u} := @IsIntegralValue
abbrev IsLocalization : IsLocalizationType.{u, v} := @IsLocalizationValue
def integral : integralType.{u} := @integralValue

theorem exists_integral : exists_integralType.{u} :=
  SmoothManifolds.GlobalIntegrationResults.exists_integral

theorem integral_unique : integral_uniqueType.{u} :=
  @SmoothManifolds.GlobalIntegrationResults.integral_unique.{u}

theorem integral_spec : integral_specType.{u} := by
  intro n a M _ S o
  exact Classical.epsilon_spec (exists_integral S o).exists

set_option maxHeartbeats 1200000 in
private theorem top_coefficients_eq {n : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] {S : SmoothManifold n a M} (C : CotangentBundle S)
    (c : ModelChart n a M) (hc : c ∈ S.smoothStructure.val) (ω : Field S n)
    (p : c.source) (I : Index n n) :
    coefficients C n c hc ω p I =
      topCoefficient C.tangent.fiberCoordinates c hc p.val p.property ω := by
  have hI : I.val = Finset.univ :=
    I.val.eq_univ_of_card (I.prop.trans (Fintype.card_fin n).symm)
  have hmem (j : Fin n) : OrderEmbedding.id (Fin n) j ∈ I.val := by
    rw [hI]
    exact Finset.mem_univ _
  have horder : Set.powersetCard.ofFinEmbEquiv.symm I = OrderEmbedding.id (Fin n) :=
    (Set.powersetCard.ofFinEmbEquiv_symm_apply I).trans
      (Finset.orderEmbOfFin_unique' I.prop hmem).symm
  exact (Geo06.DifferentialForms.coefficients_evaluate C n c hc ω p I).trans
    (congrArg (fun e : Fin n ↪o Fin n =>
      evaluate _ n (ω p.val) (fun j => coordinateVector C.tangent.fiberCoordinates
        c hc p.val p.property (e j))) horder)

theorem continuous_top_form_iff : continuous_top_form_iffType.{u} := by
  intro n a M _ S C ω
  constructor
  · intro h c hc I
    simpa only [top_coefficients_eq C c hc ω] using h C.tangent.fiberCoordinates c hc
  · intro h K c hc
    let I : Index n n := ⟨Finset.univ, by simp⟩
    refine (h c hc I).congr (fun p => ?_)
    exact (top_coefficients_eq C c hc ω p I).trans
      (SmoothManifolds.LocalIntegrationResults.topCoefficient_coordinates_eq
        C.tangent.fiberCoordinates K c hc p.val p.property ω)

theorem coordinate_formula : coordinate_formulaType.{u} :=
  SmoothManifolds.LocalIntegrationResults.coordinate_formula

theorem coordinate_integrable : coordinate_integrableType.{u} :=
  SmoothManifolds.LocalIntegrationResults.integrable

theorem chart_independence : chart_independenceType.{u} :=
  SmoothManifolds.LocalIntegrationResults.chart_independence

theorem boundary_null : boundary_nullType.{u} :=
  SmoothManifolds.LocalIntegrationResults.boundary_null

theorem localization : localizationType.{u, v} :=
  SmoothManifolds.GlobalIntegrationResults.localization

theorem finite_localization : finite_localizationType.{u, v} := by
  classical
  intro n a M _ S o I hI s hs K ι c hc ρ ω hρ
  dsimp only
  obtain ⟨t, ht, _⟩ := SmoothManifolds.GlobalIntegrationResults.localization_decomposition c ρ ω hρ
  have hzero (i : ι) (hi : i ∉ t) :
      coordinateIntegral s K (c i) (hc i) (fun p => ρ i p • ω.field p) = 0 := by
    rw [ht i hi]
    exact SmoothManifolds.GlobalConstructionResults.coordinate_zero s K (c i) (hc i)
  refine ⟨t, hzero, (localization S o I hI s hs K c hc ρ ω hρ).trans ?_⟩
  apply finsum_eq_sum_of_support_subset
  intro i hi
  by_contra hit
  exact hi (hzero i hit)

theorem reversal : reversalType.{u} :=
  SmoothManifolds.GlobalIntegrationResults.reversal

theorem diffeomorphism_differential : diffeomorphism_differentialType.{u} :=
  @SmoothManifolds.GlobalIntegrationResults.diffeomorphism_differential.{u}

theorem diffeomorphism_form : diffeomorphism_formType.{u} :=
  SmoothManifolds.GlobalIntegrationResults.diffeomorphism_form

theorem component_sign : component_signType.{u} :=
  SmoothManifolds.GlobalIntegrationResults.component_sign

theorem substitution : substitutionType.{u} :=
  SmoothManifolds.GlobalIntegrationResults.substitution

theorem constant_sign_substitution : constant_sign_substitutionType.{u} :=
  SmoothManifolds.GlobalIntegrationResults.constant_sign_substitution

theorem diffeomorphism_pullback_eq : diffeomorphism_pullback_eqType.{u} := by
  intro n a b M N _ _ S T F E hE hf η
  have hdiff (p : M) :
      Specs.Geo06.TangentDifferential.differentialValue S T F.toEquiv hf p =
        (E p).toLinearMap := by
    obtain ⟨L, _, hL⟩ := SmoothManifolds.differential_exists S T F.toEquiv hf p
    exact (hL _ (SmoothManifolds.differential_spec S T F.toEquiv hf p)).trans (hL _ (hE p)).symm
  unfold Specs.Geo06.FormPullback.smoothPullbackValue
  rw [funext hdiff]

theorem zero_finite_sum : zero_finite_sumType.{u} :=
  SmoothManifolds.GlobalIntegrationResults.zero_finite_sum

theorem empty_integral : empty_integralType.{u} := by
  intro n a M _ _ S o I hI ω
  have hz : ω.field = (0 : ℝ) • ω.field := funext (fun p => isEmptyElim p)
  simpa using hI.2.1 0 ω ω hz

end Geo06.OrientedIntegration
