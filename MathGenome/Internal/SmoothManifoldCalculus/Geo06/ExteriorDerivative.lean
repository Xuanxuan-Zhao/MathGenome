import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ExteriorDerivative
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.DifferentialForms
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.FormPullback
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Products
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch07.CornerNaturality

/-! The exterior derivative in ordinary and corner charts (GEO-06 C04.02). -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace Geo06.ExteriorDerivative

open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.BundleOperationsData SmoothManifolds.ExteriorData
  SmoothManifolds.ExteriorDerivativeData SmoothManifolds.CornerData
open Specs.Geo06.ExteriorDerivative
open scoped Topology

universe u

abbrev exteriorDerivative : exteriorDerivativeType.{u} := @exteriorDerivativeValue.{u}

theorem chart_formula : chart_formulaType.{u} := by
  intro n a M _ S C k ω hω
  exact SmoothManifolds.ExteriorDerivativeResults.chartDerivative_has C k ω hω

theorem coordinate_extension : coordinate_extensionType.{u} :=
  SmoothManifolds.ExteriorDerivativeResults.coordinate_formula_extension

theorem c1_continuous : c1_continuousType.{u} := by
  intro n a M _ S C k B ω hω
  exact SmoothManifolds.ExteriorDerivativeResults.c1_derivative_section_continuous C k B ω _
    hω (chart_formula C k ω hω)

theorem locality : localityType.{u} := by
  intro n a M _ S C k ω η hω hη p he
  exact SmoothManifolds.ExteriorDerivativeResults.derivative_locality C k ω η _ _
    (chart_formula C k ω hω) (chart_formula C k η hη) p he

theorem support : supportType.{u} := by
  intro n a M _ S C k ω hω
  exact SmoothManifolds.ExteriorDerivativeResults.derivative_support C k ω _
    (chart_formula C k ω hω)

theorem zero_dimension : zero_dimensionType.{u} := by
  intro a M _ S C k ω
  funext p
  let h := S.smoothStructure.property.1.1 p
  exact SmoothManifolds.ExteriorDerivativeResults.zero_dim_derivative C k ω
    (Classical.choose h) (Classical.choose_spec h).1 p (Classical.choose_spec h).2 |>.symm

theorem smooth_characterization : smooth_characterizationType.{u} := by
  intro n a M _ S C B
  open SmoothManifolds.ExteriorDerivativeResults in
  have hregular (k : ℕ) (ω : Field S k) (hω : IsForm (B k) ω) (r : ℕ∞) :
      IsRegularField C r k ω := smooth_regular C k (B k) ω r hω
  have hd (k : ℕ) (ω : Field S k) (hω : IsForm (B k) ω) :
      HasExteriorDerivative C ω (exteriorDerivative C k ω) :=
    chart_formula C k ω (hregular k ω hω 1)
  have hsm (k : ℕ) (ω : Field S k) (hω : IsForm (B k) ω) :
      IsForm (B (k+1)) (exteriorDerivative C k ω) :=
    SmoothManifolds.ExteriorDerivativeResults.derivative_smooth C k (B k) (B (k+1))
      ω _ hω (hd k ω hω)
  open SmoothManifolds.ExteriorDerivativeResults in
  have hD : DerivativeAxioms C B (exteriorDerivative C) := by
    refine ⟨hsm, ?_, ?_, ?_, ?_, ?_⟩
    · intro k α β hα hβ
      exact derivative_unique C k (α + β) _ _
        (hd _ _ (add_form C k (B k) α β hα hβ))
        (derivative_add C k α β _ _ (hregular k α hα 1) (hregular k β hβ 1)
          (hd k α hα) (hd k β hβ))
    · intro k r α hα
      have hα' := Geo06.DifferentialForms.smooth_iff_regular C k (B k) (r • α) |>.mpr
        (regularField_smul C k ⊤ r (hregular k α hα ⊤))
      exact derivative_unique C k (r • α) _ _ (hd _ _ hα')
        (derivative_smul C k r α _ (hregular k α hα 1) (hd k α hα))
    · intro f hf p
      exact congrFun (derivative_unique C 0 _ _ _
        (hd 0 _ (scalarField_form C (B 0) f hf)) (function_derivative C f hf)) p
    · intro k ω hω
      exact Euclidean.intrinsic_derivative_square C k ω _ _ (hregular k ω hω 2)
        (hd k ω hω) (hd (k+1) _ (hsm k ω hω))
    · intro k l α β hα hβ p
      have hw := Geo06.DifferentialForms.wedge_smooth C k l (B k) (B l) (B (k+l)) α β hα hβ
      exact CoefficientCalculus.intrinsic_derivative_leibniz C k l α β _ _ _
        (hregular k α hα 1) (hregular l β hβ 1) (hd k α hα) (hd l β hβ) (hd (k+l) _ hw) p
  exact ⟨hD, fun D h k ω hω =>
    SmoothManifolds.ExteriorDerivativeResults.axioms_unique C B _ D hD h k ω hω⟩

theorem exists_smooth_calculus : exists_smooth_calculusType.{u} := by
  intro n a M _ S
  obtain ⟨C, B, _⟩ := Geo06.DifferentialForms.exists_formBundles S
  exact ⟨C, B, (smooth_characterization C B).1⟩

theorem c1_naturality : c1_naturalityType.{u} := by
  intro n m a b M N _ _ S T C A f hf k ω hω
  let L := Specs.Geo06.TangentDifferential.differentialValue S T f hf
  have hL := Geo06.TangentDifferential.differential_spec S T f hf
  obtain ⟨hpull, hderiv⟩ :=
    SmoothManifolds.ExteriorDerivativeResults.c1_naturality S T C A f hf L hL k ω
      (exteriorDerivative A k ω) hω (chart_formula A k ω hω)
  exact ⟨hpull, SmoothManifolds.ExteriorDerivativeResults.derivative_unique C k _ _ _
    hderiv (chart_formula C k _ hpull)⟩

theorem smooth_naturality : smooth_naturalityType.{u} := by
  intro n m a b M N _ _ S T C A f hf k ω B E hω
  exact ⟨Geo06.FormPullback.pullback_smooth S T C A f hf
    (Specs.Geo06.TangentDifferential.differentialValue S T f hf)
    (Geo06.TangentDifferential.differential_spec S T f hf) k B E ω hω,
    (c1_naturality C A f hf k ω
      (SmoothManifolds.ExteriorDerivativeResults.smooth_regular A k E ω 1 hω)).2⟩

theorem open_restriction : open_restrictionType.{u} := by
  intro n a M _ S C s hs
  obtain ⟨R, hR, hmax, hi⟩ := SmoothManifolds.exists_openSubset_smoothManifold S s hs
  exact ⟨R, hi, hR, hmax, fun A k ω hω => c1_naturality A C Subtype.val hi k ω hω⟩

theorem orthant_extension : orthant_extensionType :=
  SmoothManifolds.ExteriorDerivativeResults.orthant_extension_independence

theorem orthant_naturality : orthant_naturalityType :=
  SmoothManifolds.ExteriorDerivativeResults.orthant_extDerivWithin_pullback

section Corners

open SmoothManifolds.CornerStokesData SmoothManifolds.CornerStokesResults

private theorem cornerForm_ext {n k : ℕ} {M : Type u} [TopologicalSpace M]
    {S : CornerManifold n M} {α β : Form S k} (h : α.field = β.field) : α = β := by
  cases α
  cases β
  cases h
  rfl

theorem corner_calculus : corner_calculusType.{u} := by
  intro n k M _ S ω hω
  let η := derivativeForm ω hω
  have hη : HasDerivative ω η := fun _ _ _ => rfl
  refine ⟨η, ⟨hη, derivative_continuous ω hω η hη, derivative_support ω η hη, ?_⟩, ?_⟩
  · intro r s hrs hs c hc p
    obtain ⟨U, hU, hp, F, hF, he⟩ := hs c hc p
    have h1 : (1 : ℕ∞) ≤ s := le_trans (by simp) hrs
    have hF' : ContDiffOn ℝ r (extDeriv F) U :=
      (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Euclidean n) ℝ).contDiff.comp_contDiffOn
        (hF.fderiv_of_isOpen hU (by exact_mod_cast hrs))
    exact ⟨U, hU, hp, extDeriv F, hF', fun q hq =>
      (hη c hc q).trans (ambientForm_extension_derivative ω c hc q U hU hq F
        (hF.of_le (by exact_mod_cast h1)) he) |>.symm⟩
  · intro ζ hζ
    apply cornerForm_ext
    funext c hc p
    exact (hζ.1 c hc p).trans (hη c hc p).symm

theorem corner_formula : corner_formulaType.{u} := by
  intro n k M _ S ω η hη c hc p U F hU hp hF he v
  obtain ⟨e, heval, hformula⟩ :=
    SmoothManifolds.ExteriorDerivativeResults.Euclidean.coefficient_alternating_bridge n k
  have hΦ : ContDiffOn ℝ 1 (fun x => e (F x)) U :=
    e.toContinuousLinearMap.contDiff.comp_contDiffOn hF
  have hEq (q : c.2.source) (hq : (c.2 q.val).val ∈ U) :
      e (F (c.2 q.val).val) = ω.field c hc q := by
    ext w
    exact (heval _ w).trans (he q hq w).symm
  rw [hη c hc p, ambientForm_extension_derivative ω c hc p U hU hp _ hΦ hEq,
    hformula F _ ((hF.contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_num)) v,
    SmoothManifolds.ExteriorDerivativeResults.Euclidean.differential_sum_eq_standard_map]
  rfl

theorem corner_naturality : corner_naturalityType.{u} := by
  intro n m k M N _ _ S T f hf ω η hω hη
  have h : η = derivativeForm ω hω := cornerForm_ext (by
    funext c hc p
    exact hη c hc p)
  subst η
  let α := cornerPullback hf ω
  let β := cornerPullback hf (derivativeForm ω hω)
  have hα := cornerPullback_regular hf ω hω
  have hβ : β = derivativeForm α hα := cornerPullback_exteriorDerivative hf ω hω
  refine ⟨α, β, ?_, ?_, hα, ?_⟩
  · intro c hc d hd p hp
    exact cornerPullback_in_chart hf ω c hc d hd p hp
  · intro c hc d hd p hp
    exact cornerPullback_in_chart hf (derivativeForm ω hω) c hc d hd p hp
  · rw [hβ]
    intro c hc p
    rfl

end Corners

end Geo06.ExteriorDerivative
