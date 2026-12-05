import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.DeRham.RelativeComparison
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.DeRham.ExactComparison
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.DeRham.OrdinaryIntegration
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.DeRham.RelativeCochains

/-! Relative de Rham and singular cochain comparisons at a compact set. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory HomologicalComplex TopologicalSpace
open P202.DeRhamComparison P202Specs.DeRhamComparison P202Specs.SmoothSingularComparison

universe u

namespace Top03.DeRham

open Specs.Top03.DeRham Top03Specs.DeRham.RelativeCochains

theorem relativeIntegration_square : RelativeIntegrationSquare.{u} := by
  intro n M _ S U
  exact ordinaryIntegration_natural (openManifold S U) S Subtype.val
    (openSubmanifold_inclusion_smooth S U)

theorem relativeIntegration_quasiIso : RelativeIntegrationQuasiIso.{u} := by
  intro n M _ S K h
  let U := compactComplementValue S K
  exact quasiIso_relativeConeMap (restrictFormsValue S U) (smoothOpenRestriction S U)
    (ordinaryIntegrationValue S) (ordinaryIntegrationValue (openManifold S U))
    h (ordinaryIntegration_quasiIso S) (ordinaryIntegration_quasiIso (openManifold S U))

private theorem restriction_quasiIso {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : Manifold n M) : QuasiIso (restriction S) := by
  rw [quasiIso_iff]
  intro q
  exact (quasiIsoAt_iff_isIso_homologyMap _ q).mpr
    (P202.SmoothSingularComparison.smoothSingularComparison.1 S q).2

theorem relativeComparison_quasiIso : RelativeComparisonQuasiIso.{u} := by
  intro n M _ S K
  let U := compactComplementValue S K
  have square := comparison_rows S U
  let comparison : ordinaryRow U ⟶ smoothRow S U :=
    { τ₁ := relativeComparison S U
      τ₂ := restriction S
      τ₃ := restriction (openManifold S U)
      comm₁₂ := square.1
      comm₂₃ := square.2.symm }
  exact quasiIso_left comparison
    (shortExact_of_degreewise_shortExact _ (ordinary_exact U))
    (shortExact_of_degreewise_shortExact _ (smooth_exact S U))
    (restriction_quasiIso S) (restriction_quasiIso (openManifold S U))

theorem relativeConePullback_square : RelativeConePullbackSquare.{u} := by
  intro n m M N _ _ S T U V f hf hUV
  change pullbackForms (openManifold T V) T Subtype.val _ ≫
      pullbackForms (openManifold S U) (openManifold T V) (mapOnOpen U V f hUV) _ =
    pullbackForms S T f hf ≫ pullbackForms (openManifold S U) S Subtype.val _
  rw [← pullbackForms_comp, ← pullbackForms_comp]
  rfl

/-- Commutativity on both coordinates gives commutativity of the cone maps. -/
private theorem coneMap_comm {A₀ B₀ A₁ B₁ A₂ B₂ A₃ B₃ : RealCochain.{u}}
    {r₀ : A₀ ⟶ B₀} {r₁ : A₁ ⟶ B₁} {r₂ : A₂ ⟶ B₂} {r₃ : A₃ ⟶ B₃}
    {f₀₁ : A₀ ⟶ A₁} {g₀₁ : B₀ ⟶ B₁} {f₁₃ : A₁ ⟶ A₃} {g₁₃ : B₁ ⟶ B₃}
    {f₀₂ : A₀ ⟶ A₂} {g₀₂ : B₀ ⟶ B₂} {f₂₃ : A₂ ⟶ A₃} {g₂₃ : B₂ ⟶ B₃}
    (h₀₁ : r₀ ≫ g₀₁ = f₀₁ ≫ r₁) (h₁₃ : r₁ ≫ g₁₃ = f₁₃ ≫ r₃)
    (h₀₂ : r₀ ≫ g₀₂ = f₀₂ ≫ r₂) (h₂₃ : r₂ ≫ g₂₃ = f₂₃ ≫ r₃)
    (hf : f₀₁ ≫ f₁₃ = f₀₂ ≫ f₂₃) (hg : g₀₁ ≫ g₁₃ = g₀₂ ≫ g₂₃) :
    relativeConeMap _ _ _ _ h₀₁ ≫ relativeConeMap _ _ _ _ h₁₃ =
      relativeConeMap _ _ _ _ h₀₂ ≫ relativeConeMap _ _ _ _ h₂₃ := by
  ext q x
  exact Prod.ext
    (congrArg (fun ψ : A₀ ⟶ A₃ => ψ.f q x.1) hf)
    (congrArg (fun ψ : B₀ ⟶ B₃ => ψ.f (q + (-1)) x.2) hg)

theorem relativeComparisons_natural : RelativeComparisonsNaturality.{u} := by
  intro n m M N _ _ S T K L f hf U V hUV hS hT h
  refine ⟨?_, (pair_pullback S T U V f hf hUV).2.2⟩
  exact coneMap_comm h hS hT (smoothOpenRestriction_natural S T U V f hf hUV)
    (ordinaryIntegration_natural S T f hf)
    (ordinaryIntegration_natural (openManifold S U) (openManifold T V) (mapOnOpen U V f hUV)
      (mapOnOpen_smooth S T U V f hf hUV))

theorem relativeComparisons_nested : RelativeComparisonsNested.{u} := by
  intro n M _ S K L hle U V hVU rs
  have hn := nested_restrictions S V U hVU
  have hf : restrictFormsValue S U ≫ restrictBetweenValue S U V hVU =
      𝟙 (formsValue S) ≫ restrictFormsValue S V := by
    rw [Category.id_comp]
    exact restrictForms_nested S U V hVU
  have hs : smoothOpenRestriction S U ≫ rs =
      𝟙 (smoothCochains S) ≫ smoothOpenRestriction S V := by
    rw [Category.id_comp]
    exact hn.2.2.1
  refine ⟨hf, hs, ?_, hn.2.2.2⟩
  intro hU hV
  exact coneMap_comm hf hV hU hs (by simp)
    (ordinaryIntegration_natural (openManifold S V) (openManifold S U)
      (openInclusionMap U V hVU) (openInclusionMap_smooth S U V hVU))

end Top03.DeRham
