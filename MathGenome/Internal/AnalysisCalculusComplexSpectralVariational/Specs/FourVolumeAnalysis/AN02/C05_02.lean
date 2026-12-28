import MathGenome.Internal.MultivariableAnalysis.Specs.D04.C10.Reparametrization

noncomputable section
open scoped RealInnerProductSpace
namespace Specs.FourVolumeAnalysis.AN02.Patches
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C06.JordanRegions.Model
open Specs.D04.C10.PatchGeometryGram.Model Specs.D04.C10.AreaIntegral.Model
open Specs.D04.C10.Reparametrization

def rankCriterion : Prop :=
  ∀ {n : ℕ} {U : Set (E 2)} {φ : E 2 → E n},
    RegularPatch U φ ↔ IsOpen U ∧ ContDiffOn ℝ 1 φ U ∧
      ∀ x ∈ U, Module.finrank ℝ (LinearMap.range (fderiv ℝ φ x).toLinearMap) = 2

def scalarArea : Prop :=
  ∀ {n : ℕ} {U D : Set (E 2)} {φ : E 2 → E n},
    RegularPatch U φ → IsCompact D → Jordan D → D ⊆ U →
    ∀ f : φ '' D → ℝ, Continuous f →
      AreaIntegrable D φ f ∧
      areaIntegral D φ f = regionIntegral (fun x : D =>
        f (imagePoint D φ x) * Real.sqrt (patchGram φ x).det)

def densityThree : Prop :=
  ∀ {U : Set (E 2)} {φ : E 2 → E 3}, RegularPatch U φ →
    ∀ x ∈ U, Real.sqrt (patchGram φ x).det = ‖areaVector φ x‖ ∧
      areaVector φ x ≠ 0 ∧ IsUnitNormal (tangentPlane φ x) (unitNormal φ x)

def signedFlux : Prop :=
  ∀ {U D : Set (E 2)} {φ : E 2 → E 3},
    RegularPatch U φ → IsCompact D → Jordan D → D ⊆ U →
    ∀ F : φ '' D → E 3, Continuous F →
      FluxIntegrable D φ F ∧
      RegionIntegrable (fun x : D =>
        ⟪F (imagePoint D φ x), unitNormal φ x⟫ * patchJacobian φ x) ∧
      normalFluxIntegral D φ F (unitNormal φ) =
        regionIntegral (fun x : D => ⟪F (imagePoint D φ x), areaVector φ x⟫)

-- Reuse the library propositions for open partial homeomorphisms with
-- C¹ forward and inverse maps. Continuity is relative to the common image.
def changeOfParameters : Prop :=
  regular_compType ∧ jordan_imageType ∧ patchGram_compType ∧
  patchJacobian_compType ∧ area_substitutionType ∧ areaVector_compType ∧
  flux_reversingType ∧ fixed_normal_fluxType ∧ image_data_extensionType

-- A prescribed field along the parameters can distinguish different visits.
def transportedFlux : Prop :=
  ∀ {U : Set (E 2)} {φ : E 2 → E 3}, RegularPatch U φ →
    ∀ e : OpenPartialHomeomorph (E 2) (E 2),
    ContDiffOn ℝ 1 e e.source → ContDiffOn ℝ 1 e.symm e.target → e.target ⊆ U →
    ∀ {S : Set (E 2)}, IsCompact S → Jordan S → S ⊆ e.source →
    ∀ (F : E 3 → E 3) (N : E 2 → E 3),
    ((ContinuousOn F (φ '' (e '' S)) ∧ ContinuousOn N (e '' S)) ∨
      RegionIntegrable (fun x : e '' S =>
        ⟪F (φ x), N x⟫ * patchJacobian φ x)) →
    RegionIntegrable (fun x : S =>
      ⟪F (φ (e x)), N (e x)⟫ * patchJacobian (φ ∘ e) x) ∧
    RegionIntegrable (fun x : e '' S =>
      ⟪F (φ x), N x⟫ * patchJacobian φ x) ∧
    normalFluxIntegral S (φ ∘ e) (fun y => F y) (N ∘ e) =
      normalFluxIntegral (e '' S) φ (fun y => F y) N

end Specs.FourVolumeAnalysis.AN02.Patches
