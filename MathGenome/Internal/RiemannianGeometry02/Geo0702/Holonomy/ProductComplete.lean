import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Complete
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.ProductGeometry
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.ProductComplete

set_option autoImplicit false

namespace Geo0702

open Set
open SmoothManifolds.MaximalFlowData
open P202.GeodesicData (Phase IsGeodesicOn)
open Specs.Geo0702.Holonomy.ProductGeometry (projections)
open Specs.Geo0702.Holonomy.ProductComplete (ProductComplete)
open private tangentEquiv tangentEquiv_apply from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.ProductGeometry

universe u

theorem product_complete : ProductComplete.{u} := by
  intro n m M N _ _ _ _ S T P hP g h G hG hg hh
  refine ⟨inferInstance, (complete_iff_geodesicallyComplete G).mpr ?_⟩
  intro w I q hq
  let w₁ : Phase S := ⟨w.1.1, (projections hP w.1 w.2).1⟩
  let w₂ : Phase T := ⟨w.1.2, (projections hP w.1 w.2).2⟩
  let F₁ := riemannianGeodesicFamily g
  let F₂ := riemannianGeodesicFamily h
  let q₁ := F₁.curve w₁
  let q₂ := F₂.curve w₂
  have h₁ := riemannianGeodesicFamily_spec g w₁
  have h₂ := riemannianGeodesicFamily_spec h w₂
  have d₁ : (F₁.interval w₁).carrier = univ := complete_geodesicDomain g hg w₁
  have d₂ : (F₂.interval w₂).carrier = univ := complete_geodesicDomain h hh w₂
  have hg₁ : IsGeodesicOn S (leviCivitaConnection g) univ q₁ :=
    d₁ ▸ h₁.2.2.1
  have hg₂ : IsGeodesicOn T (leviCivitaConnection h) univ q₂ :=
    d₂ ▸ h₂.2.2.1
  let join (v₁ : Phase S) (v₂ : Phase T) : Phase P :=
    ⟨(v₁.1, v₂.1), (tangentEquiv hP (v₁.1, v₂.1)).symm (v₁.2, v₂.2)⟩
  let r : ℝ → Phase P := fun t => join (q₁ t) (q₂ t)
  have hproj (t : ℝ) : projections hP (r t).1 (r t).2 = ((q₁ t).2, (q₂ t).2) := by
    rw [← tangentEquiv_apply]
    exact (tangentEquiv hP (r t).1).apply_symm_apply _
  have hfirst (t : ℝ) :
      (⟨(r t).1.1, (projections hP (r t).1 (r t).2).1⟩ : Phase S) = q₁ t := by
    rw [hproj]
  have hsecond (t : ℝ) :
      (⟨(r t).1.2, (projections hP (r t).1 (r t).2).2⟩ : Phase T) = q₂ t := by
    rw [hproj]
  have hr : IsGeodesicOn P (leviCivitaConnection G) univ r := by
    apply (Holonomy.ProductGeometry.geodesics_split hP hG
      (leviCivitaConnection_spec g) (leviCivitaConnection_spec h)
      (leviCivitaConnection_spec G) univ r).mpr
    rw [funext hfirst, funext hsecond]
    exact ⟨hg₁, hg₂⟩
  have hr0 : r 0 = w := by
    change join (q₁ 0) (q₂ 0) = w
    have h₁₀ : q₁ 0 = w₁ := h₁.2.1
    have h₂₀ : q₂ 0 = w₂ := h₂.2.1
    rw [h₁₀, h₂₀]
    change (⟨w.1, (tangentEquiv hP w.1).symm
      ((projections hP w.1 w.2).1, (projections hP w.1 w.2).2)⟩ : Phase P) = w
    rw [Prod.eta, ← tangentEquiv_apply, LinearEquiv.symm_apply_apply]
  let J : D13Unified.OpenTimeInterval :=
    { carrier := univ
      nonempty := univ_nonempty
      ordConnected := ordConnected_univ
      isOpen := isOpen_univ }
  exact subset_antisymm (subset_univ _) (hq.2.2.2 J r (mem_univ _) hr0 hr).1

end Geo0702
