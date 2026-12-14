import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.VolumeFirstVariation

set_option autoImplicit false

open scoped Topology CompactlySupported

namespace Specs.Geo0701.C0604

open _root_.SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.TangentBundleData SmoothManifolds.DensityIntegrationData
  SmoothManifolds.BoundaryData
  P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.GreenData
  P202.VolumeVariationData

universe u

/-- Proposition C06.04 with the induced metrics and the geometric data supplied
for each smooth variation. The same data enter the pointwise, compact, and
compactly supported formulas. -/
def firstVariationType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold m b N}
    (Q : SmoothVariation S T) (h : RiemannianMetric T),
    ∃ (g : ℝ → RiemannianMetric S)
      (C : Connection (tangentBundle S)) (K : Connection (tangentBundle T))
      (B : (p : M) → TangentSpace S p →ₗ[ℝ] TangentSpace S p →ₗ[ℝ]
        TangentSpace T (Q.map 0 p))
      (W : Field S) (ξ : (p : M) → TangentSpace T (Q.map 0 p))
      (bnd : BoundaryGeometry (g 0)),
      InducedMetrics Q h g ∧
      IsLeviCivita (g 0) C ∧ IsLeviCivita h K ∧
      IsSecondFundamentalForm h (Q.map 0) (initialImmersion Q) C K B ∧
      VariationDecomposition Q h W ξ ∧
      LocalDensityVariation Q h g C B W ξ ∧
      (∀ [_compact : CompactSpace M],
        ∃ (f : C_c(M, ℝ)) (q : C_c(intrinsicBoundary S, ℝ)),
          (∀ p, f p = normalIntegrand Q h (g 0) B ξ p) ∧
          (∀ p, q p = flux (g 0) bnd W p) ∧
          HasDerivAt (fun s => compactVolume (g s))
            (-P202.VolumeData.integral (g 0) f + P202.VolumeData.integral bnd.metric q) 0) ∧
      (CompactlySupportedVariation Q →
        (∃ L : Set M, IsCompact L ∧ ∀ᶠ s in 𝓝 (0 : ℝ),
          s ∈ Q.domain ∧ ∃ ρ : CompactDensity S,
            ρ.field = (fun p => P202.VolumeData.density (g s) p - P202.VolumeData.density (g 0) p) ∧
            (∀ p ∉ L, ρ.field p = 0) ∧
            localVolumeChange g s = P202.VolumeData.densityIntegral S ρ) ∧
        ∃ (f : C_c(M, ℝ)) (q : C_c(intrinsicBoundary S, ℝ)),
          (∀ p, f p = normalIntegrand Q h (g 0) B ξ p) ∧
          (∀ p, q p = flux (g 0) bnd W p) ∧
          HasDerivAt (localVolumeChange g)
            (-P202.VolumeData.integral (g 0) f + P202.VolumeData.integral bnd.metric q) 0)

end Specs.Geo0701.C0604
