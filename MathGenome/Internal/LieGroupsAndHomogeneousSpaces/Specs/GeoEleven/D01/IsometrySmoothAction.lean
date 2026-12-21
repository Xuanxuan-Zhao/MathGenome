import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.IsometryOrbitCharts

open scoped ContDiff Manifold Bundle
open Set
open Specs.GeoEleven.FrameCharts Specs.GeoEleven.IsometryFrames
open Specs.GeoEleven.IsometryFrameTopology
open _root_.GeoEleven

namespace Specs.GeoEleven.IsometrySmoothAction

/-- On the compact-open isometry group, the atlas transported from the
embedded frame orbit makes evaluation and composition jointly smooth. -/
noncomputable def isometrySmoothActionType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : RiemannianMetricData (M := M) 𝓘(ℝ, E)),
    LengthDistance.completeDef g →
    ∀ {h : IsOpen (frameSet E M)} (u : frameOpen h),
    let Iso := isometryGroupValue g
    letI : TopologicalSpace Iso := isometryCompactOpenTopologyValue g
    let O := range (frameJet (g := g) u)
    letI : ChartedSpace (E × (E →L[ℝ] E)) (frameOpen h) :=
      inferInstanceAs (ChartedSpace (ModelProd E (E →L[ℝ] E)) (frameOpen h))
    ∃ (A B : Submodule ℝ (E × (E →L[ℝ] E))) (orbitCharts : ChartedSpace A O)
      (groupCharts : ChartedSpace A Iso) (groupOps : Group Iso),
      letI := orbitCharts
      letI := groupCharts
      letI := groupOps
      IsSliceAtlas (E := E × (E →L[ℝ] E)) B O orbitCharts ∧
      IsManifold 𝓘(ℝ, A) ∞ O ∧
      IsManifold 𝓘(ℝ, A) ∞ Iso ∧
      T2Space Iso ∧ SecondCountableTopology Iso ∧
      (1 : Iso).val = Diffeomorph.refl 𝓘(ℝ, E) M ∞ ∧
      (∀ f k : Iso, (f * k).val = k.val.trans f.val) ∧
      (∀ f : Iso, (f⁻¹).val = f.val.symm) ∧
      (∃ j : Diffeomorph 𝓘(ℝ, A) 𝓘(ℝ, A) Iso O ∞,
        ∀ f : Iso, (j f).val = frameJet u f) ∧
      ContMDiff (𝓘(ℝ, A).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
        (fun p : Iso × M => p.1.val p.2) ∧
      ContMDiff (𝓘(ℝ, A).prod 𝓘(ℝ, A)) 𝓘(ℝ, A) ∞
        (fun p : Iso × Iso => p.1 * p.2)

end Specs.GeoEleven.IsometrySmoothAction
