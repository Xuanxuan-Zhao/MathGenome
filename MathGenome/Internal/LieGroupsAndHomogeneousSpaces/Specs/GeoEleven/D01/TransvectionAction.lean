import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.ComponentGeneration
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.IsometryLieGroup
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.TransvectionJets

open Set
open scoped ContDiff Manifold
open _root_.GeoEleven (RiemannianMetricData)

namespace Specs.GeoEleven.TransvectionAction

open AffineDefs ComponentGeneration GeodesicDefs GlobalSymmetryDefs IsometryFrames
open LeviCivitaBasic ParallelTransport

/-- The compact-open isometry group of a connected globally symmetric manifold
has a Lie group presentation whose identity component acts smoothly and
transitively. Along every global geodesic, the specified products of point
symmetries give a smooth one-parameter subgroup in this component. The
geodesic may have any speed, including zero. -/
noncomputable def transvectionActionType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : RiemannianMetricData (M := M) 𝓘(ℝ, E)),
    IsGloballySymmetricValue g →
    let Iso := isometryGroupValue g
    letI : TopologicalSpace Iso := isometryCompactOpenTopologyValue g
    ∃ (A : Submodule ℝ (E × (E →L[ℝ] E))) (charts : ChartedSpace A Iso) (ops : Group Iso),
      letI := charts
      letI := ops
      ∃ lie : LieGroup 𝓘(ℝ, A) ∞ Iso,
        letI := lie
        let G := component A Iso
        ∃ hOpen : IsOpen (G : Set Iso),
          let U : TopologicalSpace.Opens Iso := ⟨G, hOpen⟩
          letI : ChartedSpace A G := U.instChartedSpace
          FiniteDimensional ℝ A ∧ IsManifold 𝓘(ℝ, A) ∞ Iso ∧
          T2Space Iso ∧ SecondCountableTopology Iso ∧ LieGroup 𝓘(ℝ, A) ∞ G ∧
          (1 : Iso).val = Diffeomorph.refl 𝓘(ℝ, E) M ∞ ∧
          (∀ f k : Iso, (f * k).val = k.val.trans f.val) ∧
          (∀ f : Iso, (f⁻¹).val = f.val.symm) ∧
          ContMDiff (𝓘(ℝ, A).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
            (fun p : Iso × M => p.1.val p.2) ∧
          ContMDiff (𝓘(ℝ, A).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
            (fun p : G × M => p.1.val.val p.2) ∧
          (∀ p q : M, ∃ k : G, k.val.val p = q) ∧
          (∀ (s : M → Iso), (∀ p, IsPointSymmetryValue g p (s p)) →
            ∀ {C : AffineConnectionValue (M := M) 𝓘(ℝ, E)}, IsLeviCivitaValue g C →
            ∀ {γ : ℝ → M} {V : ∀ t, TangentSpace 𝓘(ℝ, E) (γ t)},
              IsGeodesicOnValue C γ V univ →
              ∃ τ : ℝ → G,
                τ 0 = 1 ∧ (∀ t u, τ (t + u) = τ t * τ u) ∧
                ContMDiff 𝓘(ℝ) 𝓘(ℝ, A) ∞ τ ∧
                (∀ t, (τ t).val.val = (s (γ 0)).val.trans (s (γ (t / 2))).val) ∧
                (∀ t r, (τ t).val.val (γ r) = γ (r + t)) ∧
                ∀ (t r : ℝ) (v : TangentSpace 𝓘(ℝ, E) (γ r)),
                  (show E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (τ t).val.val (γ r) v) =
                    transportValue C γ univ ⟨r, mem_univ _⟩ ⟨r + t, mem_univ _⟩ v)

end Specs.GeoEleven.TransvectionAction
