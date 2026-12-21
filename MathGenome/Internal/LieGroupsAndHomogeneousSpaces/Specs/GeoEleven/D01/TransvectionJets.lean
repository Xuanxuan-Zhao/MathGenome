import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.SymmetricComplete
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.ParallelTransport

open Set
open scoped ContDiff Manifold

namespace Specs.GeoEleven.TransvectionJets

open _root_.GeoEleven (RiemannianMetricData)
open AffineDefs GeodesicDefs GlobalSymmetryDefs LeviCivitaBasic RiemannianDefs

/-- At reflected times, the differential of a point symmetry negates a parallel
field. In the second equality both tangent vectors are expressed in the common
underlying model type, with the base points identified by the first equality. -/
def pointSymmetry_parallelType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M],
  ∀ {g : RiemannianMetricData (M := M) 𝓘(ℝ, E)}
    {C : AffineConnectionValue (M := M) 𝓘(ℝ, E)}, IsLeviCivitaValue g C →
    ∀ {γ : ℝ → M} {V : ∀ t, TangentSpace 𝓘(ℝ, E) (γ t)},
      IsGeodesicOnValue C γ V univ →
      ∀ {a : ℝ} {s : RiemannianIsometryValue g g}, IsPointSymmetryValue g (γ a) s →
        ∀ {W : ∀ t, TangentSpace 𝓘(ℝ, E) (γ t)}, ParallelAlongOnValue C γ W univ →
          ∀ r : ℝ, s.val (γ r) = γ (2 * a - r) ∧
            (show E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) s.val (γ r) (W r)) = -W (2 * a - r)

/-- The transvections translate the whole geodesic and act on its tangent fibers
by Levi-Civita parallel transport. The family of point symmetries can be chosen
from global symmetry. The conclusion holds at every geodesic speed. -/
def transvectionJetsType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M],
  ∀ {g : RiemannianMetricData (M := M) 𝓘(ℝ, E)}
    {C : AffineConnectionValue (M := M) 𝓘(ℝ, E)}, IsLeviCivitaValue g C →
    ∀ (s : M → RiemannianIsometryValue g g), (∀ p, IsPointSymmetryValue g p (s p)) →
    ∀ {γ : ℝ → M} {V : ∀ t, TangentSpace 𝓘(ℝ, E) (γ t)},
      IsGeodesicOnValue C γ V univ →
      ∃ τ : ℝ → RiemannianIsometryValue g g,
        (∀ t, (τ t).val = (s (γ 0)).val.trans (s (γ (t / 2))).val) ∧
        (∀ t r, (τ t).val (γ r) = γ (r + t)) ∧
        (∀ (t r : ℝ) (v : TangentSpace 𝓘(ℝ, E) (γ r)),
          (show E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (τ t).val (γ r) v) =
            ParallelTransport.transportValue C γ univ ⟨r, mem_univ _⟩
              ⟨r + t, mem_univ _⟩ v) ∧
        ((τ 0).val = Diffeomorph.refl 𝓘(ℝ, E) M ∞) ∧
        (∀ t u, (τ (t + u)).val = (τ u).val.trans (τ t).val)

end Specs.GeoEleven.TransvectionJets
