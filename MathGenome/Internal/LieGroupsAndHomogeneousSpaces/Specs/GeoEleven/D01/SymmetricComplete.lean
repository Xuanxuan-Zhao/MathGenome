import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.SymmetricBoundaryless
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.HopfRinow

open Set
open scoped ContDiff Manifold Topology

namespace Specs.GeoEleven.SymmetricComplete

open _root_.GeoEleven (RiemannianMetricData)
open AffineDefs GeodesicDefs GlobalSymmetryDefs LengthDistance LeviCivitaBasic RiemannianDefs

/-- A point symmetry is unique at its center. -/
def pointSymmetry_uniqueType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M],
  ∀ [ConnectedSpace M] {g : RiemannianMetricData (M := M) 𝓘(ℝ, E)} {p : M} {s r : RiemannianIsometryValue g g},
    IsPointSymmetryValue g p s → IsPointSymmetryValue g p r → s = r

/-- A point symmetry squares to the identity. -/
def pointSymmetry_involutiveType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M],
  ∀ [ConnectedSpace M] {g : RiemannianMetricData (M := M) 𝓘(ℝ, E)} {p : M} {s : RiemannianIsometryValue g g},
    IsPointSymmetryValue g p s → Function.Involutive (⇑s.val)

/-- The center is isolated in the fixed set of a point symmetry. -/
def pointSymmetry_isolatedType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M],
  ∀ {g : RiemannianMetricData (M := M) 𝓘(ℝ, E)} {p : M} {s : RiemannianIsometryValue g g},
    IsPointSymmetryValue g p s → ∀ᶠ q in 𝓝 p, s.val q = q → q = p

/-- Reflection holds wherever both parameter values lie in the geodesic's interval. -/
def pointSymmetry_reversesType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M],
  ∀ {g : RiemannianMetricData (M := M) 𝓘(ℝ, E)} {C : AffineConnectionValue (M := M) 𝓘(ℝ, E)}, IsLeviCivitaValue g C →
    ∀ {γ : ℝ → M} {V : ∀ t, TangentSpace 𝓘(ℝ, E) (γ t)} {J : Set ℝ},
      IsOpen J → OrdConnected J → IsGeodesicOnValue C γ V J →
      ∀ {a : ℝ}, a ∈ J → ∀ {s : RiemannianIsometryValue g g},
        IsPointSymmetryValue g (γ a) s →
        ∀ {t : ℝ}, t ∈ J → 2 * a - t ∈ J → s.val (γ t) = γ (2 * a - t)

/-- The Levi-Civita geodesics of a globally symmetric space exist for all time. -/
def geodesicallyCompleteType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M],
  ∀ {g : RiemannianMetricData (M := M) 𝓘(ℝ, E)} {C : AffineConnectionValue (M := M) 𝓘(ℝ, E)}, IsLeviCivitaValue g C →
    IsGloballySymmetricValue g → GeodesicallyCompleteValue C

/-- A connected globally symmetric space is complete for its Riemannian length distance. -/
def completeType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M],
  ∀ [ConnectedSpace M] {g : RiemannianMetricData (M := M) 𝓘(ℝ, E)}, IsGloballySymmetricValue g → completeDef g

/-- A symmetric half-space presentation has a complete symmetric Euclidean
presentation with the metric identified by the identity map. -/
def complete_boundarylessPresentationType : Prop :=
  ∀ {n : ℕ} [NeZero n] {M : Type*} [t : TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ConnectedSpace M]
    [c : ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
    {g : RiemannianMetricData (M := M) (𝓡∂ n)}, IsGloballySymmetricValue g →
    ∃ (d : ChartedSpace (EuclideanSpace ℝ (Fin n)) M)
      (hd : @IsManifold ℝ _ _ _ _ _ _ (𝓡 n) ∞ M t d)
      (h : @RiemannianMetricData _ _ M _ _ _ t d (𝓡 n) hd)
      (e : @RiemannianIsometryValue _ _ M _ _ _ t d (𝓡 n)
        _ _ M _ _ _ t c (𝓡∂ n) hd _ h g),
      (∀ x, e.val x = x) ∧ @IsGloballySymmetricValue _ _ M _ _ _ t d (𝓡 n) hd h ∧
        @completeDef _ M _ _ t d hd h

end Specs.GeoEleven.SymmetricComplete
