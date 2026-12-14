import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.UnitTangent

set_option autoImplicit false

namespace Geo0701Specs.BoundedPhases

open SmoothManifolds.AtlasData P202.MetricData P202.GeodesicData
open Set

universe u

def boundedPhasesCompactType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S)
    {K : Set M}, IsCompact K → ∀ B : ℝ, 0 ≤ B →
    IsCompact {w : Phase S | w.1 ∈ K ∧ tangentNorm g w.1 w.2 ≤ B}

def unitPhasesCompactType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S)
    {K : Set M}, IsCompact K →
    @IsCompact (UnitTangent.unitTangentValue g) (UnitTangent.unitTangentTopologyValue g)
      {w | UnitTangent.unitProjectionValue g w ∈ K}

def unitTangentCompactSpaceType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} [CompactSpace M] (g : RiemannianMetric S),
    @CompactSpace (UnitTangent.unitTangentValue g) (UnitTangent.unitTangentTopologyValue g)

end Geo0701Specs.BoundedPhases
