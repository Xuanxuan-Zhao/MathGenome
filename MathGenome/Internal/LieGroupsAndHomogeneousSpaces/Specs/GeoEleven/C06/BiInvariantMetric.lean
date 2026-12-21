import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.RiemannianDefs
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.InfinitesimalAdjoint

open scoped ContDiff Manifold

namespace Specs.GeoEleven.C06.BiInvariantMetric

open _root_.GeoEleven (RiemannianMetricData)
open RiemannianDefs (pullbackTangentFormValue)

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G]

variable [LieGroup 𝓘(ℝ, E) ∞ G]

/-- Left translations preserve the tangent pairing of the metric. -/
def LeftInvariant (m : RiemannianMetricData (M := G) 𝓘(ℝ, E)) : Prop :=
  ∀ a : G, pullbackTangentFormValue (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, E)) (a * ·) m.inner = m.inner

/-- Right translations preserve the tangent pairing of the metric. -/
def RightInvariant (m : RiemannianMetricData (M := G) 𝓘(ℝ, E)) : Prop :=
  ∀ a : G, pullbackTangentFormValue (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, E)) (· * a) m.inner = m.inner

/-- The pairing at the identity is fixed by every adjoint transformation. -/
def AdInvariant (b : E →L[ℝ] E →L[ℝ] ℝ) : Prop :=
  ∀ (a : G) (u v : E),
    b (Adjoint.adjointLinearValue (E := E) a u) (Adjoint.adjointLinearValue (E := E) a v) = b u v

/-- The prescribed identity pairing extends uniquely to a smooth left-invariant metric. -/
def existsUnique_leftInvariantMetricStatement : Prop :=
  ∀ (b : E →L[ℝ] E →L[ℝ] ℝ), (∀ u v, b u v = b v u) →
    (∀ u ≠ 0, 0 < b u u) →
    ∃! m : RiemannianMetricData (M := G) 𝓘(ℝ, E),
      LeftInvariant m ∧ ∀ u v : E, m.inner (1 : G) u v = b u v

/-- For a left-invariant metric, right invariance is equivalent to invariance
of the identity pairing under the full adjoint action. -/
def rightInvariant_iff_adInvariantStatement : Prop :=
  ∀ (m : RiemannianMetricData (M := G) 𝓘(ℝ, E)), LeftInvariant m →
    (RightInvariant m ↔ AdInvariant (G := G) (show E →L[ℝ] E →L[ℝ] ℝ from m.inner 1))

variable [FiniteDimensional ℝ E] [T2Space G] [SecondCountableTopology G]

/-- Each infinitesimal adjoint endomorphism is skew with respect to an
adjoint-invariant identity pairing. -/
def ad_skewStatement : Prop :=
  letI := TangentLie.tangentLieRingValue (E := E) (G := G)
  letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  ∀ (b : E →L[ℝ] E →L[ℝ] ℝ), AdInvariant (G := G) b →
    ∀ X Y Z : GroupLieAlgebra 𝓘(ℝ, E) G,
      b (InfinitesimalAdjoint.adValue (E := E) X Y) Z +
        b Y (InfinitesimalAdjoint.adValue (E := E) X Z) = 0

/-- Every compact Lie group admits a smooth bi-invariant Riemannian metric. -/
def exists_biInvariantMetricStatement [CompactSpace G] : Prop :=
  ∃ m : RiemannianMetricData (M := G) 𝓘(ℝ, E), LeftInvariant m ∧ RightInvariant m

section

def existsUnique_leftInvariantMetricType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G],
    existsUnique_leftInvariantMetricStatement (E := E) (G := G)

def rightInvariant_iff_adInvariantType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G],
    rightInvariant_iff_adInvariantStatement (E := E) (G := G)

def ad_skewType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [FiniteDimensional ℝ E] [T2Space G] [SecondCountableTopology G],
    ad_skewStatement (E := E) (G := G)

def exists_biInvariantMetricType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G],
    exists_biInvariantMetricStatement (E := E) (G := G)

end

end Specs.GeoEleven.C06.BiInvariantMetric
