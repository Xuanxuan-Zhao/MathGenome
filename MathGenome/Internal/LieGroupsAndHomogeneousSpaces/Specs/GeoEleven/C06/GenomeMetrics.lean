import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.RiemannianDefs
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.GenomeTangent
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.SmoothMetrics

open Set
open scoped Manifold ContDiff
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.DifferentialData SmoothManifolds.BundleOperationsData
open _root_.GeoEleven _root_.GeoEleven.GenomeAtlas _root_.GeoEleven.GenomeTangent

namespace Specs.GeoEleven.GenomeMetrics

universe u

local notation "TS" => SmoothManifolds.TangentData.TangentSpace
local notation "Metric" => P202.MetricData.RiemannianMetric
local notation "pair" => P202.MetricData.pairing
local notation "realize" => P202.MetricData.tangentRealization

variable {E F : Type*} {M N : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
  {n m : ℕ} {a : E ≃L[ℝ] Euclidean n} {b : F ≃L[ℝ] Euclidean m}
  {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}

abbrev FiberComparison (E : Type*) {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {n : ℕ} (S : SmoothManifold n .euclidean M) :=
  ∀ p : M, _root_.TangentSpace 𝓘(ℝ, E) p ≃ₗ[ℝ] TS S p

/-- Both metric objects have the same pairing under the given fiber comparison. -/
def PairingsAgree (L : FiberComparison E S)
    (g : RiemannianMetricData (M := M) 𝓘(ℝ, E)) (G : Metric S) : Prop :=
  ∀ p v w, pair G p (L p v) (L p w) = g.inner p v w

/-- The equivalence transports the actual pairings, and in the chosen
realization its Gram entries are precisely the ordinary chart-frame entries. -/
noncomputable def metricEquivalenceAt (a : E ≃L[ℝ] Euclidean n)
    (S : SmoothManifold n .euclidean M) : Prop :=
  Matches a S →
  ∃ (L : FiberComparison E S)
    (e : RiemannianMetricData (M := M) 𝓘(ℝ, E) ≃ Metric S),
    (∀ p, Evaluates p (L p)) ∧ (∀ g, PairingsAgree L g (e g)) ∧
    ∀ (g : RiemannianMetricData (M := M) 𝓘(ℝ, E)) (c : OpenPartialHomeomorph M E)
      (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
      (hd : chart a c ∈ S.smoothStructure.val) (p : M) (hp : p ∈ c.source) (j k : Fin n),
      letI := (realize S).space.topology
      let t := (realize S).space.bundle.trivialization ⟨chart a c, hd⟩
      pair (e g) p (t.symm p (Pi.single j 1)) (t.symm p (Pi.single k 1)) =
        g.inner p (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (c p) (a.symm (Pi.single j 1)))
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (c p) (a.symm (Pi.single k 1)))

noncomputable def metricEquivalenceType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {n : ℕ} (a : E ≃L[ℝ] Euclidean n) (S : SmoothManifold n .euclidean M),
    metricEquivalenceAt a S

/-- Pullback agrees before any injectivity or positivity condition is imposed. -/
noncomputable def pullbackAt (a : E ≃L[ℝ] Euclidean n) (b : F ≃L[ℝ] Euclidean m)
    (S : SmoothManifold n .euclidean M) (T : SmoothManifold m .euclidean N) : Prop :=
  Matches a S → Matches b T →
  ∀ (L : FiberComparison E S) (K : FiberComparison F T),
    (∀ p, Evaluates p (L p)) → (∀ q, Evaluates q (K q)) →
    ∀ (h : RiemannianMetricData (M := N) 𝓘(ℝ, F)) (H : Metric T), PairingsAgree K h H →
      ∀ (f : M → N), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f →
      ∀ (D : ∀ p, TS S p →ₗ[ℝ] TS T (f p)), (∀ p, IsDifferential S T f p (D p)) →
      ∀ p v w,
        P202.MetricData.pullbackForm H f D p (L p v) (L p w) =
          RiemannianDefs.pullbackTangentFormValue f h.inner p v w

/-- The isometry condition on the same bijection, including smoothness of
both directions. -/
noncomputable def isometryAt (a : E ≃L[ℝ] Euclidean n) (b : F ≃L[ℝ] Euclidean m)
    (S : SmoothManifold n .euclidean M) (T : SmoothManifold m .euclidean N) : Prop :=
  Matches a S → Matches b T →
  ∀ (L : FiberComparison E S) (K : FiberComparison F T),
    (∀ p, Evaluates p (L p)) → (∀ q, Evaluates q (K q)) →
    ∀ (g : RiemannianMetricData (M := M) 𝓘(ℝ, E)) (G : Metric S),
      PairingsAgree L g G →
    ∀ (h : RiemannianMetricData (M := N) 𝓘(ℝ, F)) (H : Metric T),
      PairingsAgree K h H →
    ∀ f : M ≃ N,
      (∃ φ : RiemannianDefs.RiemannianIsometryValue g h,
        φ.val.toEquiv = f) ↔
      IsSmoothMap S T f ∧ IsSmoothMap T S f.symm ∧
        ∃ D : ∀ p, TS S p →ₗ[ℝ] TS T (f p),
          (∀ p, IsDifferential S T f p (D p)) ∧ P202.MetricData.IsMetricPreserving G H f D

/-- This comparison applies also to maps on the induced open manifolds
equipped with the metrics given by `restrictionAt`. -/
noncomputable def localIsometryAt (a : E ≃L[ℝ] Euclidean n) (b : F ≃L[ℝ] Euclidean m)
    (S : SmoothManifold n .euclidean M) (T : SmoothManifold m .euclidean N) : Prop :=
  Matches a S → Matches b T →
  ∀ (L : FiberComparison E S) (K : FiberComparison F T),
    (∀ p, Evaluates p (L p)) → (∀ q, Evaluates q (K q)) →
    ∀ (g : RiemannianMetricData (M := M) 𝓘(ℝ, E)) (G : Metric S),
      PairingsAgree L g G →
    ∀ (h : RiemannianMetricData (M := N) 𝓘(ℝ, F)) (H : Metric T),
      PairingsAgree K h H →
    ∀ f : M → N, RiemannianDefs.IsLocalRiemannianIsometryValue g h f ↔
      P202.MetricData.IsLocalIsometry G H f

/-- Restriction uses the induced open atlas and pulls the two metric forms
back along the differentials of the same inclusion. -/
noncomputable def restrictionAt (a : E ≃L[ℝ] Euclidean n)
    (S : SmoothManifold n .euclidean M) : Prop :=
  Matches a S →
  ∀ (L : FiberComparison E S), (∀ p, Evaluates p (L p)) →
  ∀ (g : RiemannianMetricData (M := M) 𝓘(ℝ, E)) (G : Metric S), PairingsAgree L g G →
  ∀ V : TopologicalSpace.Opens M,
    ∃ (R : SmoothManifold n .euclidean V) (K : FiberComparison E R)
      (h : RiemannianMetricData (M := V) 𝓘(ℝ, E)) (H : Metric R)
      (D : ∀ p : V, TS R p →ₗ[ℝ] TS S p.val),
      R.topologicalManifold.atlas = openSubsetAtlas S.smoothStructure.val V.carrier V.isOpen ∧
      R.smoothStructure.val = maximalExtension ⊤ R.topologicalManifold.atlas ∧
      Matches a R ∧ (∀ p, Evaluates p (K p)) ∧ PairingsAgree K h H ∧
      h.inner = RiemannianDefs.pullbackTangentFormValue Subtype.val g.inner ∧
      (∀ p, IsDifferential R S Subtype.val p (D p)) ∧
      ∀ p, pair H p = P202.MetricData.pullbackForm G Subtype.val D p

noncomputable def restrictionType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {n : ℕ} (a : E ≃L[ℝ] Euclidean n) (S : SmoothManifold n .euclidean M),
    restrictionAt a S

noncomputable def pullbackType : Prop :=
  ∀ {E F : Type*} {M N : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
    {n m : ℕ} (a : E ≃L[ℝ] Euclidean n) (b : F ≃L[ℝ] Euclidean m)
    (S : SmoothManifold n .euclidean M) (T : SmoothManifold m .euclidean N),
    pullbackAt a b S T

noncomputable def isometryType : Prop :=
  ∀ {E F : Type*} {M N : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
    {n m : ℕ} (a : E ≃L[ℝ] Euclidean n) (b : F ≃L[ℝ] Euclidean m)
    (S : SmoothManifold n .euclidean M) (T : SmoothManifold m .euclidean N),
    isometryAt a b S T

noncomputable def localIsometryType : Prop :=
  ∀ {E F : Type*} {M N : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
    {n m : ℕ} (a : E ≃L[ℝ] Euclidean n) (b : F ≃L[ℝ] Euclidean m)
    (S : SmoothManifold n .euclidean M) (T : SmoothManifold m .euclidean N),
    localIsometryAt a b S T

end Specs.GeoEleven.GenomeMetrics
