import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.ConeAlgebra

set_option autoImplicit false

namespace Specs.Geo0702.Causal.ConeTopology

open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.TangentBundleData _root_.SmoothManifolds.MapData
open _root_.P202.MetricData (tangentStructure)
open Specs.Geo0702.Causal.Conventions
open Set

universe u v

/-- A specified future vector extends to a smooth future timelike field locally. -/
def LocalFutureFieldType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {g : LorentzMetric S},
  ∀ (o : TimeOrientation g) (p : M) (w : TangentSpace S p), w ∈ o.future p →
    letI := (tangentStructure S).topology
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∃ X : (q : M) → TangentSpace S q,
      X p = w ∧
      ManifoldSmoothOn S.smoothStructure.val (tangentStructure S).manifold.smoothStructure.val
        (fun q => (⟨q, X q⟩ : TotalSpace S)) U ∧
      ∀ q ∈ U, X q ∈ o.future q

/-- The full cones are closed in the tangent total space, including its zero section. -/
def ClosedTimeConesType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {g : LorentzMetric S},
  ∀ (o : TimeOrientation g),
    letI := (tangentStructure S).topology
    IsClosed {z : TotalSpace S | z.2 ∈ o.closedFuture z.1} ∧
    IsClosed {z : TotalSpace S | z.2 ∈ @closure _ (fiberTopology S z.1) (o.past z.1)}

/-- Both time directions are relatively open among nonzero causal vectors. -/
def OpenTimeDirectionsType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {g : LorentzMetric S},
  ∀ (o : TimeOrientation g),
    letI := (tangentStructure S).topology
    let C := {z : TotalSpace S | IsCausal g.toPseudoMetric z.2}
    IsOpen {z : C | z.val.2 ∈ o.futureCausal z.val.1} ∧
    IsOpen {z : C | z.val.2 ∈ @closure _ (fiberTopology S z.val.1) (o.past z.val.1) \ {0}}

/-- A continuous family of nonzero causal vectors over a preconnected parameter set
has a single direction. This applies in particular to any real interval. -/
def ConstantTimeDirectionType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {g : LorentzMetric S},
  ∀ (o : TimeOrientation g) {A : Type v} [TopologicalSpace A] (J : Set A),
    letI := (tangentStructure S).topology
    ∀ (V : A → TotalSpace S), IsPreconnected J → ContinuousOn V J →
      (∀ t ∈ J, IsCausal g.toPseudoMetric (V t).2) →
      (∀ t ∈ J, (V t).2 ∈ o.futureCausal (V t).1) ∨
      (∀ t ∈ J, (V t).2 ∈ @closure _ (fiberTopology S (V t).1) (o.past (V t).1) \ {0})

/-- An everywhere timelike smooth section induces the orientation given by its
own connected component in each timelike fiber. -/
def TimeOrientationOfFieldType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {g : LorentzMetric S},
    letI := (tangentStructure S).topology
    ∀ (X : (p : M) → TangentSpace S p),
      IsSmoothMap S (tangentStructure S).manifold (fun p => ⟨p, X p⟩) →
      (∀ p, IsTimelike g.toPseudoMetric (X p)) →
      ∃ o : TimeOrientation g, ∀ p,
        o.future p = @connectedComponentIn _ (fiberTopology S p)
          {w | IsTimelike g.toPseudoMetric w} (X p)

end Specs.Geo0702.Causal.ConeTopology
