import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Immersion.SpaceNecessity

set_option autoImplicit false

noncomputable section

namespace Specs.Geo0702.Immersion.C0610

open _root_.SmoothManifolds (differential)
open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.ModelData
  SmoothManifolds.BundleData SmoothManifolds.TangentData SmoothManifolds.FrameData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.SpaceFormData
open Specs.Geo0702.Core.Models
open Specs.Geo0702.Immersion.ImmersionData
open Specs.Geo0702.Immersion.FundamentalData (equationsValue)

universe u v w

/-- Local existence with the induced smooth atlas and the restrictions of
all the prescribed data to the open neighborhood. -/
def LocalExistence : Prop :=
  ∀ {n k : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean k) E)]
    {B : SmoothVectorBundle S k ι E}
    (g : RiemannianMetric S) (C : Connection (tangentBundle S))
    (hC : IsLeviCivita g C) (N : NormalData B)
    {c : ℝ} (Q : SpaceForm.{u} (n + k) c),
    2 ≤ n + k → equationsValue g C hC N c →
    letI := Q.topology
    ∀ p : M, ∃ (U : Set M) (hU : IsOpen U) (_hp : p ∈ U)
      (R : SmoothManifold n .euclidean U)
      (hi : IsSmoothMap R S Subtype.val)
      (gU : RiemannianMetric R),
      R.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
        (openSubsetAtlas S.smoothStructure.val U hU) ∧
      let I := differential R S Subtype.val hi
      (∀ q, Function.Bijective (I q)) ∧
      IsMetricPreserving gU g Subtype.val I ∧
      let P := P202.PullbackData.bundle B R Subtype.val hi
      letI := P.space.topology
      ∃ NU : NormalData P.space.bundle,
        (∀ q, NU.metric.form q = N.metric.form q.val) ∧
        P202.PullbackData.IsPullback B N.connection Subtype.val hi P NU.connection ∧
        (∀ q x y, NU.form q x y = N.form q.val (I q x) (I q y)) ∧
        Nonempty (Realization gU Q.metric NU)

/-- The curvature identities hold for the induced geometry and for any
prescribed data identified with that geometry. -/
def Necessity : Prop :=
  SpaceNecessity.InducedEquations.{u} ∧ SpaceNecessity.RealizedEquations.{u,v,w}

/-- A global ambient isometry compares the two marked immersions. The
source here is the common domain equipped with its restricted data. -/
def Uniqueness : Prop :=
  ∀ {n k : ℕ} {M : Type u} [TopologicalSpace M] [PreconnectedSpace M]
    {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean k) E)]
    {B : SmoothVectorBundle S k ι E} {g : RiemannianMetric S} {N : NormalData B}
    {c : ℝ} (Q : SpaceForm.{u} (n + k) c),
    2 ≤ n + k →
    letI := Q.topology
    ∀ R₁ R₂ : Realization g Q.metric N, Congruent R₁ R₂

end Specs.Geo0702.Immersion.C0610
