import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.TubularParametrizations
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.BundleDiscShrinking
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OpenSubmanifoldsAndProducts
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Tangent.EmbeddedComparison
import Mathlib.Data.Matrix.Mul

/-! The Euclidean stage of GEO-06 C06.07, on the common normal quotient. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Specs.Geo06.EuclideanTubular

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.BundleData _root_.SmoothManifolds.BundleOperationsData
  _root_.SmoothManifolds.BundleMetricData _root_.SmoothManifolds.ConstantRankData
  _root_.SmoothManifolds.EmbeddedData _root_.SmoothManifolds.BoundaryData
  _root_.SmoothManifolds.FiniteRegularityData _root_.SmoothManifolds.PartitionData
open Specs.Geo06.ManifoldMapClasses (IsSmoothEmbeddingValue)
open Specs.Geo06.TubularParametrizations
open Bundle Set

section Quotient

variable {m a : ℕ} {Q : Set (Euclidean a)}
  {S : SmoothManifold m .euclidean Q}
  {A : SmoothManifold a .euclidean (Euclidean a)}

/-- Ambient tangent coordinates in the standard Euclidean chart. -/
noncomputable def ambientCoordinates
    (hA : euclideanChart a ∈ A.smoothStructure.val)
    (N : NormalBundle S A (Subtype.val : Q → Euclidean a)) (p : Q) :
    TangentSpace A p.val ≃ₗ[ℝ] Euclidean a :=
  N.ambientTangent.fiberCoordinates.equiv (euclideanChart a) hA p.val (mem_univ _)

/-- A lift of the normal quotient given by its Euclidean orthogonal representatives. -/
structure IsOrthogonalLift
    (hA : euclideanChart a ∈ A.smoothStructure.val)
    (N : NormalBundle S A (Subtype.val : Q → Euclidean a))
    (t : (p : Q) → NormalFiber N p →ₗ[ℝ] TangentSpace A p.val) : Prop where
  rightInverse : ∀ p v, normalProjection N p (t p v) = v
  orthogonal : ∀ p v w, dotProduct (ambientCoordinates hA N p (N.differential p w))
    (ambientCoordinates hA N p (t p v)) = 0
  unique : ∀ (p : Q) (v : NormalFiber N p) (u : TangentSpace A p.val),
    normalProjection N p u = v →
    (∀ w, dotProduct (ambientCoordinates hA N p (N.differential p w))
      (ambientCoordinates hA N p u) = 0) →
    u = t p v
  smooth : letI := N.ambientRealization.space.topology
    letI := N.pullback.space.topology
    letI := normalTopology N
    IsSmoothMap (normalBundle N).totalManifold N.pullback.space.bundle.totalManifold
      (fun z : NormalTotal N => ⟨z.proj, t z.proj z.snd⟩)

/-- The addition map in quotient coordinates and its derivative at zero.
The product coordinates of a linear bundle chart at zero give the
canonical splitting into the tangent to the zero section and the fiber. -/
def IsAdditionTube
    (hA : euclideanChart a ∈ A.smoothStructure.val)
    (N : NormalBundle S A (Subtype.val : Q → Euclidean a))
    (t : (p : Q) → NormalFiber N p →ₗ[ℝ] TangentSpace A p.val)
    (τ : NormalizedTube N) : Prop :=
  letI := normalTopology N
  let B := normalBundle N
  (∀ z : NormalTotal N, τ.tube.map z =
    z.proj.val + ambientCoordinates hA N z.proj (t z.proj z.snd)) ∧
  ∀ (p : Q) (k : Q) (_hpk : p ∈ B.baseSet k)
    (c : ModelChart m .euclidean Q) (hc : c ∈ S.smoothStructure.val)
    (hp : p ∈ c.source) (w : TangentSpace S p) (v : NormalFiber N p),
    let b := bundleChart B.coordinates (B.trivialization k) c
    let C := N.sourceTangent.fiberCoordinates.equiv c hc p hp
    coordinateDerivative b τ.tube.map ⟨p, 0⟩
        (B.coordinates.linearEquiv (C w, (B.trivialization k ⟨p, v⟩).2)) =
      ambientCoordinates hA N p (N.differential p w + t p v)

end Quotient

/-- The tube and all its metric-disc restrictions retain the actual addition
map and use the smooth structure of the original submanifold for retraction. -/
def euclidean_tubularType : Prop :=
  ∀ {m a : ℕ} {b : ModelKind} {Q : Set (Euclidean a)}
    (S : SmoothManifold m b Q) (A : SmoothManifold a .euclidean (Euclidean a))
    (hA : euclideanChart a ∈ A.smoothStructure.val),
    intrinsicBoundary S = ∅ → IsSmoothEmbeddingValue S A Subtype.val →
    ∃ E : SmoothManifold m .euclidean Q,
      IsSmoothMap S E id ∧ IsSmoothMap E S id ∧
      ∃ (N : NormalBundle E A (Subtype.val : Q → Euclidean a))
        (t : (p : Q) → NormalFiber N p →ₗ[ℝ] TangentSpace A p.val),
      IsOrthogonalLift hA N t ∧
      letI := normalTopology N
      ∃ τ : NormalizedTube N,
        IsAdditionTube hA N t τ ∧
        (∃ r : τ.tube.target → Q,
          ManifoldSmooth (openSubsetAtlas A.smoothStructure.val τ.tube.target
            τ.tube.open_target) S.smoothStructure.val r ∧
          (∀ y, r y = (((τ.tube.bijOn.equiv τ.tube.map).symm y).val).proj) ∧
          ∀ (p : Q) (hp : p.val ∈ τ.tube.target), r ⟨p.val, hp⟩ = p) ∧
        ∀ g : SmoothFiberMetric (normalBundle N),
          ∃ (ε : Q → ℝ) (σ : NormalizedTube N),
            ScalarSmooth S.smoothStructure.val ε ∧ (∀ p, 0 < ε p) ∧
            σ.tube.source = {z | Real.sqrt (g.form z.proj z.snd z.snd) < ε z.proj} ∧
            σ.tube.source ⊆ τ.tube.source ∧ IsAdditionTube hA N t σ

end Specs.Geo06.EuclideanTubular
