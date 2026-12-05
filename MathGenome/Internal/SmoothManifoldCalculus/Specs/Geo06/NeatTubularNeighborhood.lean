import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.NeatNormalBundle
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.TubularParametrizations
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.BundleDiscShrinking

/-! D02.07 on the given manifold structures and their intrinsic boundaries. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Specs.Geo06.NeatTubularNeighborhood

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.DifferentialData _root_.SmoothManifolds.BoundaryData
  _root_.SmoothManifolds.BundleOperationsData _root_.SmoothManifolds.MetricSplittingData
  _root_.SmoothManifolds.BundleMetricData _root_.SmoothManifolds.PartitionData
  _root_.SmoothManifolds.QuotientData
open Specs.Geo06.NeatNormalBundle Specs.Geo06.TubularParametrizations
open Specs.Geo06.ManifoldMapClasses (IsSmoothEmbeddingValue)
open Bundle Set Filter
open scoped Topology

universe u

variable {m n : ℕ} {a b : ModelKind} {M : Type u} [TopologicalSpace M] {s : Set M}
  {S : SmoothManifold m a s} {T : SmoothManifold n b M}
  {BS : InducedBoundary S} {BT : InducedBoundary T}
  {h : Subtype.val ⁻¹' intrinsicBoundary T = intrinsicBoundary S}

abbrev BoundaryNormalFiber
    (NB : NormalBundle BS.manifold BT.manifold (boundaryInclusion h))
    (p : intrinsicBoundary S) :=
  QuotientFiber (E := fun q : intrinsicBoundary S =>
    TangentSpace BT.manifold (boundaryInclusion h q))
    (fun q => (NB.differential q).range) p

abbrev BoundaryNormalTotal
    (NB : NormalBundle BS.manifold BT.manifold (boundaryInclusion h)) :=
  TotalSpace (Euclidean ((n - 1) - (m - 1))) (BoundaryNormalFiber NB)

/-- The boundary restriction is an open diffeomorphism in the induced atlases.
Its graph is the restriction of the ambient tube along the specified comparison,
and its vertical derivative induces the identity in the boundary quotient.
The maps are on the two open subtypes, so the empty boundary tube is allowed
even when the ambient boundary is nonempty. -/
def IsBoundaryTube
    (N : NormalBundle S T Subtype.val)
    (NB : NormalBundle BS.manifold BT.manifold (boundaryInclusion h))
    (e : (p : intrinsicBoundary S) →
      BoundaryNormalFiber NB p ≃ₗ[ℝ] NormalFiber N p.val)
    (τ : NormalizedTube N) : Prop :=
  letI := normalTopology N
  letI := NB.ambientRealization.space.topology
  letI := NB.pullback.space.topology
  letI := NB.quotient.topology
  let lift : BoundaryNormalTotal NB → NormalTotal N :=
    fun z => ⟨z.proj.val, e z.proj z.snd⟩
  (τ.tube.map '' (τ.tube.source ∩ {z | z.proj ∈ intrinsicBoundary S}) =
    τ.tube.target ∩ intrinsicBoundary T) ∧
  let W := lift ⁻¹' τ.tube.source
  let U := (Subtype.val : intrinsicBoundary T → M) ⁻¹' τ.tube.target
  ∃ (hW : IsOpen W) (hU : IsOpen U) (f : W ≃ₜ U),
    let A := openSubsetAtlas NB.quotient.bundle.totalManifold.smoothStructure.val W hW
    let B := openSubsetAtlas BT.manifold.smoothStructure.val U hU
    ManifoldSmooth A B f ∧ ManifoldSmooth B A f.symm ∧
    (∀ z : W, (f z).val.val = τ.tube.map (lift z.val)) ∧
    (∀ (p : intrinsicBoundary S) (hp : (⟨p, 0⟩ : BoundaryNormalTotal NB) ∈ W),
      (f ⟨⟨p, 0⟩, hp⟩).val = boundaryInclusion h p) ∧
    ∀ (p : intrinsicBoundary S) (v : BoundaryNormalFiber NB p),
      ∃ (γ : ℝ → intrinsicBoundary T) (w : TangentSpace BT.manifold (boundaryInclusion h p)),
        (∀ᶠ t in 𝓝 0, ∃ ht : (⟨p, t • v⟩ : BoundaryNormalTotal NB) ∈ W,
          γ t = (f ⟨⟨p, t • v⟩, ht⟩).val) ∧
        CurveRepresentsDerivation BT.manifold (boundaryInclusion h p) .twoSided γ w ∧
          (NB.differential p).range.mkQ w = v

/-- The normal comparison and a neat normalized tubular neighborhood, with
the disc option for each specified smooth fiber metric. -/
def neat_tubularType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {M : Type u} [TopologicalSpace M] {s : Set M}
    (S : SmoothManifold m a s) (T : SmoothManifold n b M)
    (BS : InducedBoundary S) (BT : InducedBoundary T)
    (h : Subtype.val ⁻¹' intrinsicBoundary T = intrinsicBoundary S),
    IsLocallyClosed s → IsSmoothEmbeddingValue S T Subtype.val →
    ∀ N : NormalBundle S T Subtype.val, IsTransverseAlongBoundary BT h N →
      letI := N.ambientRealization.space.topology
      letI := N.pullback.space.topology
      letI := normalTopology N
      ∃ NB : NormalBundle BS.manifold BT.manifold (boundaryInclusion h),
        letI := NB.ambientRealization.space.topology
        letI := NB.pullback.space.topology
        letI := NB.quotient.topology
        ∃ R : PullbackBundle (normalBundle N) BS.manifold Subtype.val,
          letI := R.space.topology
          ∃ e : SmoothBundleIso NB.quotient.bundle R.space.bundle,
            (∀ p : intrinsicBoundary S,
              @QuotientSquare (TangentSpace BT.manifold (boundaryInclusion h p))
                (TangentSpace T p.val.val) inferInstance inferInstance inferInstance inferInstance
                (NB.differential p).range (N.differential p.val).range
                (e.equiv p) (ambientBoundaryDifferential BT h p)) ∧
            (∃ τ : NormalizedTube N, IsBoundaryTube N NB e.equiv τ) ∧
            ∀ g : SmoothFiberMetric (normalBundle N),
              ∃ (ε : s → ℝ) (τ : NormalizedTube N),
                ScalarSmooth S.smoothStructure.val ε ∧ (∀ p, 0 < ε p) ∧
                τ.tube.source =
                  {z | Real.sqrt (g.form z.proj z.snd z.snd) < ε z.proj} ∧
                IsBoundaryTube N NB e.equiv τ

end Specs.Geo06.NeatTubularNeighborhood
