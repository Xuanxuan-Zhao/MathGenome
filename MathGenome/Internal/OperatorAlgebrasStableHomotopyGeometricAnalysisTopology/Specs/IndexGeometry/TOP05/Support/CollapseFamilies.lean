import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.CollapseNormalModel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Collapse
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C1_11

noncomputable section
open Set Topology
open scoped unitInterval QuotientGroup
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.MapClassData SmoothManifolds.MapData
open SmoothManifolds.TangentData SmoothManifolds.DifferentialData
open Specs.Geo0702.Focal.FocalData Specs.Geo0702.Focal.NormalSplitting
open Specs.Geo0702.Focal.NormalDifferential P202.MetricData
namespace IndexGeometry.TOP05.FamiliesSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

def Identifies {V W F E : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    [AddCommGroup F] [Module ℝ F] (J : V →ₗ[ℝ] W) (u : E → W) (g : E → F) : Prop :=
  ∃ q : (W ⧸ J.range) ≃ₗ[ℝ] F, ∀ v, g v = q (J.range.mkQ (u v))

def EndFrame {V W F E : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    [AddCommGroup E] [Module ℝ E] (J : V →ₗ[ℝ] W) (g : W → E)
    (vertical : E → F → Prop) (agrees : W → F → Prop) : Prop :=
  ∃ ψ : E ≃ₗ[ℝ] (W ⧸ J.range), (∀ u, ψ.symm (J.range.mkQ u) = g u) ∧
    ∀ v, ∃ w, vertical v w ∧ ∀ u, J.range.mkQ u = ψ v ↔ agrees u w

def Track {Z B : Type} [TopologicalSpace Z] [TopologicalSpace B]
    (a : Z → B) (b : I × Z → B) (U : Set B) : Prop :=
  Continuous a ∧ Continuous b ∧ IsOpenEmbedding (fun y => (y.1,b y)) ∧ range b ⊆ U ∧
    ∃ H : C((I × Z) × I,B), (∀ y, H (y,0) = a y.2) ∧ (∀ y, H (y,1) = b y)

def isotopy : Prop :=
  ∀ {n m : ℕ} {L B : Type} [TopologicalSpace L] [TopologicalSpace B] [CompactSpace L]
    (S : SmoothManifold n .euclidean L) (T : SmoothManifold m .euclidean B)
    (i : I × L → B), JointTopology.IsEmbeddingIsotopy S T i →
    ∀ U : Set B, IsOpen U → range i ⊆ U →
    (m ≤ n → Track (fun x => i (0,x)) i U) ∧
    (n < m →
    ∃ (Φ : I × B → B) (h : RiemannianMetric T) (g : RiemannianMetric S)
      (D : EmbeddedSubmanifold S T (fun x => i (0,x)) g h),
      JointTopology.IsAmbientIsotopy T Φ ∧ (∀ t x, Φ (t,i (0,x)) = i (t,x)) ∧
      SplittingExists D ∧ ExpZeroDifferential D ∧
      letI := (normalBundle D).topology
      ∃ (M : NormalModel (m-n) (fun x =>
        Specs.Geo0702.Immersion.ImmersionData.NormalFiber D.immersion D.geometry.ambientMetric x))
        (r : L → ℝ) (c : ℝ) (b : I × NormalVector D → B),
        (0 < c ∧ ∀ x, c < r x) ∧
        SmoothManifolds.PartitionData.ScalarSmooth S.smoothStructure.val r ∧
        Track (fun z => i (0,z.proj)) b U ∧
        (∀ t x, b (t,zeroNormal D x) = i (t,x)) ∧
        (∀ t z, b (t,z) = Φ (t,normalExp D ⟨z.proj,
          (r z.proj / Real.sqrt (r z.proj ^ 2 + squaredLength D z)) • z.snd⟩)) ∧
        ∀ t x, ∃ A : TangentSpace T (i (0,x)) ≃ₗ[ℝ] TangentSpace T (Φ (t,i (0,x))),
          IsDifferential T T (fun y => Φ (t,y)) (i (0,x)) A.toLinearMap ∧
          let J := A.toLinearMap.comp (D.immersion.differential x)
          IsDifferential S T (fun y => Φ (t,i (0,y))) x J ∧
          @Identifies (TangentSpace S x) (TangentSpace T (Φ (t,i (0,x)))) (M.plane.Fiber x) (Specs.Geo0702.Immersion.ImmersionData.NormalFiber D.immersion D.geometry.ambientMetric x)
            inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
            J (fun v => A v.val) (M.fiber x))

/-- A family of framings is a trivialization over the cylinder. -/
def frames : Prop :=
  ∀ {L B : Type} [TopologicalSpace L] [TopologicalSpace B]
    (P : PlaneBundle ℝ L) {k : ℕ} (φ : ∀ _t : I, ∀ x, Euclidean k ≃ₗ[ℝ] P.Fiber x),
    IsHomeomorph (fun z : I × (L × Euclidean k) =>
      (z.1,P.point z.2.1 (φ z.1 z.2.1 z.2.2))) →
    ∀ b : I × P.Total → B, IsOpenEmbedding (fun z => (z.1,b z)) →
      IsOpenEmbedding (fun z : I × (L × Euclidean k) =>
        (z.1,b (z.1,P.point z.2.1 (φ z.1 z.2.1 z.2.2))))

open SmoothManifolds.BoundaryData SmoothManifolds.CollarData
open SmoothManifolds.BundleOperationsData Specs.Geo06.TubularParametrizations
open Specs.Geo06.NeatNormalBundle

def boundary : Prop :=
  ∀ {n m : ℕ} {a b : SmoothManifolds.ModelKind} {Y : Type} [TopologicalSpace Y]
    {s : Set Y} [CompactSpace s] (S : SmoothManifold n a s) (T : SmoothManifold m b Y)
    (C : SmoothCollar S) (B : SmoothCollar T)
    (h : Subtype.val ⁻¹' intrinsicBoundary T = intrinsicBoundary S),
    IsSmoothEmbedding S T Subtype.val →
    (∀ p t, (C.toHomeomorph (p,t)).val.val =
      (B.toHomeomorph (boundaryInclusion h p,t)).val) →
    ∀ (N : NormalBundle S T Subtype.val) (BS : InducedBoundary S) (BT : InducedBoundary T),
    letI := normalTopology N
    ∃ NB : NormalBundle BS.manifold BT.manifold (boundaryInclusion h),
      HasCanonicalNormalComparison BS BT h N NB ∧
      ∀ (φ : ∀ x : s, Euclidean (m-n) ≃ₗ[ℝ] NormalFiber N x) (τ : NormalizedTube N)
        (c : ℝ),
      let d := fun z : s × Euclidean (m-n) =>
        (⟨z.1,φ z.1 ((1+c*‖z.2‖)⁻¹ • z.2)⟩ : NormalTotal N)
      IsOpenEmbedding (τ.tube.map ∘ d) →
      (∀ z, τ.tube.map (d z) ∈ intrinsicBoundary T ↔ z.1.val ∈ intrinsicBoundary T) →
      ∃ e : intrinsicBoundary S × Euclidean (m-n) → intrinsicBoundary T,
        IsOpenEmbedding e ∧ (∀ z, (e z).val = τ.tube.map (d (z.1.val,z.2))) ∧
        (∀ p, e (p,0) = boundaryInclusion h p) ∧
        ∀ p : intrinsicBoundary S,
          @EndFrame (TangentSpace BS.manifold p) (TangentSpace BT.manifold (boundaryInclusion h p)) (TangentSpace T p.val.val) (Euclidean (m-n))
            inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
            (NB.differential p)
            (fun u => (φ p.val).symm (normalProjection N p.val (ambientBoundaryDifferential BT h p u)))
            (fun v w => τ.tube.IsVerticalImage p.val (φ p.val v) w)
            (fun u w => normalProjection N p.val (ambientBoundaryDifferential BT h p u) =
                normalProjection N p.val w)

end IndexGeometry.TOP05.FamiliesSpec
