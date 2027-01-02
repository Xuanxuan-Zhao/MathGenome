import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Geodesics
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Focal.NormalDifferential
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch04.EuclideanTubular
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch06.Collar
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.NeatTubularNeighborhood
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SFramedTube

noncomputable section
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
open SmoothManifolds.MapClassData SmoothManifolds.PartitionData
open SmoothManifolds.BundleData SmoothManifolds.BundleMetricData
open Specs.Geo0702.Focal.FocalData Specs.Geo0702.Focal.NormalSplitting
open Specs.Geo0702.Focal.NormalDifferential
open P202.MetricData Set

namespace Specs.IndexGeometry.GEO12.Tube
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

/-- A diffeomorphism on an open set containing the disk, so it can also
be restricted to any smaller disk. The image lies in the requested open set. -/
def OnDisk {n m : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {S : SmoothManifold n .euclidean X} {T : SmoothManifold m .euclidean Y}
    {f : X → Y} {g : RiemannianMetric S} {h : RiemannianMetric T}
    (D : EmbeddedSubmanifold S T f g h) (U : Set Y) : Prop :=
  letI := (normalBundle D).topology
  ∃ (V : Set (NormalVector D)) (W : Set Y)
    (hV : IsOpen V) (hW : IsOpen W) (e : V ≃ₜ W),
    V ⊆ normalExponentialDomain D ∧ range f ⊆ W ∧ W ⊆ U ∧
    (∀ z : V, (e z).val = normalExp D z.val) ∧
    ManifoldSmooth (openSubsetAtlas (normalManifold D).smoothStructure.val V hV)
      (openSubsetAtlas T.smoothStructure.val W hW) e ∧
    ManifoldSmooth (openSubsetAtlas T.smoothStructure.val W hW)
      (openSubsetAtlas (normalManifold D).smoothStructure.val V hV) e.symm ∧
    ∃ r : X → ℝ, ScalarSmooth S.smoothStructure.val r ∧ (∀ p, 0 < r p) ∧
      (CompactSpace X → ∃ c : ℝ, 0 < c ∧ ∀ p, c < r p) ∧
      let A := {z : NormalVector D | Real.sqrt (squaredLength D z) < r z.proj}
      IsOpen A ∧ (∀ p, zeroNormal D p ∈ A) ∧ A ⊆ V

def exponentialTube : Prop :=
  ∀ {n m : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (S : SmoothManifold n .euclidean X) (T : SmoothManifold m .euclidean Y)
    (f : X → Y) (h : RiemannianMetric T), IsSmoothEmbedding S T f → n < m →
    ∃ (g : RiemannianMetric S) (D : EmbeddedSubmanifold S T f g h),
      SplittingExists D ∧ ExpZeroDifferential D ∧
      ∀ U : Set Y, IsOpen U → range f ⊆ U → OnDisk D U

/-- In codimension zero the normal bundle is the base itself. -/
def openImage : Prop :=
  ∀ {n m : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (S : SmoothManifold n .euclidean X) (T : SmoothManifold m .euclidean Y)
    (f : X → Y), IsSmoothEmbedding S T f → m ≤ n →
    ∃ (ho : IsOpen (range f)) (e : X ≃ₜ range f), (∀ p, (e p).val = f p) ∧
      ManifoldSmooth (openSubsetAtlas T.smoothStructure.val (range f) ho)
        S.smoothStructure.val e.symm

def rescale : Prop :=
  ∀ {n k : ℕ} {a : SmoothManifolds.ModelKind} {X : Type} [TopologicalSpace X]
    {S : SmoothManifold n a X} {ι : Type} {E : X → Type}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean k) E)]
    {B : SmoothVectorBundle S k ι E} (g : SmoothFiberMetric B)
    (r : X → ℝ), ScalarSmooth S.smoothStructure.val r → (∀ p, 0 < r p) →
    let A := {z : Bundle.TotalSpace (Euclidean k) E |
      Real.sqrt (g.form z.proj z.snd z.snd) < r z.proj}
    let L := B.totalManifold.smoothStructure.val
    ∃ (ho : IsOpen A) (e : Bundle.TotalSpace (Euclidean k) E ≃ₜ A),
      ManifoldSmooth L (openSubsetAtlas L A ho) e ∧
      ManifoldSmooth (openSubsetAtlas L A ho) L e.symm ∧
      ∀ z, (e z).val = ⟨z.proj, (r z.proj /
        Real.sqrt (r z.proj ^ 2 + g.form z.proj z.snd z.snd)) • z.snd⟩

open SmoothManifolds.EuclideanTubularData SmoothManifolds.EmbeddedData
def euclidean : Prop := Specs.SmoothManifolds.Ch04.EuclideanTubular.euclidean_tubularType

def nearest : Prop :=
  ∀ {n q : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X]
    (S : SmoothManifold n .euclidean X) (T : SmoothManifold q .euclidean (Euclidean q)),
    euclideanChart q ∈ T.smoothStructure.val →
    ∀ j : X → Euclidean q, IsSmoothEmbedding S T j →
    ∃ (W : Set (Euclidean q)) (hW : IsOpen W) (π : W → X),
      range j ⊆ W ∧
      ManifoldSmooth (openSubsetAtlas T.smoothStructure.val W hW) S.smoothStructure.val π ∧
      ∀ y : W, y.val - j (π y) ∈ normalFiber S j (π y) ∧
        ∀ p, p ≠ π y → dotProduct (y.val - j (π y)) (y.val - j (π y)) <
          dotProduct (y.val - j p) (y.val - j p)

def neat : Prop := Specs.Geo06.NeatTubularNeighborhood.neat_tubularType.{0}
def framed : Prop := Specs.JointTopology.framedDiskEmbedding ∧
  Specs.JointTopology.restrictFramedTube

open SmoothManifolds.BoundaryData SmoothManifolds.CollarData
open SmoothManifolds.BundleOperationsData Specs.Geo06.NeatNormalBundle
open Specs.Geo06.TubularParametrizations

/-- Over matching collars the tube is the product of its boundary
restriction with time, up to the linear identification of normal fibers. -/
def collared : Prop :=
  ∀ {n m : ℕ} {a b : SmoothManifolds.ModelKind} {Y : Type} [TopologicalSpace Y]
    {s : Set Y} [CompactSpace s] (S : SmoothManifold n a s) (T : SmoothManifold m b Y)
    (C : SmoothCollar S) (B : SmoothCollar T)
    (h : Subtype.val ⁻¹' intrinsicBoundary T = intrinsicBoundary S),
    IsSmoothEmbedding S T Subtype.val →
    (∀ p t, (C.toHomeomorph (p,t)).val.val =
      (B.toHomeomorph (⟨p.val.val, show p.val ∈ Subtype.val ⁻¹' intrinsicBoundary T from
        h.symm ▸ p.property⟩,t)).val) →
    ∀ N : NormalBundle S T Subtype.val,
    letI := normalTopology N
    ∃ (τ : NormalizedTube N) (δ : ℝ), 0 < δ ∧
      ∀ p : intrinsicBoundary S, ∀ t : CollarTime, t.val < δ →
        ∃ L : Specs.Geo06.TubularParametrizations.NormalFiber N p.val ≃ₗ[ℝ]
          Specs.Geo06.TubularParametrizations.NormalFiber N (C.toHomeomorph (p,t)).val,
        ∀ v, (⟨p.val,v⟩ ∈ τ.tube.source ↔
          ⟨(C.toHomeomorph (p,t)).val,L v⟩ ∈ τ.tube.source) ∧
          (⟨p.val,v⟩ ∈ τ.tube.source →
            ∃ hy : τ.tube.map ⟨p.val,v⟩ ∈ intrinsicBoundary T,
              τ.tube.map ⟨(C.toHomeomorph (p,t)).val,L v⟩ =
                (B.toHomeomorph (⟨_,hy⟩,t)).val)


/-- Passing to Euclidean model atlases preserves the original embedding
and the prescribed ambient metric on the actual tangent spaces. -/
def presentations : Prop :=
  ∀ (M N : _root_.IndexGeometry.GEO12.Manifold)
    (f : M → N) (h : _root_.IndexGeometry.GEO12.RiemannianMetric N),
    M.model.boundary M = ∅ → N.model.boundary N = ∅ →
    _root_.IndexGeometry.GEO12.Embedding M N f →
    ∃ (S : SmoothManifold M.dim .euclidean M) (T : SmoothManifold N.dim .euclidean N)
      (g : RiemannianMetric T)
      (e : ∀ p, SmoothManifolds.TangentData.TangentSpace T p ≃ₗ[ℝ]
        SmoothManifolds.TangentData.TangentSpace N.presentation p),
      IsSmoothMap M.presentation S id ∧ IsSmoothMap S M.presentation id ∧
      IsSmoothMap N.presentation T id ∧ IsSmoothMap T N.presentation id ∧
      (∀ p, SmoothManifolds.DifferentialData.IsDifferential T N.presentation id p
        (e p).toLinearMap) ∧
      (∀ p v w, pairing g p v w =
        h.g p ((_root_.IndexGeometry.GEO12.Atlas.tangentEquiv N p).symm (e p v))
          ((_root_.IndexGeometry.GEO12.Atlas.tangentEquiv N p).symm (e p w))) ∧
      IsSmoothEmbedding S T f

/-- A framed compact piece (in particular a disk) in an open embedded
submanifold. The compact piece may have boundary. The tube extends across
its rim in the larger submanifold. -/
def relative : Prop :=
  ∀ {n m : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (S : SmoothManifold n .euclidean X) (T : SmoothManifold m .euclidean Y)
    (f : X → Y), IsSmoothEmbedding S T f →
    ∀ N : NormalBundle S T f,
    letI := SmoothManifolds.AbstractTubularData.normalTopology N
    ∀ K : Set X, IsCompact K → ∀ U : Set Y, IsOpen U → MapsTo f K U →
    ∀ φ : (p : X) → Euclidean (m-n) ≃ₗ[ℝ]
      SmoothManifolds.AbstractTubularData.NormalFiber N p,
    let Φ : X × Euclidean (m-n) → SmoothManifolds.AbstractTubularData.NormalTotal N :=
      fun z => ⟨z.1, φ z.1 z.2⟩
    Continuous Φ →
    ∃ (H : SmoothManifolds.AbstractTubularData.TubularNeighborhood N)
      (F : SmoothManifolds.AbstractTubularData.NormalTotal N → Y) (r : ℝ),
      JointTopology.TubeContracts.NormalCompatible N H ∧
      (∀ z : H.domain, F z.val = (H.homeomorph z).val) ∧ 0 < r ∧
      ∀ p ∈ K, ∀ v, JointTopology.Framed.radius v ≤ r →
        Φ (p,v) ∈ H.domain ∧ F (Φ (p,v)) ∈ U

end Specs.IndexGeometry.GEO12.Tube
