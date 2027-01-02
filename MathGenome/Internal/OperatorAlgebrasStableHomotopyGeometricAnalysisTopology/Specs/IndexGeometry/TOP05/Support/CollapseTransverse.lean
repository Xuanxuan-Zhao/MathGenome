import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Collapse
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.CollapseNormalModel

noncomputable section
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
open SmoothManifolds.MapClassData SmoothManifolds.TangentData SmoothManifolds.DifferentialData
open SmoothManifolds.BundleData Bundle Set Topology P202.CurveConnectionData
open scoped OnePoint Topology
namespace IndexGeometry.TOP05.Transverse
open CollapseSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {L B X Y : Type} [TopologicalSpace L] [TopologicalSpace B]
  [TopologicalSpace X] [TopologicalSpace Y]

/-- The normal presentation includes the quotient of the actual ambient tangent space. -/
structure Normal (L X : Type) [TopologicalSpace L] [TopologicalSpace X] where
  n : ℕ
  m : ℕ
  S : SmoothManifold n .euclidean L
  T : SmoothManifold m .euclidean X
  i : C(L,X)
  emb : IsSmoothEmbedding S T i
  E : L → Type
  [group : ∀ x, AddCommGroup (E x)]
  [moduleE : ∀ x, Module ℝ (E x)]
  [top : TopologicalSpace (TotalSpace (Euclidean (m-n)) E)]
  ι : Type
  bundle : SmoothVectorBundle S (m-n) ι E
  model : NormalModel (m-n) E
  di : ∀ x, TangentSpace S x →ₗ[ℝ] TangentSpace T (i x)
  diff : ∀ x, IsDifferential S T i x (di x)
  q : ∀ x, TangentSpace T (i x) →ₗ[ℝ] model.plane.Fiber x
  onto : ∀ x, Function.Surjective (q x)
  ker : ∀ x, LinearMap.ker (q x) = LinearMap.range (di x)

attribute [instance] Normal.group Normal.moduleE Normal.top
variable (A : Normal L X) (D : Normal B Y)
abbrev Normal.P (A : Normal L X) := A.model.plane
abbrev Normal.Z (A : Normal L X) := TotalSpace (Euclidean (A.m-A.n)) A.E

def shift {m : ℕ} (T : SmoothManifold m .euclidean X) {x y : X} (h : x = y)
    (v : TangentSpace T x) : TangentSpace T y := h ▸ v

/-- Normalization tests just one tube, by the velocity of each vertical line. -/
structure Tube where
  j : C(A.P.Total,X)
  op : IsOpenEmbedding j
  zero : ∀ x, j (A.P.point x 0) = A.i x
  smooth : IsSmoothMap A.bundle.totalManifold A.T (j ∘ A.model.total)
  inverseSmooth : ∀ x : L, ∃ r : X → A.Z,
    ManifoldSmoothAt A.T.smoothStructure.val A.bundle.totalManifold.smoothStructure.val r (A.i x) ∧
    ∀ᶠ z in 𝓝 (A.P.point x 0), r (j z) = A.model.total.symm z
  normalized : ∀ x (v : A.P.Fiber x),
    let c := fun t : ℝ => j (A.P.point x (t • v))
    ∃ (h : c 0 = A.i x) (w : TangentSpace A.T (c 0)),
      HasVelocityWithinAt A.T c univ 0 w ∧ A.q x (shift A.T h w) = v

/-- Transversality of a pullback square in quotient form. No topology or
tube-coordinate formula is imposed on the induced linear equivalences. -/
structure Square where
  f : C(X,Y)
  g : C(L,B)
  smooth : IsSmoothMap A.T D.T f
  smoothBase : IsSmoothMap A.S D.S g
  comm : ∀ x, f (A.i x) = D.i (g x)
  cart : f ⁻¹' range D.i = range A.i
  df : ∀ x, TangentSpace A.T x →ₗ[ℝ] TangentSpace D.T (f x)
  diff : ∀ x, IsDifferential A.T D.T f x (df x)
  normal : ∀ x, A.P.Fiber x ≃ₗ[ℝ] D.P.Fiber (g x)
  induced : ∀ x w, normal x (A.q x w) = D.q (g x) (shift D.T (comm x) (df (A.i x) w))

variable {A D}
def Square.linear (s : Square A D) (z : A.P.Total) : D.P.Total :=
  D.P.point (s.g (A.P.proj z)) (s.normal _ (A.P.vector z))

def Data (s : Square A D) (a : Tube A) (d : Tube D)
    (n : A.P.Metric) (m : D.P.Metric) : Prop :=
  ∃ (u : C(OnePoint X,OnePoint Y)) (l : C(OnePoint A.P.Total,OnePoint D.P.Total)),
    ⇑u = OnePoint.map s.f ∧ ⇑l = OnePoint.map s.linear ∧ u ∞ = ∞ ∧ l ∞ = ∞ ∧
    u ⁻¹' (OnePoint.some '' (d.j '' zeros D.P m)) =
      OnePoint.some '' (a.j '' zeros A.P n) ∧
    l ⁻¹' coreImage D.P m = coreImage A.P n ∧ InCharts A.P n D.P a.j d.j u l

/-- Coordinates for the sum are a normal vector and a twisting vector
based at its origin. -/
structure Lift (a : Tube A) (V : PlaneBundle ℝ X) where
  origin : C(A.P.Total,X)
  base : ∀ z, origin z = A.i (A.P.proj z)
  e : (V.pullback origin).Total → V.Total
  op : IsOpenEmbedding e
  iso : ∀ z, V.Fiber (origin z) ≃ₗ[ℝ] V.Fiber (a.j z)
  formula : ∀ z v, e ((V.pullback origin).point z v) = V.point (a.j z) (iso z v)
  fixed : ∀ x v, e ((V.pullback origin).point (A.P.point x 0) v) =
    V.point (origin (A.P.point x 0)) v

def Twist (s : Square A D) (a : Tube A) (d : Tube D) (V : PlaneBundle ℝ Y)
    (p : Lift a (V.pullback s.f)) (r : Lift d V) : Prop :=
  let U := (V.pullback s.f).pullback p.origin
  let W := V.pullback r.origin
  ∃ (u : C(OnePoint (V.pullback s.f).Total,OnePoint V.Total))
    (l : C(OnePoint U.Total,OnePoint W.Total)),
    ⇑u = OnePoint.map (Thom.pullbackTotal V s.f) ∧ u ∞ = ∞ ∧ l ∞ = ∞ ∧
    (∀ z v, ∃ w, l ↑(U.point z v) = ↑(W.point (s.linear z) w) ∧
      V.point (r.origin (s.linear z)) w = V.point (s.f (p.origin z)) v) ∧
    ∃ F G : C(OnePoint (V.pullback s.f).Total,OnePoint W.Total),
      ⇑F = l ∘ collapse p.e ∧ ⇑G = collapse r.e ∘ u ∧ F.HomotopicRel G {∞}

namespace Expected
variable [CompactSpace L] [CompactSpace B] [CompactSpace X] [CompactSpace Y]
def comparison : Prop :=
  ∀ {L B X Y : Type} [TopologicalSpace L] [TopologicalSpace B] [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace L] [CompactSpace B] [CompactSpace X] [CompactSpace Y]
    {A : Normal L X} {D : Normal B Y} (s : Square A D) (a : Tube A) (d : Tube D)
    (n : A.P.Metric) (m : D.P.Metric), Data s a d n m

def independence : Prop :=
  ∀ {L X : Type} [TopologicalSpace L] [TopologicalSpace X] [CompactSpace L] [CompactSpace X]
    {A : Normal L X} (a d : Tube A) (n : A.P.Metric), InCharts A.P n A.P a.j d.j id id

def twisted : Prop :=
  transverseChartComparison →
  ∀ {L B X Y : Type} [TopologicalSpace L] [TopologicalSpace B] [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace L] [CompactSpace B] [CompactSpace X] [CompactSpace Y]
    {A : Normal L X} {D : Normal B Y} (s : Square A D) (a : Tube A) (d : Tube D)
    (V : PlaneBundle ℝ Y) (p : Lift a (V.pullback s.f)) (r : Lift d V), Twist s a d V p r

open Specs.Geo0702.Focal.FocalData Specs.Geo0702.Focal.NormalSplitting
open Specs.Geo0702.Focal.NormalDifferential P202.MetricData SmoothManifolds.PartitionData
def exponential : Prop :=
  ∀ {n m : ℕ} {L X : Type} [TopologicalSpace L] [TopologicalSpace X]
    [CompactSpace L] [CompactSpace X]
    (S : SmoothManifold n .euclidean L) (T : SmoothManifold m .euclidean X)
    (i : L → X), IsSmoothEmbedding S T i → n < m →
    ∀ h : RiemannianMetric T, ∃ (g : RiemannianMetric S) (D : EmbeddedSubmanifold S T i g h),
    letI := (normalBundle D).topology
    ∃ A : Normal L X, HEq A.S S ∧ HEq A.T T ∧ ⇑A.i = i ∧
      ∃ M : NormalModel (m-n) (fun x =>
        Specs.Geo0702.Immersion.ImmersionData.NormalFiber D.immersion D.geometry.ambientMetric x),
      ∃ eq : A.P = M.plane, ∀ U : Set X, IsOpen U → range i ⊆ U →
      ∃ (a : Tube A) (r : L → ℝ) (c : ℝ), ScalarSmooth S.smoothStructure.val r ∧
        0 < c ∧ (∀ x, c < r x) ∧ range a.j ⊆ U ∧
        ∀ z : NormalVector D, a.j (eq.symm ▸ M.total z) =
          normalExp D ⟨z.proj,(r z.proj / Real.sqrt (r z.proj ^ 2 + squaredLength D z)) • z.snd⟩
end Expected
end IndexGeometry.TOP05.Transverse
