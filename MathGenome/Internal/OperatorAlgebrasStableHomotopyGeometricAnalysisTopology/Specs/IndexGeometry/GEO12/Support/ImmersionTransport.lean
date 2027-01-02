import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.CurvatureTransport
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0102
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0602

noncomputable section
open scoped Manifold ContDiff Topology
open Filter P202.ConnectionData P202.LeviCivitaData P202.GaussWeingartenData
open SmoothManifolds.BundleOperationsData SmoothManifolds.BundleMetricData
open SmoothManifolds.MapData P202.PullbackData
open P202.MetricData (SmoothImmersion IsMetricPreserving)
open P202.CurvatureEquationsData (covariantB AmbientEquations)
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace IndexGeometry.GEO12.Transport
open Geometry Atlas
variable {M N : Manifold} {f : M → N}
abbrev PB (f : M → N) := PullbackBundle (tangentBundle N.presentation) M.presentation f
abbrev Along (f : M → N) := ∀ x, Tangent N (f x)
abbrev PC (P : PB f) := letI := P.space.topology; Connection P.space.bundle
abbrev PS (P : PB f) := letI := P.space.topology; Section P.space.bundle
def alongField (s : Along f) := fun x => tangentEquiv N (f x) (s x)
def alongBack {P : PB f} (s : PS P) : Along f := fun x => (tangentEquiv N (f x)).symm (s.val x)
def localAlong (P : PB f) (s : Along f) (x : M) :=
  ∃ t : PS P, ∀ᶠ y in 𝓝 x, t.val y = alongField s y
def pulled (f : M → N) (Y : TangentField N) : Along f := fun x => Y (f x)
def pushed (f : M → N) (X : TangentField M) : Along f :=
  fun x => mfderiv M.model N.model f x (X x)
def nativeField (X : Field M.presentation) : TangentField M :=
  fun x => (tangentEquiv M x).symm (X.val x)
def derivativeAlong {P : PB f} (D : PC P) (X : TangentField M) (s : Along f) : Along f :=
  letI := P.space.topology
  fun x => (tangentEquiv N (f x)).symm (pointDerivative D (alongField s) x (field X x))

def tanPart (g : RiemannianMetric M) (h : RiemannianMetric N) (f : M → N)
    (x : M) (z : Tangent N (f x)) :=
  sharp g x ((h.g (f x) z).comp (mfderiv M.model N.model f x).toLinearMap)
def norPart (g : RiemannianMetric M) (h : RiemannianMetric N) (f : M → N)
    (x : M) (z : Tangent N (f x)) :=
  z - mfderiv M.model N.model f x (tanPart g h f x z)

def Comparisons (g : RiemannianMetric M) (h : RiemannianMetric N)
    {i : SmoothImmersion M.presentation N.presentation f} {P : PB f}
    {hp : letI := P.space.topology; SmoothFiberMetric P.space.bundle}
    {W : AdaptedSplitting i P hp} {m : P202.MetricData.RiemannianMetric M.presentation}
    {C : Connection (tangentBundle M.presentation)} {D : PC P}
    (G : P202.CurvatureEquationsData.Geometry i P hp W m C D) : Prop := by
  letI := P.space.topology
  letI := W.orthogonal.right.topology
  letI := W.sum.space.topology
  let B := fun X Y => alongBack (P := P) (G.normalLift (G.second X Y))
  let F := fun X => pushed f (nativeField X)
  let A := fun s => alongBack (P := P) (G.normalLift s)
  let dD := fun X => derivativeAlong (P := P) D (nativeField X)
  exact
    (∀ x z, let w := (W.iso.equiv x).symm (tangentEquiv N (f x) z)
            tangentEquiv M x (tanPart g h f x z) = w.1 ∧
            tangentEquiv N (f x) (norPart g h f x z) = w.2.val) ∧
    (∀ X Y, dD X (F Y) = pushed f (nabla g (nativeField X) (nativeField Y)) + B X Y ∧
      B X Y = B Y X) ∧
    (∀ X s x, let v := dD X (A s) x;
              -tanPart g h f x v = nativeField (G.shape s X) x ∧
              norPart g h f x v = A (G.CN.cov X s) x ∧
              ∀ Y, h.g (f x) v (F Y x) = -h.g (f x) (B X Y x) (A s x)) ∧
    (∀ X Y Z V x, rm g x (nativeField X x) (nativeField Y x) (nativeField Z x) (nativeField V x) =
      rm h (f x) (F X x) (F Y x) (F Z x) (F V x) +
      h.g (f x) (B X V x) (B Y Z x) - h.g (f x) (B Y V x) (B X Z x)) ∧
    (∀ X Y Z x, norPart g h f x (RAt h (f x) (F X x) (F Y x) (F Z x)) =
      A (covariantB G X Y Z) x - A (covariantB G Y X Z) x)
end IndexGeometry.GEO12.Transport

namespace Specs.IndexGeometry.GEO12.ImmersionTransport
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Geometry
open _root_.IndexGeometry.GEO12.Atlas _root_.IndexGeometry.GEO12.Transport
def pullDType := {M N : Manifold} → {f : M → N} → {P : PB f} → PC P →
  TangentField M → Along f → Along f
def pullDValue : pullDType := @derivativeAlong

def canonical : Prop := ∀ {M N : Manifold} {f : M → N}, Smooth M N f →
  ∀ h : RiemannianMetric N, ∃ H : IsSmoothMap M.presentation N.presentation f,
  ∃ K : Connection (tangentBundle N.presentation),
  (∃ m, Matches h m ∧ IsLeviCivita m K) ∧
  let P := bundle (tangentBundle N.presentation) M.presentation f H
  letI := P.space.topology
  ∃ D : PC P, IsPullback (tangentBundle N.presentation) K f H P D ∧
    LocalRule (tangentBundle N.presentation) K f H P D ∧
    FrameRule (tangentBundle N.presentation) K f H P D ∧
    ∀ D' : PC P, IsPullback (tangentBundle N.presentation) K f H P D' → D' = D

def leibniz : Prop := ∀ {M N : Manifold} {f : M → N} {P : PB f} (D : PC P)
  {U : Set M}, IsOpen U → ∀ {x : M}, x ∈ U → ∀ {a : M → ℝ}, ScalarOn M U a →
  ∀ {s : Along f}, localAlong P s x → ∀ X,
  derivativeAlong D X (fun y => a y • s y) x =
    d a x (X x) • s x + a x • derivativeAlong D X s x

def expansion : Prop := ∀ {M N : Manifold} {f : M → N}
  (H : IsSmoothMap M.presentation N.presentation f) (P : PB f)
  (h : RiemannianMetric N) (m : P202.MetricData.RiemannianMetric N.presentation)
  (K : Connection (tangentBundle N.presentation)) (D : PC P),
  Matches h m → IsLeviCivita m K → IsPullback (tangentBundle N.presentation) K f H P D →
  ∀ {U : Set M} {V : Set N}, IsOpen U → IsOpen V → ∀ {x : M}, x ∈ U → f x ∈ V →
  ∀ {k : ℕ} (a : Fin k → M → ℝ) (E : Fin k → TangentField N) (s : Along f),
  (∀ j, ScalarOn M U (a j)) → (∀ j, VectorFieldOn N V (E j)) →
  (∀ᶠ y in 𝓝 x, s y = ∑ j, a j y • E j (f y)) →
  localAlong P s x ∧ ∀ X, derivativeAlong D X s x =
    ∑ j, (d (a j) x (X x) • E j (f x) +
      a j x • leviCivita h (E j) (f x) (pushed f X x))

def action : Prop := ∀ {M N : Manifold} {f : M → N}
  (H : IsSmoothMap M.presentation N.presentation f) (P : PB f)
  (h : RiemannianMetric N) (m : P202.MetricData.RiemannianMetric N.presentation)
  (K : Connection (tangentBundle N.presentation)) (D : PC P),
  Matches h m → IsLeviCivita m K → IsPullback (tangentBundle N.presentation) K f H P D →
  ∀ {x : M} {X Y : TangentField M} {s : Along f},
  (∃ A, Germ X A x) → (∃ B, Germ Y B x) → localAlong P s x →
  derivativeAlong D X (derivativeAlong D Y s) x - derivativeAlong D Y (derivativeAlong D X s) x -
    derivativeAlong D (bracket X Y) s x = RAt h (f x) (pushed f X x) (pushed f Y x) (s x)

def immersion : Prop := ∀ {M N : Manifold} {f : M → N}
  (g : RiemannianMetric M) (h : RiemannianMetric N), Immersion M N f →
  (∀ x u v, h.g (f x) (mfderiv M.model N.model f x u)
    (mfderiv M.model N.model f x v) = g.g x u v) →
  ∃ i : SmoothImmersion M.presentation N.presentation f,
  (∀ x v, i.differential x (tangentEquiv M x v) = tangentEquiv N (f x) (mfderiv M.model N.model f x v)) ∧
  ∃ m n C K, Matches g m ∧ Matches h n ∧ IsLeviCivita m C ∧ IsLeviCivita n K ∧
  IsMetricPreserving m n f i.differential ∧
  let P := bundle (tangentBundle N.presentation) M.presentation f i.smooth
  letI := P.space.topology
  ∃ (hp : SmoothFiberMetric P.space.bundle) (D : PC P) (W : AdaptedSplitting i P hp)
    (G : P202.CurvatureEquationsData.Geometry i P hp W m C D),
    (∀ x, hp.form x = n.form (f x)) ∧ IsPullback (tangentBundle N.presentation) K f i.smooth P D ∧
    Comparisons g h G
end Specs.IndexGeometry.GEO12.ImmersionTransport
