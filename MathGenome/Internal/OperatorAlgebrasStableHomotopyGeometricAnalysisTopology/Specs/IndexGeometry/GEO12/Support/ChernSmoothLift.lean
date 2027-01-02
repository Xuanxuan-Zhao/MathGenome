import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ChernForms
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BChernForm

noncomputable section
namespace IndexGeometry.GEO12.ChernSmoothLift
open TOP05 ChernForms JointTopology.Bundles Frames FrameEquivalence SmoothFrames
open Specs.Geo0702.Core.Principal SmoothManifolds
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {W : SmoothBundle M ℂ} {V : PlaneBundle ℂ M}
  (u : Forget.Underlying W V) (h : W.Metric)

structure Data where
  S : SmoothManifold M.dim .euclidean M
  forward : IsSmoothMap M.presentation S id
  backward : IsSmoothMap S M.presentation id
  A : Lift S (fixed u)
  m : (fixed u).Metric
  e : ∀ x, W.fiber x ≃ₗ[ℂ] (fixed u).E x
  metric : ∀ x v w, m.inner x (e x v) (e x w) = h.h x w v
  rank : (fixed u).rank = W.rank
  C : ChernForm.Model (fixed u).rank
  P : Type
  [top : TopologicalSpace P]
  B : Principal C S P
  J : Link (ChernForm.U (fixed u).rank).subtype B.toPrincipalBundle (fixed u) (some m)
  evaluates : Evaluates (B := B) A J

attribute [instance] Data.top
variable {u h} (D : Data u h)

structure Local (U : Set M) where
  opened : IsOpen U
  s : U → D.P
  proj : ∀ x, D.B.proj (s x) = x.val
  smooth : IsSmoothMap (openManifold D.S U opened) D.B.totalManifold s

abbrev BasisMap (u : Forget.Underlying W V) :=
  ∀ x, Std ℂ (fixed u).rank ≃ₗ[ℂ] W.fiber x

structure Presentation (u : Forget.Underlying W V) (h : W.Metric) extends Data u h where
  frame : ∀ {U}, Local toData U → BasisMap u
  eval : ∀ {U} (s : Local toData U) (x : U) v,
    J.ev (s.s x) v = ⟨x.val, e x.val (frame s x.val v)⟩
  orthonormal : ∀ {U} (s : Local toData U) x, x ∈ U → ∀ v w,
    h.h x (frame s x v) (frame s x w) = JointTopology.Bundles.Frames.pairing w v
  columns : ∀ {U} (s : Local toData U) v, W.SectionOn U (fun x => frame s x v)
  coordinates : ∀ {U} (s : Local toData U) t, W.SectionOn U t →
    ∀ i, ScalarOn M U (fun x => (frame s x).symm (t x) i)
  change : ∀ {U T} (s : Local toData U) (t : Local toData T) (x : M)
    (hx : x ∈ U) (hy : x ∈ T) (g : ChernForm.U (fixed u).rank),
    B.action.act (s.s ⟨x,hx⟩) g = t.s ⟨x,hy⟩ →
      ∀ v, (frame s x).symm (frame t x v) = g.val v
  cover : ∀ x : M, ∃ U, x ∈ U ∧ Nonempty (Local toData U)

def resultType : Prop := ∀ {M : Manifold}, Closed M →
  ∀ {W : SmoothBundle M ℂ} {V : PlaneBundle ℂ M}
    (u : Forget.Underlying W V) (h : W.Metric), Nonempty (Presentation u h)
end IndexGeometry.GEO12.ChernSmoothLift
