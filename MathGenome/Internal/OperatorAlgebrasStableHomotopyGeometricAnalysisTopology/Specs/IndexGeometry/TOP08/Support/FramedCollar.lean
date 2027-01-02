import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FramedSum

noncomputable section
namespace IndexGeometry.TOP08.FramedCollarSpec
open FramedSumSpec Geometry GEO12 IntersectionSpec
open JointTopology.Homotopy.HCover.Spec P202Specs.Topology
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {X : TopCat.{0}} {A : NormalSpec.Oriented X}
  {m : ℕ} {R : NormalMapSpec.Representative m A} {b : R.M}
  {P : Space} {S : FramedSumSpec.Sphere P} {h : P.dim + P.dim = R.M.dim}

def slice (H : C(Time × P, Total b)) (t : Time) : C(P, Total b) :=
  ⟨fun x => H (t,x), by fun_prop⟩

structure Deformation (e : Sheet S R b h) where
  H : C(Time × P, Total b)
  N : Fin P.dim → Time × P → E R.M.dim
  start : slice H 0 = e.lift
  initial : ∀ i x, N i (0,x) = e.N i x
  inside : Set.range H ⊆ interiorLift b
  immersed : ∀ t, Immersion P R.M (baseMap (slice H t))
  framed : ∀ t, Framing (slice H t) (fun i x => N i (t,x))
  columns : ∀ i, Continuous fun p => (⟨down (H p),N i p⟩ : TangentBundle R.M.model R.M)
  spatial : Continuous fun p : Time × TangentBundle P.model P =>
    (⟨down (H (p.1,p.2.proj)), derivative (slice H p.1) p.2.proj p.2.2⟩ :
      TangentBundle R.M.model R.M)
  oriented : ∀ x, chartSign S.u x * chartSign R.o (baseMap (slice H 1) x) *
    sign (IntersectionSpec.block h (derivative (slice H 1) x)
      (LinearMap.toContinuousLinearMap (LinearMap.pi fun i =>
        ∑ j, (N j (1,x) i) • LinearMap.proj j))).det = 1
  transverse : ∀ x y, x ≠ y → baseMap (slice H 1) x = baseMap (slice H 1) y →
    (IntersectionSpec.block h (derivative (slice H 1) x) (derivative (slice H 1) y)).det ≠ 0
  simple : ∀ x y z, baseMap (slice H 1) x = baseMap (slice H 1) y →
    baseMap (slice H 1) x = baseMap (slice H 1) z → x = y ∨ x = z ∨ y = z

def transportType : Prop :=
  ∀ {X : TopCat.{0}} {A : NormalSpec.Oriented X} {m : ℕ}
    {R : NormalMapSpec.Representative m A} [ConnectedSpace R.M] {b : R.M}
    {P : Space} {S : FramedSumSpec.Sphere P} {h : P.dim + P.dim = R.M.dim}
    {a e : Sheet S R b h} {g : Pi1 R.M b} {neg : Bool},
    Parallel a e g neg → ∀ D : Deformation e, ∃ c : Sheet S R b h,
      c.lift = slice D.H 1 ∧ (∀ i x, c.N i x = D.N i (1,x)) ∧
      Parallel a c g neg ∧ Related c.toCore e.toCore
end IndexGeometry.TOP08.FramedCollarSpec
