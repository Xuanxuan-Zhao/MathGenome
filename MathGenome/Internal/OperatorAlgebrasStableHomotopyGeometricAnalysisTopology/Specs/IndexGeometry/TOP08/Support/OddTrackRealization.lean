import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.DoubleTrace
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.OddCoreUniqueness

noncomputable section
namespace IndexGeometry.TOP08.OddTrackRealizationSpec
open Geometry Quadratic FramedSumSpec P202Specs.Topology
open JointTopology.Homotopy.HCover.Spec OddCoreUniquenessSpec

open GEO12 IntersectionSpec DoubleTraceSpec
open scoped Manifold Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {X : TopCat.{0}} {A : NormalSpec.Oriented X} {m : ℕ}
  {R : NormalMapSpec.Representative m A} {b : R.M}
  {P P' : Space} {S : Sphere P} {S' : Sphere P'}
  {h : P.dim + P.dim = R.M.dim} {h' : P'.dim + P'.dim = R.M.dim}
  {a : Sheet S R b h} {a' : Sheet S' R b h'} {D : Data}
  {φ : Pi1 D.M D.b →* Pi1 R.M b}

structure Slice (d : Data) (φ : Pi1 d.M d.b →* Pi1 R.M b)
    (a : Sheet S R b h) (σ : ℤ) where
  i : P ↪ d.P
  images : ∀ x y, d.g (i x) = d.g (i y) ↔ baseMap a.lift x = baseMap a.lift y
  project : ∀ x y g, prepend g (d.lift (d.j.incl (i y))) = d.lift (d.j.incl (i x)) →
    prepend (φ g) (a.lift y) = a.lift x
  src : ∀ x, chartSign d.sp (i x) = σ * chartSign S.u x
  tgt : ∀ x, chartSign d.sb (d.g (i x)) = σ * chartSign R.o (baseMap a.lift x)
  det : ∀ x y, (block d.dim (DG d (i x)) (DG d (i y))).det =
    (block h (derivative a.lift x) (derivative a.lift y)).det


def Realized (k : ℕ) (a : Sheet S R b h) (a' : Sheet S' R b h') : Prop :=
  ∃ (d : Data) (φ : Pi1 d.M d.b →* Pi1 R.M b)
    (F : Slice d φ a (-1)) (G : Slice d φ a' 1),
    d.P.dim = k ∧ DoubleTraceSpec.Extends d ∧
    (∀ z : d.P, z ∈ Set.range F.i ∨ z ∈ Set.range G.i) ∧
    (∀ x y, d.g (F.i x) ≠ d.g (G.i y)) ∧
    ((∀ p ∈ ends d, (block d.dim (DG d p.1) (DG d p.2)).det ≠ 0) → Generic d)

section
open JetSpec Set
variable {M : Space}
def mixed (f : MapsAt (fun _ : Fin 1 => P) M true) (t : Time true) (x : P) :=
  let e := extChartAt P.model x
  let d := extChartAt M.model (f 0 (t,x))
  fderivWithin ℝ (fun p : Time true × JetSpec.E P =>
    fderivWithin ℝ (fun z => d (f 0 (p.1,e.symm z))) (range P.model) p.2)
    (cube true ×ˢ range P.model) (t,e x)


def PairTest (f : MapsAt (fun _ : Fin 1 => P) M true) : Prop :=
  ∀ {t}, t ∈ cube true → t ∉ frontier (cube true) →
    ∀ {x y}, x ≠ y → f 0 (t,x) = f 0 (t,y) → ∀ w : JetSpec.E M,
      ∃ u v z, velocity f t 0 x u v - velocity f t 0 y u z = w

def RankTest (f : MapsAt (fun _ : Fin 1 => P) M true) : Prop :=
  ∀ {t}, t ∈ cube true → t ∉ frontier (cube true) →
    ∀ x (v : JetSpec.E P), v ≠ 0 → spatial f t 0 x v = 0 →
      (∀ w, spatial f t 0 x w = 0 → ∃ a : ℝ, a • v = w) ∧
      ∀ y : JetSpec.E M, ∃ u w, mixed f t x u v + spatial f t 0 x w = y
end

def statement : Prop :=
  ∀ (k : ℕ), 3 ≤ k → Odd k →
    ∀ {X : TopCat.{0}} [ConnectedSpace X] {A : NormalSpec.Oriented X}
      (R : NormalMapSpec.Representative (2*k) A) [ConnectedSpace R.M] (b : R.M)
      {P P' : Space}, P.dim = k → P'.dim = k →
    ∀ {S : Sphere P} {S' : Sphere P'}
      {h : P.dim + P.dim = R.M.dim} {h' : P'.dim + P'.dim = R.M.dim}
      (a : Sheet S R b h) (a' : Sheet S' R b h'),
    ∀ (e : P.dim = P'.dim) (j : P ≃ₜ P'),
    (∀ x, S'.radial (j x) = radialTransport e (S.radial x)) →
    GEO12.Smooth P P' j → GEO12.Smooth P' P j.symm →
    ∀ (H : a.lift.Homotopy (a'.lift.comp ⟨j,j.continuous⟩))
      (K : a.fill.Homotopy (a'.fill.comp (diskTransport e))),
    (∀ t x, K (t,S.rim x) = R.f (down (H (t,x)))) →
    ∀ f : JetSpec.MapsAt (fun _ : Fin 1 => P) R.M true,
    JetSpec.Admissible f → PairTest f → RankTest f →
    (∀ (t : unitInterval) (x : P), f 0 (fun _ => t.val,x) = down (H (t,x))) →
    ∀ L : ∀ (t : unitInterval) (x : P), Tangent P x →L[ℝ] Tangent R.M (down (H (t,x))),
    (∀ t x, Function.Injective (L t x)) →
    Continuous (fun z : unitInterval × TangentBundle P.model P =>
      (⟨down (H (z.1,z.2.1)), L z.1 z.2.1 z.2.2⟩ : TangentBundle R.M.model R.M)) →
    (∀ t, t = 0 ∨ t = 1 → ∀ x, L t x =
      mfderiv P.model R.M.model (fun y => down (H (t,y))) x) →
    Realized k a a'

end IndexGeometry.TOP08.OddTrackRealizationSpec
