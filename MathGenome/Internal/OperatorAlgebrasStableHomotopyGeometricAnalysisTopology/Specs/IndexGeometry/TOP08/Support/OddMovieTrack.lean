import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.DoubleTrace
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.OddCoreUniqueness

noncomputable section
namespace IndexGeometry.TOP08.OddMovieTrackSpec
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

def Hit (a : Sheet S R b h) (p : P × P) :=
  p.1 ≠ p.2 ∧ baseMap a.lift p.1 = baseMap a.lift p.2

/-- Local comparison at one face, before choosing representatives of the
unordered pairs. The sign is negative on the incoming face. -/
structure Face (D : Data) (φ : Pi1 D.M D.b →* Pi1 R.M b)
    (a : Sheet S R b h) (σ : ℤ) where
  j : (P × P) ↪ (D.P × D.P)
  swap : ∀ p, j p.swap = (j p).swap
  hit : ∀ p, j p ∈ ends D ↔ Hit a p
  deck : ∀ p, Hit a p → ∀ g, label D (j p) g →
    prepend (φ g) (a.lift p.2) = a.lift p.1
  sign_eq : ∀ p, Hit a p → weight D (j p) =
    σ * orientedSign h R.o S.u a.lift a.lift p.1 p.2

def Joined (k : ℕ) (a : Sheet S R b h) (a' : Sheet S' R b h') : Prop :=
  ∃ (D : Data) (φ : Pi1 D.M D.b →* Pi1 R.M b)
    (F : Face D φ a (-1)) (G : Face D φ a' 1),
    D.P.dim = k ∧ Generic D ∧ DoubleTraceSpec.Extends D ∧
    (∀ p q, F.j p ≠ G.j q) ∧
    ∀ z ∈ ends D, z ∈ Set.range F.j ∨ z ∈ Set.range G.j

def fixed (P : Space) : JetSpec.Fixed (fun _ : Fin 1 => P) true :=
  fun _ => frontier (JetSpec.cube true) ×ˢ Set.univ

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
    JetSpec.Admissible f → JetSpec.General (fixed P) 2 f →
    (∀ (t : unitInterval) (x : P), f 0 (fun _ => t.val,x) = down (H (t,x))) →
    ∀ L : ∀ (t : unitInterval) (x : P), Tangent P x →L[ℝ] Tangent R.M (down (H (t,x))),
    (∀ t x, Function.Injective (L t x)) →
    Continuous (fun z : unitInterval × TangentBundle P.model P =>
      (⟨down (H (z.1,z.2.1)), L z.1 z.2.1 z.2.2⟩ : TangentBundle R.M.model R.M)) →
    (∀ t, t = 0 ∨ t = 1 → ∀ x, L t x =
      mfderiv P.model R.M.model (fun y => down (H (t,y))) x) →
    Joined k a a'

end IndexGeometry.TOP08.OddMovieTrackSpec
