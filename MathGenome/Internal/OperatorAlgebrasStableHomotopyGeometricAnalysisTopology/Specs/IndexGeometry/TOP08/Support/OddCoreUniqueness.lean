import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result4_A12

noncomputable section
namespace IndexGeometry.TOP08.OddCoreUniquenessSpec
open Geometry Quadratic IntersectionSpec FramedSumSpec P202.Cellular P202Specs.Topology
open JointTopology.Homotopy HCover.Spec HRel.Spec C1_2.Spec P202.Topology.MappingCylinder
open scoped Manifold Topology
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open OddMiddleSpec

def diskTransport {i j : ℕ} (e : i = j) : C(FramedSumSpec.Disk i, FramedSumSpec.Disk j) :=
  e ▸ ContinuousMap.id (FramedSumSpec.Disk i)

def radialTransport {i j : ℕ} (e : i = j) : E (i+1) → E (j+1) :=
  e ▸ (id : E (i+1) → E (i+1))

def SameCore {X : TopCat.{0}} {A : NormalSpec.Oriented X} {m : ℕ}
    {R : NormalMapSpec.Representative m A} {b : R.M}
    {P P' : Space} {S : Sphere P} {S' : Sphere P'}
    {h : P.dim + P.dim = R.M.dim} {h' : P'.dim + P'.dim = R.M.dim}
    (a : Sheet S R b h) (a' : Sheet S' R b h') : Prop :=
  ∃ (e : P.dim = P'.dim) (j : P ≃ₜ P'),
    (∀ x, S'.radial (j x) = radialTransport e (S.radial x)) ∧
    ∃ H : a.lift.Homotopy (a'.lift.comp ⟨j,j.continuous⟩),
    ∃ K : a.fill.Homotopy (a'.fill.comp (diskTransport e)),
      ∀ t x, K (t,S.rim x) = R.f (down (H (t,x)))

def changeDegree {Y : Type} [TopologicalSpace Y] {i j : ℕ}
    (e : i = j) (x : Cn Y i) : Cn Y j := e ▸ x

def statement : Prop :=
  ∀ (k : ℕ), 3 ≤ k → Odd k → ∀ {X : TopCat.{0}} [CWStructure X] [ConnectedSpace X]
    (T : Subcomplex X) (w : PDSpec.H (X := X) T.carrier (2*k)),
    SmoothPDSpec.simplePair T (2*k) w →
    ∀ (f : NormalMapSpec.PairMap (X := X) T.carrier (2*k) w) [ConnectedSpace f.rep.M],
    (∃ P : SimpleSpec.SmoothPair f.rep.M (f.rep.M.model.boundary f.rep.M),
      letI := P.cw
      Subdivision.SimpleOn P.sub T f.rep.f) →
    relativeConnected k (Set.range (bottom f.rep.f)) →
    ∀ (b : f.rep.M) (F : C(Total b,Total (f.rep.f b))),
    (∀ z, (F z).1 = f.rep.f z.1) →
    (∀ g z, F (prepend g z) = prepend (DeckSpec.inducedAt f.rep.f b g) (F z)) →
    ∀ (P P' : Space) (d : P.dim = k) (d' : P'.dim = k)
      (S : Sphere P) (S' : Sphere P')
      (h : P.dim + P.dim = f.rep.M.dim) (h' : P'.dim + P'.dim = f.rep.M.dim)
      (a : Sheet S f.rep b h) (a' : Sheet S' f.rep b h')
      (c : Cn P P.dim) (c' : Cn P' P'.dim),
    Fundamental P S c → Fundamental P' S' c' →
    ∀ x : Chain f.rep b k, Kernel f.rep b F x →
    homologous x (changeDegree d (imageChain a.lift c)) →
    homologous x (changeDegree d' (imageChain a'.lift c')) →
    SameCore a a'

end IndexGeometry.TOP08.OddCoreUniquenessSpec
