import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HObCo
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HIncSum

noncomputable section
open scoped unitInterval
universe u v w
namespace JointTopology.Homotopy.HObClosed.Spec
open P202.Cellular P202Specs.Topology SubgroupCover HCG.Spec HTransport.Spec C1_5.Spec
open JointTopology.Incidence HObCo.Spec

variable {X : Type w} [TopologicalSpace X] [CWStructure X] {A : Subcomplex X}
  {b : X} {m : ℕ}

/-- Lifted incidences in the relative skeleton. The signs represent the
same oriented disk decomposition in the cover and fiber universes. -/
structure Normalized (d : RelCell A (m+1)) (l : Sheet b d.val) where
  count : ℕ
  D : Family (spherePair m) m count
  c : Fin count → RelCell A m
  sheet : ∀ i, Sheet b (c i).val
  sign : Fin count → ℤ
  unit : ∀ i, sign i = 1 ∨ sign i = -1
  coverOrientation : ∃ o, Oriented.{w} D sign o
  fiberOrientation : ∃ o, Oriented.{u} D sign o
  G : C((spherePair m).space × I,HCover.Spec.Total b)
  start : ∀ x, G (x,0) = l.val (boundaryInclusion (m+1) x)
  within : ∀ z, endpoint ⊥ (G z) ∈ stage A (m+1)
  rest : ∀ x ∈ D.rest, endpoint ⊥ (G (x,1)) ∈ stage A m
  piece : ∀ i z, G (D.param i z,1) = (sheet i).val z

def normalization : Prop :=
  ∀ {X : Type w} [TopologicalSpace X] [CWStructure X] [ConnectedSpace X]
    (A : Subcomplex X) (b : X) (m : ℕ), 1 ≤ m →
    ∀ (d : RelCell A (m+1)) (l : Sheet b d.val), Nonempty (Normalized.{u,w} d l)

variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
  {f : C(X,B)} {p : C(E,B)} {r : ℕ}

def Computes (L : System f p r) (a : HTransport.Spec.Fiber p (f b))
    (q : C(UnitCube (r+2),↥(Sphere (r+3)))) (s : LiftOn f p (stage A (r+3)))
    (o : ∀ c : RelCell A (r+3), Sheet b c.val → M r a) : Prop :=
  ∀ c : RelCell A (r+3), let d := characteristic X (r+3) c.val
    ∃ (k : C(↥(Sphere (r+3)),HTransport.Spec.Fiber p (f (d (center _))))) (y : HTransport.Spec.Fiber p (f (d (center _))))
      (i : CubeMap (r+2) y), Transported (f.comp d) (attaching s c.val) k ∧
      i.val = k.comp q ∧ ∀ (l : Sheet b c.val) (g : PathClass b (d (center _))),
        l.val (center _) = mkClass ⊥ g → L.T g a y (o c l) = Additive.ofMul (cubeClass i)

def closed : Prop :=
  ∀ {X : Type w} [TopologicalSpace X] [CWStructure X] [ConnectedSpace X]
    {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
    [Generated E] [Generated B] (f : C(X,B)) (p : C(E,B)), IsHurewiczFibration.{u,v,u} p →
    ∀ r : ℕ, (∀ y, ConnectedThrough (HTransport.Spec.Fiber p y) (r+2)) →
    ∀ (L : System f p r) (A : Subcomplex X) (b : X) (a : HTransport.Spec.Fiber p (f b))
      (q : C(UnitCube (r+2),↥(Sphere (r+3)))) (pole : ↥(Sphere (r+3))),
      Topology.IsQuotientMap q → (∀ t, q t = pole ↔ t ∈ CubeBoundary (r+2)) →
      (∀ t z, q t = q z → t = z ∨ q t = pole) →
      ∀ (s : LiftOn f p (stage A (r+3))) o, Computes L a q s o →
      ∀ (d : RelCell A (r+4)) (l : Sheet b d.val) (N : Normalized.{u,w} d l),
        ∑ i, N.sign i • o (N.c i) (N.sheet i) = 0

end JointTopology.Homotopy.HObClosed.Spec
