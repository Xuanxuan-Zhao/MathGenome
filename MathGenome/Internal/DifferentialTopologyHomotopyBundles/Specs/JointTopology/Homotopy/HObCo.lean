import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HTransport
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HCellCover
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HCubeSphere

noncomputable section
open scoped unitInterval
universe u v w
namespace JointTopology.Homotopy.HObCo.Spec
open P202.Cellular P202Specs.Topology SubgroupCover HCG.Spec HTransport.Spec C1_5.Spec

variable {X : Type w} [TopologicalSpace X] [CWStructure X]
  {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
  (f : C(X,B)) (p : C(E,B))

def stage (A : Subcomplex X) (m : ℕ) := A.carrier ∪ skeletonLT X m

structure LiftOn (S : Set X) where
  map : C(S,E)
  over : ∀ x, p (map x) = f x.val

variable {f p}
def Extends {U V : Set X} (s : LiftOn f p U) (t : LiftOn f p V) : Prop :=
  ∀ x : U, ∀ y : V, x.val = y.val → s.map x = t.map y

def ConnectedThrough (Y : Type u) [TopologicalSpace Y] (n : ℕ) : Prop :=
  PathConnectedSpace Y ∧ ∀ k : ℕ, k+1 < n → ∀ y : Y, Subsingleton (HigherPi (k+1) Y y)

abbrev M (r : ℕ) {Y : Type u} [TopologicalSpace Y] (a : Y) := Additive (HigherPi (r+2) Y a)

/-- Retain all choices of fiber basepoint. Transport over the identity
identifies the copies, compatibly with all paths between basepoints. -/
structure System (f : C(X,B)) (p : C(E,B)) (r : ℕ) where
  T : ∀ {x y : X}, PathClass x y → ∀ a : HTransport.Spec.Fiber p (f x), ∀ b : HTransport.Spec.Fiber p (f y), M r a ≃+ M r b
  unit : ∀ x a, T (Path.Homotopic.Quotient.refl x) a a = AddEquiv.refl _
  comp : ∀ {x y z : X} (g : PathClass x y) (h : PathClass y z) a b c,
    T (g.trans h) a c = (T g a b).trans (T h b c)
  computes : ∀ {x y : X} (g : Path x y) (k : C(HTransport.Spec.Fiber p (f x),HTransport.Spec.Fiber p (f y))),
    Along p (g.map f.continuous) k → ∀ a b (d : Path (k a) b)
      (i : CubeMap (r+2) a) (j : CubeMap (r+2) b),
      Nonempty (MovingCubeHomotopy d (cubeMap ⟨k,rfl⟩ i) j) →
      T (Path.Homotopic.Quotient.mk g) a b (Additive.ofMul (cubeClass i)) = Additive.ofMul (cubeClass j)

def center (m : ℕ) : Disk m := ⟨0,Metric.mem_closedBall_self zero_le_one⟩
abbrev RelCell (A : Subcomplex X) (m : ℕ) := {c : Cell X m // c ∉ A.cells m}
abbrev Sheet (b : X) {m : ℕ} (c : Cell X m) :=
  {l : C(Disk m,HCover.Spec.Total b) // ∀ z, endpoint ⊥ (l z) = characteristic X m c z}

def attaching {A : Subcomplex X} {m : ℕ} (s : LiftOn f p (stage A m)) (c : Cell X m) :
    C(↥(Sphere m),E) :=
  ⟨fun z => s.map ⟨boundaryMap X m c z,Or.inr (attachingMap m c z).property⟩,
   s.map.continuous.comp ((continuous_subtype_val.comp (attachingMap m c).continuous).subtype_mk _)⟩

def Transported {m : ℕ} (a : C(Disk m,B)) (s : C(↥(Sphere m),E))
    (k : C(↥(Sphere m),HTransport.Spec.Fiber p (a (center m)))) : Prop :=
  ∃ (D : C(Disk m × I,Disk m)) (H : C(↥(Sphere m) × I,E)),
    (∀ z, D (z,0) = z) ∧ (∀ z, D (z,1) = center m) ∧
    (∀ z, H (z,0) = s z) ∧ (∀ z, H (z,1) = val (k z)) ∧
    ∀ z t, p (H (z,t)) = a (D (boundaryInclusion m z,t))

def Obstruction {A : Subcomplex X} {r : ℕ} (L : System f p r) (b : X) (a : HTransport.Spec.Fiber p (f b))
    (q : C(UnitCube (r+2),↥(Sphere (r+3)))) (s : LiftOn f p (stage A (r+3))) : Prop :=
  ∃ o : ∀ c : RelCell A (r+3), Sheet b c.val → M r a,
    (∀ c l l' g, (∀ z, l'.val z = HCover.Spec.prepend g (l.val z)) →
      o c l' = (L.T (pathClass g) a a).symm (o c l)) ∧
    (∀ c : RelCell A (r+3), let d := characteristic X (r+3) c.val
      ∃ (k : C(↥(Sphere (r+3)),HTransport.Spec.Fiber p (f (d (center _))))) (y : HTransport.Spec.Fiber p (f (d (center _))))
        (i : CubeMap (r+2) y), Transported (f.comp d) (attaching s c.val) k ∧
        i.val = k.comp q ∧ ∀ (l : Sheet b c.val) (g : PathClass b (d (center _))),
          l.val (center _) = mkClass ⊥ g → L.T g a y (o c l) = Additive.ofMul (cubeClass i)) ∧
    ((∃ t : LiftOn f p (stage A (r+4)), Extends s t) ↔ ∀ c l, o c l = 0)

def primary : Prop :=
  ∀ {X : Type w} [TopologicalSpace X] [CWStructure X] [ConnectedSpace X]
    {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
    [Generated E] [Generated B] (f : C(X,B)) (p : C(E,B)), IsHurewiczFibration.{u,v,u} p →
    ∀ r : ℕ, (∀ y, ConnectedThrough (HTransport.Spec.Fiber p y) (r+2)) →
    (∃ L : System f p r, ∀ (A : Subcomplex X) (b : X) (a : HTransport.Spec.Fiber p (f b)),
      (∀ s : LiftOn f p A.carrier, ∃ t : LiftOn f p (stage A (r+3)), Extends s t) ∧
      (∀ c : RelCell A (r+3), Nonempty (Sheet b c.val)) ∧
      ∀ (q : C(UnitCube (r+2),↥(Sphere (r+3)))) (pole : ↥(Sphere (r+3))),
        Topology.IsQuotientMap q → (∀ t, q t = pole ↔ t ∈ CubeBoundary (r+2)) →
        (∀ t z, q t = q z → t = z ∨ q t = pole) →
        ∀ s : LiftOn f p (stage A (r+3)), Obstruction L b a q s)

end JointTopology.Homotopy.HObCo.Spec
