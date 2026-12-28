import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HObCo
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HIncSum
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C3_9

noncomputable section
open scoped unitInterval
universe u v w
namespace JointTopology.Homotopy.HObChange.Spec
open P202.Cellular P202Specs.Topology SubgroupCover HCG.Spec HTransport.Spec C1_5.Spec
open HObCo.Spec HDiffDisk.Spec JointTopology.Incidence
open P202Specs.RelativeSingularChains
set_option backward.isDefEq.respectTransparency false

def diskId (m : ℕ) : ClosedDisk m ≃ₜ Disk m where
  toFun z := ⟨z.val, by simpa [Metric.mem_closedBall] using z.property⟩
  invFun z := ⟨z.val, mem_closedBall_zero_iff.mp z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

structure Orientation (m : ℕ) where
  frame : Frame m
  q : C(UnitCube m,↥(Sphere (m+1)))
  pole : ↥(Sphere (m+1))
  quotient : Topology.IsQuotientMap q
  boundary : ∀ t, q t = pole ↔ t ∈ CubeBoundary m
  injective : ∀ t z, q t = q z → t = z ∨ q t = pole

variable {m n r : ℕ}

def collapse (Q : Orientation m) : C(Disk m,↥(Sphere (m+1))) :=
  ⟨fun z => Q.q (Q.frame.d.symm ((diskId m).symm z)), by fun_prop⟩

/-- Compare both fundamental classes in the sphere relative to its pole. -/
def Signs (Q : Orientation m) (D : Family (spherePair m) m n) (s : Fin n → ℤ) : Prop :=
  let P : Pair.{0} := ⟨(spherePair m).space,{Q.pole}⟩
  ∃ o, Oriented.{0} D s o ∧
    ∃ h : ∀ x : Disk m, ‖x.val‖ = 1 → collapse Q x ∈ P.subspace,
      ∀ z, (H m).map (fromDisk (Q := P) (collapse Q) h) (o z) =
        (H m).map (fromSmall (P := spherePair m) (Q := P) (ContinuousMap.id _)
          (by intro x hx; exact False.elim hx)) z

variable {X : Type w} [TopologicalSpace X] [CWStructure X]
  {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
  {f : C(X,B)} {p : C(E,B)} {A : Subcomplex X} {b : X} {a : HTransport.Spec.Fiber p (f b)}

abbrev Values (A : Subcomplex X) (b : X) (a : HTransport.Spec.Fiber p (f b)) (r m : ℕ) :=
  ∀ c : RelCell A m, Sheet b c.val → M r a

def Equivariant (L : System f p r) (o : Values A b a r m) : Prop :=
  ∀ c l l' g, (∀ z, l'.val z = HCover.Spec.prepend g (l.val z)) →
    o c l' = (L.T (pathClass g) a a).symm (o c l)

def RepresentsAt (L : System f p r) (o : Values A b a r m) (c : RelCell A m)
    {y : HTransport.Spec.Fiber p (f (characteristic X m c.val (HObCo.Spec.center m)))}
    (i : CubeMap (r+2) y) : Prop :=
  ∀ (l : Sheet b c.val) (g : PathClass b (characteristic X m c.val (HObCo.Spec.center m))),
    l.val (HObCo.Spec.center m) = mkClass ⊥ g →
      L.T g a y (o c l) = Additive.ofMul (cubeClass i)

def IsObstruction (L : System f p r) (Q : Orientation (r+2))
    (s : LiftOn f p (stage A (r+3))) (o : Values A b a r (r+3)) : Prop :=
  Equivariant L o ∧ ∀ c : RelCell A (r+3), let d := characteristic X (r+3) c.val
    ∃ (k : C(↥(Sphere (r+3)),HTransport.Spec.Fiber p (f (d (HObCo.Spec.center _)))))
      (y : HTransport.Spec.Fiber p (f (d (HObCo.Spec.center _)))) (i : CubeMap (r+2) y),
      Transported (f.comp d) (attaching s c.val) k ∧ i.val = k.comp Q.q ∧ RepresentsAt L o c i

def Agree (s t : LiftOn f p (stage A (m+1))) : Prop :=
  ∀ x, x.val ∈ stage A m → s.map x = t.map x

def Vertical (s t : LiftOn f p (stage A m)) : Prop :=
  ∃ F : C(↥(stage A m) × I,E), (∀ x, F (x,0) = s.map x) ∧
    (∀ x, F (x,1) = t.map x) ∧ (∀ x j, p (F (x,j)) = f x.val) ∧
    ∀ x, x.val ∈ A.carrier → ∀ j, F (x,j) = s.map x

/-- Transport the two halves together, with common seam throughout. -/
def Difference (L : System f p r) (Q : Orientation (r+2))
    (t s : LiftOn f p (stage A (r+3))) (v : Values A b a r (r+2)) : Prop :=
  Agree t s ∧ Equivariant L v ∧ ∀ c : RelCell A (r+2),
    let d := characteristic X (r+2) c.val
    let F := HTransport.Spec.Fiber p (f (d (HObCo.Spec.center _)))
    ∃ (D : C(Disk (r+2) × I,Disk (r+2))) (U V : C(ClosedDisk (r+2) × I,E))
      (k l : C(ClosedDisk (r+2),F)) (h : Same k l),
      (∀ z, D (z,0) = z) ∧ (∀ z, D (z,1) = HObCo.Spec.center _) ∧
      (∀ z, ∃ x : stage A (r+3), x.val = d (diskId _ z) ∧
        U (z,0) = t.map x ∧ V (z,0) = s.map x) ∧
      (∀ z j, p (U (z,j)) = f (d (D (diskId _ z,j))) ∧
        p (V (z,j)) = f (d (D (diskId _ z,j)))) ∧
      (∀ z ∈ DiskBoundary _, ∀ j, U (z,j) = V (z,j)) ∧
      (∀ z, U (z,1) = val (k z) ∧ V (z,1) = val (l z)) ∧
      RepresentsAt L v c (glued Q.frame k l h)

/-- Lifted cellular incidences computed by the normal form of Lemma 3.8. -/
def Coboundary (Q : Orientation (r+2)) (v : Values A b a r (r+2))
    (w : Values A b a r (r+3)) : Prop :=
  ∀ (c : RelCell A (r+3)) (l : Sheet b c.val),
    ∃ (G : C(↥(Sphere (r+3)) × I,HCover.Spec.Total b)) (n : ℕ)
      (D : Family (spherePair (r+2)) (r+2) n) (s : Fin n → ℤ)
      (e : Fin n → RelCell A (r+2)) (h : ∀ i, Sheet b (e i).val),
      (∀ z, G (z,0) = l.val (boundaryInclusion _ z)) ∧
      (∀ z, endpoint ⊥ (G z) ∈ stage A (r+3)) ∧
      (∀ z ∈ D.rest, endpoint ⊥ (G (z,1)) ∈ stage A (r+2)) ∧
      (∀ i z, G (D.param i z,1) = (h i).val z) ∧
      (∀ i, s i = 1 ∨ s i = -1) ∧ Signs Q D s ∧
      w c l = ∑ i, s i • v (e i) (h i)

def change : Prop :=
  ∀ {X : Type w} [TopologicalSpace X] [CWStructure X] [ConnectedSpace X]
    {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
    [Generated E] [Generated B] (f : C(X,B)) (p : C(E,B)), IsHurewiczFibration.{u,v,u} p →
    ∀ r : ℕ, (∀ y, ConnectedThrough (HTransport.Spec.Fiber p y) (r+2)) →
    ∀ (L : System f p r) (A : Subcomplex X) (b : X) (a : HTransport.Spec.Fiber p (f b))
      (Q : Orientation (r+2)) (s : LiftOn f p (stage A (r+3))),
      (∀ t, Agree t s → ∃ v : Values A b a r (r+2), Difference L Q t s v) ∧
      (∀ t (v : Values A b a r (r+2)), Difference L Q t s v →
        ∀ o' o : Values A b a r (r+3), IsObstruction L Q t o' → IsObstruction L Q s o →
          Coboundary Q v (o' - o)) ∧
      (∀ v : Values A b a r (r+2), Equivariant L v → ∃ t, Difference L Q t s v) ∧
      (∀ t : LiftOn f p (stage A (r+3)), (∀ x, x.val ∈ A.carrier → s.map x = t.map x) →
        ∃ s', Vertical s s' ∧ Agree s' t ∧
          ∀ o : Values A b a r (r+3), IsObstruction L Q s o ↔ IsObstruction L Q s' o)

end JointTopology.Homotopy.HObChange.Spec
