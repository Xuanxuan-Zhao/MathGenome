import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HCubeSphere
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C1_2

noncomputable section
universe u v
open scoped unitInterval
open P202Specs.Topology Topology
namespace JointTopology.Homotopy.HMarkedDisk.Spec
open HRel.Spec C1_2.Spec

abbrev Box (n : ℕ) := UnitCube n × I
abbrev D (n : ℕ) := ↥(P202.Cellular.Disk (n+1))
def rim (n : ℕ) : Set (D n) := {z | z.val ∈ P202.Cellular.Sphere (n+1)}
abbrev Chart (n : ℕ) := Box n ≃ₜ D n
variable {n : ℕ} {X : Type u} [TopologicalSpace X] {A : Set X} {x : A}

def good (d : Chart n) := ∀ p, d p ∈ rim n ↔ p ∈ J n ∨ p ∈ T n

def marked (d : Chart n) (A : Set X) (x : A) (f : C(D n,X)) : Prop :=
  f (d 0) = x.val ∧ Set.MapsTo f (rim n) A

def forget (d : Chart n) (a : relativeCube n A x) : C(D n,X) :=
  a.val.comp ⟨d.symm, d.symm.continuous⟩

def charts : Prop := ∀ n, ∃ d : Chart n, good d

/-- The forgetful map gives a bijection on classes by the representative criterion. -/
def comparison : Prop :=
  ∀ (n : ℕ) (d : Chart n), good d →
  ∀ (X : Type u) [TopologicalSpace X] (A : Set X) (x : A),
    (∀ a : relativeCube n A x, marked d A x (forget d a)) ∧
    (∀ f, marked d A x f → ∃ a : relativeCube n A x,
      ContinuousMap.HomotopicWith f (forget d a) (marked d A x)) ∧
    ∀ a b : relativeCube n A x, cls a = cls b ↔
      ContinuousMap.HomotopicWith (forget d a) (forget d b) (marked d A x)

def naturality : Prop :=
  ∀ (n : ℕ) (d : Chart n) (X : Type u) (Y : Type v) [TopologicalSpace X]
    [TopologicalSpace Y] (A : Set X) (B : Set Y) (x : A) (y : B)
    (k : C(X,Y)) (h : Set.MapsTo k A B) (e : k x = y) (a : relativeCube n A x),
    ∃ b : relativeCube n B y, cls b = induced n k h e (cls a) ∧
      forget d b = k.comp (forget d a)

/-- On J the restriction is constant, and on T it factors through
the boundary quotient with the indicated cubical boundary class. -/
def restriction : Prop :=
  ∀ (m : ℕ) (d : Chart (m+1)), good d →
    ∃ (p : C1_1.Spec.Sphere (m+1)) (q : C(UnitCube (m+1), C1_1.Spec.Sphere (m+1))),
      IsQuotientMap q ∧ (∀ t, q t = p ↔ t ∈ CubeBoundary (m+1)) ∧
      (∀ s t, q s = q t → s = t ∨ q s = p) ∧
      ∀ (X : Type u) [TopologicalSpace X] (A : Set X) (x : A)
        (a : relativeCube (m+1) A x),
        ∃ g : PointedMap _ A p x,
          (∀ z ∈ J (m+1), forget d a (d z) = (g.map p).val) ∧
          (∀ z, forget d a (d (z,1)) = (g.map (q z)).val) ∧
          (topFace a).val = g.map.comp q ∧ boundary m (cls a) = cubeClass (topFace a)

def compression : Prop :=
  ∀ (n : ℕ) (X : Type u) [TopologicalSpace X] (A : Set X) (f : C(D n,X)),
    (∃ g : C(D n,X), Set.range g ⊆ A ∧
      ContinuousMap.HomotopicWith f g (fun k => Set.MapsTo k (rim n) A)) →
    ∃ g : C(D n,X), Set.range g ⊆ A ∧ ContinuousMap.HomotopicRel f g (rim n)

end JointTopology.Homotopy.HMarkedDisk.Spec
