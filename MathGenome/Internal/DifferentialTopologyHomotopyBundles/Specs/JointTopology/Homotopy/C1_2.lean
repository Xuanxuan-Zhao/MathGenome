import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HRel
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HCGMaps
import Mathlib.Algebra.Group.TransferInstance

noncomputable section
universe u v
open scoped unitInterval
open P202Specs.Topology
namespace JointTopology.Homotopy.C1_2.Spec
open HRel.Spec HCG

variable {X : Type u} [TopologicalSpace X] {A : Set X} {x : A} {n : ℕ}

abbrev cls (a : relativeCube n A x) : relativePi n A x := Quotient.mk _ a

def pathsTo (A : Set X) (x : A) : Set C(I, X) := {p | p 0 = x.val ∧ p 1 ∈ A}
abbrev P (A : Set X) (x : A) := HCG.Spec.kSubspace (pathsTo A x)

def base (A : Set X) (x : A) : P A x :=
  forgetK.symm ⟨ContinuousMap.const _ x.val, rfl, x.property⟩

def adjoint (a : relativeCube n A x) (b : CubeMap n (base A x)) : Prop :=
  ∀ z t, (forgetK (b.val z)).val t = a.val (z,t)

def product (i : Fin n) (a b c : relativeCube n A x) : Prop :=
  ∀ (z : UnitCube n) (t : I), c.val (z,t) =
    if (z i : ℝ) ≤ 1 / 2 then
      a.val (Function.update z i (Set.projIcc 0 1 zero_le_one (2 * z i)), t)
    else b.val (Function.update z i (Set.projIcc 0 1 zero_le_one (2 * z i - 1)), t)

def laws (G : Group (relativePi (n+1) A x)) : Prop :=
  letI := G
  ∀ (i : Fin (n+1)) (a b : relativeCube (n+1) A x),
    ∃ c, product i a b c ∧ cls c = cls a * cls b

def groups : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (A : Set X) (x : A) (n : ℕ),
    ∃ G : Group (relativePi (n+1) A x), letI := G
    laws G ∧ constantClass (n+1) A x = 1 ∧
    (0 < n → ∀ a b : relativePi (n+1) A x, a * b = b * a) ∧
    ∃ (E : relativePi (n+1) A x ≃* HigherPi (n+1) (P A x) (base A x))
      (ev : PointedMap (P A x) A (base A x) x),
      (∀ p, (ev.map p).val = (forgetK p).val 1) ∧
      (∀ a, ∃ b, adjoint a b ∧ E (cls a) = cubeClass b) ∧
      (∀ a, boundary n a = higherInduced n ev (E a)) ∧
      ∀ a b : relativePi (n+1) A x, boundary n (a * b) = boundary n a * boundary n b

def degreeOne : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (A : Set X) (x : A),
    ∃ E : relativePi 0 A x ≃ RelativePiOne A x,
      E (constantClass 0 A x) = relativeOnePoint A x ∧
      ∀ a : relativeCube 0 A x, ∃ p : RelativePath A x,
        (∀ t, p.map t = a.val (0,t)) ∧ E (cls a) = relativePathClass p ∧
        endpoint (cls a) = ZerothHomotopy.mk (⟨p.map 1, p.target_mem⟩ : A)

def snoc (p : UnitCube n × I) : UnitCube (n+1) :=
  Fin.snoc (α := fun _ => I) p.1 p.2

def includes (j : HigherPi (n+1) X x.val → relativePi n A x) : Prop :=
  ∀ a : CubeMap (n+1) x.val, ∃ b : relativeCube n A x,
    (∀ p, b.val p = a.val (snoc p)) ∧ j (cubeClass a) = cls b

def inclusion : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (A : Set X) (x : A),
    (∃ j : HigherPi 1 X x.val → relativePi 0 A x, includes j ∧
      j 1 = constantClass 0 A x) ∧
    ∀ (n : ℕ) (G : Group (relativePi (n+1) A x)), letI := G
    laws G → ∃ j : HigherPi (n+2) X x.val →* relativePi (n+1) A x, includes j

def naturality : Prop :=
  ∀ (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y]
    (A : Set X) (B : Set Y) (x : A) (y : B) (k : C(X,Y)) (h : Set.MapsTo k A B)
    (e : k x = y),
    ∃ r : PointedMap A B x y, (∀ a, (r.map a).val = k a) ∧
      (∀ a, endpoint (induced 0 k h e a) = componentMap r.map (endpoint a)) ∧
      (∀ n, induced n k h e (constantClass n A x) = constantClass n B y) ∧
      (∀ n a, boundary n (induced (n+1) k h e a) = higherInduced n r (boundary n a)) ∧
      (∀ n (j : HigherPi (n+1) X x.val → relativePi n A x)
        (l : HigherPi (n+1) Y y.val → relativePi n B y), includes j → includes l →
        ∀ a, induced n k h e (j a) = l (higherInduced n ⟨k,e⟩ a)) ∧
      ∀ (n : ℕ) (G : Group (relativePi (n+1) A x)) (D : Group (relativePi (n+1) B y)),
        letI := G
        letI := D
        laws G → laws D → ∀ a b, induced (n+1) k h e (a * b) =
          induced (n+1) k h e a * induced (n+1) k h e b

end JointTopology.Homotopy.C1_2.Spec
