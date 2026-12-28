import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C1_2

noncomputable section
universe u v
open scoped unitInterval
open P202Specs.Topology
namespace JointTopology.Homotopy.C1_3.Spec
open HRel.Spec C1_2.Spec

variable {X : Type u} [TopologicalSpace X] {n : ℕ}

def Absolute {x y : X} (d : Path x y)
    (E : HigherPi (n+1) X x ≃* HigherPi (n+1) X y) : Prop :=
  ∀ a b, MovingCubeHomotopy d a b → E (cubeClass a) = cubeClass b

variable {A : Set X} {x y : A}

structure Moving (d : Path x y) (a : relativeCube n A x) (b : relativeCube n A y)
    extends a.val.Homotopy b.val where
  trace : ∀ t, admissible n A (d t) (toHomotopy.curry t)

def Relative (d : Path x y) (E : relativePi n A x ≃ relativePi n A y) : Prop :=
  ∀ a b, Moving d a b → E (cls a) = cls b

def existence : Prop :=
  (∀ (X : Type u) [TopologicalSpace X] (x y : X) (d : Path x y) (n : ℕ),
    (∃! E : HigherPi (n+1) X x ≃* HigherPi (n+1) X y, Absolute d E) ∧
    ∀ a : CubeMap (n+1) x, ∃ b, Nonempty (MovingCubeHomotopy d a b)) ∧
  ∀ (X : Type u) [TopologicalSpace X] (A : Set X) (x y : A) (d : Path x y) (n : ℕ),
    (∃! E : relativePi n A x ≃ relativePi n A y, Relative d E) ∧
    ∀ a : relativeCube n A x, ∃ b, Nonempty (Moving d a b)

def compatibility : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (A : Set X) (x y : A) (d : Path x y),
    (∀ n (E : relativePi n A x ≃ relativePi n A y), Relative d E →
      E (constantClass n A x) = constantClass n A y) ∧
    (∀ E : relativePi 0 A x ≃ relativePi 0 A y, Relative d E →
      ∀ a, endpoint (E a) = endpoint a) ∧
    ∀ n (E : relativePi (n+1) A x ≃ relativePi (n+1) A y), Relative d E →
      (∀ F : HigherPi (n+1) A x ≃* HigherPi (n+1) A y, Absolute d F →
        ∀ a, boundary n (E a) = F (boundary n a)) ∧
      ∀ (G : Group (relativePi (n+1) A x)) (D : Group (relativePi (n+1) A y)),
        letI := G
        letI := D
        laws G → laws D → ∀ a b, E (a * b) = E a * E b

def naturality : Prop :=
  ∀ (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y] (k : C(X,Y)) (n : ℕ),
    (∀ (x y : X) (d : Path x y) (E : HigherPi (n+1) X x ≃* HigherPi (n+1) X y)
      (F : HigherPi (n+1) Y (k x) ≃* HigherPi (n+1) Y (k y)),
      Absolute d E → Absolute (d.map k.continuous) F → ∀ a,
        higherInduced n ⟨k,rfl⟩ (E a) = F (higherInduced n ⟨k,rfl⟩ a)) ∧
    ∀ (A : Set X) (B : Set Y) (h : Set.MapsTo k A B) (x y : A) (d : Path x y),
      let r : C(A,B) := ⟨fun a => ⟨k a,h a.property⟩,
        (k.continuous.comp continuous_subtype_val).subtype_mk _⟩
      ∀ (E : relativePi n A x ≃ relativePi n A y) (F : relativePi n B (r x) ≃ relativePi n B (r y)),
      Relative d E → Relative (d.map r.continuous) F → ∀ a,
        induced n k h rfl (E a) = F (induced n k h rfl a)

-- Identity and traversal-order composition specialize to right actions
-- on setting x = y = z. Homotopy invariance descends these to loop classes.
def action : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (n : ℕ),
    (∀ (x y z : X) (d : Path x y) (e : Path y z)
      (E : HigherPi (n+1) X x ≃* HigherPi (n+1) X y)
      (F : HigherPi (n+1) X y ≃* HigherPi (n+1) X z),
      Absolute d E → Absolute e F →
      Absolute (Path.refl x) (MulEquiv.refl (HigherPi (n+1) X x)) ∧
      Absolute (d.trans e) (E.trans F) ∧
      ∀ d' : Path x y, d.Homotopic d' → Absolute d' E) ∧
    ∀ (A : Set X) (x y z : A) (d : Path x y) (e : Path y z)
      (E : relativePi n A x ≃ relativePi n A y)
      (F : relativePi n A y ≃ relativePi n A z),
      Relative d E → Relative e F →
      Relative (Path.refl x) (Equiv.refl (relativePi n A x)) ∧
      Relative (d.trans e) (E.trans F) ∧
      ∀ d' : Path x y, d.Homotopic d' → Relative d' E

end JointTopology.Homotopy.C1_3.Spec
