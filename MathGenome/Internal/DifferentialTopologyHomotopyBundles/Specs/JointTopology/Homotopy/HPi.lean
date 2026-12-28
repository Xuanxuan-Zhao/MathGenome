import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.HigherHomotopy
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.Whitehead

noncomputable section
universe u v
namespace JointTopology.Homotopy.HPi.Spec
open P202Specs.Topology

abbrev componentsType := ∀ (X : Type u) [TopologicalSpace X], Type u
abbrev components : componentsType.{u} := @PathComponents.{u}

abbrev componentPointType := ∀ {X : Type u} [TopologicalSpace X], X → PathComponents X
abbrev componentPoint : componentPointType.{u} := @ZerothHomotopy.mk.{u}

abbrev positivePiType := ∀ (_ : ℕ) (X : Type u) [TopologicalSpace X], X → Type u
abbrev positivePi (r : ℕ) (X : Type u) [TopologicalSpace X] (x : X) :=
  HigherPi (r + 1) X x

abbrev additivePiType := positivePiType.{u}
abbrev additivePi (r : ℕ) (X : Type u) [TopologicalSpace X] (x : X) :=
  Additive (HigherPi (r + 1) X x)

/-- Since additivePi already shifts by one, this commutative structure starts in degree two. -/
abbrev additivePiGroupType := ∀ (r : ℕ) (X : Type u) [TopologicalSpace X] (x : X),
  AddCommGroup (additivePi (r + 1) X x)
@[instance_reducible] def additivePiGroup : additivePiGroupType.{u} := fun _ _ _ _ => inferInstance

abbrev inducedType := ∀ (r : ℕ) {X : Type u} {Y : Type v} [TopologicalSpace X]
  [TopologicalSpace Y] {x : X} {y : Y}, PointedMap X Y x y →
  (HigherPi (r + 1) X x →* HigherPi (r + 1) Y y)
abbrev induced : inducedType.{u,v} := fun r => higherInduced r

abbrev oneEquivType := ∀ {X : Type u} [TopologicalSpace X] (x : X),
  HigherPi 1 X x ≃* Pi1 X x
abbrev oneEquiv : oneEquivType.{u} := @higherPiOneEquiv.{u}

abbrev weakEquivalenceType := ∀ {X : Type u} {Y : Type v} [TopologicalSpace X]
  [TopologicalSpace Y], C(X, Y) → Prop
abbrev weakEquivalence : weakEquivalenceType.{u,v} := @IsWeakHomotopyEquivalence.{u,v}

abbrev componentGroupType := ∀ (G : Type u) [TopologicalSpace G] [Group G]
  [IsTopologicalGroup G], Group (PathComponents G)

@[instance_reducible] def componentGroup (G : Type u) [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] : Group (PathComponents G) where
  one := ZerothHomotopy.mk (1 : G)
  mul := Quotient.map₂ (· * ·) (fun _ _ h _ _ k => Joined.mul h k)
  inv := Quotient.map Inv.inv (fun _ _ h => Joined.inv h)
  mul_assoc a b c := by
    obtain ⟨a, rfl⟩ := ZerothHomotopy.mk_surjective a
    obtain ⟨b, rfl⟩ := ZerothHomotopy.mk_surjective b
    obtain ⟨c, rfl⟩ := ZerothHomotopy.mk_surjective c
    exact congrArg ZerothHomotopy.mk (mul_assoc a b c)
  one_mul a := by
    obtain ⟨a, rfl⟩ := ZerothHomotopy.mk_surjective a
    exact congrArg ZerothHomotopy.mk (one_mul a)
  mul_one a := by
    obtain ⟨a, rfl⟩ := ZerothHomotopy.mk_surjective a
    exact congrArg ZerothHomotopy.mk (mul_one a)
  inv_mul_cancel a := by
    obtain ⟨a, rfl⟩ := ZerothHomotopy.mk_surjective a
    exact congrArg ZerothHomotopy.mk (inv_mul_cancel a)

attribute [local instance] componentGroup

def componentLawsType : Prop :=
  ∀ (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G],
    ZerothHomotopy.mk (1 : G) = 1 ∧
    (∀ a b : G, ZerothHomotopy.mk (a * b) = ZerothHomotopy.mk a * ZerothHomotopy.mk b) ∧
    (∀ a : G, ZerothHomotopy.mk a⁻¹ = (ZerothHomotopy.mk a)⁻¹)

end JointTopology.Homotopy.HPi.Spec
