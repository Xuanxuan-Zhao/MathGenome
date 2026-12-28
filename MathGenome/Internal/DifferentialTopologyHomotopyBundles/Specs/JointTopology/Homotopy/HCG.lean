import Mathlib.Topology.Category.CompactlyGenerated
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.CWComplex.Classical.Basic
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Orientation

noncomputable section
open Topology
universe u v

namespace JointTopology.Homotopy.HCG

/-- Type synonym keeping the probe topology separate from the input instance. -/
def K (X : Type u) [TopologicalSpace X] := X

instance instTopologyK (X : Type u) [TopologicalSpace X] : TopologicalSpace (K X) :=
  TopologicalSpace.compactlyGenerated.{u} X

def forgetK {X : Type u} [TopologicalSpace X] : K X ≃ X := Equiv.refl _

namespace Spec

set_option linter.unusedVariables false

def GeneratedType := ∀ (X : Type u) [TopologicalSpace X], Prop

abbrev Generated (X : Type u) [TopologicalSpace X] : Prop :=
  CompactlyGeneratedSpace X

def kTopologyType := ∀ (X : Type u) [TopologicalSpace X], TopologicalSpace X

abbrev kTopology (X : Type u) [TopologicalSpace X] : TopologicalSpace X :=
  TopologicalSpace.compactlyGenerated.{u} X

def kProdType := ∀ (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y], Type (max u v)

abbrev kProd (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y] : Type (max u v) :=
  K (X × Y)

def kSubspaceType := ∀ {X : Type u} [TopologicalSpace X] (A : Set X), Type u

abbrev kSubspace {X : Type u} [TopologicalSpace X] (A : Set X) : Type u :=
  K A

def kPullbackType := ∀ {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] (f : C(X, Z)) (g : C(Y, Z)), Type u

abbrev kPullback {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] (f : C(X, Z)) (g : C(Y, Z)) : Type u :=
  K {p : X × Y // f p.1 = g p.2}

def kLimitType := ∀ {J : Type u} (D : J → Type v) [∀ i, TopologicalSpace (D i)]
    (E : J → J → Type u) (a : ∀ i j, E i j → C(D i, D j)), Type (max u v)

abbrev kLimit {J : Type u} (D : J → Type v) [∀ i, TopologicalSpace (D i)]
    (E : J → J → Type u) (a : ∀ i j, E i j → C(D i, D j)) : Type (max u v) :=
  K {p : ∀ i, D i // ∀ i j (e : E i j), a i j e (p i) = p j}

def quotientTopologyType := ∀ {X : Type u} [TopologicalSpace X] (r : Setoid X), TopologicalSpace (Quotient r)

abbrev quotientTopology {X : Type u} [TopologicalSpace X] (r : Setoid X) : TopologicalSpace (Quotient r) :=
  TopologicalSpace.coinduced (@Quotient.mk X r) inferInstance

def mappingSpaceType := ∀ (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y], Type (max u v)

abbrev mappingSpace (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y] : Type (max u v) :=
  K C(X, Y)

def pathSpaceType := ∀ (X : Type u) [TopologicalSpace X], Type u

abbrev pathSpace (X : Type u) [TopologicalSpace X] : Type u :=
  mappingSpace ↥unitInterval X

def basedMapType := ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (x : X) (y : Y), Type u

abbrev basedMap {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (x : X) (y : Y) : Type u :=
  {f : C(X, Y) // f x = y}

def basedMappingSpaceType := ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (x : X) (y : Y), Type u

abbrev basedMappingSpace {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (x : X) (y : Y) : Type u :=
  K (basedMap x y)

def basedSetoidType := ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (x : X) (y : Y), Setoid (basedMap x y)

abbrev basedSetoid {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (x : X) (y : Y) : Setoid (basedMap x y) :=
  {
    r := fun f g => ContinuousMap.HomotopicRel f.val g.val {x}
    iseqv := ⟨fun f => ContinuousMap.HomotopicRel.refl f.val,
      fun h => h.symm, fun h k => h.trans k⟩ }

def basedClassesType := ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (x : X) (y : Y), Type u

abbrev basedClasses {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (x : X) (y : Y) : Type u :=
  Quotient (basedSetoid x y)

def vertexType := ∀ {X : Type u} [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C], Set X

abbrev vertex {X : Type u} [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C] : Set X :=
  (CWComplex.skeleton C 0 : Set X)

def basedCWPointType := ∀ {X : Type u} [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C], Type u

abbrev basedCWPoint {X : Type u} [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C] : Type u :=
  ↥(vertex C)

def relativeSkeletonType := ∀ {X : Type u} [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C] (A : Set X) (j : ℕ), Set X

abbrev relativeSkeleton {X : Type u} [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C] (A : Set X) (j : ℕ) : Set X :=
  A ∪ (CWComplex.skeleton C j : Set X)

def prismOrientationType := ∀ {j : ℕ} {V : Type u} [AddCommGroup V] [Module ℝ V] (b : Module.Basis (Fin j) ℝ V), Orientation ℝ (V × ℝ) (Fin (j + 1))

abbrev prismOrientation {j : ℕ} {V : Type u} [AddCommGroup V] [Module ℝ V] (b : Module.Basis (Fin j) ℝ V) : Orientation ℝ (V × ℝ) (Fin (j + 1)) :=
  ((b.prod (Module.Basis.singleton (Fin 1) ℝ)).reindex finSumFinEquiv).orientation

def prismEndsType := ∀ (j : ℕ) (bottom top : ℤ), ℤ

abbrev prismEnds (j : ℕ) (bottom top : ℤ) : ℤ :=
  (-1)^j * (top - bottom)

def generatedKType := ∀ (X : Type u) [TopologicalSpace X], CompactlyGeneratedSpace (K X)

end Spec
end JointTopology.Homotopy.HCG
