import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Homotopy.QuasifibrationExcision
import Mathlib.CategoryTheory.CommSq

noncomputable section

open CategoryTheory
open scoped unitInterval

universe u

namespace KTheoryFoundations.QuasifibrationTransferSpec

open TopologyModelSpec QuasifibrationExcisionSpec

/-- Homotopies parametrized by any space in the same universe lift with
prescribed initial values. -/
def HasHomotopyLifting {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    (p : C(E, B)) : Prop :=
  ∀ (T : Type u) [TopologicalSpace T] (b : C(T, E)) (H : C(I × T, B)),
    (∀ x, p (b x) = H (0, x)) →
    ∃ L : C(I × T, E), (∀ x, L (0, x) = b x) ∧
      ∀ (t : I) (x : T), p (L (t, x)) = H (t, x)

def hasHomotopyLiftingType := type_of% (@HasHomotopyLifting)

section Squares

variable {E₀ E₁ B₀ B₁ : TopCat.{u}}
variable {p₀ : E₀ ⟶ B₀} {p₁ : E₁ ⟶ B₁} {a : E₀ ⟶ E₁} {b : B₀ ⟶ B₁}

/-- The map on point-set fibers induced by the upper arrow of a commuting square. -/
def strictSquareFiberMap (s : CommSq a p₀ p₁ b) (y : B₀) :
    C(StrictFiber p₀.hom y, StrictFiber p₁.hom (b y)) :=
  ⟨fun x ↦ ⟨a x.val, (ConcreteCategory.congr_hom s.w x.val).trans (congrArg b x.property)⟩,
    (a.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

def strictSquareFiberMapType := type_of% (@strictSquareFiberMap)

/-- The corresponding map on path fibers postcomposes each path with the lower arrow. -/
def pathSquareFiberMap (s : CommSq a p₀ p₁ b) (y : B₀) :
    C(HomotopyFiber p₀.hom y, HomotopyFiber p₁.hom (b y)) :=
  fiberMap a.hom b.hom (congrArg TopCat.Hom.hom s.w.symm) y

def strictFiberInclusion_naturality : Prop :=
  ∀ {E₀ E₁ B₀ B₁ : TopCat.{u}} {p₀ : E₀ ⟶ B₀} {p₁ : E₁ ⟶ B₁}
    {a : E₀ ⟶ E₁} {b : B₀ ⟶ B₁} (s : CommSq a p₀ p₁ b) (y : B₀),
    (pathSquareFiberMap s y).comp (strictFiberInclusion p₀.hom y) =
      (strictFiberInclusion p₁.hom (b y)).comp (strictSquareFiberMap s y)

def squareFiberMap_weakEquivalence_iff : Prop :=
  ∀ {E₀ E₁ B₀ B₁ : TopCat.{u}} {p₀ : E₀ ⟶ B₀} {p₁ : E₁ ⟶ B₁}
    {a : E₀ ⟶ E₁} {b : B₀ ⟶ B₁} (s : CommSq a p₀ p₁ b) (y : B₀),
    IsQuasifibration p₀.hom → IsQuasifibration p₁.hom →
    (IsWeakEquivalence (pathSquareFiberMap s y) ↔ IsWeakEquivalence (strictSquareFiberMap s y))

def isQuasifibration_of_cartesianSquare : Prop :=
  ∀ {E₀ E₁ B₀ B₁ : TopCat.{u}} {p₀ : E₀ ⟶ B₀} {p₁ : E₁ ⟶ B₁}
    {a : E₀ ⟶ E₁} {b : B₀ ⟶ B₁} (s : CommSq a p₀ p₁ b),
    (∀ y, IsWeakEquivalence (pathSquareFiberMap s y)) →
    (∀ y, IsWeakEquivalence (strictSquareFiberMap s y)) →
    IsQuasifibration p₁.hom → IsQuasifibration p₀.hom

def isQuasifibration_of_weakEquivalenceSquare : Prop :=
  ∀ {E₀ E₁ B₀ B₁ : TopCat.{u}} {p₀ : E₀ ⟶ B₀} {p₁ : E₁ ⟶ B₁}
    {a : E₀ ⟶ E₁} {b : B₀ ⟶ B₁} (s : CommSq a p₀ p₁ b),
    IsWeakEquivalence a.hom → IsWeakEquivalence b.hom →
    (∀ y, IsWeakEquivalence (strictSquareFiberMap s y)) →
    IsQuasifibration p₁.hom → IsQuasifibration p₀.hom

end Squares

def strictFiberInclusion_homotopyEquivalence : Prop :=
  ∀ {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    (p : C(E, B)), HasHomotopyLifting p → ∀ y : B,
    ∃ e : ContinuousMap.HomotopyEquiv (StrictFiber p y) (HomotopyFiber p y),
      e.toFun = strictFiberInclusion p y

def isQuasifibration_of_hasHomotopyLifting : Prop :=
  ∀ {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    (p : C(E, B)), HasHomotopyLifting p → IsQuasifibration p

def hasHomotopyLifting_prod_id : Prop :=
  ∀ {E B D : Type u} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace D]
    (p : C(E, B)), HasHomotopyLifting p → HasHomotopyLifting (p.prodMap (ContinuousMap.id D))

/-- A sum of maps preserving each summand label, with the coproduct topologies. -/
def sigmaProjection {J : Type u} {E B : J → Type u}
    [∀ j, TopologicalSpace (E j)] [∀ j, TopologicalSpace (B j)]
    (p : ∀ j, C(E j, B j)) : C((Σ j, E j), (Σ j, B j)) :=
  ⟨fun x ↦ ⟨x.1, p x.1 x.2⟩,
    continuous_sigma fun j ↦ continuous_sigmaMk.comp (p j).continuous⟩

def sigmaProjectionType := type_of% (@sigmaProjection)

def hasHomotopyLifting_sigma : Prop :=
  ∀ {J : Type u} {E B : J → Type u}
    [∀ j, TopologicalSpace (E j)] [∀ j, TopologicalSpace (B j)]
    (p : ∀ j, C(E j, B j)), (∀ j, HasHomotopyLifting (p j)) →
    HasHomotopyLifting (sigmaProjection p)

def hasHomotopyLifting_restrict : Prop :=
  ∀ {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    (p : C(E, B)) (U : Set B), HasHomotopyLifting p →
    HasHomotopyLifting (restrictProjection p U)

end KTheoryFoundations.QuasifibrationTransferSpec
