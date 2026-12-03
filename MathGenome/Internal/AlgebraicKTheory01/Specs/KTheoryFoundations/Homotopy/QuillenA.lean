import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.Models
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Mathlib.Topology.Homotopy.Contractible

/-! Quillen's Theorem A for the geometric realization of the nerve. -/

open CategoryTheory

universe u v

namespace KTheoryFoundations.QuillenASpec

open TopologyModelSpec

/-- The version using arrows from the image of `F` to the object of the target. -/
def costructuredArrowCriterion : Prop :=
  ∀ {A B : Type u} [Category.{v} A] [Category.{v} B] (F : A ⥤ B),
    (∀ b : B, ContractibleSpace (classifyingSpace.obj (Cat.of (CostructuredArrow F b)))) →
    IsWeakEquivalence (classifyingSpace.map F.toCatHom).hom

/-- The version using arrows from the object of the target to the image of `F`. -/
def structuredArrowCriterion : Prop :=
  ∀ {A B : Type u} [Category.{v} A] [Category.{v} B] (F : A ⥤ B),
    (∀ b : B, ContractibleSpace (classifyingSpace.obj (Cat.of (StructuredArrow b F)))) →
    IsWeakEquivalence (classifyingSpace.map F.toCatHom).hom

/-- Weak contractibility means that the unique map to a point is a weak equivalence. -/
def WeaklyContractible (X : Type u) [TopologicalSpace X] : Prop :=
  IsWeakEquivalence (ContinuousMap.const X (PUnit.unit : PUnit.{1}))

/-- The left comma spaces may be assumed weakly contractible. -/
def weakCostructuredArrowCriterion : Prop :=
  ∀ {A B : Type u} [Category.{v} A] [Category.{v} B] (F : A ⥤ B),
    (∀ b : B, WeaklyContractible (classifyingSpace.obj (Cat.of (CostructuredArrow F b)))) →
    IsWeakEquivalence (classifyingSpace.map F.toCatHom).hom

/-- The right comma spaces may be assumed weakly contractible. -/
def weakStructuredArrowCriterion : Prop :=
  ∀ {A B : Type u} [Category.{v} A] [Category.{v} B] (F : A ⥤ B),
    (∀ b : B, WeaklyContractible (classifyingSpace.obj (Cat.of (StructuredArrow b F)))) →
    IsWeakEquivalence (classifyingSpace.map F.toCatHom).hom

end KTheoryFoundations.QuillenASpec
