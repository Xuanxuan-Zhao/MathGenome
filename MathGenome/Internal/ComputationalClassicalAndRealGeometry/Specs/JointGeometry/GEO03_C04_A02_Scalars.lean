import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Hom.End
import Mathlib.Algebra.Group.IsCommutative
import Mathlib.Algebra.Ring.Subring.Defs
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C04_A02_Abelian
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C04_A02_Onto

namespace JointGeometry.ScalarSpec

universe u v
open scoped IsMulCommutative
set_option linter.checkUnivs false

def endomorphismRingType :=
  {G : Type u} → [AddCommGroup G] → {ι : Type v} →
    (ι → AddSubgroup G) → Subring (AddMonoid.End G)

/-- The unital subring of endomorphisms preserving every member of the family. -/
def endomorphismRingValue : endomorphismRingType.{u, v} :=
  fun {_G} _ {_ι} Td =>
    { carrier := {f | ∀ d x, x ∈ Td d → f x ∈ Td d}
      zero_mem' := fun d _ _ => (Td d).zero_mem
      one_mem' := fun _ _ hx => hx
      add_mem' := fun hf hg d x hx => (Td d).add_mem (hf d x hx) (hg d x hx)
      neg_mem' := fun hf d x hx => (Td d).neg_mem (hf d x hx)
      mul_mem' := fun hf hg d x hx => hf d _ (hg d x hx) }

/-- The regular translation group and its direction subgroups, with precisely the
membership and action properties supplied by the preceding translation results. -/
structure RegularDirections (A : AffinePlane.{u, v})
    (T : Subgroup (Equiv.Perm A.Point)) (Td : A.Direction → Subgroup T) : Prop where
  translation : ∀ t : Equiv.Perm A.Point, t ∈ T ↔ DilationSpec.translationValue A t
  regular : ∀ X Y : A.Point, ∃! t : T, t • X = Y
  directional : ∀ (l : A.Line) (t : T), t ∈ Td (A.direction l) ↔
    DilationSpec.directionalTranslationValue A l t.val
  disjoint : ∀ d e : A.Direction, d ≠ e → Disjoint (Td d) (Td e)

abbrev scalars {A : AffinePlane.{u, v}} {T : Subgroup (Equiv.Perm A.Point)}
    [IsMulCommutative T] (Td : A.Direction → Subgroup T) :=
  endomorphismRingValue (G := Additive T) (fun d => (Td d).toAddSubgroup)

/-- At any chosen origin, evaluation of the scalar in translation coordinates
induces a bijective point map preserving join directions. -/
def scalarPointMap : Prop :=
  ∀ (A : AffinePlane.{u, v}) (T : Subgroup (Equiv.Perm A.Point)) [IsMulCommutative T]
    (Td : A.Direction → Subgroup T), RegularDirections A T Td →
    ∀ (O : A.Point) (k : scalars Td), k ≠ 0 →
      ∃ f : A.Point → A.Point, ∃ hf : Function.Injective f,
        (∀ t : T, f (t • O) = (Additive.toMul (k.val (Additive.ofMul t))) • O) ∧
        DilationSpec.preservesDirectionsValue A f hf ∧ Function.Surjective f

/-- A nonzero scalar is bijective on translations and its compositional inverse
is again in the direction-preserving subring. -/
def scalarInverse : Prop :=
  ∀ (A : AffinePlane.{u, v}) (T : Subgroup (Equiv.Perm A.Point)) [IsMulCommutative T]
    (Td : A.Direction → Subgroup T), RegularDirections A T Td →
    ∀ k : scalars Td, k ≠ 0 →
      Function.Bijective k.val ∧
        ∃ μ : scalars Td, k * μ = 1 ∧ μ * k = 1

/-- The division ring extends the inherited subring operations, in particular
multiplication by composition. -/
def scalarDivisionRing : Prop :=
  ∀ (A : AffinePlane.{u, v}) (T : Subgroup (Equiv.Perm A.Point)) [IsMulCommutative T]
    (Td : A.Direction → Subgroup T), RegularDirections A T Td →
    ∃ D : DivisionRing (scalars Td), D.toRing = inferInstanceAs (Ring (scalars Td))

end JointGeometry.ScalarSpec
