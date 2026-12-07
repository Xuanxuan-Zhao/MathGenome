import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.RingTheory.AlgebraicIndependent.Basic

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace SchemeFoundations.Specs.IntegralSchemeDimension

universe u

/-- The algebra structure on the generic stalk obtained from the structural morphism. -/
noncomputable abbrev functionFieldAlgebra {k : Type u} [Field k] {X : Scheme.{u}}
    [IsIntegral X] (f : X ⟶ Spec (.of k)) : Algebra k X.functionField :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.presheaf.germ ⊤ (genericPoint X) trivial).hom.toAlgebra

/-- The algebra structure on the residue field obtained by evaluation of the structural map. -/
noncomputable abbrev residueFieldAlgebra {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (x : X) : Algebra k (X.residueField x) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation x).hom.toAlgebra

/-- The dimension of an integral finite type scheme equals the finite transcendence degree
of its function field. -/
def dimensionType : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) [IsIntegral X]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f],
    letI := functionFieldAlgebra f
    ∃ d : ℕ, topologicalKrullDim X = (d : WithBot ℕ∞) ∧
      Algebra.trdeg k X.functionField = (d : Cardinal)

/-- The stalk dimension plus the transcendence degree of the residue field equals the
dimension of the scheme. -/
def stalkDimensionType : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) [IsIntegral X]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f] (x : X),
    letI := residueFieldAlgebra f x
    ∃ d h r : ℕ,
      topologicalKrullDim X = (d : WithBot ℕ∞) ∧
      ringKrullDim (X.presheaf.stalk x) = (h : WithBot ℕ∞) ∧
      Algebra.trdeg k (X.residueField x) = (r : Cardinal) ∧ h + r = d

/-- Every nonempty open of an integral finite type scheme has its full dimension. -/
def openDimensionType : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) [IsIntegral X]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f]
    (U : X.Opens) [Nonempty U], topologicalKrullDim U = topologicalKrullDim X

end SchemeFoundations.Specs.IntegralSchemeDimension
