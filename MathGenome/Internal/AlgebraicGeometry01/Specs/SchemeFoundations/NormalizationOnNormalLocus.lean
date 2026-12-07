import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.IntegralSchemeNormalization
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.NormalSchemes
import Mathlib.AlgebraicGeometry.Birational.Birational
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

open AlgebraicGeometry CategoryTheory

namespace Specs.SchemeFoundations.NormalizationOnNormalLocus

open Specs.SchemeFoundations.IntegralSchemeNormalization
open Specs.SchemeFoundations.NormalSchemes (normalLocus)

universe u

/-- The normal locus of an integral scheme of finite type over a field is open. -/
def IsOpenNormalLocus : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) [IsIntegral X]
    (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f] [QuasiCompact f],
    IsOpen (normalLocus X)

/-- The generic stalk of an integral scheme is normal. -/
def GenericPointMemNormalLocus : Prop :=
  ∀ (X : Scheme.{u}) [IsIntegral X], genericPoint X ∈ normalLocus X

/-- The canonical normalization is an isomorphism over the entire normal locus. -/
def IsIsoRestrictNormalLocus : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) [IsIntegral X]
    (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f] [QuasiCompact f]
    (U : X.Opens), (U : Set X) = normalLocus X → IsIso (fromNormalization X ∣_ U)

/-- The normalization morphism gives an isomorphism of dense opens over the base. -/
def BirationalFromNormalization : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) [IsIntegral X]
    (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f] [QuasiCompact f],
    Scheme.BirationalOver (fromNormalization X) (𝟙 X)

end Specs.SchemeFoundations.NormalizationOnNormalLocus
