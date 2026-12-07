import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CastelnuovoContraction
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProjectiveSurfaceComponents
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.DifferentialChernClasses
import Mathlib.LinearAlgebra.Dimension.Finite

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace Specs.SchemeFoundations.TerminationOfSurfaceContractions

open BlowupOfIdeal (blowup)
open ClassicalProjectiveMorphisms (ClassicallyProjective)
open ContractingLinearSystem (HasSelfIntersection)
open DifferentialChernClasses (HOne)
open RelativeProjectiveSpace (projectiveSpace)

/-- A smooth projective surface of pure dimension two over the indicated field.
The irreducible components are allowed to be disjoint. -/
structure Surface (k : Type u) [Field k] where
  scheme : Scheme.{u}
  map : scheme ⟶ Spec (.of k)
  smooth : Smooth map
  projective : ClassicallyProjective map
  dimension : ∀ C : irreducibleComponents scheme, topologicalKrullDim ↥C.1 = 2

variable {k : Type u} [Field k]

/-- A smooth rational curve whose Cartier self-intersection on its component is −1. -/
def IsMinusOneCurve (X : Surface k) {E : Scheme.{u}} (i : E ⟶ X.scheme) : Prop :=
  IsClosedImmersion i ∧
  Nonempty (Over.mk (i ≫ X.map) ≅ projectiveSpace (Spec (.of k)) 1) ∧
  ∃ (C : irreducibleComponents X.scheme) (U : X.scheme.Opens),
    (U : Set X.scheme) = C.1 ∧
    ∃ (hU : IsIntegral U.toScheme) (d : topologicalKrullDim U.toScheme = 2)
      (j : E ⟶ U.toScheme), IsClosedImmersion j ∧ j ≫ U.ι = i ∧
      @HasSelfIntersection k _ U.toScheme E hU (U.ι ≫ X.map) d j (-1)

/-- The contraction is the projection of a point blowup over the field, and the
specified curve is its scheme-theoretic exceptional divisor. -/
def Contracts (X Y : Surface k) {E : Scheme.{u}} (i : E ⟶ X.scheme)
    (f : X.scheme ⟶ Y.scheme) : Prop :=
  IsMinusOneCurve X i ∧
  ∃ (y : Spec (.of k) ⟶ Y.scheme), y ≫ Y.map = 𝟙 _ ∧
    IsClosed ({y (IsLocalRing.closedPoint k)} : Set Y.scheme) ∧
    ∃ e : X.scheme ≅ (blowup Y.scheme y.ker).left,
      e.hom ≫ (blowup Y.scheme y.ker).hom = f ∧ f ≫ Y.map = X.map ∧
      (y.ker.comap (blowup Y.scheme y.ker).hom).comap e.hom = i.ker

/-- Finite contraction sequences, with the specified endpoints and number of steps. -/
inductive ContractionSequence : ℕ → Surface k → Surface k → Prop
  | nil (X : Surface k) : ContractionSequence 0 X X
  | cons {r : ℕ} {X Y Z : Surface k} {E : Scheme.{u}}
      (i : E ⟶ X.scheme) (f : X.scheme ⟶ Y.scheme)
      (step : Contracts X Y i f) (tail : ContractionSequence r Y Z) :
      ContractionSequence (r + 1) X Z

/-- Each chosen curve can be contracted within the class of smooth projective surfaces. -/
def contractionExistsType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] (X : Surface k) {E : Scheme.{u}}
    (i : E ⟶ X.scheme), IsMinusOneCurve X i →
      ∃ (Y : Surface k) (f : X.scheme ⟶ Y.scheme), Contracts X Y i f

/-- The bound applies to every finite sequence, including the zero-step sequence. -/
def lengthBoundType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X Y : Surface k} {r : ℕ},
    ContractionSequence r X Y → r ≤ Module.finrank k (HOne X.map)

/-- Contractions end at a smooth projective surface without any such curves. -/
def terminationType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] (X : Surface k),
    ∃ (r : ℕ) (Y : Surface k), ContractionSequence r X Y ∧
      r ≤ Module.finrank k (HOne X.map) ∧
      ∀ {E : Scheme.{u}} (i : E ⟶ Y.scheme), ¬ IsMinusOneCurve Y i

end Specs.SchemeFoundations.TerminationOfSurfaceContractions
