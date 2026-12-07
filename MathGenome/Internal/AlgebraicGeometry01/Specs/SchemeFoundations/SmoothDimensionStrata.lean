import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.FibreTangentVectors
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SchemeDimensionAtPoint
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.FieldTheory.IsAlgClosed.Basic

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Specs.SchemeFoundations.FibreTangentVectors
open Specs.SchemeFoundations.SchemeDimensionAtPoint

universe u

namespace Specs.SchemeFoundations.SmoothDimensionStrata

noncomputable section

def dimensionRankType := ∀ {X S : Scheme.{u}}, (X ⟶ S) → X → ℕ

def dimensionStratumType := ∀ {X S : Scheme.{u}}, (X ⟶ S) → ℕ → X.Opens

def constantCodimensionType := ∀ {Z X : Scheme.{u}}, (Z ⟶ X) → ℕ → Prop

/-- Rank of the residue fibre of the relative differentials. -/
def dimensionRank {X S : Scheme.{u}} (f : X ⟶ S) (x : X) : ℕ :=
  Module.finrank (X.residueField x) (CotangentFibre f x)

/-- The open rank stratum. For a smooth morphism the rank locus is already open. -/
def dimensionStratum {X S : Scheme.{u}} (f : X ⟶ S) (d : ℕ) : X.Opens :=
  Opens.interior {x | dimensionRank f x = d}

/-- A smooth centre has constant codimension when the image of each component
has the specified codimension in its ambient component. In the smooth ambient
scheme the components are disjoint, so chains from the image generic point
to its generalizations already lie in its ambient component. -/
def ConstantCodimension {Z X : Scheme.{u}} (i : Z ⟶ X) (c : ℕ) : Prop :=
  ∀ (C : irreducibleComponents Z) (z : Z), IsGenericPoint z (C : Set Z) →
    @Order.coheight X (specializationOrder X).toPreorder (i z) = (c : ℕ∞)

/-- The basis on a standard smooth affine chart gives the rank at every point
of the chart. -/
def chartFibreBasisType : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S) {U : S.Opens} {V : X.Opens}
    (_ : IsAffineOpen U) (_ : IsAffineOpen V) (h : V ≤ f ⁻¹ᵁ U) (d : ℕ),
    (f.appLE U V h).hom.IsStandardSmoothOfRelativeDimension d →
    ∀ x ∈ V, Nonempty (Module.Basis (Fin d) (X.residueField x) (CotangentFibre f x))

def finiteFibreType : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S) [Smooth f] (x : X),
    Module.Finite (X.residueField x) (CotangentFibre f x)

def rankOfRelativeDimensionType : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S) (d : ℕ) [SmoothOfRelativeDimension d f]
    (x : X), dimensionRank f x = d

def rankOpenImmersionType : Prop :=
  ∀ {Y X S : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] (f : X ⟶ S)
    [Smooth f] (y : Y), dimensionRank (j ≫ f) y = dimensionRank f (j y)

def rankIsoType : Prop :=
  ∀ {Y X S : Scheme.{u}} (e : Y ≅ X) (f : X ⟶ S) (g : Y ⟶ S)
    [Smooth f], e.hom ≫ f = g → ∀ y : Y, dimensionRank g y = dimensionRank f (e.hom y)

def strataType : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S) [Smooth f] (d : ℕ),
    (↑(dimensionStratum f d) : Set X) = {x | dimensionRank f x = d} ∧
      IsClopen (↑(dimensionStratum f d) : Set X) ∧
      SmoothOfRelativeDimension d ((dimensionStratum f d).ι ≫ f)

def strataCoverType : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S) [Smooth f],
    (⨆ d : ℕ, dimensionStratum f d) = ⊤ ∧
      Pairwise (fun d e => Disjoint (dimensionStratum f d) (dimensionStratum f e))

def finiteStrataType : Prop :=
  ∀ {X S : Scheme.{u}} [CompactSpace X] (f : X ⟶ S) [Smooth f],
    {d : ℕ | (↑(dimensionStratum f d) : Set X).Nonempty}.Finite

def integralComponentsType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [Smooth f] [IsSeparated f] [QuasiCompact f],
    (irreducibleComponents X).PairwiseDisjoint id ∧
      ∀ C ∈ irreducibleComponents X,
        ∃ (U : X.Opens), (↑U : Set X) = C ∧ IsClopen C ∧ IsIntegral U.toScheme ∧
          ∀ x ∈ C, topologicalKrullDim U = (dimensionRank f x : WithBot ℕ∞)

def neighbourhoodDimensionType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [Smooth f] [IsSeparated f] [QuasiCompact f] (x : X),
    dimensionAtValue X x = (dimensionRank f x : WithBot ℕ∞)

def codimensionType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {Z X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (i : Z ⟶ X) [IsClosedImmersion i]
    [Smooth f] [IsSeparated f] [QuasiCompact f] [Smooth (i ≫ f)] (c : ℕ),
    (ConstantCodimension i c ↔ ∀ z : Z, dimensionRank f (i z) = dimensionRank (i ≫ f) z + c) ∧
      ((∀ z : Z, dimensionRank f (i z) = dimensionRank (i ≫ f) z + c) ↔
        ∀ z : Z, ringKrullDim (X.presheaf.stalk (i z)) =
          ringKrullDim (Z.presheaf.stalk z) + (c : WithBot ℕ∞))

/-- Restriction of the closed centre to the ambient rank stratum, using the
actual inverse image open. If it is empty the relative dimension is vacuous. -/
def centerOnStratumType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {Z X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (i : Z ⟶ X) [IsClosedImmersion i]
    [Smooth f] [IsSeparated f] [QuasiCompact f] [Smooth (i ≫ f)] (c d : ℕ),
    ConstantCodimension i c →
    let W := i ⁻¹ᵁ dimensionStratum f d
    SmoothOfRelativeDimension (d - c) (W.ι ≫ i ≫ f) ∧ (Nonempty W → c ≤ d)

end

end Specs.SchemeFoundations.SmoothDimensionStrata
