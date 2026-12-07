import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CommonProjectiveSurfaceModel
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.FactorizationOfProperBirationalSurfaceMaps
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ResolvingAnOrdinaryNode
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.TerminationOfSurfaceContractions

universe u

namespace Specs.SchemeFoundations.PointModificationsOfRegularSurfaces

open AlgebraicGeometry CategoryTheory IsLocalRing
open PointBlowupIntersectionFormulas (PureSurface projection strictTransformIdeal)
open ResolvingAnOrdinaryNode (sectionsAlgebra strictTransformStructure)
open SmoothSurfaceComponents (pointIdeal)

noncomputable section

/-- The residue map of a local algebra, regarded as a surjective algebra map. -/
abbrev residueExtension (k R : Type u) [Field k] [CommRing R] [IsLocalRing R]
    [Algebra k R] : Algebra.Extension k (ResidueField R) where
  Ring := R
  algebra₂ := inferInstance
  isScalarTower := inferInstance
  σ x := (residue_surjective (R := R) x).choose
  algebraMap_σ x := (residue_surjective (R := R) x).choose_spec

/-- The two linear factors of the quadratic initial form, represented by
sections on an affine neighbourhood. The basis condition says their classes
in the cotangent space at the node are independent. -/
def HasOrdinaryNodeAt {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (p : X) (I : X.IdealSheafData) : Prop :=
  ∃ (U : X.affineOpens) (hp : p ∈ U.1) (x : Fin 2 → Γ(X, U.1)) (f : Γ(X, U.1)),
    let q := (U.2.primeIdealOf ⟨p, hp⟩).asIdeal
    let R := Localization.AtPrime q
    letI := sectionsAlgebra s U
    let P := residueExtension k R
    (pointIdeal p).ideal U = Ideal.span (Set.range x) ∧
    I.ideal U = Ideal.span {f} ∧
    f - x 0 * x 1 ∈ ((pointIdeal p).ideal U) ^ 3 ∧
    ∃ (a : Fin 2 → P.ker)
      (b : Module.Basis (Fin 2) (ResidueField R) P.Cotangent),
      (∀ j, (a j).val = algebraMap Γ(X, U.1) R (x j)) ∧
      ∀ j, b j = Algebra.Extension.Cotangent.mk (a j)

/-- One point blowup separates the branches of an ordinary node, and the
schematic strict transform is smooth at both points over the node. -/
def nodeType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [Smooth s] (_hX : PureSurface X)
    (p : X) (_hp : IsClosed ({p} : Set X)) (I : X.IdealSheafData),
    HasOrdinaryNodeAt s p I →
    let T := strictTransformIdeal p I
    let f := strictTransformStructure s p I
    ∃ b : Fin 2 → T.subscheme,
      Function.Injective b ∧
      (∀ z : T.subscheme, projection p (T.subschemeι z) = p ↔ z ∈ Set.range b) ∧
      ∀ i, ∃ (V : T.subscheme.Opens) (_ : b i ∈ V), Smooth (V.ι ≫ f)

/-- Proper birational morphisms of integral regular Noetherian surfaces
factor as closed-point blowups, with a terminal isomorphism. -/
def factorizationType : Prop :=
  FactorizationOfProperBirationalSurfaceMaps.FactorsAsPointBlowups.{u}

/-- A specified birational identification has a common smooth projective model
obtained from both surfaces by point blowups. -/
def commonModelType : Prop :=
  CommonProjectiveSurfaceModel.CommonModelStatement.{u}

/-- Every chosen smooth rational curve of self-intersection −1 is the exceptional
curve of a blowup at a rational point of a smooth projective surface. -/
def contractionType : Prop :=
  TerminationOfSurfaceContractions.contractionExistsType.{u}

/-- Every finite contraction sequence has length at most the dimension of the
first cohomology of the sheaf of relative differentials of its source. -/
def lengthBoundType : Prop :=
  TerminationOfSurfaceContractions.lengthBoundType.{u}

/-- A finite contraction sequence leads to a smooth projective surface without
smooth rational curves of self-intersection −1. -/
def terminationType : Prop :=
  TerminationOfSurfaceContractions.terminationType.{u}

end

end Specs.SchemeFoundations.PointModificationsOfRegularSurfaces
