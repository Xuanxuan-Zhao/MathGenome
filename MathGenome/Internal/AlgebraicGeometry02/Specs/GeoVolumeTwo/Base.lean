import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.Topology.KrullDimension
import Mathlib.RingTheory.KrullDimension.Basic
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.FieldValuedPoints
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SchemeFiberProducts
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SchemeFibers

/-! Volume II, conventions. All relative objects use the Mathlib slice category.
The first projection forgets the new base and the second is the new structure map. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
noncomputable section

namespace GeoVolumeTwo

abbrev SchemeOverRing (k : Type u) [CommRing k] := Over (Spec (CommRingCat.of k))

/-- The specified algebra structure determines the triangle for a relative point. -/
abbrev FieldPoint {k : Type u} [CommRing k] (X : SchemeOverRing k)
    (K : Type u) [Field K] [Algebra k K] :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))) ⟶ X

/-- In particular this includes arbitrary algebraically closed extensions. -/
abbrev GeometricPoint {k : Type u} [CommRing k] (X : SchemeOverRing k)
    (K : Type u) [Field K] [Algebra k K] [IsSepClosed K] :=
  FieldPoint X K

abbrev schemeDimension (X : Scheme.{u}) := topologicalKrullDim X
abbrev ringDimension (A : CommRingCat.{u}) := ringKrullDim A
abbrev residueField (X : Scheme.{u}) (x : X) := X.residueField x

variable {S T U : Scheme.{u}}

abbrev baseChange (g : T ⟶ S) : Over S ⥤ Over T := Over.pullback g

abbrev projection (X : Over S) (g : T ⟶ S) :
    ((baseChange g).obj X).left ⟶ X.left := pullback.fst X.hom g

abbrev structureMap (X : Over S) (g : T ⟶ S) :
    ((baseChange g).obj X).left ⟶ T := ((baseChange g).obj X).hom

abbrev fiber (X : Over S) (s : S) : Over (Spec (S.residueField s)) :=
  (baseChange (S.fromSpecResidueField s)).obj X

abbrev baseChangeId (S : Scheme.{u}) : baseChange (𝟙 S) ≅ 𝟭 (Over S) :=
  Over.pullbackId

abbrev baseChangeComp (h : U ⟶ T) (g : T ⟶ S) :
    baseChange (h ≫ g) ≅ baseChange g ⋙ baseChange h := Over.pullbackComp h g

abbrev restrictIso (X : Over S) (W : S.Opens) :
    ((baseChange W.ι).obj X).left ≅ (X.hom ⁻¹ᵁ W).toScheme :=
  pullbackRestrictIsoRestrict X.hom W

end GeoVolumeTwo

namespace Specs.GeoVolumeTwo.Base
open _root_.GeoVolumeTwo

def schemeOverRingType := ∀ (k : Type u) [CommRing k], Type (u+1)
def fieldPointType := ∀ {k : Type u} [CommRing k] (_X : SchemeOverRing k)
    (K : Type u) [Field K] [Algebra k K], Type u
def geometricPointType := ∀ {k : Type u} [CommRing k] (_X : SchemeOverRing k)
    (K : Type u) [Field K] [Algebra k K] [IsSepClosed K], Type u
def schemeDimensionType := Scheme.{u} → WithBot ℕ∞
def ringDimensionType := CommRingCat.{u} → WithBot ℕ∞
def residueFieldType := ∀ (X : Scheme.{u}), X → CommRingCat.{u}
def baseChangeType := ∀ {S T : Scheme.{u}}, (T ⟶ S) → Over S ⥤ Over T
def projectionType := ∀ {S T : Scheme.{u}} (X : Over S) (g : T ⟶ S),
    ((baseChange g).obj X).left ⟶ X.left
def structureMapType := ∀ {S T : Scheme.{u}} (X : Over S) (g : T ⟶ S),
    ((baseChange g).obj X).left ⟶ T
def fiberType := ∀ {S : Scheme.{u}} (_X : Over S) (s : S), Over (Spec (S.residueField s))
def baseChangeIdType := ∀ S : Scheme.{u}, baseChange (𝟙 S) ≅ 𝟭 (Over S)
def baseChangeCompType := ∀ {S T U : Scheme.{u}} (h : U ⟶ T) (g : T ⟶ S),
    baseChange (h ≫ g) ≅ baseChange g ⋙ baseChange h
def restrictIsoType := ∀ {S : Scheme.{u}} (X : Over S) (W : S.Opens),
    ((baseChange W.ι).obj X).left ≅ (X.hom ⁻¹ᵁ W).toScheme

def baseChangeSquare : Prop :=
  ∀ {S T : Scheme.{u}} (X : Over S) (g : T ⟶ S),
    IsPullback (projection X g) (structureMap X g) X.hom g

def projectionNatural : Prop :=
  ∀ {S T : Scheme.{u}} {X Y : Over S} (a : X ⟶ Y) (g : T ⟶ S),
    ((baseChange g).map a).left ≫ projection Y g = projection X g ≫ a.left

def restrictProjections : Prop :=
  ∀ {S : Scheme.{u}} (X : Over S) (W : S.Opens),
    (restrictIso X W).hom ≫ (X.hom ⁻¹ᵁ W).ι = projection X W.ι ∧
    (restrictIso X W).hom ≫ (X.hom ∣_ W) = structureMap X W.ι

def fiberSquare : Prop :=
  ∀ {S : Scheme.{u}} (X : Over S) (s : S),
    IsPullback (projection X (S.fromSpecResidueField s)) (fiber X s).hom
      X.hom (S.fromSpecResidueField s)

end Specs.GeoVolumeTwo.Base
