import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.GroupData
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Finite

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open MonObj GrpObj
universe u
noncomputable section

namespace GeoVolumeTwo

/-- Chapter 13. The group structure is supplied separately from the two
geometric properties. Commutativity is a conclusion of MOD01. -/
def IsAbelianVariety {k : Type u} [Field k] (A : SchemeOverRing k) [GrpObj A] : Prop :=
  IsProper A.hom ∧ GeometricallyIntegral A.hom

variable {S T : Scheme.{u}} (G : Over S) [GrpObj G]

/-- Left translation, using multiplicative notation for the group law. -/
def translation (a : 𝟙_ (Over S) ⟶ G) : G ⟶ G :=
  (toUnit G ≫ a) * 𝟙 G

/-- A section over any new base acts on the base-changed group. -/
def translationAfter (b : T ⟶ S) (a : 𝟙_ (Over T) ⟶ (baseChange b).obj G) :
    (baseChange b).obj G ⟶ (baseChange b).obj G :=
  letI := changeGroup G b
  translation _ a

/-- The n-fold multiple, including zero and negative integers. -/
def intMultiplication (n : ℤ) : G ⟶ G := (𝟙 G) ^ n

/-- Fibre over the identity section, also defined for maps not yet known
to preserve multiplication. -/
def groupKernel {X H : Over S} [GrpObj H] (f : X ⟶ H) : Over S :=
  Over.mk (Limits.pullback.snd f.left (groupUnit H).left ≫ (𝟙_ (Over S)).hom)

def IsIsogeny {k : Type u} [Field k] {A B : SchemeOverRing k} [GrpObj A] [GrpObj B]
    (f : A ⟶ B) : Prop :=
  IsAbelianVariety A ∧ IsAbelianVariety B ∧ IsMonHom f ∧
    Surjective f.left ∧ IsFinite (groupKernel f).hom

end GeoVolumeTwo

namespace Specs.GeoVolumeTwo.Av
open _root_.GeoVolumeTwo

def IsAbelianVarietyType := ∀ {k : Type u} [Field k] (A : SchemeOverRing k) [GrpObj A], Prop

def translationType := ∀ {S : Scheme.{u}} (G : Over S) [GrpObj G], (𝟙_ (Over S) ⟶ G) → (G ⟶ G)

def translationAfterType := ∀ {S T : Scheme.{u}} (G : Over S) [GrpObj G] (b : T ⟶ S),
  (𝟙_ (Over T) ⟶ (baseChange b).obj G) → ((baseChange b).obj G ⟶ (baseChange b).obj G)

def intMultiplicationType := ∀ {S : Scheme.{u}} (G : Over S) [GrpObj G], ℤ → (G ⟶ G)

def groupKernelType := ∀ {S : Scheme.{u}} {X H : Over S} [GrpObj H], (X ⟶ H) → Over S

def IsIsogenyType := ∀ {k : Type u} [Field k] {A B : SchemeOverRing k} [GrpObj A] [GrpObj B],
  (A ⟶ B) → Prop

def pointFormulas : Prop := ∀ {S : Scheme.{u}} (G : Over S) [GrpObj G]
    (a : 𝟙_ (Over S) ⟶ G) (n : ℤ) (X : Over S) (x : X ⟶ G),
    x ≫ translation G a = (toUnit X ≫ a) * x ∧ x ≫ intMultiplication G n = x ^ n

end Specs.GeoVolumeTwo.Av
