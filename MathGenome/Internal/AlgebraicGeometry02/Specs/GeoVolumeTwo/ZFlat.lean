import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ZCoh
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.FlatHigherImageBaseChange

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Specs.SchemeFoundations.AffineCoverCohomology (sectionCohomologyIso)
open Specs.SchemeFoundations.HigherImageBaseChangeMap
open LinearAlgebraicGroups.Specs.ArithmeticCohomologyBaseChange
open LinearAlgebraicGroups.Specs.OrderedCechComparison (IsCohomologyMap)
universe u
noncomputable section
namespace Specs.GeoVolumeTwo.ZFlat
open _root_.GeoVolumeTwo

variable {A B : Type u} [CommRing A] [CommRing B]

/-- Normalize the adjoint by the pullback unit on every pair of resolutions.
The two section comparisons transport between the two orders of deriving
global sections and restricting scalars. -/
def Canonical (φ : A →+* B) (X : SchemeOverRing A) (F : X.left.Modules) (q : ℕ)
    (e : (ModuleCat.extendScalars.{u,u,u} φ).obj ((baseCohomology X.hom ⊤ q).obj F) ≅
      (baseCohomology ((changeBase φ).obj X).hom ⊤ q).obj (fibreSheaf φ X F)) : Prop :=
  IsCohomologyMap φ (fibreProjection φ X) (fibreProjection_over φ X)
    (fibreCoefficientMap φ X F) q
    ((ModuleCat.extendRestrictScalarsAdj φ).homEquiv _ _
      ((ModuleCat.extendScalars φ).map ((sectionCohomologyIso X.hom q).hom.app F) ≫
        e.hom ≫ (sectionCohomologyIso ((changeBase φ).obj X).hom q).inv.app _))

def Comparison (φ : A →+* B) : Prop :=
  ∀ (X : SchemeOverRing A) [CompactSpace X.left] [IsSeparated X.hom]
    (F : X.left.Modules), IsQuasicoherent F → ∀ q : ℕ, ∃ e, Canonical φ X F q e

def flat : Prop :=
  ∀ {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B), φ.Flat → Comparison φ

/-- Includes field extensions and arbitrary test algebras over a field. -/
def field : Prop :=
  ∀ {k R : Type u} [Field k] [CommRing R] [Algebra k R], Comparison (algebraMap k R)

def relative : Prop :=
  Specs.SchemeFoundations.FlatHigherImageBaseChange.flatBaseChangeType.{u} ∧
  ∀ {X Y S T : Scheme.{u}} {a : Y ⟶ X} {f : X ⟶ S} {b : Y ⟶ T} {g : T ⟶ S}
    (h : IsPullback a b f g) (q : ℕ) {F G : X.Modules} (v : F ⟶ G),
    (modulePullback g).map ((higherDirectImage f q).map v) ≫ comparisonValueOnSquare h q G =
      comparisonValueOnSquare h q F ≫ (higherDirectImage b q).map ((modulePullback a).map v)

/-- Normalize both routes through a diagram to the same outer pullback map.
Neither square needs to be Cartesian. In particular either step can be
restriction to an open or pullback by a projection of a fibre product. -/
def compatibility : Prop :=
  ∀ {X Y Z S T U : Scheme.{u}} {a : Y ⟶ X} {f : X ⟶ S} {b : Y ⟶ T} {g : T ⟶ S}
    {c : Z ⟶ Y} {d : Z ⟶ U} {i : U ⟶ T} {p : Z ⟶ X} {r : U ⟶ S}
    (h : a ≫ f = b ≫ g) (k : c ≫ b = d ≫ i)
    (hp : c ≫ a = p) (hr : i ≫ g = r) (w : p ≫ f = d ≫ r) (q : ℕ) (F : X.Modules),
    unadjointed h q F ≫
      (Scheme.Modules.pushforward g).map (unadjointed k q ((modulePullback a).obj F)) ≫
      (Scheme.Modules.pushforwardComp i g).hom.app _ ≫
      (eqToHom (congrArg Scheme.Modules.pushforward hr)).app _ ≫
      (Scheme.Modules.pushforward r).map ((higherDirectImage d q).map
        ((Scheme.Modules.pullbackComp c a).hom.app F ≫
          (Scheme.Modules.pullbackCongr hp).hom.app F)) =
    unadjointed w q F

/-- The affine-base interpretation of the higher images used in compatibility. -/
def affineIdentification : Prop :=
  Specs.SchemeFoundations.SeparatedCohomologyLocalization.associatedHigherDirectImageType.{u}

def natural : Prop :=
  ∀ {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) (_ : φ.Flat)
    (X : SchemeOverRing A) {F G : X.left.Modules} (v : F ⟶ G) (q : ℕ)
    {e d}, Canonical φ X F q e → Canonical φ X G q d →
    (ModuleCat.extendScalars φ).map ((baseCohomology X.hom ⊤ q).map v) ≫ d.hom =
      e.hom ≫ (baseCohomology ((changeBase φ).obj X).hom ⊤ q).map
        ((modulePullback (fibreProjection φ X)).map v)

end Specs.GeoVolumeTwo.ZFlat
