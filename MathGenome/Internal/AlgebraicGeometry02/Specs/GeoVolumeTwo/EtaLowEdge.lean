import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaDerived
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
open CategoryTheory Limits AlgebraicGeometry GeoVolumeTwo.Etale
open GeoVolumeTwo.Etale.Derived DerivedCategory.Plus
universe u
noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard
namespace GeoVolumeTwo.Etale.Derived.Low

section
variable {C D : Type (u+1)} [Category.{u+1} C] [Category.{u+1} D]
  [Abelian C] [Abelian D] [EnoughInjectives C]
abbrev one (X : C) := (singleFunctor C 0).obj X
abbrev stalkComplex (X : C) : CochainComplex.Plus C :=
  ⟨(CochainComplex.singleFunctor C 0).obj X, 0, by infer_instance⟩

def onSingle (L : C ⥤ D) [L.Additive] (h : IsIso L.rightDerivedFunctorPlusUnit)
    (X : C) : (derive L).obj (one X) ≅ one (L.obj X) :=
  (asIso (L.rightDerivedFunctorPlusUnit.app (stalkComplex X))).symm ≪≫
    Q.mapIso (show L.mapCochainComplexPlus.obj (stalkComplex X) ≅ stalkComplex (L.obj X) from
      ObjectProperty.isoMk _ ((HomologicalComplex.singleMapHomologicalComplex L
        (.up ℤ) 0).app X))
end

variable {A : Type (u+1)} [Category.{u} A] [Abelian A]
    [HasColimitsOfSize.{u,u} A] [∀ T : Scheme.{u}, HasSheafify T.smallEtaleTopology A]
    [∀ T : Scheme.{u}, EnoughInjectives (Sh T A)] {c : continuousChange.{u}} (s : System A c)
    {U V W X Y Z : Scheme.{u}}

def pullOne (p : U ⟶ V) (M : Sh V A) :
    (s.pull p).obj (one M) ≅ one ((inverseImage A p).obj M) :=
  letI := s.add p
  onSingle _ (s.law p).1 M

def row (a : V ⟶ X) (M : Sh V A) :
    one ((direct A c a).obj M) ⟶ (push A c a).obj (one M) :=
  (s.derivedAdj a).homEquiv _ _ ((pullOne s a _).hom ≫
    (singleFunctor _ 0).map ((s.adj a).counit.app M))

def edge (a : V ⟶ X) (f : X ⟶ Z) (M : Sh V A) :
    (push A c f).obj (one ((direct A c a).obj M)) ⟶ (push A c (a ≫ f)).obj (one M) :=
  (push A c f).map (row s a M) ≫ (s.comp a f _ rfl).hom.app _

def edgeMap (a : V ⟶ X) (f : X ⟶ Z) (M : Sh V A) (q : ℕ) :
    (Rq (A := A) c f q).obj ((direct A c a).obj M) ⟶ (Rq (A := A) c (a ≫ f) q).obj M :=
  (homologyFunctor _ q).map (edge s a f M)

def bounds : Prop := ∀ {V X Z : Scheme.{u}} (a : V ⟶ X) (f : X ⟶ Z)
    (M : Sh V A) (q : ℕ), 0 < q →
    (∀ j : ℕ, 0 < j → j < q → IsZero ((Rq (A := A) c a j).obj M)) →
    Mono (edgeMap s a f M q) ∧
    (IsZero ((Rq (A := A) c a q).obj M) → IsIso (edgeMap s a f M q))

def natural : Prop := ∀ {V X Z : Scheme.{u}} (a : V ⟶ X) (f : X ⟶ Z)
    {M N : Sh V A} (d : M ⟶ N),
    (push A c f).map ((singleFunctor _ 0).map ((direct A c a).map d)) ≫ edge s a f N =
      edge s a f M ≫ (push A c (a ≫ f)).map ((singleFunctor _ 0).map d)

def squares : Prop := ∀ {U V W X Y Z : Scheme.{u}}
    {p : U ⟶ V} {a : V ⟶ X} {b : U ⟶ W} {g : W ⟶ X}
    {f : X ⟶ Z} {k : W ⟶ Y} {m : Y ⟶ Z}
    (w : p ≫ a = b ≫ g) (v : g ≫ f = k ≫ m)
    (r : p ≫ a ≫ f = (b ≫ k) ≫ m) (M : Sh V A),
    let N := (inverseImage A p).obj M
    let D := (direct A c a).obj M
    ∃! t : (s.pull g).obj (one D) ⟶ one ((direct A c b).obj N),
      (t ≫ row s b N = (s.pull g).map (row s a M) ≫ (s.bc w).app (one M) ≫
        (push A c b).map (pullOne s p M).hom) ∧
      (s.bc v).app (one D) ≫ (push A c k).map t ≫ edge s b k N =
        (s.pull m).map (edge s a f M) ≫ (s.bc r).app (one M) ≫
          (push A c (b ≫ k)).map (pullOne s p M).hom
end GeoVolumeTwo.Etale.Derived.Low

namespace Specs.GeoVolumeTwo.EtaLowEdge
open _root_.GeoVolumeTwo.Etale.Derived.Low
def result : Prop := ∀ (A : Type (u+1)) [Category.{u} A] [Abelian A]
    [HasColimitsOfSize.{u,u} A] [∀ T : Scheme.{u}, HasSheafify T.smallEtaleTopology A]
    [∀ T : Scheme.{u}, EnoughInjectives (Sh T A)] (c : continuousChange.{u}) (s : System A c),
    bounds s ∧ natural s ∧ squares s
end Specs.GeoVolumeTwo.EtaLowEdge
