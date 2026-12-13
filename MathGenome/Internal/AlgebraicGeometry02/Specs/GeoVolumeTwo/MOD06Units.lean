import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MarkedLines
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ZariskiTorsors
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open GeoVolumeTwo GeoVolumeTwo.Zariski
open Specs.SchemeFoundations.RepresentableProjectivePoints (pullSection)
open SchemeFoundations.LineBundleSpecs (sectionMap)
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Specs.GeoVolumeTwo.MOD06Units
end Specs.GeoVolumeTwo.MOD06Units
namespace GeoVolumeTwo.LiftGeometry
variable {X Y Z T : Scheme.{u}}
variable (i : X ⟶ Y) [IsClosedImmersion i] (h : i.ker ^ 2 = ⊥)
abbrev back := (TopCat.isoOfHomeo (thickeningHomeomorph i h)).inv
abbrev up (U : X.Opens) : Y.Opens := (TopologicalSpace.Opens.map (back i h)).obj U
abbrev direct (f : X ⟶ Y) := TopCat.Sheaf.pushforward AddCommGrpCat.{u} f.base
abbrev transport := TopCat.Sheaf.pushforward AddCommGrpCat.{u} (back i h)

theorem leUp (U : X.Opens) : U ≤ i ⁻¹ᵁ up i h U := by
  intro x hx
  change (thickeningHomeomorph i h).symm (thickeningHomeomorph i h x) ∈ U
  simpa using hx

def value (U : X.Opens) (x : Sec (thickeningIdeal i h) U) : Γ(Y, up i h U) :=
  (kernel.ι ((sheafCompose _ (forget₂ RingCat AddCommGrpCat.{u})).map
    i.toRingCatSheafHom)).hom.app (op (up i h U)) x

def UnitSequence (A : UnitSheaf Y) (B : UnitSheaf X)
    (inc : thickeningIdeal i h ⟶ (transport i h).obj A.group)
    (red : (transport i h).obj A.group ⟶ B.group) : Prop :=
  (∃ z : inc ≫ red = 0, (ShortComplex.mk inc red z).ShortExact) ∧
  (∀ U a, (A.units (up i h U) (inc.hom.app (op U) a)).toMul.val = 1 + value i h U a) ∧
  ∀ U a, (B.units U (red.hom.app (op U) a)).toMul.val =
    i.appLE (up i h U) U (leUp i h U) (A.units (up i h U) a).toMul.val

variable {i h} {L : LineBundle X}
abbrev BasisAt (A : MarkedLineLift i h L) (U : X.Opens) :=
  { s : Γ(A.line.val,up i h U) // IsIso (sectionMap (M := A.line.val) s) }

def reduce (A : MarkedLineLift i h L) (U : X.Opens) (s : BasisAt A U) : Γ(L.val,U) :=
  L.val.presheaf.map (homOfLE (leUp i h U)).op
    (A.marking.hom.app _ (pullSection i (M := A.line.val) s.val))

/-- The ratio torsor acts by local maps of frames over the fixed marking. -/
def Ratio (A B : MarkedLineLift i h L) (P : Torsor (thickeningIdeal i h)) : Prop :=
  ∃ e : ∀ U, P.S U → BasisAt A U → BasisAt B U,
    (∀ U t s, reduce B U (e U t s) = reduce A U s) ∧
    (∀ U a t s, (e U (P.act U a t) s).val = (1 + value i h U a) • (e U t s).val) ∧
    (∀ U (r : Γ(Y,up i h U)ˣ) t (s s' : BasisAt A U), s'.val = r.val • s.val →
      (e U t s').val = r.val • (e U t s).val) ∧
    ∀ {U V} (j : V ⟶ U) t (s : BasisAt A U) (s' : BasisAt A V),
      s'.val = A.line.val.presheaf.map ((TopologicalSpace.Opens.map (back i h)).map j).op s.val →
      (e V (P.res j t) s').val =
        B.line.val.presheaf.map ((TopologicalSpace.Opens.map (back i h)).map j).op (e U t s).val

end GeoVolumeTwo.LiftGeometry
namespace Specs.GeoVolumeTwo.MOD06Units
open _root_.GeoVolumeTwo.LiftGeometry
def statement : Prop :=
  ∀ {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i] (h : i.ker ^ 2 = ⊥) (A : UnitSheaf Y) (B : UnitSheaf X),
    ∃ inc red, UnitSequence i h A B inc red

end Specs.GeoVolumeTwo.MOD06Units
