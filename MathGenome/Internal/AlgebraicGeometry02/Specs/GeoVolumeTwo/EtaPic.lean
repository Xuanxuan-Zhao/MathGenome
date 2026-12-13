import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaGm
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaTorsorCoh
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.LineMaps

open AlgebraicGeometry CategoryTheory Opposite
open SchemeFoundations.LineBundleSpecs
open Specs.SchemeFoundations.RepresentableProjectivePoints (pullSection)
open GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Torsors
universe u
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard
namespace GeoVolumeTwo.Etale.Picard
variable {X Y : Scheme.{u}} {d : rootsDescent.{u}}

abbrev Frame (M : X.Modules) := unit X ≅ M
def value {M : X.Modules} (e : Frame M) : Γ(M, ⊤) :=
  e.hom.app ⊤ (1 : Γ(X, ⊤))

/-- Transport of a section of the pulled back module along a triangle over X. -/
def transport (M : X.Modules) {U V : X.Etale} (f : V ⟶ U)
    (s : Γ((Scheme.Modules.pullback U.hom).obj M, ⊤)) :
    Γ((Scheme.Modules.pullback V.hom).obj M, ⊤) :=
  ((Scheme.Modules.pullbackComp f.left U.hom ≪≫
    Scheme.Modules.pullbackCongr f.w).hom.app M).app ⊤ (pullSection f.left s)

/-- A natural equivariant identification with the sheaf of bases. -/
def Bases (P : Torsor (Gm d X)) (L : LineBundle X) : Prop :=
  ∃ e : ∀ U : X.Etale, Pts P U ≃ Frame ((Scheme.Modules.pullback U.hom).obj L.val),
    (∀ {U V} (f : V ⟶ U) x, value (e V (res P f x)) =
      transport L.val f (value (e U x))) ∧
    ∀ (U : X.Etale) (a : Roots 0 U.left) x, value (e U (P.act a x)) =
      (a.toMul.val.val : Γ(U.left, ⊤)) • value (e U x)

/-- Pullback of a torsor followed by extension of scalars along the unit map.
The equivariant map is written on the direct image side of adjunction. -/
def Pulls (f : X ⟶ Y) (P : Torsor (Gm d Y)) (Q : Torsor (Gm d X)) : Prop :=
  ∃ b : ∀ U : Y.Etale, Pts P U → Pts Q ((change f).obj U),
    (∀ {U V} (g : V ⟶ U) x, res Q ((change f).map g) (b U x) = b V (res P g x)) ∧
    ∀ (U : Y.Etale) (a : Roots 0 U.left) x, b U (P.act a x) =
      Q.act (U := (change f).obj U) (resRoot 0 (Limits.pullback.fst U.hom f) a) (b U x)

end GeoVolumeTwo.Etale.Picard

namespace Specs.GeoVolumeTwo.EtaPic
open _root_.GeoVolumeTwo.Etale.Picard
def comparison : Prop := ∀ d : rootsDescent.{u},
  ∃ (e : ∀ X : Scheme.{u}, Pic X ≃ H1 (Gm d X))
    (cl : ∀ X : Scheme.{u}, Torsor (Gm d X) → H1 (Gm d X)),
    (∀ X, Function.Surjective (cl X)) ∧
    (∀ X P L, Bases P L ↔ cl X P = e X (picClass L)) ∧
    (∀ X P {ι : Type u} (V : ι → Over (topObj X)), Cech.Covers V →
      ∀ s h, CechImage (M := Gm d X) V (difference P V s) h ↔ h = cl X P) ∧
    (∀ X (L K : LineBundle X) (h : IsLineBundle (tensor L.val K.val)),
      e X (picClass ⟨tensor L.val K.val, h⟩) = e X (picClass L) + e X (picClass K)) ∧
    (∀ {c : continuousChange.{u}} (s : Derived.System AddCommGrpCat.{u} c)
      {X Y : Scheme.{u}} (f : X ⟶ Y)
      (hf : IsIso (Derived.comparison (Slice.sectionsIso AddCommGrpCat.{u} c f)))
      (L : LineBundle Y) (h : IsLineBundle ((Scheme.Modules.pullback f).obj L.val)),
      Slice.pullCohomology s f hf (rootsPull (c := c) d s.adj f 0) 1 (e Y (picClass L)) =
        e X (picClass ⟨_, h⟩)) ∧
    ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) (L : LineBundle Y)
      (h : IsLineBundle ((Scheme.Modules.pullback f).obj L.val)) P Q,
      cl Y P = e Y (picClass L) →
      (Pulls f P Q ↔ cl X Q = e X (picClass ⟨_, h⟩))
end Specs.GeoVolumeTwo.EtaPic
