import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MOD06Units
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open GeoVolumeTwo GeoVolumeTwo.Zariski
open Specs.SchemeFoundations.RepresentableProjectivePoints (pullSection)
open SchemeFoundations.LineBundleSpecs (sectionMap)
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Specs.GeoVolumeTwo.MOD06RatioPull
open _root_.GeoVolumeTwo.LiftGeometry
variable {X Y Z T : Scheme.{u}}

def Compatible {i : X ⟶ Y} [IsClosedImmersion i] {h : i.ker ^ 2 = ⊥}
    {j : Z ⟶ T} [IsClosedImmersion j] {k : j.ker ^ 2 = ⊥}
    (f : Z ⟶ X) (g : T ⟶ Y) (w : j ≫ g = f ≫ i)
    {L : LineBundle X} {K : LineBundle Z} (l : (modulePullback f).obj L.val ≅ K.val)
    (A : MarkedLineLift i h L) (B : MarkedLineLift j k K)
    (b : (modulePullback g).obj A.line.val ≅ B.line.val) : Prop :=
  (modulePullback j).map b.hom ≫ B.marking.hom =
    (Scheme.Modules.pullbackComp j g).hom.app A.line.val ≫
    (eqToIso (congrArg (fun p => (modulePullback p).obj A.line.val) w)).hom ≫
    (Scheme.Modules.pullbackComp f i).inv.app A.line.val ≫
    (modulePullback f).map A.marking.hom ≫ l.hom

def statement : Prop :=
  ∀ {X Y Z T : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i] (h : i.ker ^ 2 = ⊥)
    (j : Z ⟶ T) [IsClosedImmersion j] (k : j.ker ^ 2 = ⊥)
    (f : Z ⟶ X) (g : T ⟶ Y) (w : j ≫ g = f ≫ i)
    (v : ∀ U, up j k (f ⁻¹ᵁ U) ≤ g ⁻¹ᵁ up i h U)
    (a : thickeningIdeal i h ⟶ (direct f).obj (thickeningIdeal j k)),
    (∀ U x, value j k _ (a.hom.app (op U) x) = g.appLE _ _ (v U) (value i h U x)) →
    ∀ (L : LineBundle X) (K : LineBundle Z) (l : (modulePullback f).obj L.val ≅ K.val)
      (A : MarkedLineLift i h L) (B : MarkedLineLift j k K) b, Compatible f g w l A B b →
    ∀ (C : MarkedLineLift i h L) (J : MarkedLineLift j k K) r, Compatible f g w l C J r →
    ∀ P R, Ratio A C P → Ratio B J R →
      ∃ e : ∀ U, P.S U → R.S (f ⁻¹ᵁ U),
        (∀ {U V} (i : V ⟶ U) t,
          e V (P.res i t) = R.res ((TopologicalSpace.Opens.map f.base).map i) (e U t)) ∧
        ∀ U x t, e U (P.act U x t) = R.act _ (a.hom.app (op U) x) (e U t)

end Specs.GeoVolumeTwo.MOD06RatioPull
