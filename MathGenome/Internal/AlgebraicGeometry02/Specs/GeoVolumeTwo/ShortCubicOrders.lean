import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EllipticPoles
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.PoleFiltrationBases

open AlgebraicGeometry CategoryTheory
open GeoVolumeTwo GeoVolumeTwo.Elliptic
open Specs.GeoVolumeTwo.LineMaps
open Specs.GeoVolumeTwo.EllipticPoles (powerSection res)
open Specs.GeoVolumeTwo.PoleFiltrationBases (step)
open SchemeFoundations.LineBundleSpecs (tensorPower sectionMap Generates IsLineBundle)
open Specs.SchemeFoundations.RepresentableProjectivePoints (Tuple HasChartCoordinates)
open Specs.SchemeFoundations.RelativeProjectiveSpace (StandardCharts)

universe u
namespace Specs.GeoVolumeTwo.ShortCubicOrders

def comparison : Prop :=
  ∀ (B : Scheme.{u}) [IsAffine B] (_ : B ⟶ base) (F : Family B)
    (D : EffectiveCartier F.E), D.val = F.origin.ker →
    ∀ (s : RegularSection F.E), Defines s D →
    let L := dual s.M.val
    let z := asSection _ s.eval
    ∀ (x : Γ(tensorPower L 2,⊤)) (y : Γ(tensorPower L 3,⊤)),
    let v : Fin 3 → Γ(tensorPower L 3,⊤) := ![step z 2 x,y,powerSection z 3]
    ∀ (C : StandardCharts B 2) (i : Over.mk F.π ⟶ projectiveSpace B 2)
      (h : IsLineBundle (tensorPower L 3))
      (gen : Generates (tensorPower L 3) (fun j : ULift.{u} (Fin 3) => v j.down)),
    HasChartCoordinates C (T := Over.mk F.π) (⟨⟨_,h⟩,v,gen⟩ : Tuple F.E 2) i →
    ∀ (V : F.E.Opens) (e : Γ(L,V)), IsIso (sectionMap e) →
    ∀ (hv : ⊤ ≤ F.origin ⁻¹ᵁ V) (d a b : Γ(F.E,V)),
    F.origin.appLE V ⊤ hv d = 0 → F.origin.appLE V ⊤ hv a = 1 →
    F.origin.appLE V ⊤ hv b = 1 →
    res V (v 0) = (a*d) • powerSection e 3 →
    res V (v 1) = b • powerSection e 3 →
    res V (v 2) = d^3 • powerSection e 3 →
    ∀ j k : Fin 3, (j = 1 ∧ k = 2) ∨ (j = 2 ∧ k = 1) →
    let U := i.left ⁻¹ᵁ C.opens j
    let fj := (F.π.appLE ⊤ U le_top).hom
    let xj := i.left.app (C.opens j) (C.coord j 0)
    let tj := i.left.app (C.opens j) (C.coord j k)
    ∃ (S T : Type u) (_ : CommRing S) (_ : CommRing T)
      (f : Γ(B,⊤) →+* S) (o : S →+* Γ(B,⊤)) (g : S →+* T) (ρ : Γ(F.E,U) →+* T),
      (∀ r, o (f r) = r) ∧ Function.Injective g ∧ ρ.comp fj = g.comp f ∧
      ∃ D₀ A₀ B₀ : S, o D₀ = 0 ∧ o A₀ = 1 ∧ o B₀ = 1 ∧ IsUnit (g D₀) ∧
        (j = 1 → ρ xj = g A₀ * g D₀ ∧ ρ tj = g B₀ * (g D₀)^3) ∧
        (j = 2 → ρ xj * (g D₀)^2 = g A₀ ∧ ρ tj * (g D₀)^3 = g B₀)

end Specs.GeoVolumeTwo.ShortCubicOrders
