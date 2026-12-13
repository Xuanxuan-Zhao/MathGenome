import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.TOR05
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ToricCartier

universe u
namespace GeoVolumeTwo.TOR05
open Toric
attribute [local instance] Model.integral Model.locNoeth

theorem divisorClasses : Specs.GeoVolumeTwo.TOR05.divisorClasses.{u} := by
  intro k _ _ N _ Δ A
  obtain ⟨p, hc, ho, D, hd, hp⟩ := ToricWeil.classes A
  obtain ⟨w, hw, _, hinj, _⟩ := Divisors.comparison A.X.left (ToricCartier.normal A)
  refine ⟨(ToricWeil.boundary A).1, p, hc, ho, D, hd, hp, w, hw, hinj, fun a => ?_⟩
  exact ⟨ToricCartier.criterion A p hc ho D hd w hw a,
    fun C => ToricCartier.frames A p hc ho D hd w hw C a⟩

end GeoVolumeTwo.TOR05
