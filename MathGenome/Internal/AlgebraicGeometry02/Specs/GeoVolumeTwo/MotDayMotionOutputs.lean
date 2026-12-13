import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayMotionHorns

open CategoryTheory
open scoped Simplicial
universe u v

namespace GeoVolumeTwo.MotDay.Restriction.Relative.Filling.Gluing
open Mot Mot.Day SSet

def Expected.outputs : Prop :=
  ∀ {F G E : SymmetricMonoidal.{v}} {J : Vertex (strong F G)}
    {N : ℕ} {b : Δ[N] ⟶ strong F E}
    (h : Fin 2 → (Δ[N] ⟶ Mapping Δ[2] Monoidal.Ambient.{v})),
    (∀ j, Family.{u,v} J b (h j)) → OutputLift (proj h)

end GeoVolumeTwo.MotDay.Restriction.Relative.Filling.Gluing
