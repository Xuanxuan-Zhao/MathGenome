import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayFiberSeed

open CategoryTheory SSet
open scoped Simplicial
universe v
namespace GeoVolumeTwo.MotDayFiberRectification.Frames
open Mot Cone MotDayPowerTransport

def Expected.mixed : Prop :=
  ∀ (C : SSet.{v}) [C.Quasicategory] (D : SymmetricMonoidal.{v}) (c : Coordinates D C),
    Strict c → ∀ k (x : Chain.{v} ⦋k⦌), (∀ Q, x ≠ Constant.chain Q ⦋k⦌) →
      ∀ (P : Partial c x) (F : Faces P), Seed P F → Finished P

end GeoVolumeTwo.MotDayFiberRectification.Frames
