import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ValuePoints

namespace GeoVolumeTwo.TRO01Types
open Toric Trop
universe u

def kapranov : Prop :=
  ∀ {K : Type u} [Field K] [IsAlgClosed K] (v : RealVal K),
    (∃ x : Kˣ, unitValue v x ≠ 0) →
    ∀ {n : ℕ} (f : CoordLaurent K n), f ≠ 0 →
      closure (vector v '' {x : Fin n → Kˣ | eval K x f = 0}) = tieLocus v f

end GeoVolumeTwo.TRO01Types
