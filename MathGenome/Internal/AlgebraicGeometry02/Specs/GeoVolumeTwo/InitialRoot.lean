import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ValuePoints

namespace GeoVolumeTwo.InitialRootTypes
open Trop Toric
universe u

def exists_unit_zero : Prop :=
  ∀ {K : Type u} [Field K] [IsAlgClosed K] (v : RealVal K)
    {n : ℕ} (f : integralLaurent v n),
    (↑(reduce v f).coeff.support : Set (Exponents n)).Nontrivial →
    ∃ x : Fin n → Kˣ, (∀ i, v (x i) = 1) ∧ eval K x (extend v f) = 0

end GeoVolumeTwo.InitialRootTypes
