import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.FormalArc
import Mathlib.RingTheory.RegularLocalRing.Defs

open GeoVolumeTwo.FormalArc
universe u
namespace Specs.GeoVolumeTwo.ArcDrop

/-- A power of the parameter kills the conormal quotient by any generic generator. -/
def torsion : Prop :=
  ∀ (k : Type u) [Field k] (R : Type u) [CommRing R] [IsNoetherianRing R]
    (f : R →+* PowerSeries k), Function.Surjective f →
    ∀ t, f t = PowerSeries.X →
    let P := RingHom.ker f
    letI : P.IsPrime := RingHom.ker_isPrime f
    let L := Localization.AtPrime P
    ∀ v ∈ P, P.map (algebraMap R L) = Ideal.span {algebraMap R L v} →
      ∃ n : ℕ, ∀ x ∈ P, t ^ n * x ∈ P ^ 2 ⊔ Ideal.span {v}

def regularStage : Prop :=
  ∀ (k : Type u) [Field k] (B : Branch k), (∀ n, IsNoetherianRing (B.R n)) →
    IsIntegrallyClosed (B.R 0) → (∀ n, ringKrullDim (B.R n) = 2) →
    ∀ φ, Compatible B φ → Function.Surjective (φ 0) →
      ∃ n, (RingHom.ker (φ n)).IsPrincipal ∧ IsRegularLocalRing (B.R n)

end Specs.GeoVolumeTwo.ArcDrop
