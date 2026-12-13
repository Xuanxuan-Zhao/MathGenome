import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Curves
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaSite
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaImages
import Mathlib.AlgebraicGeometry.Morphisms.Finite

open AlgebraicGeometry CategoryTheory Limits GeoVolumeTwo GeoVolumeTwo.Etale
universe u

namespace Specs.GeoVolumeTwo.EtaPrimeLineQuotient

def quotient : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {U : Scheme.{u}} [ConnectedSpace U]
    (p : U ⟶ Spec (.of k)) [IsSeparated p], IsSmoothCurve p →
    ∀ (l : ℕ), l.Prime → ∀ (L : AbSheaf U), finiteLocallyConstantAb L → l • 𝟙 L = 0 →
    ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (x : Point U Ω)
      {V : Scheme.{u}} [ConnectedSpace V] (r : V ⟶ U) [IsFinite r] [AlgebraicGeometry.Etale r]
      (y : Point V Ω), y ≫ r = x →
    ∀ a : (constantAb V).obj (AddCommGrpCat.of (cyclicCoefficients V l)) ⟶
        (inverseImage AddCommGrpCat.{u} r).obj L,
      Mono a → Finite ((stalkAb x).obj L) →
      finiteLocallyConstantAb (cokernel a) ∧ l • 𝟙 (cokernel a) = 0 ∧
      Nat.card ((stalkAb y).obj (cokernel a)) < Nat.card ((stalkAb x).obj L)

end Specs.GeoVolumeTwo.EtaPrimeLineQuotient
