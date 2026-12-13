import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaSurvival
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Normalization

open CategoryTheory Limits AlgebraicGeometry GeoVolumeTwo.Etale
open GeoVolumeTwo.Etale.Derived GeoVolumeTwo.Etale.Obstruction GeoVolumeTwo.Etale.Pieces
open Specs.SchemeFoundations.NormalSchemes GeoVolumeTwo
universe u
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] HasDerivedCategory.standard

namespace Specs.GeoVolumeTwo.ETAA10

/-- The horizontal map factors through the generic point via the indicated
extension of function fields. Modulus zero represents the infinite cyclic group. -/
def result : Prop :=
  ∀ {c : continuousChange.{u}} (s : System AddCommGrpCat.{u} c)
    {V S : Scheme.{u}} (p : V ⟶ S) (n : ℤ) (q : ℕ), 0 < q → lower s p n q →
  ∀ {U T : Scheme.{u}} (b : U ⟶ S) (g : T ⟶ U) [QuasiCompact g] [QuasiSeparated g]
    (F : AbSheaf T), n • 𝟙 F = 0 → ¬ IsIso (mate s p b g q F) →
  ∃ (X : Scheme.{u}) (_ : IsAffine X) (_ : IsIntegral X) (_ : isNormal X)
    (_ : IsAlgClosed X.functionField) (a : X ⟶ S)
    (K : Type u) (_ : Field K) (_ : IsAlgClosed K) (_ : Algebra X.functionField K)
    (d : ℕ), (d : ℤ) ∣ n ∧ (torsionAb F → 0 < d) ∧
      ¬ IsIso (mate s p a (extensionPoint X K) q
        ((constantAb _).obj (AddCommGrpCat.of (cyclicCoefficients (Spec (.of K)) d))))
end Specs.GeoVolumeTwo.ETAA10
