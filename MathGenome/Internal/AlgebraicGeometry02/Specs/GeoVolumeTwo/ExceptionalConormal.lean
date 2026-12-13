import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ExceptionalSet
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Lines
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ConormalDifferentialSequence

open AlgebraicGeometry CategoryTheory GeoVolumeTwo
open Specs.SchemeFoundations.ConormalDifferentialSequence (conormal)
open SchemeFoundations.LineBundleSpecs (unit)

universe u
namespace Specs.GeoVolumeTwo.ExceptionalConormal

/-- The divisor obstruction of SUR-A06. Only the local normal surface
hypotheses and the residue field hypothesis are needed here. -/
def obstruction : Prop :=
  ∀ (A : CommRingCat.{u}) [IsLocalRing A] [IsDomain A] [IsNoetherianRing A]
    [IsIntegrallyClosed A] [IsAlgClosed (IsLocalRing.ResidueField A)],
    ringDimension A = 2 →
    ∀ {W : Scheme.{u}} (f : W ⟶ Spec A), IsNormalModification f →
    ∀ Z : EffectiveCartier W, Nonempty Z.val.subscheme →
    (∀ x ∈ Z.val.support, f x = IsLocalRing.closedPoint A) →
    ¬ Nonempty (conormal Z.val.subschemeι ≅ unit Z.val.subscheme)

end Specs.GeoVolumeTwo.ExceptionalConormal
