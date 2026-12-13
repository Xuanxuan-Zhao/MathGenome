import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaPrimeCriterion
import Mathlib.AlgebraicGeometry.Morphisms.Proper

open CategoryTheory Limits AlgebraicGeometry
open GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Derived
universe u
noncomputable section
attribute [local instance] HasDerivedCategory.standard

namespace GeoVolumeTwo.Etale
def UniversalComparison {d : continuousChange.{u}} (s : System AddCommGrpCat.{u} d)
    {X S : Scheme.{u}} (f : X ⟶ S) : Prop :=
  ∀ {W Y : Scheme.{u}} {p : W ⟶ X} {q : W ⟶ Y} {g : Y ⟶ S}
    (h : IsPullback p q f g) (F : AbSheaf X), torsionAb F →
      IsIso ((s.bc h.w).app (Low.one F))
end GeoVolumeTwo.Etale

namespace Specs.GeoVolumeTwo.EtaComparisonDescent
def reduction : Prop :=
  ∀ (d : continuousChange.{u}) (s : System AddCommGrpCat.{u} d)
    {Z X S : Scheme.{u}} (a : Z ⟶ X) (f : X ⟶ S) [IsProper a] [IsProper f],
    UniversalComparison s a →
    (UniversalComparison s f → UniversalComparison s (a ≫ f)) ∧
    (Surjective a → UniversalComparison s (a ≫ f) → UniversalComparison s f)
end Specs.GeoVolumeTwo.EtaComparisonDescent
