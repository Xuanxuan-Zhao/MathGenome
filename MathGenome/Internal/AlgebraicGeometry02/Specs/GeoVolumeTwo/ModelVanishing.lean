import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Lines
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ZData
import Mathlib.FieldTheory.IsAlgClosed.Basic

open AlgebraicGeometry CategoryTheory GeoVolumeTwo SchemeFoundations.LineBundleSpecs
universe u

namespace Specs.GeoVolumeTwo.ModelVanishing

def higher : Prop :=
  ∀ {A : CommRingCat.{u}} [IsNoetherianRing A] [IsLocalRing A]
    [IsAlgClosed (IsLocalRing.ResidueField A)] {X : Scheme.{u}} (f : X ⟶ Spec A),
    ClassicallyProjective f → schemeDimension (f.fiber (IsLocalRing.closedPoint A)) ≤ 1 →
    ∀ (F : X.Modules), IsCoherent F → ∀ j : ℕ, 2 ≤ j →
      Subsingleton ((cohomology (X := X) ⊤ j).obj F)

def first : Prop :=
  ∀ {A : CommRingCat.{u}} [IsNoetherianRing A] [IsLocalRing A]
    [IsAlgClosed (IsLocalRing.ResidueField A)] {X : Scheme.{u}} (f : X ⟶ Spec A),
    ClassicallyProjective f → schemeDimension (f.fiber (IsLocalRing.closedPoint A)) ≤ 1 →
    Subsingleton ((cohomology (X := X) ⊤ 1).obj (unit X)) →
    ∀ (F : X.Modules), IsCoherent F → GloballyGenerated F →
      Subsingleton ((cohomology (X := X) ⊤ 1).obj F)

end Specs.GeoVolumeTwo.ModelVanishing
