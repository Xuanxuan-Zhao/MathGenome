import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DopSpencer

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open GeoVolumeTwo GeoVolumeTwo.Analytification GeoVolumeTwo.Differential
open GeoVolumeTwo.AnalyticD GeoVolumeTwo.Spencer
namespace Specs.GeoVolumeTwo.DopHorizontalScalars
set_option backward.isDefEq.respectTransparency false

def extendScalars : Prop :=
  ∀ (X : Space) [Fact (good X)] (n : ℕ), SmoothVariety X →
    SmoothOfRelativeDimension n X.hom → ∀ (B : AnalyticFunctor) (O : Functions (An X)),
    Holomorphic X B O → ∀ (r : RegularMap X B O) (A : LeftModule X),
    IsFiniteLocallyFree A.M →
    (∃ (E : OModule O) (a : Comparison r A E), ScalarExtension a) ∧
    (∀ (E : OModule O) (a : Comparison r A E), ScalarExtension a → Bundle E)

def pulledBasis : Prop :=
  ∀ (X : Space) [Fact (good X)] (n : ℕ), SmoothVariety X →
    SmoothOfRelativeDimension n X.hom → ∀ (B : AnalyticFunctor) (O : Functions (An X)),
    Holomorphic X B O → ∀ (r : RegularMap X B O) (A : LeftModule X),
    IsFiniteLocallyFree A.M → ∀ (E : OModule O) (a : Comparison r A E),
    ScalarExtension a → ∀ x : An X, ∃ U : X.left.Opens, underlying (X := X) x ∈ U ∧
    ∃ (d : ℕ) (b : Fin d → Sections A U),
    (∀ W (i : W ≤ U), Function.Bijective (fun c : Fin d → Γ(X.left,W) =>
      ∑ j, c j • rest A i (b j))) ∧
    ∃ V : Opens (An X), x ∈ V ∧ ∃ h : Above X V U,
    ∀ W (i : W ≤ V), Function.Bijective (fun c : Fin d → Sec O.F W =>
      ∑ j, E.mul (c j) (restrict E.F i (a.pull h (b j))))

end Specs.GeoVolumeTwo.DopHorizontalScalars
