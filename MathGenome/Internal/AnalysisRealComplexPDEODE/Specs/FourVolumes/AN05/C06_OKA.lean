import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Spaces

universe u
namespace FourVolumes.AN05.Expected

def okaManifold : Prop :=
  ∀ {X : TopCat.{u}} {M : ComplexAtlas X} (O : HolomorphicRingSheaf M),
    coherent (SheafOfModules.unit O.ring)

def okaSpace : Prop :=
  ∀ {X : TopCat.{u}} (A : ComplexSpace X),
    coherent (SheafOfModules.unit A.ring)

end FourVolumes.AN05.Expected
