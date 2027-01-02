import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Sequential

open CategoryTheory
universe u

namespace IndexGeometry.TOP05.SpectrificationResult
open Sequential

def replacement : Prop :=
  ∃ Q : SequentialSpectrum.{u} ⥤ SequentialSpectrum.{u}, ∃ η : 𝟭 _ ⟶ Q,
    ∀ E, isOmegaSpectrum (Q.obj E) ∧ stableEquivalences (η.app E)

def detection : Prop :=
  ∀ {E F : SequentialSpectrum.{u}} (f : E ⟶ F), isOmegaSpectrum E → isOmegaSpectrum F →
    (stableEquivalences f ↔
      ∀ n, P202Specs.Topology.IsWeakHomotopyEquivalence (f.hom.level n).hom)

end IndexGeometry.TOP05.SpectrificationResult
