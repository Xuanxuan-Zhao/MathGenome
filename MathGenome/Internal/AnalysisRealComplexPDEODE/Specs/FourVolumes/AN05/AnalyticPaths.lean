import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.D02_NULLSTELLENSATZ
import Mathlib.Topology.Connected.LocallyPathConnected

open Topology
universe u
namespace FourVolumes.AN05.Expected

def branchPathRepresentatives : Prop :=
  ∀ {n : ℕ} {a : Cn n} (S : AnalyticSetGerm a), IrreducibleGerm S →
    ∀ N ∈ 𝓝 a, ∃ U Z : Set (Cn n), a ∈ U ∧ U ⊆ N ∧
      IsAnalyticSubset U Z ∧ RepresentsGerm S Z ∧ a ∈ Z ∧ IsPathConnected Z

def complexSpaceLocallyPathConnected : Prop :=
  ∀ {X : TopCat.{u}}, ComplexSpace X → LocallyPathConnectedSpace X

end FourVolumes.AN05.Expected
