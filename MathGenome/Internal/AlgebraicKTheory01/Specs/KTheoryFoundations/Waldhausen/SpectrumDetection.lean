import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Waldhausen.ConnectiveSpectrum

open CategoryTheory

universe u

namespace KTheoryFoundations.Waldhausen.SpectrumDetectionSpec

open ConnectiveSpectrumSpec TopologyModelSpec

/-- A strict map of the Waldhausen omega spectra is a levelwise weak equivalence
if it induces bijections in degrees at least three at every positive level,
and those levels are path connected. -/
def WeakOfHighHomotopy : Prop :=
  ∀ [RelativeSModels.{u}] (S : WaldhausenSpectrumStructure.{u})
    {C D : WaldhausenCat.{u}} (f : C ⟶ D),
    (∀ r : ℕ, PathConnectedSpace (spectrumSpace C (r + 1))) →
    (∀ r : ℕ, PathConnectedSpace (spectrumSpace D (r + 1))) →
    (∀ r n : ℕ, Function.Bijective (piSuccMap (n + 2) (spectrumMap f (r + 1)))) →
    spectrumWeakEquivalences (waldhausenSpectrumMap S f)

end KTheoryFoundations.Waldhausen.SpectrumDetectionSpec
