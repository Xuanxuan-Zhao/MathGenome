import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.CharacteristicMeans

open D12Complex D12Complex.LocalQuotientsArithmetic
namespace FourVolumeAnalysis.Nevanlinna.Expected

def firstMainTheorem : Prop :=
  ∀ F : Map, NonconstantMap F → ∀ a : ℂ, ∃ C : ℝ, ∀ r : ℝ, 1 ≤ r →
    |proximity (meromorphicInv (meromorphicSub F (fun _ => sphereFinite a))) r +
      counting F (sphereFinite a) r - characteristic F r| ≤ C

/-- Use the meromorphic quotient of the two affine forms, with the sphere
value restored from the punctured germ also at poles of F. -/
def moebiusCharacteristic : Prop :=
  ∀ F : Map, NonconstantMap F → ∀ a b c d : ℂ, a * d - b * c ≠ 0 →
    ∃ C : ℝ, ∀ r : ℝ, 1 ≤ r →
      |characteristic (fill (fun z => (a * scalarFinitePart F z + b) /
        (c * scalarFinitePart F z + d))) r - characteristic F r| ≤ C

def firstMainRegularity : Prop := characteristicRegularity

end FourVolumeAnalysis.Nevanlinna.Expected
