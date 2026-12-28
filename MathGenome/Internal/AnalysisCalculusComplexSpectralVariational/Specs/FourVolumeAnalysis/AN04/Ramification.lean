import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.D03_03

open D12Complex
namespace FourVolumeAnalysis.Nevanlinna.Expected.Ramification

def nonzero : Prop := ∀ F : Map, NonconstantMap F → NonzeroMap (derivative F)

def poles : Prop := ∀ F : Map, NonconstantMap F → ∀ z : ℂ,
    (derivative F z = sphereInfty ↔ F z = sphereInfty) ∧
    multiplicity (derivative F) sphereInfty z =
      multiplicity F sphereInfty z + min 1 (multiplicity F sphereInfty z)

def finiteOrder : Prop := ∀ F : Map, NonconstantMap F → ∀ a z : ℂ,
    F z = sphereFinite a → 0 < multiplicity F (sphereFinite a) z ∧
    order (derivative F) z = ↑((multiplicity F (sphereFinite a) z : ℤ) - 1)

def poleCount : Prop := ∀ F : Map, NonconstantMap F → ∀ r : ℝ, 1 ≤ r →
    counting (derivative F) sphereInfty r =
      counting F sphereInfty r + reducedCounting F sphereInfty r

def excess : Prop := ∀ F : Map, NonconstantMap F → ∀ A : Finset ℂ, ∀ r : ℝ, 1 ≤ r →
    (∑ a ∈ A, (counting F (sphereFinite a) r - reducedCounting F (sphereFinite a) r)) ≤
      counting (derivative F) (sphereFinite 0) r

end FourVolumeAnalysis.Nevanlinna.Expected.Ramification
