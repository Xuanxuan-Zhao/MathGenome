import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C04_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.ProductTests

open TopologicalSpace JointAnalysis.AN07
open scoped Topology
namespace JointExpansions.AN19.ProperProjection

variable {m n : ℕ} {X : Opens (E m)} {Y : Opens (E n)}

def ProperOverFirst (w : DistributionSpace (productOpen X Y)) : Prop :=
  ∀ K : Set (E m), K ⊆ X → IsCompact K →
    IsCompact (relativeSupport w ∩ (fun z => (splitCoords m n z).1) ⁻¹' K)

/-- The test can be any compactly supported extension of the pulled-back
test near the support, in particular its product with any admissible cutoff. -/
def Pushes (w : DistributionSpace (productOpen X Y)) (v : DistributionSpace X) : Prop :=
  ∀ (φ : TestSpace X) (ψ : TestSpace (productOpen X Y)),
    (∀ z ∈ relativeSupport w, ∀ᶠ t in 𝓝 z, ψ t = φ (splitCoords m n t).1) →
    v φ = w ψ

def Expected.pushforward : Prop :=
  ∀ {m n : ℕ} {X : Opens (E m)} {Y : Opens (E n)}
    (w : DistributionSpace (productOpen X Y)), ProperOverFirst w →
    ∃ v : DistributionSpace X, Pushes w v ∧
      (∀ u, Pushes w u → u = v) ∧
      ∀ x ξ, (x, ξ) ∈ smoothWavefrontSet v →
        ∃ y ∈ Y, ((splitCoords m n).symm (x, y), (splitCoords m n).symm (ξ, 0)) ∈
          smoothWavefrontSet w

end JointExpansions.AN19.ProperProjection
