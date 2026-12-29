import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.KernelProduct
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.ProperProjection

open TopologicalSpace JointAnalysis.AN07
open P102.U4 (SmoothCoefficient regularDistribution coefficientTestProduct)
namespace JointExpansions.AN19.KernelAction
open KernelProduct ProperProjection
variable {n m : ℕ} {X : Opens (E n)} {Y : Opens (E m)}

def Twisted (K : DistributionSpace (productOpen X Y))
    (x ξ : E n) (y η : E m) : Prop :=
  ξ ≠ 0 ∧ η ≠ 0 ∧ (concat x y, concat ξ (-η)) ∈ smoothWavefrontSet K

def Transmitted (K : DistributionSpace (productOpen X Y)) (u : DistributionSpace Y)
    (x ξ : E n) : Prop :=
  ∃ y η, Twisted K x ξ y η ∧ (y, η) ∈ smoothWavefrontSet u

def NonzeroFactors (K : DistributionSpace (productOpen X Y)) : Prop :=
  ∀ x y ξ η, (concat x y, concat ξ η) ∈ smoothWavefrontSet K → ξ ≠ 0 ∧ η ≠ 0

def Acts (K : DistributionSpace (productOpen X Y)) (u : DistributionSpace Y)
    (t : DistributionSpace X) : Prop :=
  ∃ v w, Graph K u v w ∧ Pushes w t

def Expected.kernelAction : Prop :=
  ∀ {n m : ℕ} {X : Opens (E n)} {Y : Opens (E m)}
    (K : DistributionSpace (productOpen X Y)), ProperOverFirst K →
    (∀ u : DistributionSpace Y, Exclusion K u →
      ∃ t, Acts K u t ∧ (∀ s, Acts K u s → s = t) ∧
        ∀ x ξ, (x, ξ) ∈ smoothWavefrontSet t →
          Transmitted K u x ξ ∨
          ∃ y ∈ relativeSupport u, (concat x y, concat ξ (0 : E m)) ∈ smoothWavefrontSet K) ∧
    (NonzeroFactors K → ∀ u : DistributionSpace Y,
      ∃ t, Acts K u t ∧ (∀ s, Acts K u s → s = t) ∧
        ∀ x ξ, (x, ξ) ∈ smoothWavefrontSet t → Transmitted K u x ξ) ∧
    (∀ f : SmoothCoefficient ℂ Y,
      ∃ g : SmoothCoefficient ℂ (productOpen X Y), g.val = f.val ∘ projY n m ∧
        ∃ t, Acts K (regularDistribution Y f.val) t ∧
          Pushes (P102.U4.distributionMultiplier g K) t)

end JointExpansions.AN19.KernelAction
