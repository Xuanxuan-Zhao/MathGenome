import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.SectorData
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

open Set
namespace JointExpansions.AN15.DifferentiateSpec
open ScaleSpec SectorSpec
universe u

def derivativeEstimates : Prop :=
  ∀ {P : Type u} (F : P → ℂ → ℂ) (a : ℕ → P → ℂ)
    (r b θ t : ℝ), 0 < r → 0 < θ → θ < Real.pi →
    (∀ p, DifferentiableOn ℂ (F p) (openSector (Ioo 0 r) b θ)) →
    (∀ j, uniformNorm (a j) < ⊤) →
    (∀ N : ℕ, SectorBigOAtZero (openSector (Ioo 0 r) b θ)
      (fun z p => F p z - ∑ j ∈ Finset.range N, a j p * z ^ j) (fun x => x ^ N)) →
    0 < t → t < θ → ∀ k N : ℕ,
    SectorBigOAtZero (closedSector (Ioo 0 r) b t)
      (fun z p => iteratedDeriv k (fun w => F p w - ∑ j ∈ Finset.range N, a j p * w ^ j) z)
      (fun x => x ^ ((N : ℤ) - k)) ∧
    (k ≤ N → SectorBigOAtZero (closedSector (Ioo 0 r) b t)
      (fun z p => iteratedDeriv k (F p) z -
        ∑ j ∈ Finset.range N, a j p * ((j.descFactorial k : ℂ) * z ^ (j - k)))
      (fun x => x ^ ((N : ℤ) - k)))

end JointExpansions.AN15.DifferentiateSpec
