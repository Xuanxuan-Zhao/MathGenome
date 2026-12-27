import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.FlatJets
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.BandBounds

noncomputable section
open P102.U4 P102.Trace MeasureTheory Filter
open Specs.AN06.Fourier Specs.FourierAN06.Scales
open scoped ENNReal Topology ContDiff
namespace JointAnalysis.AN11.Expected

def jetHorizontal {n : ℕ} (x : Space (n+1)) : Space n :=
  WithLp.toLp 2 fun i => x i.castSucc

def jetSummand {n m : ℕ} (r : InhomogeneousResolution n) (j : Fin m)
    (χ : ℝ → ℝ) (g : Tempered.Distribution n) (l : ℕ) (x : Space (n+1)) : ℂ :=
  let t := x (Fin.last n)
  ((t ^ j.val / (Nat.factorial j.val : ℝ) * χ (2 ^ l * t) : ℝ) : ℂ) *
    inhomogeneousBlockFun r l g (jetHorizontal x)

def PositiveJetLift : Prop :=
  ∀ {n m : ℕ}, 1 ≤ n → ∀ (r : InhomogeneousResolution n)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (j : Fin m), 0 < jetSmoothnessValue p j →
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ᶠ t in 𝓝 (0 : ℝ), χ t = 1) ∧
      (∀ t, 1 < t → χ t = 0) ∧
    ∃ B : Submodule ℂ (Tempered.Distribution n),
      (B : Set _) = InhomogeneousBesov r (jetSmoothnessValue p j) p p ∧
    ∃ L : B →ₗ[ℂ] Sobolev ℂ (halfSpace n) m p,
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : B,
      ‖L g‖ ≤ C * (inhomogeneousBesovNorm r (jetSmoothnessValue p j) p p g.val).toReal ∧
      (∃ u : ℕ → Sobolev ℂ (halfSpace n) m p,
        (∀ l, sobolevUnderlying (u l) =ᵐ[volume.restrict (halfSpace n : Set (Space (n+1)))]
          jetSummand r j χ g.val l) ∧ HasSum u (L g)) ∧
      ∀ (T : HalfSobolev n ℂ p →L[ℂ] BoundaryLp n ℂ p) (hT : IsFlatTrace T),
        (∃ f : Lp ℂ p (volume : Measure (Space n)), Tempered.regularLp f = g.val ∧
          (fun z => flatJetValue hp T hT j (L g) z) =ᵐ[volume]
            fun z => f (jetHorizontal (point n z 0))) ∧
        ∀ i : Fin m, i ≠ j → flatJetValue hp T hT i (L g) = 0

end JointAnalysis.AN11.Expected
