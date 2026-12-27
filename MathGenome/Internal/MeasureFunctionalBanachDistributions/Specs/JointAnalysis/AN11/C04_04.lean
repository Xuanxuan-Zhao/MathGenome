import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C04_01
import MathGenome.Internal.FourierSobolev.Specs.P102.U4.BiLipschitzPullback
import MathGenome.Internal.FourierSobolev.Specs.P102.U4.NegativeSobolev

/-! AN11-C04-04, with the same distribution graph and sum norm as AN11-C04-01. -/
noncomputable section
open Set TopologicalSpace MeasureTheory P102.U4
open scoped ENNReal NNReal
namespace JointAnalysis.AN11.Expected

def WeakComposition : Prop :=
  ∀ {d : ℕ} (Ω : Opens (Space d)) (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ →
    ∀ (u : Sobolev ℝ Ω 1 p) (F : ℝ → ℝ),
    ContDiff ℝ 1 F → (∃ C : ℝ≥0, ∀ t, ‖fderiv ℝ F t‖ ≤ C) →
    MemLp (fun x => F (sobolevUnderlying u x)) p (volume.restrict (Ω : Set (Space d))) →
    ∃ w : Sobolev ℝ Ω 1 p,
      sobolevUnderlying w =ᵐ[volume.restrict (Ω : Set (Space d))]
        (fun x => F (sobolevUnderlying u x)) ∧
      ∀ j : Fin d, firstWeakDerivative w j =ᵐ[volume.restrict (Ω : Set (Space d))]
        (fun x => fderiv ℝ F (sobolevUnderlying u x) (firstWeakDerivative u j x))

/-- Essential boundedness of both factors. Includes the infinite exponent. -/
def WeakLeibniz : Prop := ChainProductExpected.ProductRule

def CoordinateChange : Prop :=
  ∀ (d : ℕ) (𝕜 : Type) [RCLike 𝕜]
    (U V : Opens (Space d)) (L M : ℝ≥0) (g : BiLipschitzChart U V L M)
    (p : ℝ≥0∞) [Fact (1 ≤ p)],
    (∀ᵐ x ∂volume.restrict (V : Set (Space d)),
      HasFDerivAt g.toFun (chartDerivative g x) x) ∧
    ∃ T : Sobolev 𝕜 U 1 p →L[𝕜] Sobolev 𝕜 V 1 p,
      (∀ u, sobolevUnderlying (T u) =ᵐ[volume.restrict (V : Set (Space d))]
        (sobolevUnderlying u ∘ g.toFun)) ∧
      (∀ u (j : Fin d),
        firstWeakDerivative (T u) j =ᵐ[volume.restrict (V : Set (Space d))]
          (fun x => ∑ i : Fin d,
            (chartDerivative g x (coordinateVector d j) i) •
              firstWeakDerivative u i (g.toFun x)))

/-- The coefficient norm in Representation is the finite Pi norm (maximum).
The two formulas expand the signed pairing and the distributional divergence. -/
def NegativeOrder : Prop :=
  NegativeSobolevExpected.PairingFormula ∧ NegativeSobolevExpected.DivergenceFormula ∧
    NegativeSobolevExpected.Representation

end JointAnalysis.AN11.Expected
