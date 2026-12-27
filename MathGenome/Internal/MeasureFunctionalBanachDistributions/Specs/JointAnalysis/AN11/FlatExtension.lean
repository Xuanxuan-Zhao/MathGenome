import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.GraphDensity

noncomputable section
open TopologicalSpace MeasureTheory P102.U4 P102.Trace
open scoped ENNReal
namespace JointAnalysis.AN11

/-- Normal dilation, with negative parameter for reflection. -/
def flatScale {n : ℕ} (a : ℝ) (x : Space (n+1)) : Space (n+1) :=
  WithLp.toLp 2 (fun i => if i = Fin.last n then a * x i else x i)

def flatNode {m : ℕ} (j : Fin m) : ℝ := -((j.val : ℝ) + 1)

def FlatMoments {m : ℕ} (c : Fin m → ℝ) : Prop :=
  ∀ k : ℕ, k < m → ∑ j, c j * flatNode j ^ k = 1

/-- The same coefficients work in every dimension and for all exponents.
The index of order zero gives the formula for the underlying function. -/
def Expected.flatExtension : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ c : Fin m → ℝ, FlatMoments c ∧
    ∀ (n : ℕ) (𝕜 : Type) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)],
      ∃ E : Sobolev 𝕜 (halfSpace n) m p →L[𝕜] Sobolev 𝕜 (⊤ : Opens (Space (n+1))) m p,
        ∀ (u : Sobolev 𝕜 (halfSpace n) m p) (α : SobolevIndex (n+1) m),
          ∀ᵐ x ∂volume,
            (0 < x (Fin.last n) → sobolevDerivative (E u) α x = sobolevDerivative u α x) ∧
            (x (Fin.last n) < 0 → sobolevDerivative (E u) α x =
              ∑ j, (c j * flatNode j ^ α.val.count (Fin.last n)) •
                sobolevDerivative u α (flatScale (flatNode j) x))

end JointAnalysis.AN11
