import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.FlatTrace
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C06_01
import MathGenome.Internal.FourierSobolev.P102.U4.SobolevSpace

/-! AN11-C05-06. The ambient dimension is n+1. The first-order trace
is an explicit parameter satisfying the ordinary slice characterization.
The frequency spaces use the chapter's complex distribution convention. -/
noncomputable section
open P102.U4 P102.Trace Specs.FourierAN06.Scales
open scoped ENNReal

namespace JointAnalysis.AN11.Expected

variable {n m : ℕ} {𝕜 : Type} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

def normalIndexValue (n : ℕ) (j : Fin m) : SobolevIndex (n+1) m :=
  ⟨Multiset.replicate j.val (Fin.last n), by
    rw [Multiset.card_replicate]
    exact j.isLt.le⟩

/-- The graph projection exists because one more differentiation stays
within the original tuple of weak derivatives. -/
theorem normalDerivative_mem (j : Fin m) (u : Sobolev 𝕜 (halfSpace n) m p) :
    ∃ v : HalfSobolev n 𝕜 p,
      sobolevUnderlying v = sobolevDerivative u (normalIndexValue n j) := by
  change sobolevDerivative u (normalIndexValue n j) ∈
    Set.range (@sobolevUnderlying (n+1) 𝕜 _ (halfSpace n) 1 p _)
  rw [sobolev_range]
  intro α hα
  have h : (α + (normalIndexValue n j).val).card ≤ m := by
    simp only [Multiset.card_add, normalIndexValue, Multiset.card_replicate]
    omega
  refine ⟨sobolevDerivative u ⟨_, h⟩, ?_⟩
  rw [← sobolev_derivative_distribution _ _ _ u (normalIndexValue n j),
    ← derivative_add]
  exact sobolev_derivative_distribution _ _ _ u ⟨_, h⟩

def normalDerivativeValue (j : Fin m) (u : Sobolev 𝕜 (halfSpace n) m p) :
    HalfSobolev n 𝕜 p :=
  (normalDerivative_mem j u).choose

def flatJetValue (_hp : p ≠ ∞)
    (T : HalfSobolev n 𝕜 p →L[𝕜] BoundaryLp n 𝕜 p) (_hT : IsFlatTrace T)
    (j : Fin m) (u : Sobolev 𝕜 (halfSpace n) m p) : BoundaryLp n 𝕜 p :=
  T (normalDerivativeValue j u)

def jetSmoothnessValue (p : ℝ≥0∞) (j : Fin m) : ℝ :=
  (m : ℝ) - j.val - 1 / p.toReal

/-- Keep the carrier and its norm together. Zero smoothness in the stated
range occurs precisely for p = 1 and j = m - 1. -/
def jetFactorValue (r : InhomogeneousResolution n) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (_hp : p ≠ ∞) (j : Fin m) : Σ X : Type, X → ℝ := by
  classical
  let s := jetSmoothnessValue p j
  exact if s = 0 then
    ⟨BoundaryLp n ℂ 1, fun g => ‖g‖⟩
  else
    ⟨↥(InhomogeneousBesov r s p p), fun g => (inhomogeneousBesovNorm r s p p g.val).toReal⟩

def JetDataValue (r : InhomogeneousResolution n) (m : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ∞) : Type :=
  (j : Fin m) → (jetFactorValue r p hp j).1

def jetDataNormValue (r : InhomogeneousResolution n) (m : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (g : JetDataValue r m p hp) : ℝ :=
  ∑ j : Fin m, (jetFactorValue r p hp j).2 (g j)

abbrev normalIndexType := type_of% (@normalIndexValue)
abbrev normalDerivativeType := type_of% (@normalDerivativeValue)
abbrev flatJetType := type_of% (@flatJetValue)
abbrev jetSmoothnessType := type_of% (@jetSmoothnessValue)
abbrev jetFactorType := type_of% (@jetFactorValue)
abbrev JetDataType := type_of% (@JetDataValue)
abbrev jetDataNormType := type_of% (@jetDataNormValue)

end JointAnalysis.AN11.Expected
