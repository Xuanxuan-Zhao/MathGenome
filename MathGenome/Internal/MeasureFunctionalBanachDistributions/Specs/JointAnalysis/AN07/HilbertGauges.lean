import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.Links
import Mathlib.Analysis.InnerProductSpace.Completion

noncomputable section
namespace JointAnalysis.AN07.HilbertGauges.Spec
open JointAnalysis.AN07.NullQuotient UniformSpace ExpandedFA.P1.C01Norm

def HilbertianType :=
  ∀ {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E],
    Seminorm 𝕜 E → Prop

def HilbertianValue : HilbertianType := fun {𝕜 E} _ _ _ _ p =>
  Continuous p ∧ ∃ b : PreInnerProductSpace.Core 𝕜 E,
    ∀ x, p x ^ 2 = RCLike.re (b.inner x x)

def Root : Prop :=
  ∀ {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (b : PreInnerProductSpace.Core 𝕜 E),
    ∃ p : Seminorm 𝕜 E, (∀ x, p x = Real.sqrt (RCLike.re (b.inner x x))) ∧
      (∀ x y, ‖b.inner x y‖ ≤ p x * p y) ∧
      (∀ [TopologicalSpace E], Continuous p → HilbertianValue p)

def Scale : Prop :=
  ∀ {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    (p : Seminorm 𝕜 E), HilbertianValue p → ∀ c : ℝ, 0 < c →
      ∃ q : Seminorm 𝕜 E, HilbertianValue q ∧ ∀ x, q x = c * p x

def SumSquares : Prop :=
  ∀ {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    (p q : Seminorm 𝕜 E), HilbertianValue p → HilbertianValue q →
      ∃ r : Seminorm 𝕜 E, HilbertianValue r ∧ p ≤ r ∧ q ≤ r ∧
        ∀ x, r x = Real.sqrt (p x ^ 2 + q x ^ 2)

def Descent : Prop :=
  ∀ {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (p : Seminorm 𝕜 E) (b : PreInnerProductSpace.Core 𝕜 E),
    (∀ x, p x ^ 2 = RCLike.re (b.inner x x)) →
    ∀ H : NullQuotient.Spec.Realization p,
    letI := normedGroup H.choose H.choose_spec.choose
    letI n : NormedSpace 𝕜 (V p) :=
      { norm_smul_le := fun a z => (map_smul_eq_mul H.choose a z).le }
    ∃ d : InnerProductSpace 𝕜 (V p), d.toNormedSpace = n ∧
      (∀ x y, d.inner (proj p x) (proj p y) = b.inner x y) ∧
      ∃ t : InnerProductSpace 𝕜 (Completion (V p)),
        t.toNormedSpace = (inferInstance : NormedSpace 𝕜 (Completion (V p))) ∧
        ∀ z w : V p, t.inner z w = d.inner z w

end JointAnalysis.AN07.HilbertGauges.Spec
