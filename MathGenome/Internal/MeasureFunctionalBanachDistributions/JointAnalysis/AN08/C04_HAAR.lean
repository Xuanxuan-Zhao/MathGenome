import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C03_BASIS
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C04_HAAR
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.SchauderHaar

open ExpandedFA.P1 MeasureTheory
open scoped ENNReal unitInterval
universe u

namespace JointAnalysis.AN08.Bases

/-- Uniqueness identifies every ordered expansion with the chosen coordinates.
The finite-subset limit agrees with the ordered limit. -/
private theorem unconditional_iff {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {e : ℕ → E} (h : IsSchauderBasis (𝕜 := 𝕜) e) :
    IsUnconditionalBasis (𝕜 := 𝕜) e ↔
      C15Unconditional.Spec.IsUnconditionalSchauderBasisValue 𝕜 E e := by
  have ho (x : E) : C01Banach.Spec.HasSequentialSumValue E
      (fun n => coordinates h x n • e n) x :=
    (C01Banach.hasSequentialSum_iff E _ x).mpr (C15Basis.rawCoordinates_tendsto h x)
  rw [C15Unconditional.isUnconditionalSchauderBasis_iff 𝕜 E e]
  constructor
  · rintro ⟨_, hu⟩
    have heq (x : E) (a : ℕ → 𝕜)
        (ha : C01Banach.Spec.HasSequentialSumValue E (fun n => a n • e n) x) :
        a = coordinates h x :=
      C15Basis.rawCoordinates_unique h x a ((C01Banach.hasSequentialSum_iff E _ x).mp ha)
    refine ⟨⟨h.1, fun x => ⟨coordinates h x, ho x, heq x⟩⟩, ?_⟩
    intro x a ha
    rw [heq x a ha]
    exact hu x
  · exact fun hu => ⟨h, fun x => hu.2 x (coordinates h x) (ho x)⟩

theorem dyadicBases :
  ∀ (𝕜 : Type u) [RCLike 𝕜],
    (IsSchauderBasis (𝕜 := 𝕜) (SchauderHatBasis.Spec.basis 𝕜) ∧
      ¬ IsUnconditionalBasis (𝕜 := 𝕜) (SchauderHatBasis.Spec.basis 𝕜)) ∧
    (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ →
      ∃ h : IsSchauderBasis (𝕜 := 𝕜) (HaarBasis.Spec.haarLp 𝕜 p),
        ∀ (N : ℕ) (f : Lp 𝕜 p (volume : Measure I)), ‖initialSum h N f‖ ≤ ‖f‖) ∧
    (¬ IsUnconditionalBasis (𝕜 := 𝕜) (HaarBasis.Spec.haarLp 𝕜 1)) ∧
    (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 1 < p → p ≠ ∞ →
      IsUnconditionalBasis (𝕜 := 𝕜) (HaarBasis.Spec.haarLp 𝕜 p)) := by
  intro 𝕜 _
  obtain ⟨hat, haar, hc, h₁, hi⟩ := SchauderHaar.function_space_bases 𝕜
  refine ⟨⟨hat, fun hu => hc ((unconditional_iff hat).mp hu)⟩, ?_,
    fun hu => h₁ ((unconditional_iff (haar 1 (by simp))).mp hu), ?_⟩
  · intro p _ hp
    have h := haar p hp
    refine ⟨h, ?_⟩
    intro N f
    have heq := C15Basis.rawCoordinates_unique h f (HaarBasis.Spec.haarCoefficient f)
      (HaarBasis.haar_convergence 𝕜 p hp f)
    change ‖C15Basis.orderedPartialSum _ (C15Basis.rawCoordinates h f) N‖ ≤ ‖f‖
    rw [← heq]
    exact HaarBasis.haar_contractions 𝕜 p hp N f
  · intro p _ hlt hp
    exact (unconditional_iff (haar p hp)).mpr (hi p hlt hp)

end JointAnalysis.AN08.Bases
