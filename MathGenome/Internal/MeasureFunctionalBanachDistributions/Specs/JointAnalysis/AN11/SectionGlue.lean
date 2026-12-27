import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.FrameChange

noncomputable section
open TopologicalSpace
open scoped Distributions
namespace JointAnalysis.AN11.SectionGlueSpec
open ManifoldTestsSpec FrameChangeSpec
universe u

/-- The test bundle D may in particular be dualDensity B. Local data are
indexed by an arbitrary covering family of open subsets of framed charts.
Equality of the two zero extensions expresses agreement on overlaps. -/
def BundleGlue : Prop :=
  ∀ {A : Atlas} {R : Type} [Fintype R] [DecidableEq R] (D : Transitions A R),
    IsBundle D → ∀ {ι : Type} (j : ι → A.I) (U : ι → Opens A.X),
    (∀ a, (U a : Set A.X) ⊆ (A.chart (j a)).target) →
    (∀ p, ∃ a, p ∈ (A.chart (j a)).source ∧ A.chart (j a) p ∈ U a) →
    ∀ (E : Type u) [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
      [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
      [LocallyConvexSpace ℝ E]
      (T : ∀ a, Local (U a) R →L[ℂ] E),
    let represents := fun a (ψ : Local (U a) R) (f : tests D) =>
      ∀ p, (p ∈ (A.chart (j a)).source → f.val (j a) p = ψ (A.chart (j a) p)) ∧
        (p ∉ (A.chart (j a)).source → ∀ i, f.val i p = 0)
    (∀ a b ψ φ f, represents a ψ f → represents b φ f → T a ψ = T b φ) →
      ∃! S : tests D →L[ℂ] E, ∀ a ψ f, represents a ψ f → S f = T a ψ

def OpenGlue : Prop :=
  ∀ {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℂ V] {ι : Type} (Ω : Opens X) (U : ι → Opens X),
    (∀ a, U a ≤ Ω) → (∀ x ∈ Ω, ∃ a, x ∈ U a) →
    ∀ (E : Type u) [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
      [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
      [LocallyConvexSpace ℝ E] (T : ∀ a, 𝓓(U a, V) →L[ℂ] E),
    (∀ a b (ψ : 𝓓(U a, V)) (φ : 𝓓(U b, V)), (ψ : X → V) = φ → T a ψ = T b φ) →
      ∃! S : 𝓓(Ω, V) →L[ℂ] E,
        ∀ a (ψ : 𝓓(U a, V)) (f : 𝓓(Ω, V)), (f : X → V) = ψ → S f = T a ψ

end JointAnalysis.AN11.SectionGlueSpec
