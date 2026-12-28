import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.TangentCurve

open Filter Topology

namespace Specs.FourVolumeAnalysis.AN17

def equalityMultiplier : Prop :=
  ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {k : ℕ} {U : Set X} {J : X → ℝ} {G : X → EuclideanSpace ℝ (Fin k)} {u : X},
    IsOpen U → u ∈ U → ContDiffOn ℝ 1 J U → ContDiffOn ℝ 1 G U →
    G u = 0 → Function.Surjective (fderiv ℝ G u) →
    (∀ᶠ v in 𝓝 u, G v = 0 → J u ≤ J v) →
    ∃! μ : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ, fderiv ℝ J u = μ.comp (fderiv ℝ G u)

def strictMinOfKernelBound : Prop :=
  ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {k : ℕ} {U : Set X} {J : X → ℝ} {G : X → EuclideanSpace ℝ (Fin k)} {u : X}
    {μ : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ} {c : ℝ},
    IsOpen U → u ∈ U → ContDiffOn ℝ 2 J U → ContDiffOn ℝ 2 G U →
    G u = 0 → Function.Surjective (fderiv ℝ G u) →
    fderiv ℝ J u = μ.comp (fderiv ℝ G u) →
    0 < c →
    (∀ h : X, fderiv ℝ G u h = 0 →
      c * ‖h‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (fun x => J x - μ (G x))) u h h) →
    ∀ᶠ v in 𝓝 u, G v = 0 → v ≠ u → J u < J v

end Specs.FourVolumeAnalysis.AN17
