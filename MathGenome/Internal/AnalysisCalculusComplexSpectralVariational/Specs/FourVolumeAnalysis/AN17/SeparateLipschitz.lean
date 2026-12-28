import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.D01_QC_DEF

namespace FourVolumeAnalysis.AN17

def coordinateBox {m n : ℕ} (C : Gradient m n) (R : ℝ) : Set (Gradient m n) :=
  {A | ∀ i, |A i - C i| ≤ R}

namespace SeparateLipschitzSpecs

/-- M is any upper bound for the oscillation, including the oscillation itself. -/
def halfBox : Prop :=
  ∀ {m n : ℕ} [NeZero m] [NeZero n] {f : Gradient m n → ℝ},
    QCSpecs.rankOneConvexValue f →
    ∀ {C : Gradient m n} {R M : ℝ}, 0 < R →
    (∀ X ∈ coordinateBox C R, ∀ Y ∈ coordinateBox C R, f X - f Y ≤ M) →
    ∀ A ∈ coordinateBox C (R / 2), ∀ B ∈ coordinateBox C (R / 2),
      |f A - f B| ≤ (2 / R * M) * ∑ i, |A i - B i|

def localEstimate : Prop :=
  ∀ {m n : ℕ} [NeZero m] [NeZero n] {f : Gradient m n → ℝ},
    QCSpecs.rankOneConvexValue f →
    (∀ (C : Gradient m n) (R : ℝ), 0 < R →
      ∃ K : ℝ, ∀ A ∈ coordinateBox C R, |f A| ≤ K) →
    LocallyLipschitz f

end SeparateLipschitzSpecs
end FourVolumeAnalysis.AN17
