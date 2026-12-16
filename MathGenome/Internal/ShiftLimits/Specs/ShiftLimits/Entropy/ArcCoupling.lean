import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Entropy.Arc

open MeasureTheory

namespace ShiftLimits.ArcCouplingSpec

open ArcSpec

/-- Mean expected angular distance of the two words under their joint law. -/
noncomputable def meanAngularDistance {m : ℕ}
    (P : ProbabilityMeasure ((Fin m → Circle) × (Fin m → Circle))) : ℝ :=
  (∑ i : Fin m, ∫ w, angularDistance (w.1 i) (w.2 i)
    ∂(P : Measure ((Fin m → Circle) × (Fin m → Circle)))) / m

/-- The integrated word entropies of two coupled words differ by at most the
binary correction cost from their mean angular distance. -/
def arcWordEntropyCouplingStatement : Prop :=
  ∀ (α : ℝ), IsArcLength α → ∀ {m : ℕ}
    (P : ProbabilityMeasure ((Fin m → Circle) × (Fin m → Circle))),
    meanAngularDistance P < 1 / 4 →
    |arcWordEntropy α (P.map Prod.fst) - arcWordEntropy α (P.map Prod.snd)| ≤
      m * EntropySpec.binaryEntropy (2 * meanAngularDistance P)

/-- In the law of `(X, Y, R)`, the common rotation `R` can depend on both
points. The bound uses the distance of the original pair. -/
def arcEntropySharedRotationCouplingStatement : Prop :=
  ∀ (α : ℝ), IsArcLength α → ∀ (P : ProbabilityMeasure (Circle × Circle × Circle)),
    let δ := ∫ w, angularDistance w.1 w.2.1 ∂(P : Measure (Circle × Circle × Circle))
    δ < 1 / 4 →
    |arcEntropy α (P.map (fun w => w.1 * w.2.2)) -
      arcEntropy α (P.map (fun w => w.2.1 * w.2.2))| ≤
      EntropySpec.binaryEntropy (2 * δ)

end ShiftLimits.ArcCouplingSpec
