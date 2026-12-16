import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Counts.MarkPhase

open Filter
open scoped BigOperators Topology

namespace ShiftLimits.SeparateSitesSpec

/-- The joint Fourier test at distinct signed sites factors asymptotically
into the corresponding unshifted one-site tests. The boundary values can
vary arbitrarily with the cutoff. -/
def separateSites : Prop :=
  ∀ {N : ℕ → ℕ+} {r d k : ℕ}
    (C : MarksSpec.CountData N r) (M : MarksSpec.MarkData N d)
    (h : Fin k → ℤ) (θ : Fin k → Fin r → ℝ) (t : Fin k → MarksSpec.MarkVector d)
    (outside : ℕ → ℤ → MarksSpec.PrimeCountVector r × MarksSpec.MarkVector d),
    Function.Injective h →
    Tendsto (fun j ↦
      let X := MarksSpec.shiftedCountMarks (N j) (C.bins j) (M.marks j) (outside j)
      Phase.mean (N j) (fun n ↦ ∏ i, (MarkPhaseSpec.fourierValue (θ i) (t i) (X n (h i)) : ℂ)) -
        ∏ i, Phase.mean (N j) (fun n ↦ (MarkPhaseSpec.fourierValue (θ i) (t i) (X n 0) : ℂ)))
      atTop (𝓝 0)

end ShiftLimits.SeparateSitesSpec
