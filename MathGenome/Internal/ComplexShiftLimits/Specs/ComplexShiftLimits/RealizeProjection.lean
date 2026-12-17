import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.SimultaneousStage

open Filter
open scoped Topology

namespace ComplexShiftLimits.RealizeProjectionSpec

open ShiftSpec ResidueSpec NoiseSpec JointModelSpec SimultaneousStageSpec

/-- Realization of the projected word, retaining the common starting residue
and position, along a subsequence of the given sequence of joint centres. -/
def realizeProjectionStatement : Prop :=
  ∀ {s b l : ℕ} (a : JointModelData s b l) (N : ℕ → Positive),
    (∀ i, AdmissiblePhase (a.w i)) →
    independentLeading a.degree a.β →
    a.ρ ∈ torusNoise l →
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    Tendsto (fun j => jointFixedCentre a (N j)) atTop (𝓝 a.η) →
    ∃ (g : Fin l → Phase) (φ : ℕ → ℕ), StrictMono φ ∧
      IsMarkedShiftLimitAlong (fun _ => phaseRow (fixedPhase a) g)
        (N ∘ φ) (jointProjectedMarkedLaw a)

end ComplexShiftLimits.RealizeProjectionSpec
