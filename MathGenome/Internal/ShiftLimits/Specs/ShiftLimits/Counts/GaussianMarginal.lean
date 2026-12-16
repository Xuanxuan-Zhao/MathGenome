import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Counts.Marks

open Filter Matrix MeasureTheory
open scoped RealInnerProductSpace Topology

namespace ShiftLimits.GaussianMarginalSpec

/-- The law of the mark at the uniformly sampled positive integer. -/
noncomputable def marginalLaw {d : ℕ} (N : ℕ+) (b : ℕ → MarksSpec.MarkVector d) :
    ProbabilityMeasure (MarksSpec.MarkVector d) :=
  (ProcessSpec.uniformPrefix N).map (MarksSpec.centeredMarkSum N b)

/-- Convergence of the scalar characteristic function in every projection. -/
def characteristicStatement : Prop :=
  ∀ {N : ℕ → ℕ+} {d : ℕ} (data : MarksSpec.MarkData N d)
    (v : MarksSpec.MarkVector d) (t : ℝ),
    Tendsto
      (fun j => ∫ n, Complex.exp ((↑(t * ⟪v, MarksSpec.centeredMarkSum (N j) (data.marks j) n⟫) : ℂ) *
        Complex.I) ∂(ProcessSpec.uniformPrefix (N j) : Measure ℕ))
      atTop (𝓝 (Complex.exp (-(↑(t ^ 2 * (v ⬝ᵥ data.covariance *ᵥ v)) : ℂ) / 2)))

/-- Weak convergence of the full mark vector, including singular covariance. -/
def convergenceStatement : Prop :=
  ∀ {N : ℕ → ℕ+} {d : ℕ} (data : MarksSpec.MarkData N d),
    ProcessSpec.WeakConverges atTop (fun j => marginalLaw (N j) (data.marks j))
      (MarksSpec.markGaussian data.covariance)

end ShiftLimits.GaussianMarginalSpec
