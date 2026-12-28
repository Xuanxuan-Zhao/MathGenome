import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.D04_04

/-! AN17-D04-04. Expose the shared definitions with explicit Euclidean signatures. -/
noncomputable section
namespace FourVolumeAnalysis.AN17.D04_04

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

abbrev regularSubdiff (U : Set E) (hU : IsOpen U) (f : E → EReal) (x : E) : Set E :=
  AN17.regularSubdiff U hU f x

abbrev limitingSubdiff (U : Set E) (hU : IsOpen U) (f : E → EReal) (x : E) : Set E :=
  AN17.limitingSubdiff U hU f x

abbrev clarkeDerivative (U : Set E) (hU : IsOpen U) (f : E → ℝ)
    (hf : LocallyLipschitzOn U f) (x : E) (hx : x ∈ U) (d : E) : ℝ :=
  AN17.clarkeDerivative U hU f hf x hx d

abbrev clarkeSubdiff (U : Set E) (hU : IsOpen U) (f : E → ℝ)
    (hf : LocallyLipschitzOn U f) (x : E) (hx : x ∈ U) : Set E :=
  AN17.clarkeSubdiff U hU f hf x hx

end FourVolumeAnalysis.AN17.D04_04
