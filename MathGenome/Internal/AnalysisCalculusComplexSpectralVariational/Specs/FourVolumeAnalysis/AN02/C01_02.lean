import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.C01_01

open Filter Topology

namespace Specs.FourVolumeAnalysis.AN02

def frechet_unique : Prop :=
  ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} {f : E → F} {x : E} {A : E →L[ℝ] F}
    (_hU : IsOpen U) (_hx : x ∈ U) (_hA : HasFDerivAt f A x)
    {B : E →L[ℝ] F} (_hB : HasFDerivAt f B x),
    A = B

def frechet_continuousAt : Prop :=
  ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} {f : E → F} {x : E} {A : E →L[ℝ] F}
    (_hU : IsOpen U) (_hx : x ∈ U) (_hA : HasFDerivAt f A x),
    ContinuousAt f x

def frechet_increment_bound : Prop :=
  ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} {f : E → F} {x : E} {A : E →L[ℝ] F}
    (_hU : IsOpen U) (_hx : x ∈ U) (_hA : HasFDerivAt f A x),
    ∀ᶠ h in 𝓝 (0 : E), ‖f (x + h) - f x‖ ≤ (‖A‖ + 1) * ‖h‖

def frechet_directional : Prop :=
  ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} {f : E → F} {x : E} {A : E →L[ℝ] F}
    (_hU : IsOpen U) (_hx : x ∈ U) (_hA : HasFDerivAt f A x) (v : E),
    D04.HasDirectionalDerivative f x v (A v)

def frechet_coordinate : Prop :=
  ∀ {n : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set (D04.E n)} {f : D04.E n → F} {x : D04.E n} {A : D04.E n →L[ℝ] F}
    (_hU : IsOpen U) (_hx : x ∈ U) (_hA : HasFDerivAt f A x) (j : Fin n),
    D04.HasDirectionalDerivative f x (D04.standardBasis n j) (A (D04.standardBasis n j))

end Specs.FourVolumeAnalysis.AN02
