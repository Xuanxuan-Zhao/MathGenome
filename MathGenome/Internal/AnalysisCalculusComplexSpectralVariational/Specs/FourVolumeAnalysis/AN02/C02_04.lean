import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.C02_01

open Topology
open Specs.D04.C03.HigherInterfaces.Model

namespace Specs.FourVolumeAnalysis.AN02

def pointwise_taylor_peano : Prop :=
  ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (_ : 1 ≤ k) (U : Set E) (f : E → F) (x : E),
    TimesDifferentiableAt k U f x →
    (fun h => f (x + h) - taylorPolynomial k f x h) =o[𝓝 (0 : E)] (fun h => ‖h‖ ^ k)

def pointwise_taylor_peano_zero : Prop :=
  ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x : E),
    ContinuousAt f x →
    (fun h => f (x + h) - taylorPolynomial 0 f x h) =o[𝓝 (0 : E)] (fun _ => (1 : ℝ))

end Specs.FourVolumeAnalysis.AN02
