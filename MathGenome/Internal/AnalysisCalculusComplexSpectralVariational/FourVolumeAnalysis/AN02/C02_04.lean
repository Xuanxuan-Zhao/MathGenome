import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.C02_04
import MathGenome.Internal.MultivariableAnalysis.D04.C03.TaylorPeano

open Topology
open Specs.D04.C03.HigherInterfaces.Model

namespace FourVolumeAnalysis.AN02

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem pointwise_taylor_peano (k : ℕ) (hk : 1 ≤ k) (U : Set E) (f : E → F) (x : E)
    (hf : TimesDifferentiableAt k U f x) :
    (fun h => f (x + h) - taylorPolynomial k f x h) =o[𝓝 (0 : E)] (fun h => ‖h‖ ^ k) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  exact D04.taylorPeano_succ j U f x hf

theorem pointwise_taylor_peano_zero (f : E → F) (x : E) (hf : ContinuousAt f x) :
    (fun h => f (x + h) - taylorPolynomial 0 f x h) =o[𝓝 (0 : E)] (fun _ => (1 : ℝ)) := by
  have h := D04.taylorPeano_zero f x hf
  simp only [pow_zero] at h
  exact h

end FourVolumeAnalysis.AN02
