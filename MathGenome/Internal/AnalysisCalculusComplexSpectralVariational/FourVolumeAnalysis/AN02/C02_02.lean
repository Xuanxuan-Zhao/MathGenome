import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.C02_01
import MathGenome.Internal.MultivariableAnalysis.D04.C03.Symmetry
import MathGenome.Internal.MultivariableAnalysis.D04.C03.LineRestrictions

open Specs.D04.C03.HigherInterfaces.Model

namespace FourVolumeAnalysis.AN02

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem higherDifferential_symmetric (k : ℕ) (U : Set E) (f : E → F) (x : E)
    (hf : TimesDifferentiableAt k U f x) (σ : Equiv.Perm (Fin k)) (v : Fin k → E) :
    higherDifferential k f x (v ∘ σ) = higherDifferential k f x v :=
  D04.higherDifferential_symmetric k U f x hf σ v

theorem affineLine_iteratedDeriv (k : ℕ) (U : Set E) (f : E → F)
    (hU : IsOpen U) (hf : ContDiffOn ℝ k f U) (x h : E) (t : ℝ) (j : ℕ)
    (hj : j ≤ k) (ht : x + t • h ∈ U) :
    iteratedDeriv j (fun s : ℝ => f (x + s • h)) t =
      differentialDiagonal (higherDifferential j f (x + t • h)) h := by
  have hjf : ContDiffOn ℝ j f U := hf.of_le (by exact_mod_cast hj)
  exact D04.lineRestriction_iteratedDeriv j U f x h t
    (finite_pointwise j U f hU hjf _ ht)

end FourVolumeAnalysis.AN02
