import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.C02_01
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

open Specs.D04.C03.HigherInterfaces.Model

namespace Specs.FourVolumeAnalysis.AN02

def higherDifferential_symmetric : Prop :=
  ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (U : Set E) (f : E → F) (x : E),
    TimesDifferentiableAt k U f x → ∀ (σ : Equiv.Perm (Fin k)) (v : Fin k → E),
    higherDifferential k f x (v ∘ σ) = higherDifferential k f x v

def affineLine_iteratedDeriv : Prop :=
  ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (U : Set E) (f : E → F), IsOpen U → ContDiffOn ℝ k f U →
    ∀ (x h : E) (t : ℝ) (j : ℕ), j ≤ k → x + t • h ∈ U →
    iteratedDeriv j (fun s : ℝ => f (x + s • h)) t =
      differentialDiagonal (higherDifferential j f (x + t • h)) h

end Specs.FourVolumeAnalysis.AN02
