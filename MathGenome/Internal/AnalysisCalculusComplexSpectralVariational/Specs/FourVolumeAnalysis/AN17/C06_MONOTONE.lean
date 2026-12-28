import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.C06_GAMMA_DEF
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.RelaxFormula

namespace Specs.FourVolumeAnalysis.AN17
universe u

def gammaConverges_monotone : Prop :=
  ∀ {X : Type u} [MetricSpace X] (F : ℕ → X → ENNReal),
    Monotone F → (∀ j, SeqLowerSemicontinuous (F j)) →
      GammaConverges F (fun x => ⨆ j, F j x)

def gammaConverges_antitone : Prop :=
  ∀ {X : Type u} [MetricSpace X] (F : ℕ → X → ENNReal),
    Antitone F → GammaConverges F (ballRelaxation (fun x => ⨅ j, F j x))

def gammaConverges_const : Prop :=
  ∀ {X : Type u} [MetricSpace X] (G : X → ENNReal),
    GammaConverges (fun _ => G) (ballRelaxation G)

end Specs.FourVolumeAnalysis.AN17
