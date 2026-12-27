import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.CountableDensities
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.C03_05

namespace Specs.JointAnalysis.AN08.D02_02
open Specs.JointAnalysis.AN03.C03_12

def rnp_lp_one.{u,v,w} : Prop :=
  ∀ {I : Type w} {E : I → Type v} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℝ (E i)] [∀ i, CompleteSpace (E i)],
    (∀ i, RNPValue.{v,u} (E i)) → RNPValue.{max w v,u} (lp E 1)

def rnp_real.{u,w} : Prop :=
  ∀ (I : Type w), RNPValue.{w,u} (lp (fun _ : I => ℝ) 1)

def rnp_complex.{u,w} : Prop :=
  ∀ (I : Type w), RNPValue.{w,u} (lp (fun _ : I => ℂ) 1)

end Specs.JointAnalysis.AN08.D02_02
