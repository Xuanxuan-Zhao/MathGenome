import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.D01_04
import Mathlib.Analysis.LocallyConvex.SeparatingDual

open MeasureTheory
universe u v
noncomputable section
namespace JointAnalysis.AN03.D01_04

open Specs.JointAnalysis.AN03.D01_04

def Represents : RepresentsType.{u,v} := @RepresentsValue.{u,v}
def ScalarlyIntegrable : integrabilityType.{u,v} := @ScalarlyIntegrableValue.{u,v}
def PettisIntegrable : integrabilityType.{u,v} := @PettisIntegrableValue.{u,v}
def pettisIntegral : pettisIntegralType.{u,v} := @pettisIntegralValue.{u,v}

variable {X : Type u} [MeasurableSpace X] {E : Type v} [NormedAddCommGroup E]
  (𝕜 : Type) [RCLike 𝕜] [NormedSpace 𝕜 E]

theorem represents_unique (μ : Measure X) (f : X → E) (A : Set X) {y z : E}
    (hy : Represents 𝕜 μ f A y) (hz : Represents 𝕜 μ f A z) : y = z :=
  (SeparatingDual.eq_iff_forall_dual_eq (R := 𝕜)).2 fun ℓ =>
    (hy ℓ).trans (hz ℓ).symm

variable [CompleteSpace E] [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem pettisIntegral_spec (μ : Measure X) [μ.IsComplete] (f : X → E)
    (hf : PettisIntegrable 𝕜 μ f) (A : Set X) (hA : MeasurableSet A) :
    Represents 𝕜 μ f A (pettisIntegral 𝕜 μ f hf A hA) :=
  Classical.choose_spec (hf.2 A hA)

end JointAnalysis.AN03.D01_04
