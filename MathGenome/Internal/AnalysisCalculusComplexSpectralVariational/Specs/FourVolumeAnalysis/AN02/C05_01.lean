import MathGenome.Internal.MultivariableAnalysis.Specs.D04.C09.GradientIntegral
import MathGenome.Internal.MultivariableAnalysis.Specs.D04.C09.Reparametrization

open Set
open scoped ENNReal
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C02.DerivativeInterfaces.Model Specs.D04.C02.DerivativeBridge.Model
open Specs.D04.C09.PathsLength.Model Specs.D04.C09.LineIntegrals.Model
open Specs.D04.C09.Reparametrization.Model
open Specs.SingleVariableAnalysis.Ch08.Integral

namespace Specs.FourVolumeAnalysis.AN02

def pathLength : Prop :=
  ∀ {n a b} {γ : IntervalPath n a b} (v : PiecewiseC1Data γ),
    ∃ h : ∀ i, realIntegrableValue (fun t => ‖v.velocity i t‖)
      (v.partition.point i.castSucc) (v.partition.point i.succ),
      length γ a b = ENNReal.ofReal (piecewiseSpeedIntegral v h) ∧ length γ a b < ∞

def scalarIntegral : Prop :=
  ∀ {n a b} {γ : IntervalPath n a b} (v : PiecewiseC1Data γ)
    (f : E n → ℝ), ContinuousOn f (trace γ) →
    ∃ hv : ScalarIntegrable v f, ∀ w : PiecewiseC1Data γ,
      ∃ hw : ScalarIntegrable w f, scalarLineIntegral v f hv = scalarLineIntegral w f hw

def fieldWork : Prop :=
  ∀ {n a b} {γ : IntervalPath n a b} (v : PiecewiseC1Data γ)
    (F : E n → E n), ContinuousOn F (trace γ) →
    ∃ hv : WorkIntegrable v F, ∀ w : PiecewiseC1Data γ,
      ∃ hw : WorkIntegrable w F, workLineIntegral v F hv = workLineIntegral w F hw

def changeParameter : Prop :=
  ∀ {n a b c d} {γ : IntervalPath n a b} (v : PiecewiseC1Data γ)
    (h : ParameterChange a b c d) (f : E n → ℝ) (F : E n → E n),
    ContinuousOn f (trace γ) → ContinuousOn F (trace γ) →
    length (reparametrize γ h) c d = length γ a b ∧
    (StrictMonoOn h (Icc c d) ∨ StrictAntiOn h (Icc c d)) ∧
    ∃ w : PiecewiseC1Data (reparametrize γ h),
      ∃ sf : ScalarIntegrable v f, ∃ tf : ScalarIntegrable w f,
      ∃ sF : WorkIntegrable v F, ∃ tF : WorkIntegrable w F,
      scalarLineIntegral w f tf = scalarLineIntegral v f sf ∧
      (StrictMonoOn h (Icc c d) → workLineIntegral w F tF = workLineIntegral v F sF) ∧
      (StrictAntiOn h (Icc c d) → workLineIntegral w F tF = -workLineIntegral v F sF)

def workOfGradient : Prop :=
  ∀ {n a b} {γ : IntervalPath n a b} (v : PiecewiseC1Data γ)
    (U : Set (E n)) (u : E n → ℝ) (F : E n → E n),
    IsOpen U → CrOn 1 U u → trace γ ⊆ U → EqOn F (scalarGradient u) (trace γ) →
    ∃ hw : WorkIntegrable v F, workLineIntegral v F hw = u (γ b) - u (γ a)

end Specs.FourVolumeAnalysis.AN02
