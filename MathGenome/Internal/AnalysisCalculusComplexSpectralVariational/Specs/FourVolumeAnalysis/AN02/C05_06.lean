import MathGenome.Internal.MultivariableAnalysis.Specs.D04.C12.IntegrationByPartsAndGreenIdentities

open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C02.DerivativeBridge.Model
open Specs.D04.C06.JordanRegions.Model
open Specs.D04.C11.EuclideanVectorOperators.Model
open Specs.D04.C12.ClassicalRegularDomains.Model
open Specs.D04.C12.IntegrationByPartsAndGreenIdentities

namespace Specs.FourVolumeAnalysis.AN02.Green

def coordinates : Prop :=
  ∀ {n : ℕ} {U : Set (E n)} {u : E n → ℝ}, IsOpen U → ContDiffOn ℝ 2 u U →
    ∀ x ∈ U, (∀ i, scalarGradient u x i = scalarPartialDerivative u x i) ∧
      laplacian u x = ∑ i, scalarPartialDerivative (fun y => scalarPartialDerivative u y i) x i

-- These include existence of both the Jordan and boundary density integrals.
def first : Prop := first_greenType

def second : Prop := second_greenType

def compactEnergy : Prop :=
  ∀ {d : ℕ} {D : Set (E (d+1))}, IsClassicalRegularDomain D →
    ∀ u : E (d+1) → ℝ, ContDiffOn ℝ 2 u D → HasCompactSupport (fun x : D => u x) →
    let z := zeroExtension (fun x : D => u x)
    ContDiff ℝ 2 z ∧
    (∀ x ∈ D, z x = u x ∧ scalarGradient z x = scalarGradient u x ∧
      laplacian z x = laplacian u x) ∧
    RegionIntegrable (fun x : D => u x * laplacian u x) ∧
    RegionIntegrable (fun x : D => ‖scalarGradient u x‖ ^ 2) ∧
    regionIntegral (fun x : D => u x * laplacian u x) =
      -regionIntegral (fun x : D => ‖scalarGradient u x‖ ^ 2)

end Specs.FourVolumeAnalysis.AN02.Green
