import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C05_04
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.PositivePowers

noncomputable section
open ExpandedFA.Unbounded ExpandedFA.SpectralMeasure
open ExpandedFA.Unbounded.MeasurableSpectralCalculus FourVolumeAnalysis.AN09
namespace IndexGeometry.AN10.Antilinear
open PositivePowers
universe u

structure PartialAnti (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  domain : Submodule ℂ H
  act : domain →ₗ⋆[ℂ] H

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def PartialAnti.graph (S : PartialAnti H) : Set (H × H) :=
  Set.range fun x : S.domain => ((x : H), S.act x)

def PartialAnti.adj (S : PartialAnti H) (y z : H) : Prop :=
  ∀ x : S.domain, inner ℂ y (S.act x) = inner ℂ (x : H) z

def Factors (S : PartialAnti H) (B : Operator ℂ H H) (J : H ≃ₗᵢ⋆[ℂ] H) : Prop :=
  ∀ x y, (x,y) ∈ B.graph ↔ (x,J y) ∈ S.graph

namespace Spec

def criterion : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : PartialAnti H), Dense (S.domain : Set H) →
    ((∀ y : H, (0,y) ∈ closure S.graph → y = 0) ↔ Dense {y | ∃ z, S.adj y z})

def polar : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : PartialAnti H), Dense (S.domain : Set H) → IsClosed S.graph →
    Function.Injective S.act → DenseRange S.act →
    ∃ (D : Operator ℂ H H) (E : ProjectionValuedMeasure ℝ H) (C : BoundedRealization E)
      (J : H ≃ₗᵢ⋆[ℂ] H) (R : H →L[ℂ] H),
      let B := power C (1/2)
      let I := power C (-(1/2))
      (∀ x z, (x,z) ∈ D.graph ↔ ∃ y, (x,y) ∈ S.graph ∧ S.adj y z) ∧
      SymmetricSpec.selfAdjoint D ∧ (∀ x : D.domain, 0 ≤ (inner ℂ (x : H) (D x)).re) ∧
      Function.Injective D ∧ measurableIntegral C Complex.ofReal = D ∧ E (Set.Iic 0) = 0 ∧
      R.IsPositive ∧ (∀ x y, (x,y) ∈ D.graph ↔ R (x+y) = x) ∧
      SymmetricSpec.selfAdjoint B ∧ (∀ x : B.domain, 0 ≤ (inner ℂ (x : H) (B x)).re) ∧
      OperatorDomainsSpec.productValue B B = D ∧
      B.domain = S.domain ∧ Set.range (CFC.sqrt R : H →L[ℂ] H) = (S.domain : Set H) ∧
      (∀ x : S.domain, ∀ y : B.domain, (x : H) = y → ‖S.act x‖ = ‖B y‖) ∧
      Factors S B J ∧ (∀ K, Factors S B K → K = J) ∧
      (∀ x y, (x,y) ∈ I.graph ↔ (y,x) ∈ B.graph) ∧
      (∀ x y, (y,x) ∈ S.graph ↔ (J.symm x,y) ∈ I.graph) ∧
      (∀ x y, S.adj x y ↔ (J.symm x,y) ∈ B.graph) ∧
      ((∀ x y, (x,y) ∈ S.graph ↔ (y,x) ∈ S.graph) →
        Function.Involutive J ∧ (∀ x y, (x,y) ∈ D.graph ↔ (J y,J x) ∈ D.graph) ∧
        (∀ x y, S.adj x y ↔ (x,J.symm y) ∈ I.graph))

end Spec
end IndexGeometry.AN10.Antilinear
