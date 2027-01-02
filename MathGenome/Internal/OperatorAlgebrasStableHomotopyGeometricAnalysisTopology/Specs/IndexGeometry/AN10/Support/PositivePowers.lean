import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.UnboundedSpectral

noncomputable section
open Filter Topology ExpandedFA.Unbounded ExpandedFA.SpectralMeasure
open ExpandedFA.Unbounded.MeasurableSpectralCalculus
open ExpandedFA.Semigroups.Stone FourVolumeAnalysis.AN09
namespace IndexGeometry.AN10.PositivePowers
universe u v
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {E : ProjectionValuedMeasure ℝ H} (C : BoundedRealization E)

def logSymbol (r : ℝ) : ℂ := Real.log r
def symbol (z : ℂ) (r : ℝ) : ℂ := Complex.exp (z * logSymbol r)
def logarithm := measurableIntegral C logSymbol
def power (z : ℂ) := measurableIntegral C (symbol z)
def band (n : ℕ) : Set ℝ := Set.Icc (n : ℝ)⁻¹ n

def Approximation (E : ProjectionValuedMeasure ℝ H) (A : Operator ℂ H H) : Prop :=
  (∀ n : ℕ, 0 < n → ∃ T : H →L[ℂ] H, ∀ x, (E (band n) x, T x) ∈ A.graph) ∧
  ∀ x : A.domain,
    (∀ n, (E (band n) x, E (band n) (A x)) ∈ A.graph) ∧
    Tendsto (fun n => (E (band n) x, E (band n) (A x))) atTop (𝓝 ((x : H), A x))

namespace Spec

def calculus : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (D : Operator ℂ H H), SymmetricSpec.selfAdjoint D →
    (∀ x : D.domain, 0 ≤ (inner ℂ (x : H) (D x)).re) → Function.Injective D →
    ∃ (E : ProjectionValuedMeasure ℝ H) (C : BoundedRealization E),
      measurableIntegral C Complex.ofReal = D ∧
      E (Set.Iic 0) = 0 ∧
      (∀ f, Measurable f → measurableIntegral C f = PVMSpec.pvmIntegralValue E f) ∧
      MeasurableSpectralCalculus.Spec.MeasurableCalculus C ∧
      SymmetricSpec.selfAdjoint (logarithm C) ∧
      power C 1 = D ∧
      (∀ z, Measurable (symbol z) ∧ (power C z).adjoint = power C (star z)) ∧
      (∀ z w, (OperatorDomainsSpec.productValue (power C z) (power C w)).domain =
          (power C w).domain ⊓ (power C (z+w)).domain ∧
        OperatorDomainsSpec.productValue (power C z) (power C w) ≤ power C (z+w)) ∧
      (∃ U : UnitaryGroup H, DerivativeGraph U (logarithm C) ∧
        ∀ t : ℝ, power C (Complex.I * t) =
          (U.operators t).toLinearEquiv.toLinearMap.toPMap ⊤) ∧
      (∀ x, Tendsto (fun n => E (band n) x) atTop (𝓝 x)) ∧
      Approximation E (logarithm C) ∧ ∀ z, Approximation E (power C z)

def covariance : Prop :=
  ∀ {H : Type u} {K : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (E : ProjectionValuedMeasure ℝ H) (F : ProjectionValuedMeasure ℝ K)
    (J : H ≃ₗᵢ⋆[ℂ] K),
    (∀ x y, (x,y) ∈ (PVMSpec.pvmIntegralValue E Complex.ofReal).graph ↔
      (J x,J y) ∈ (PVMSpec.pvmIntegralValue F Complex.ofReal).graph) →
    (∀ B, MeasurableSet B → ∀ x, J (E B x) = F B (J x)) ∧
    ∀ f : ℝ → ℂ, Measurable f → ∀ x y,
      (x,y) ∈ (PVMSpec.pvmIntegralValue E f).graph ↔
      (J x,J y) ∈ (PVMSpec.pvmIntegralValue F (star f)).graph

end Spec
end IndexGeometry.AN10.PositivePowers
