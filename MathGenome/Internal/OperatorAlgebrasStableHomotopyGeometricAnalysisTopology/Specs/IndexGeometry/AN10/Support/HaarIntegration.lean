import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Haar
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section
namespace IndexGeometry.AN10.HaarIntegration.Spec
open MeasureTheory Haar.Spec
open scoped ENNReal
universe u v w

local instance {X : Type*} [TopologicalSpace X] : MeasurableSpace X := borel X
local instance {X : Type*} [TopologicalSpace X] : BorelSpace X := ⟨rfl⟩

def changes : Prop :=
  ∀ {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (μ : Measure G), LeftHaar μ →
    ∀ {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (f : G → E),
    (∀ s : G, (∫ x, f (s * x) ∂μ) = ∫ x, f x ∂μ) ∧
    (∀ s : G, (∫ x, f (x * s⁻¹) ∂μ) = delta μ s • ∫ x, f x ∂μ) ∧
    (∫ x, f x⁻¹ ∂μ) = ∫ x, (delta μ x)⁻¹ • f x ∂μ

def vectorIntegral : Prop :=
  ∀ {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (μ : Measure G), LeftHaar μ →
    ∀ {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (f : G → E), Continuous f → HasCompactSupport f →
    Integrable f μ ∧ ‖∫ x, f x ∂μ‖ ≤ (∫ x, ‖f x‖ ∂μ) ∧
    ∀ {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (L : E →L[ℝ] F), L (∫ x, f x ∂μ) = ∫ x, L (f x) ∂μ

def fubini : Prop :=
  ∀ {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (μ : Measure G), LeftHaar μ →
    ∀ {K : Type v} [TopologicalSpace K] [Group K] [IsTopologicalGroup K]
    [T2Space K] [LocallyCompactSpace K] (ν : Measure K), LeftHaar ν →
    ∀ {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (f : G × K → E), Continuous f → HasCompactSupport f →
    (∀ x, Integrable (fun y => f (x,y)) ν) ∧
    (∀ y, Integrable (fun x => f (x,y)) μ) ∧
    Integrable (fun x => ∫ y, f (x,y) ∂ν) μ ∧
    Integrable (fun y => ∫ x, f (x,y) ∂μ) ν ∧
    (∫ x, ∫ y, f (x,y) ∂ν ∂μ) = ∫ y, ∫ x, f (x,y) ∂μ ∂ν

def scalarDense : Prop :=
  ∀ {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (μ : Measure G), LeftHaar μ →
    ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ →
    Dense {f : ScalarLp μ p | ∃ g : Cc G, f =ᵐ[μ] (g : G → ℂ)}

def tensorDense : Prop :=
  ∀ {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (μ : Measure G), LeftHaar μ →
    ∀ (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    Dense (Submodule.span ℂ {f : Lp H 2 μ | ∃ (g : Cc G) (ξ : H),
      f =ᵐ[μ] fun x => g x • ξ} : Set (Lp H 2 μ))

end IndexGeometry.AN10.HaarIntegration.Spec
