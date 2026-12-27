import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.TestOrder
import MathGenome.Internal.FourierSobolev.Specs.P102.U4.SmoothDistributionPullback
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

noncomputable section
open TopologicalSpace Set MeasureTheory P102.U4
open scoped ContDiff
namespace JointAnalysis.AN11.PullbackCharts
open SmoothDistributionPullbackExpected

def Charts : Prop :=
  Construction ∧ FixedSupportContinuity ∧ RegularCompatibility ∧
  ∀ (d : ℕ) (U V : Opens (Space d)) (g : SmoothChart V U)
    (A : TestSpace ℂ U →L[ℂ] TestSpace ℂ V), g.HasTestTransportGraph A →
    ∀ u : DistributionSpace ℂ V,
      relativeSupport (u.comp A) = (U : Set _) ∩ g.toFun ⁻¹' relativeSupport u

/-- Product coordinates, with the product Lebesgue measure. -/
abbrev Split (d m k : ℕ) := Space d ≃L[ℝ] (Space m × Space k)

variable {d m k : ℕ}
def base (e : Split d m k) (x : Space d) := (e x).1

def FiberGraph {U : Opens (Space d)} {V : Opens (Space m)} (e : Split d m k)
    (A : TestSpace ℂ U →L[ℂ] TestSpace ℂ V) : Prop :=
  ∀ φ y, A φ y = ∫ z : Space k, φ (e.symm (y,z))

def Projection : Prop :=
  ∀ (d m k : ℕ) (e : Split d m k) (U : Opens (Space d)) (V : Opens (Space m)),
    MapsTo (base e) U V →
    ∃ A : TestSpace ℂ U →L[ℂ] TestSpace ℂ V, FiberGraph e A ∧
    ∀ (K : Compacts (Space d)) (hK : (K : Set (Space d)) ⊆ U),
    ∃ (J : Compacts (Space m)) (hJ : (J : Set (Space m)) ⊆ V)
      (B : FixedSupport d ℂ K →L[ℂ] FixedSupport m ℂ J),
      (J : Set (Space m)) = base e '' (K : Set (Space d)) ∧
      (∀ φ, stageInclusion ℂ hJ (B φ) = A (stageInclusion ℂ hK φ)) ∧
      ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ φ,
        coordinateSupSeminorm ℂ J n (B φ) ≤ C * coordinateSupSeminorm ℂ K n φ

def ProjectionRegular : Prop :=
  ∀ (d m k : ℕ) (e : Split d m k), MeasurePreserving e →
  ∀ (U : Opens (Space d)) (V : Opens (Space m)), MapsTo (base e) U V →
  ∀ (A : TestSpace ℂ U →L[ℂ] TestSpace ℂ V), FiberGraph e A →
  ∀ f : Space m → ℂ, ContDiffOn ℝ ∞ f V →
    (regularDistribution V f).comp A = regularDistribution U (f ∘ base e)

def ProjectionSupport : Prop :=
  ∀ (d m k : ℕ) (e : Split d m k)
    (U : Opens (Space d)) (V : Opens (Space m)), MapsTo (base e) U V →
  ∀ (A : TestSpace ℂ U →L[ℂ] TestSpace ℂ V), FiberGraph e A →
  ∀ u : DistributionSpace ℂ V,
    relativeSupport (u.comp A) = (U : Set _) ∩ base e ⁻¹' relativeSupport u

def LocalCharts : Prop :=
  ∀ (d m : ℕ) (U : Opens (Space d)) (V : Opens (Space m)) (F : Space d → Space m),
    MapsTo F U V → ContDiffOn ℝ ∞ F U →
    ∀ x ∈ U, Function.Surjective (fderiv ℝ F x) →
    ∃ (k : ℕ) (e : Split d m k) (W P : Opens (Space d))
      (B : Opens (Space m)) (Z : Opens (Space k)) (g : SmoothChart P W),
      MeasurePreserving e ∧ x ∈ W ∧ W ≤ U ∧ B ≤ V ∧
      (P : Set _) = e ⁻¹' ((B : Set _) ×ˢ (Z : Set _)) ∧ EqOn (base e ∘ g.toFun) F W

end JointAnalysis.AN11.PullbackCharts
