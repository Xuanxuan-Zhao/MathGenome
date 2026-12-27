import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.VectorTests
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.MeasureTheory.Integral.Bochner.Set

noncomputable section
open MeasureTheory Filter TopologicalSpace P102.U4
open scoped Topology
namespace JointAnalysis.AN11.VectorIntegralSpec
universe u v
variable {d : ℕ} {E : Type u} [AddCommGroup E] [Module ℂ E]

/-- The fibres are the measurable cells, with tags given by their common value.
The mesh condition is uniform on the integration domain. -/
def Fine (K : Set (Space d)) (t : ℕ → SimpleFunc (Space d) (Space d)) : Prop :=
  (∀ n x, x ∈ K → t n x ∈ K) ∧
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ K, dist x (t n x) < ε

def sum (K : Set (Space d)) (f : Space d → E) (t : SimpleFunc (Space d) (Space d)) : E :=
  ∑ x ∈ t.range, ((volume.restrict K).real (t ⁻¹' {x}) : ℂ) • f x

variable [UniformSpace E]

def Represents (μ : Measure (Space d)) (f : Space d → E) (z : E) : Prop :=
  ∀ L : E →L[ℂ] ℂ, L z = ∫ x, L (f x) ∂μ

def OnCompact (K : Set (Space d)) (f : Space d → E) : Prop :=
  ∃ z : E, Represents (volume.restrict K) f z ∧
    (∀ t, Fine K t → Tendsto (fun n => sum K f (t n)) atTop (𝓝 z)) ∧
    ∀ q : Seminorm ℂ E, Continuous q → q z ≤ ∫ x in K, q (f x)

def tagsType : Prop :=
  ∀ {d : ℕ} (K : Set (Space d)), IsCompact K → ∃ t, Fine K t

def compactType : Prop :=
  ∀ {d : ℕ} {E : Type u} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
    [IsUniformAddGroup E] [PolynormableSpace ℂ E] [CompleteSpace E]
    (K : Set (Space d)), IsCompact K → ∀ f : Space d → E, ContinuousOn f K → OnCompact K f

def integralType : Prop :=
  ∀ {d : ℕ} {E : Type u} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
    [IsUniformAddGroup E] [PolynormableSpace ℂ E] [CompleteSpace E]
    (f : Space d → E), Continuous f → HasCompactSupport f →
    ∃ z : E, Represents volume f z ∧
      (∀ t, Fine (tsupport f) t →
        Tendsto (fun n => sum (tsupport f) f (t n)) atTop (𝓝 z)) ∧
      ∀ q : Seminorm ℂ E, Continuous q → q z ≤ ∫ x, q (f x)

def mapType : Prop :=
  ∀ {d : ℕ} {E : Type u} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
    {F : Type v} [AddCommGroup F] [Module ℂ F] [UniformSpace F]
    {μ : Measure (Space d)} {f : Space d → E} {z : E}, Represents μ f z →
    ∀ T : E →L[ℂ] F, Represents μ (T ∘ f) (T z)

def uniqueType : Prop :=
  ∀ {d : ℕ} {E : Type u} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
    [IsUniformAddGroup E] [PolynormableSpace ℂ E] [T2Space E]
    {μ : Measure (Space d)} {f : Space d → E} {z w : E},
    Represents μ f z → Represents μ f w → z = w

def scalarType : Prop :=
  ∀ {d : ℕ} {μ : Measure (Space d)} {f : Space d → ℂ} {z : ℂ},
    Represents μ f z → z = ∫ x, f x ∂μ

def stepType : Prop :=
  ∀ {d m : ℕ} (S : Compacts (Space m)) [CompleteSpace (FixedSupport m ℂ S)]
    (K : Set (Space d)), IsCompact K → ∀ f : Space d → FixedSupport m ℂ S,
    ContinuousOn f K → OnCompact K f
end JointAnalysis.AN11.VectorIntegralSpec
