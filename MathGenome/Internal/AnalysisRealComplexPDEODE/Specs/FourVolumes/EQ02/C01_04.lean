import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Slope
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

open Set Filter
open scoped Topology
noncomputable section
namespace FourVolumes.EQ02.ExactSpec

abbrev Plane := ℝ × ℝ
abbrev Field := Plane → ℝ

def form (P Q : Field) (z : Plane) : Plane →L[ℝ] ℝ :=
  P z • ContinuousLinearMap.fst ℝ ℝ ℝ + Q z • ContinuousLinearMap.snd ℝ ℝ ℝ

def Potential (U : Set Plane) (P Q F : Field) : Prop :=
  ∀ z ∈ U, HasFDerivAt F (form P Q z) z

def ClosedForm (U : Set Plane) (P Q : Field) : Prop :=
  ∀ z ∈ U, fderiv ℝ P z (0,1) = fderiv ℝ Q z (1,0)

def exactness : Prop :=
  ∀ (U : Set Plane) (P Q : Field), IsOpen U → Convex ℝ U →
    ContDiffOn ℝ 1 P U → ContDiffOn ℝ 1 Q U →
    ((∃ F, Potential U P Q F) ↔ ClosedForm U P Q)

def conservation : Prop :=
  ∀ (U : Set Plane) (P Q F : Field) (I : Set ℝ) (x v : ℝ → ℝ),
    Potential U P Q F → SolutionInterval I → GraphIn U I x →
    (∀ t ∈ I, HasDerivWithinAt x (v t) I t) →
    ((∀ t ∈ I, P (t,x t) + Q (t,x t) * v t = 0) ↔
      ∃ c, ∀ t ∈ I, F (t,x t) = c)

def levelGraph : Prop :=
  ∀ (U : Set Plane) (P Q F : Field) (p : Plane), IsOpen U →
    ContDiffOn ℝ 1 P U → ContDiffOn ℝ 1 Q U → Potential U P Q F →
    p ∈ U → Q p ≠ 0 →
    ∃ g : ℝ → ℝ, g p.1 = p.2 ∧ (∀ᶠ z in 𝓝 p, F z = F p ↔ z.2 = g z.1) ∧
      ∀ᶠ t in 𝓝 p.1, (t,g t) ∈ U ∧ Q (t,g t) ≠ 0 ∧ F (t,g t) = F p ∧
        HasDerivAt g (-P (t,g t) / Q (t,g t)) t

def factor : Prop :=
  ∀ (U : Set Plane) (P Q μ : Field), IsOpen U → Convex ℝ U →
    ContDiffOn ℝ 1 P U → ContDiffOn ℝ 1 Q U → ContDiffOn ℝ 1 μ U →
    (∀ z ∈ U, μ z ≠ 0) →
    (∀ z ∈ U, ∀ v : ℝ, (μ * P) z + (μ * Q) z * v = 0 ↔ P z + Q z * v = 0) ∧
    ((∃ F, Potential U (μ * P) (μ * Q) F) ↔ ClosedForm U (μ * P) (μ * Q))

def exponential : Prop :=
  ∀ (I J : Set ℝ) (P Q : Field) (r : ℝ → ℝ) (a : ℝ),
    IsOpen I → Convex ℝ I → IsOpen J → Convex ℝ J → a ∈ I →
    ContDiffOn ℝ 1 P (I ×ˢ J) → ContDiffOn ℝ 1 Q (I ×ˢ J) →
    ContinuousOn r I → (∀ z ∈ I ×ˢ J, Q z ≠ 0) →
    (∀ z ∈ I ×ˢ J, (fderiv ℝ P z (0,1) - fderiv ℝ Q z (1,0)) / Q z = r z.1) →
    let μ : Field := fun z => Real.exp (∫ t in a..z.1, r t)
    ContDiffOn ℝ 1 μ (I ×ˢ J) ∧ (∀ z ∈ I ×ˢ J, μ z ≠ 0) ∧
    ClosedForm (I ×ˢ J) (μ * P) (μ * Q) ∧ ∃ F, Potential (I ×ˢ J) (μ * P) (μ * Q) F

end FourVolumes.EQ02.ExactSpec
