import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.BanachAlgebra.ContourCalculus
import Mathlib.Analysis.CStarAlgebra.Classes

noncomputable section
namespace IndexGeometry.AN10.Riesz
open ExpandedFA.BanachAlgebra.ContourCalculus Filter Set
open scoped Topology
universe u v

def right : Set ℂ := {z | 1/2 < z.re}
def left : Set ℂ := {z | z.re < 1/2}
def domain := right ∪ left
def step := right.indicator (fun _ => (1 : ℂ))

variable {A : Type u} [CStarAlgebra A]

def Gap (b : A) := spectrum ℂ b ⊆ domain
def cut (b : A) : A := Spec.HolomorphicValueValue A b domain step

/-- A two-sided inverse in the corner with unit p, also when p = 0. -/
def CornerRegular (p b : A) (z : ℂ) : Prop :=
  ∃ x : A, p * x = x ∧ x * p = x ∧
    (z • p - p * b) * x = p ∧ x * (z • p - p * b) = p

namespace Expected
def splitting : Prop :=
  ∀ (A : Type u) [CStarAlgebra A] (b : A), Gap b →
    cut b * cut b = cut b ∧ Commute b (cut b) ∧
    (∀ z ∉ right, CornerRegular (cut b) b z) ∧
    (∀ z ∉ left, CornerRegular (1 - cut b) b z) ∧
    (Disjoint (spectrum ℂ b) right → cut b = 0) ∧
    (Disjoint (spectrum ℂ b) left → cut b = 1)

def deformation : Prop :=
  ∀ (A : Type u) [CStarAlgebra A] (b : A), Gap b →
    ∀ s ∈ Icc (0 : ℝ) 1, Gap (((1 : ℂ) - s) • b + (s : ℂ) • cut b)

def persistence : Prop :=
  ∀ (A : Type u) [CStarAlgebra A] (b : A) (Γ : Cycle), Gap b →
    Γ.Admissible (spectrum ℂ b) domain →
    ∀ᶠ a in 𝓝 b, Gap a ∧ Γ.Admissible (spectrum ℂ a) domain ∧
      cut a = Spec.ContourValueValue A Γ a step

def continuity : Prop :=
  ∀ (A : Type u) [CStarAlgebra A], ContinuousOn (cut : A → A) {b | Gap b}

/-- In particular L can insert a scalar matrix on a projection block. -/
def blocks : Prop :=
  ∀ (A : Type u) [CStarAlgebra A] (B : Type v) [CStarAlgebra B]
    (a : A) (b : B) (L : A →L[ℂ] B), Gap a → Gap b →
    (∀ x, L (a * x) = b * L x) → L (cut a) = cut b * L 1
end Expected
end IndexGeometry.AN10.Riesz
