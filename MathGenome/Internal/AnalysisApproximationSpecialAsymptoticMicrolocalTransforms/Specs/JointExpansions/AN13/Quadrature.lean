import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.ContinuousMap.Ordered
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! AN-13, Chapter 10. Real quadrature and the compact interval conventions. -/
noncomputable section
open MeasureTheory
namespace JointExpansions.AN13.Quadrature

/-- Indices distinguish observations even when their nodes coincide. -/
structure Rule (n : ℕ) where
  node : Fin n → ℝ
  weight : Fin n → ℝ

namespace Spec

def integralType := (μ : Measure ℝ) → [IsFiniteMeasure μ] → (ℝ → ℝ) → ℝ

/-- The Bochner integral, used on integrable representatives. -/
def integral (μ : Measure ℝ) [IsFiniteMeasure μ] (f : ℝ → ℝ) : ℝ :=
  ∫ x, f x ∂μ

def massType := (μ : Measure ℝ) → [IsFiniteMeasure μ] → ℝ

def mass (μ : Measure ℝ) [IsFiniteMeasure μ] : ℝ := μ.real Set.univ

def evaluateType := {n : ℕ} → Rule n → (ℝ → ℝ) → ℝ

def evaluate {n : ℕ} (q : Rule n) (f : ℝ → ℝ) : ℝ :=
  ∑ i, q.weight i * f (q.node i)

def onIntervalType := {n : ℕ} → (μ : Measure ℝ) → [IsFiniteMeasure μ] →
  Rule n → ℝ → ℝ → Prop

def onInterval {n : ℕ} (μ : Measure ℝ) [IsFiniteMeasure μ] (q : Rule n) (a b : ℝ) : Prop :=
  a < b ∧ μ.support ⊆ Set.Icc a b ∧ ∀ i, q.node i ∈ Set.Icc a b

def exactOnType := {n : ℕ} → (μ : Measure ℝ) → [IsFiniteMeasure μ] →
  Rule n → Set (ℝ → ℝ) → Prop

def exactOn {n : ℕ} (μ : Measure ℝ) [IsFiniteMeasure μ] (q : Rule n)
    (V : Set (ℝ → ℝ)) : Prop :=
  ∀ f ∈ V, integral μ f = evaluate q f

def polynomialsType := ℕ → Set (ℝ → ℝ)

def polynomials (m : ℕ) : Set (ℝ → ℝ) :=
  {f | ∃ p : Polynomial ℝ, p.natDegree ≤ m ∧ f = fun x => p.eval x}

def representativeType := {a b : ℝ} → a < b → C(Set.Icc a b, ℝ) → ℝ → ℝ

/-- Constant extension outside the interval preserves both specified endpoint values. -/
def representative {a b : ℝ} (h : a < b) (f : C(Set.Icc a b, ℝ)) : ℝ → ℝ :=
  ContinuousMap.IccExtend h.le f

def exactOnIntervalType := {n : ℕ} → (μ : Measure ℝ) → [IsFiniteMeasure μ] →
  Rule n → {a b : ℝ} → a < b → Set C(Set.Icc a b, ℝ) → Prop

def exactOnInterval {n : ℕ} (μ : Measure ℝ) [IsFiniteMeasure μ] (q : Rule n)
    {a b : ℝ} (h : a < b) (V : Set C(Set.Icc a b, ℝ)) : Prop :=
  ∀ f ∈ V, integral μ (representative h f) = evaluate q (representative h f)

end Spec
end JointExpansions.AN13.Quadrature
