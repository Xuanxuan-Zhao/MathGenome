import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.EuclideanData
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.EReal.Operations

noncomputable section
open scoped RealInnerProductSpace
namespace A056.OTPotential

def lineIsometry : E 1 ≃ₗᵢ[ℝ] ℝ := (OrthonormalBasis.singleton (Fin 1) ℝ).repr.symm

def finiteDomain {V : Type} : (V → EReal) → Set V := fun φ =>
  {x | φ x ≠ ⊥ ∧ φ x ≠ ⊤}

def epigraph {V : Type} : (V → EReal) → Set (V × ℝ) := fun φ =>
  {p | φ p.1 ≤ (p.2 : EReal)}

def ProperConvex {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] : (V → EReal) → Prop := fun φ =>
  (∀ x, φ x ≠ ⊥) ∧ (finiteDomain φ).Nonempty ∧ Convex ℝ (epigraph φ)

def subdifferential {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] : (V → EReal) → V → Set V := fun φ x =>
  {y | x ∈ finiteDomain φ ∧ ∀ z, φ x + (⟪y, z - x⟫ : EReal) ≤ φ z}

def subgradientImage {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] : (V → EReal) → Set V → Set V := fun φ A =>
  ⋃ x ∈ A, subdifferential φ x

def conjugate {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] : (V → EReal) → V → EReal := fun φ y =>
  ⨆ z, (⟪y, z⟫ : EReal) - φ z

/-- The extension by zero at infinite values is immaterial on the open interior. -/
def realPart {V : Type} : (V → EReal) → V → ℝ := fun φ x =>
  (φ x).toReal

def DifferentiableAt {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] : (V → EReal) → V → Prop := fun φ x =>
  x ∈ interior (finiteDomain φ) ∧ _root_.DifferentiableAt ℝ (realPart φ) x

def HasGradientAt {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] : (V → EReal) → V → V → Prop := fun φ y x =>
  x ∈ interior (finiteDomain φ) ∧ _root_.HasGradientAt (realPart φ) y x

/-- Used at interior differentiability points. -/
def gradient {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] : (V → EReal) → V → V := fun φ x =>
  _root_.gradient (realPart φ) x

namespace Spec

def lineIsometryType := E 1 ≃ₗᵢ[ℝ] ℝ
def lineIsometryValue : E 1 ≃ₗᵢ[ℝ] ℝ := (OrthonormalBasis.singleton (Fin 1) ℝ).repr.symm

def finiteDomainType := ∀ {V : Type}, (V → EReal) → Set V
def finiteDomainValue {V : Type} : (V → EReal) → Set V := fun φ =>
  {x | φ x ≠ ⊥ ∧ φ x ≠ ⊤}

def epigraphType := ∀ {V : Type}, (V → EReal) → Set (V × ℝ)
def epigraphValue {V : Type} : (V → EReal) → Set (V × ℝ) := fun φ =>
  {p | φ p.1 ≤ (p.2 : EReal)}

def ProperConvexType := ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V], (V → EReal) → Prop
def ProperConvexValue {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] : (V → EReal) → Prop := fun φ =>
  (∀ x, φ x ≠ ⊥) ∧ (finiteDomain φ).Nonempty ∧ Convex ℝ (epigraph φ)

def subdifferentialType := ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V], (V → EReal) → V → Set V
def subdifferentialValue {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] : (V → EReal) → V → Set V := fun φ x =>
  {y | x ∈ finiteDomain φ ∧ ∀ z, φ x + (⟪y, z - x⟫ : EReal) ≤ φ z}

def subgradientImageType := ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V], (V → EReal) → Set V → Set V
def subgradientImageValue {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] : (V → EReal) → Set V → Set V := fun φ A =>
  ⋃ x ∈ A, subdifferential φ x

def conjugateType := ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V], (V → EReal) → V → EReal
def conjugateValue {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] : (V → EReal) → V → EReal := fun φ y =>
  ⨆ z, (⟪y, z⟫ : EReal) - φ z

def realPartType := ∀ {V : Type}, (V → EReal) → V → ℝ
def realPartValue {V : Type} : (V → EReal) → V → ℝ := fun φ x =>
  (φ x).toReal

def DifferentiableAtType := ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V], (V → EReal) → V → Prop
def DifferentiableAtValue {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] : (V → EReal) → V → Prop := fun φ x =>
  x ∈ interior (finiteDomain φ) ∧ _root_.DifferentiableAt ℝ (realPart φ) x

def HasGradientAtType := ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V], (V → EReal) → V → V → Prop
def HasGradientAtValue {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] : (V → EReal) → V → V → Prop := fun φ y x =>
  x ∈ interior (finiteDomain φ) ∧ _root_.HasGradientAt (realPart φ) y x

def gradientType := ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V], (V → EReal) → V → V
def gradientValue {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] : (V → EReal) → V → V := fun φ x =>
  _root_.gradient (realPart φ) x

end Spec

end A056.OTPotential
