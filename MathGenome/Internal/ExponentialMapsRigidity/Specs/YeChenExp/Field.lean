import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Base
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace Specs.YeChenExp.Field

abbrev pullback_type := (ℂ → ℂ) → (ℂ → ℂ) → ℂ → ℂ

/-- Pull back a complex coefficient. Total division supplies the value at a
critical point. -/
def pullback : pullback_type :=
  fun h ν z => ν (h z) * (starRingEnd ℂ (deriv h z) / deriv h z)

abbrev InvariantCoefficient_type := (ℂ → ℂ) → (ℂ → ℂ) → Prop

/-- Invariance of a coefficient on the plane, as an almost-everywhere equation. -/
def InvariantCoefficient : InvariantCoefficient_type :=
  fun f μ => pullback f μ =ᵐ[Base.planeArea] μ

universe u

abbrev LocallyL1ConvergesOn_type := {ι : Type u} →
  Filter ι → (ι → Set ℂ) → Set ℂ → (ι → ℂ → ℂ) → (ℂ → ℂ) → Prop

/-- Each compact test set in the limiting domain is eventually in the
approximants' domains. Integrability makes its real norm integrals meaningful. -/
def LocallyL1ConvergesOn : LocallyL1ConvergesOn_type.{u} :=
  fun {_} l U V ν μ => ∀ ⦃K : Set ℂ⦄, IsCompact K → K ⊆ V →
    IntegrableOn μ K Base.planeArea ∧
    (∀ᶠ i in l, K ⊆ U i ∧ IntegrableOn (ν i) K Base.planeArea) ∧
    Tendsto (fun i => ∫ z in K, ‖ν i z - μ z‖ ∂Base.planeArea) l (𝓝 0)

abbrev meanNormError_type := (ℂ → ℂ) → ℂ → ℝ → ℝ

/-- The planar mean error on the disk, computed using the value at its center. -/
def meanNormError : meanNormError_type :=
  fun μ x r =>
    (∫ z in Base.disk x r, ‖μ z - μ x‖ ∂Base.planeArea) / (Real.pi * r ^ 2)

abbrev IsLebesguePoint_type := (ℂ → ℂ) → ℂ → Prop

/-- The ordinary right limit of the disk mean error at a Lebesgue point. -/
def IsLebesguePoint : IsLebesguePoint_type :=
  fun μ x => (∃ r > 0, IntegrableOn μ (Base.disk x r) Base.planeArea) ∧
    Tendsto (meanNormError μ x) (𝓝[>] (0 : ℝ)) (𝓝 0)

abbrev LineFieldOn_type := Set ℂ → (ℂ → ℂ) → Prop

/-- The modulus is the indicator of a positive-area subset of the prescribed set.
Both measurability conditions use the Lebesgue completion. -/
def LineFieldOn : LineFieldOn_type :=
  fun S μ => AEMeasurable μ Base.planeArea ∧
    ∃ E : Set ℂ, E ⊆ S ∧ NullMeasurableSet E Base.planeArea ∧
      0 < Base.planeArea E ∧
      (fun z => ‖μ z‖) =ᵐ[Base.planeArea] E.indicator (fun _ => (1 : ℝ))

abbrev InvariantLineFieldOn_type := (ℂ → ℂ) → Set ℂ → (ℂ → ℂ) → Prop

def InvariantLineFieldOn : InvariantLineFieldOn_type :=
  fun f S μ => LineFieldOn S μ ∧ InvariantCoefficient f μ

/-- The two unit vectors of a real line represent the same direction. -/
abbrev unitDirectionSetoid_type := Setoid Base.T

@[instance_reducible]
def unitDirectionSetoid : unitDirectionSetoid_type where
  r u v := (u : ℂ) = (v : ℂ) ∨ (u : ℂ) = -(v : ℂ)
  iseqv := {
    refl := fun _ => Or.inl rfl
    symm := by
      intro u v huv
      rcases huv with h | h
      · exact Or.inl h.symm
      · exact Or.inr (by rw [h, neg_neg])
    trans := by
      intro u v w huv hvw
      rcases huv with h | h <;> rcases hvw with k | k
      · exact Or.inl (h.trans k)
      · exact Or.inr (h.trans k)
      · exact Or.inr (h.trans (congrArg Neg.neg k))
      · exact Or.inl (h.trans (by rw [k, neg_neg]))
  }

abbrev LineDirection_type := Type

/-- Unoriented real tangent lines, using unit vectors modulo sign. The
measurable space is Mathlib's quotient measurable space. -/
abbrev LineDirection : LineDirection_type := Quotient unitDirectionSetoid

abbrev lineDirection_type := Base.T → LineDirection

def lineDirection : lineDirection_type := Quotient.mk _

abbrev GeometricLineFieldOn_type := Set ℂ → Set ℂ → (ℂ → LineDirection) → Prop

/-- A measurable assignment of lines on the support set, represented by a
total function with arbitrary values off that set. -/
def GeometricLineFieldOn : GeometricLineFieldOn_type :=
  fun S E L => E ⊆ S ∧ NullMeasurableSet E Base.planeArea ∧
    0 < Base.planeArea E ∧ AEMeasurable L (Base.planeArea.restrict E)

abbrev InvariantGeometricLineFieldOn_type :=
  (ℂ → ℂ) → Set ℂ → Set ℂ → (ℂ → LineDirection) → Prop

/-- Complete invariance of the support set modulo null sets and transport of
its unoriented lines by the real differential. A nonzero real multiple of a
unit representative of the target line expresses equality of the image line. -/
def InvariantGeometricLineFieldOn : InvariantGeometricLineFieldOn_type :=
  fun f S E L => GeometricLineFieldOn S E L ∧
    (∀ᵐ z ∂Base.planeArea, f z ∈ E ↔ z ∈ E) ∧
    ∀ᵐ z ∂Base.planeArea.restrict E, f z ∈ E ∧
      ∃ u v : Base.T, lineDirection u = L z ∧ lineDirection v = L (f z) ∧
        ∃ r : ℝ, r ≠ 0 ∧ (fderiv ℝ f z) (u : ℂ) = r • (v : ℂ)

end Specs.YeChenExp.Field
