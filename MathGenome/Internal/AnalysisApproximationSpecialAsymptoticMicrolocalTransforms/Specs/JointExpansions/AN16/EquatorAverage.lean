import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.SphereCalculus
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
open MeasureTheory Set JointExpansions.AN19
namespace JointExpansions.AN16.Funk
abbrev S := Direction 3
abbrev Circle (z : S) := ↥(Metric.sphere (0 : perp z) 1)
def includePoint (z : S) (x : Circle z) : S :=
  ⟨x.val.val, mem_sphere_zero_iff_norm.mpr (mem_sphere_zero_iff_norm.mp x.property)⟩
def arc (z : S) : Measure (Circle z) :=
  ENNReal.ofReal (2 * Real.pi)⁻¹ • (subspaceVolume (perp z)).toSphere
def average (f : S → ℂ) (z : S) : ℂ := ∫ x, f (includePoint z x) ∂arc z
abbrev H := Lp ℂ 2 sphereAreaProb

namespace Expected
def pairs : Prop :=
  ∃ μ : Measure (S × S), IsProbabilityMeasure μ ∧
    (∀ s : Set (S × S), MeasurableSet s →
      μ s = ∫⁻ z, arc z {x | (z, includePoint z x) ∈ s} ∂sphereAreaProb) ∧
    (∀ A : E 3 ≃ₗᵢ[ℝ] E 3, MeasurePreserving
      (fun p : S × S => ((⟨A p.1.val, by simp⟩ : S), (⟨A p.2.val, by simp⟩ : S))) μ μ) ∧
    MeasurePreserving Prod.swap μ μ

def operator : Prop :=
  ∃ F : H →L[ℂ] H, ‖F‖ ≤ 1 ∧
    (∀ f g, inner ℂ (F f) g = inner ℂ f (F g)) ∧
    (∀ (f : S → ℂ) (hf : MemLp f 2 sphereAreaProb),
      (∀ᵐ z ∂sphereAreaProb, Integrable (fun x => f (includePoint z x)) (arc z)) ∧
      ⇑(F (hf.toLp f)) =ᵐ[sphereAreaProb] average f) ∧
    ∀ f : S → ℂ, Continuous f → Continuous (average f)
end Expected
end JointExpansions.AN16.Funk
