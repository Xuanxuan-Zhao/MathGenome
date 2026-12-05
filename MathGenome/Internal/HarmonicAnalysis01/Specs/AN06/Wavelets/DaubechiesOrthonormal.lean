import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Wavelets.DaubechiesScaling
import Mathlib.MeasureTheory.Function.L2Space

/-! Integer translates of the four-coefficient Daubechies scaling function. -/

open MeasureTheory Set Filter
open scoped ComplexInnerProductSpace Topology

namespace Specs.AN06.Wavelets.Daubechies

noncomputable section

def periodization (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑' k : ℤ, ‖transform φ (t + k)‖ ^ 2

def periodizationValueType : Type := (ℝ → ℝ) → ℝ → ℝ

def integerTranslate (φ : ℝ → ℝ) (h : IsScalingFunction φ) (k : ℤ) :
    Lp ℂ 2 (volume : Measure ℝ) :=
  MemLp.toLp (fun x : ℝ => (φ (x - k) : ℂ)) (by
    have hs : Function.support (fun x : ℝ => (φ (x - k) : ℂ)) ⊆
        Icc (k : ℝ) (3 + k) := by
      intro x hx
      have hx' : x - (k : ℝ) ∈ Function.support φ := by
        exact fun hn => hx (by simp [hn])
      have hm := h.2.1 hx'
      exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
    have hc : Continuous (fun x : ℝ => (φ (x - k) : ℂ)) :=
      Complex.continuous_ofReal.comp (h.1.comp (continuous_id.sub continuous_const))
    exact hc.memLp_of_hasCompactSupport
        (isCompact_Icc.of_isClosed_subset isClosed_closure (closure_minimal hs isClosed_Icc)))

def integerTranslateType : Type :=
  ∀ φ : ℝ → ℝ, IsScalingFunction φ → ℤ → Lp ℂ 2 (volume : Measure ℝ)

def filterNormSqType : Prop :=
  ∀ t : ℝ, ‖m₀ t‖ ^ 2 = Real.cos (Real.pi * t) ^ 4 * (1 + 2 * Real.sin (Real.pi * t) ^ 2)

def filterComplementType : Prop :=
  ∀ t : ℝ, ‖m₀ t‖ ^ 2 + ‖m₀ (t + 1 / 2)‖ ^ 2 = 1

def periodizationPropertiesType : Prop :=
  ∀ (φ : ℝ → ℝ), IsScalingFunction φ →
    (∀ a b : ℝ, TendstoUniformlyOn
      (fun (s : Finset ℤ) (t : ℝ) => ∑ k ∈ s, ‖transform φ (t + k)‖ ^ 2)
      (periodization φ) atTop (Icc a b)) ∧
    Continuous (periodization φ) ∧ Function.Periodic (periodization φ) 1 ∧
    periodization φ 0 = 1 ∧
    (∀ t : ℝ, periodization φ t =
      ‖m₀ (t / 2)‖ ^ 2 * periodization φ (t / 2) +
      ‖m₀ (t / 2 + 1 / 2)‖ ^ 2 * periodization φ (t / 2 + 1 / 2)) ∧
    ∀ t : ℝ, periodization φ t = 1

def translateInnerType : Prop :=
  ∀ (φ : ℝ → ℝ) (h : IsScalingFunction φ) (k l : ℤ),
    ⟪integerTranslate φ h k, integerTranslate φ h l⟫ =
      ∫ t in Ico (0 : ℝ) 1, phase (((l - k : ℤ) : ℝ) * t) * (periodization φ t : ℂ)

def translatesOrthonormalType : Prop :=
  ∀ (φ : ℝ → ℝ) (h : IsScalingFunction φ), Orthonormal ℂ (integerTranslate φ h)

end

end Specs.AN06.Wavelets.Daubechies
