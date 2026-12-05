import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Wavelets.MultiresolutionData
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace AN06.Wavelets.Specs

def haarCellType := ℤ → ℤ → Set ℝ

/-- The half-open dyadic interval of scale j and index k. -/
def haarCell (j k : ℤ) : Set ℝ :=
  Ico ((k : ℝ) * (2 : ℝ) ^ (-j)) (((k : ℝ) + 1) * (2 : ℝ) ^ (-j))

/-- The L² class of the indicator of a bounded half-open interval. -/
def intervalIndicator (a b : ℝ) : L2 :=
  indicatorConstLp 2 measurableSet_Ico (by simp [Real.volume_Ico] : volume (Ico a b) ≠ ⊤) 1

def haarScalingType : Type := L2

def haarScaling : L2 := intervalIndicator 0 1

def haarWaveletType : Type := L2

def haarWavelet : L2 := intervalIndicator 0 (1 / 2) - intervalIndicator (1 / 2) 1

def haarLevelType := ℤ → Submodule ℂ L2

/-- The L² classes that are a.e. constant on each cell of the given scale. -/
def haarLevel (j : ℤ) : Submodule ℂ L2 where
  carrier := {f | ∀ k : ℤ, ∃ c : ℂ, (f : ℝ → ℂ) =ᵐ[volume.restrict (haarCell j k)] fun _ => c}
  zero_mem' k := ⟨0, ae_restrict_of_ae (Lp.coeFn_zero ℂ 2 volume)⟩
  add_mem' {f g} hf hg k := by
    obtain ⟨c, hc⟩ := hf k
    obtain ⟨d, hd⟩ := hg k
    refine ⟨c + d, ?_⟩
    filter_upwards [hc, hd, ae_restrict_of_ae (s := haarCell j k) (Lp.coeFn_add f g)]
      with x hx hy hxy
    simpa [hx, hy] using hxy
  smul_mem' z f hf k := by
    obtain ⟨c, hc⟩ := hf k
    refine ⟨z • c, ?_⟩
    filter_upwards [hc, ae_restrict_of_ae (s := haarCell j k) (Lp.coeFn_smul z f)] with x hx hzx
    simpa [hx] using hzx

def haarProjectionType := ℤ → L2 →L[ℂ] L2

/-- Orthogonal projection onto the closed space of scale-j dyadic step functions. -/
def haarProjection (j : ℤ) : L2 →L[ℂ] L2 :=
  (haarLevel j).topologicalClosure.starProjection

def haarProjectionAverage : Prop :=
  ∀ (j k : ℤ) (f : L2),
    (haarProjection j f : ℝ → ℂ) =ᵐ[volume.restrict (haarCell j k)]
      fun _ => ((2 : ℝ) ^ j) • (∫ x in haarCell j k, f x)

def haarProjectionLimits : Prop :=
  ∀ f : L2, Tendsto (fun j => haarProjection j f) atTop (𝓝 f) ∧
    Tendsto (fun j => haarProjection j f) atBot (𝓝 0)

def haarMultiresolution : Prop :=
  IsMultiresolution haarLevel haarScaling

def haarScalingBasisAtLevel : Prop :=
  ∀ j : ℤ, ∃ b : HilbertBasis ℤ ℂ (haarLevel j),
    ∀ k : ℤ, (b k : L2) = dyadicTranslate j k haarScaling

def haarIsWavelet : Prop :=
  IsWavelet haarLevel haarWavelet

def haarHilbertBasis : Prop :=
  ∃ b : HilbertBasis (ℤ × ℤ) ℂ L2,
    ∀ j k : ℤ, b (j, k) = dyadicTranslate j k haarWavelet

end AN06.Wavelets.Specs
