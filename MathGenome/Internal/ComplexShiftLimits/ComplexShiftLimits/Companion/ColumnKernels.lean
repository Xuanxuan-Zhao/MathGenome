import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.ColumnKernels
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCount

namespace ComplexShiftLimits.Companion.ColumnKernels

open LocalUniformity.Eisenstein
open SeparationSpec (join)

noncomputable section

/-- The first zero-extended column kernel in the variables `qₓ / ℓ`. -/
def firstKernel := ColumnKernelsSpec.firstKernelValue

/-- The second zero-extended column kernel in the variables `qₙ / X'`. -/
def secondKernel := ColumnKernelsSpec.secondKernelValue

def firstWindow := ColumnKernelsSpec.firstWindowValue

def secondWindow := ColumnKernelsSpec.secondWindowValue

private theorem idealNormReal_pos (n : NonzeroIdeal) : 0 < (idealNorm n : ℝ) := by
  exact_mod_cast ZCount.ideal_norm_pos n

theorem firstKernel_atColumns (f : SchwartzMap ℂ ℂ) (W : ℝ → ℂ) (H L : ℝ)
    (C t d x₁ x₂ : NonzeroIdeal) (h : Integer) (hL : 0 < L) :
    let z₁ := FirstPoissonGroupedSpec.columnPoint L (C, t) x₁
    let z₂ := FirstPoissonGroupedSpec.columnPoint L (C, t) x₂
    let A := FirstPoissonGroupedSpec.rowParameter H L C d h
    firstKernel f W A (join z₁ z₂) =
      W z₁ * star (W z₂) * FirstPoissonGroupedSpec.poissonKernel f A (join z₁ z₂) := by
  have hscale : 0 < FirstPoissonGroupedSpec.columnScale L C t :=
    div_pos hL (mul_pos (idealNormReal_pos C) (idealNormReal_pos t))
  have hpoint (x : NonzeroIdeal) : 0 < FirstPoissonGroupedSpec.columnPoint L (C, t) x :=
    div_pos (idealNormReal_pos x) hscale
  dsimp only [firstKernel, ColumnKernelsSpec.firstKernelValue, join, WithLp.fst, WithLp.snd,
    WithLp.ofLp_toLp, FirstPoissonGroupedSpec.poissonKernel]
  erw [ite_eq_left ⟨hpoint x₁, hpoint x₂⟩, Complex.real_smul, mul_assoc]

theorem secondKernel_atColumns (f : SchwartzMap ℂ ℂ) (U : ℝ → ℂ)
    (cI totalScale F H L X X₀ : ℝ) (r n₁ n₂ : NonzeroIdeal) (k : Integer)
    (hX : 0 < X) (hX₀ : 0 < X₀) :
    let q := SecondPoissonSpec.q
    let A := cI * totalScale * F * SecondPoissonSpec.qElement k * q r ^ 2 / (H * L)
    secondKernel f U A (X / X₀) (join (q n₁ / X) (q n₂ / X)) =
      SecondPoissonSpec.kernel f U cI totalScale F H L r k (q n₁ / X₀) (q n₂ / X₀) := by
  let q := SecondPoissonSpec.q
  have hpoint (n : NonzeroIdeal) : 0 < q n / X :=
    div_pos (idealNormReal_pos n) hX
  have hrescale (n : NonzeroIdeal) : (X / X₀) * (q n / X) = q n / X₀ := by
    field_simp [hX.ne', hX₀.ne']
  have hproduct : (X / X₀) ^ 2 * (q n₁ / X) * (q n₂ / X) =
      (q n₁ / X₀) * (q n₂ / X₀) := by
    calc
      _ = ((X / X₀) * (q n₁ / X)) * ((X / X₀) * (q n₂ / X)) := by ring
      _ = _ := by rw [hrescale, hrescale]
  dsimp only [secondKernel, ColumnKernelsSpec.secondKernelValue, join, WithLp.fst, WithLp.snd,
    WithLp.ofLp_toLp, SecondPoissonSpec.kernel]
  erw [ite_eq_left ⟨hpoint n₁, hpoint n₂⟩, hrescale, hrescale, hproduct, div_div]
  rw [mul_assoc (H * L)]

end

end ComplexShiftLimits.Companion.ColumnKernels
