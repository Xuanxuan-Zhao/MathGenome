import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.Rademacher

noncomputable section
open MeasureTheory

namespace JointAnalysis.AN08

def radMeasure : Measure ℝ := Specs.radMeasure

/-- The Rademacher signs start at j = 1. -/
def rademacher : ℕ → ℝ → ℝ := Specs.rademacher

theorem measurable_rademacher (j : ℕ) : Measurable (rademacher j) :=
  Specs.measurable_rademacher j

theorem rademacher_on_cell (j k : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ico ((k : ℝ) / 2 ^ j) (((k : ℝ) + 1) / 2 ^ j)) :
    rademacher j x = if k % 2 = 0 then 1 else -1 := by
  have hp : 0 < (2 : ℝ) ^ j := pow_pos zero_lt_two _
  have hl := (div_le_iff₀ hp).mp hx.1
  have hu := (lt_div_iff₀ hp).mp hx.2
  have hf : ⌊(2 : ℝ) ^ j * x⌋₊ = k := by
    rw [mul_comm]
    exact (Nat.floor_eq_iff ((Nat.cast_nonneg k).trans hl)).mpr ⟨hl, hu⟩
  unfold rademacher Specs.rademacher
  rw [hf]

theorem abs_rademacher (j : ℕ) (x : ℝ) : |rademacher j x| = 1 := by
  unfold rademacher Specs.rademacher
  split <;> simp

theorem rademacher_one (j : ℕ) : rademacher (j + 1) 1 = 1 := by
  have hf : ⌊(2 : ℝ) ^ (j + 1) * 1⌋₊ = 2 ^ (j + 1) := by
    rw [mul_one, ← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_pow, Nat.floor_natCast]
  unfold rademacher Specs.rademacher
  rw [hf, pow_succ, Nat.mul_mod_left]
  rfl

def radClass : ℕ → (ℝ →ₘ[radMeasure] ℝ) := Specs.radClass

theorem radClass_ae (j : ℕ) : ⇑(radClass j) =ᵐ[radMeasure] rademacher j :=
  AEEqFun.coeFn_mk (rademacher j) (measurable_rademacher j).aestronglyMeasurable

end JointAnalysis.AN08
