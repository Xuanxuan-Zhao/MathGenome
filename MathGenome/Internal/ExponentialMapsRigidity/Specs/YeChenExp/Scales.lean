import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Exp
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Limits

noncomputable section

open Filter Function
open scoped ENNReal Topology

namespace Specs.YeChenExp.Scales

/-- The same positive scale sequence is used for all histories at the chosen ultrafilter. -/
def IsScale (U : Limits.FreeUltrafilter) (r : ℕ → ℝ) : Prop :=
  (∀ n, 0 < r n) ∧ Tendsto r (Limits.freeFilter U) (𝓝 0)

abbrev IsScale_type := Limits.FreeUltrafilter → (ℕ → ℝ) → Prop

/-- The time-`i n` iterate at index `n`, in coordinates with unit of length `r n`. -/
def rescaledIterate (c : ℂ) (r : ℕ → ℝ) (i : ℕ → ℕ) (n : ℕ) (z : ℂ) : ℂ :=
  (Exp.f c)^[i n] ((r n : ℂ) * z) / (r n : ℂ)

abbrev rescaledIterate_type := ℂ → (ℕ → ℝ) → (ℕ → ℕ) → ℕ → ℂ → ℂ

/-- The rescaled singular orbit at a possibly varying time. -/
def rescaledOrbit (c : ℂ) (r : ℕ → ℝ) (i : ℕ → ℕ) (n : ℕ) : ℂ :=
  Exp.a c (i n) / (r n : ℂ)

abbrev rescaledOrbit_type := ℂ → (ℕ → ℝ) → (ℕ → ℕ) → ℕ → ℂ

/-- A single positive lower bound is required along the fixed ultrafilter for each
time sequence. The bound can depend on that sequence. -/
def effectiveTimes (c : ℂ) (U : Limits.FreeUltrafilter) (r : ℕ → ℝ) : Set (ℕ → ℕ) :=
  {i | ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in Limits.freeFilter U,
    ENNReal.ofReal (δ * r n) ≤ Exp.b c (i n)}

abbrev effectiveTimes_type := ℂ → Limits.FreeUltrafilter → (ℕ → ℝ) → Set (ℕ → ℕ)

def rescaledIterate_zero_time_type : Prop :=
  ∀ (c : ℂ) (r : ℕ → ℝ) (n : ℕ), r n ≠ 0 →
    rescaledIterate c r (fun _ => 0) n = id

def rescaledIterate_zero_type : Prop :=
  ∀ (c : ℂ) (r : ℕ → ℝ) (i : ℕ → ℕ) (n : ℕ),
    rescaledIterate c r i n 0 = rescaledOrbit c r i n

def deriv_rescaledIterate_type : Prop :=
  ∀ (c : ℂ) (r : ℕ → ℝ) (i : ℕ → ℕ) (n : ℕ) (z : ℂ), r n ≠ 0 →
    deriv (rescaledIterate c r i n) z = deriv ((Exp.f c)^[i n]) ((r n : ℂ) * z)

def deriv_rescaledIterate_zero_type : Prop :=
  ∀ (c : ℂ) (r : ℕ → ℝ) (i : ℕ → ℕ) (n : ℕ), r n ≠ 0 →
    deriv (rescaledIterate c r i n) 0 = Exp.D c (i n)

def rescaledIterate_add_type : Prop :=
  ∀ (c : ℂ) (r : ℕ → ℝ) (i j : ℕ → ℕ) (n : ℕ), r n ≠ 0 →
    rescaledIterate c r (fun k => i k + j k) n =
      rescaledIterate c r i n ∘ rescaledIterate c r j n

/-- A shift in elapsed time leaves the index, scale and ultrafilter fixed. -/
def rescaledIterate_sub_comp_type : Prop :=
  ∀ (c : ℂ) (U : Limits.FreeUltrafilter) (r : ℕ → ℝ) (i j : ℕ → ℕ),
    IsScale U r → (∀ᶠ n in Limits.freeFilter U, i n ≤ j n) →
      ∀ᶠ n in Limits.freeFilter U, rescaledIterate c r j n =
        rescaledIterate c r (fun k => j k - i k) n ∘ rescaledIterate c r i n

def rescaledIterate_congr_type : Prop :=
  ∀ (c : ℂ) (U : Limits.FreeUltrafilter) (r : ℕ → ℝ) (i j : ℕ → ℕ),
    i =ᶠ[Limits.freeFilter U] j → rescaledIterate c r i =ᶠ[Limits.freeFilter U]
      rescaledIterate c r j

def zero_mem_effectiveTimes_type : Prop :=
  ∀ (c : ℂ) (U : Limits.FreeUltrafilter) (r : ℕ → ℝ),
    (fun _ => 0) ∈ effectiveTimes c U r

def mem_effectiveTimes_congr_type : Prop :=
  ∀ (c : ℂ) (U : Limits.FreeUltrafilter) (r : ℕ → ℝ) (i j : ℕ → ℕ),
    i =ᶠ[Limits.freeFilter U] j → (i ∈ effectiveTimes c U r ↔ j ∈ effectiveTimes c U r)

def mem_effectiveTimes_iff_type : Prop :=
  ∀ (c : ℂ) (U : Limits.FreeUltrafilter) (r : ℕ → ℝ) (i : ℕ → ℕ),
    IsScale U r → (i ∈ effectiveTimes c U r ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in Limits.freeFilter U,
        ∀ j : ℕ, 1 ≤ j → j ≤ i n → δ ≤ ‖rescaledOrbit c r (fun _ => j) n‖)

end Specs.YeChenExp.Scales
