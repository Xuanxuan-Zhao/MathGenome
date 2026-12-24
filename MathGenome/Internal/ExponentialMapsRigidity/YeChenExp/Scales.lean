import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Exp
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Limits

noncomputable section

open Filter Function
open scoped ENNReal Topology

namespace YeChenExp

/-- Positive scales tending to zero along the fixed free ultrafilter. -/
def IsScale (U : FreeUltrafilter) (r : ℕ → ℝ) : Prop :=
  (∀ n, 0 < r n) ∧ Tendsto r (freeFilter U) (𝓝 0)

/-- The time-`i n` iterate in the coordinates obtained by scaling by `r n`. -/
def rescaledIterate (c : ℂ) (r : ℕ → ℝ) (i : ℕ → ℕ) (n : ℕ) (z : ℂ) : ℂ :=
  (f c)^[i n] ((r n : ℂ) * z) / (r n : ℂ)

/-- The rescaled singular orbit at a varying time. -/
def rescaledOrbit (c : ℂ) (r : ℕ → ℝ) (i : ℕ → ℕ) (n : ℕ) : ℂ :=
  a c (i n) / (r n : ℂ)

/-- Effective times have an eventual lower bound for the minimum orbit modulus
in units of the given scale. -/
def effectiveTimes (c : ℂ) (U : FreeUltrafilter) (r : ℕ → ℝ) : Set (ℕ → ℕ) :=
  {i | ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in freeFilter U, ENNReal.ofReal (δ * r n) ≤ b c (i n)}

theorem rescaledIterate_zero_time (c : ℂ) (r : ℕ → ℝ) (n : ℕ) (hr : r n ≠ 0) :
    rescaledIterate c r (fun _ => 0) n = id := by
  have h : (r n : ℂ) ≠ 0 := by exact_mod_cast hr
  funext z
  simp [rescaledIterate, mul_div_cancel_left₀ _ h]

theorem rescaledIterate_zero (c : ℂ) (r : ℕ → ℝ) (i : ℕ → ℕ) (n : ℕ) :
    rescaledIterate c r i n 0 = rescaledOrbit c r i n := by
  simp [rescaledIterate, rescaledOrbit, a]

theorem deriv_rescaledIterate (c : ℂ) (r : ℕ → ℝ) (i : ℕ → ℕ) (n : ℕ) (z : ℂ)
    (hr : r n ≠ 0) :
    deriv (rescaledIterate c r i n) z = deriv ((f c)^[i n]) ((r n : ℂ) * z) := by
  have h : (r n : ℂ) ≠ 0 := by exact_mod_cast hr
  have hf : Differentiable ℂ (f c) := fun x =>
    ((Complex.hasDerivAt_exp x).const_mul c).differentiableAt
  have hin : HasDerivAt (fun w : ℂ => (r n : ℂ) * w) (r n : ℂ) z := by
    simpa using (hasDerivAt_id' z).const_mul (r n : ℂ)
  have hout := ((hf.iterate (i n)) ((r n : ℂ) * z)).hasDerivAt
  change deriv (fun w => (f c)^[i n] ((r n : ℂ) * w) / (r n : ℂ)) z = _
  simpa only [Function.comp_def, mul_div_cancel_right₀ _ h] using
    (((hout.comp z hin).div_const (r n : ℂ)).deriv)

theorem deriv_rescaledIterate_zero (c : ℂ) (r : ℕ → ℝ) (i : ℕ → ℕ) (n : ℕ)
    (hr : r n ≠ 0) :
    deriv (rescaledIterate c r i n) 0 = D c (i n) := by
  simpa only [mul_zero, D] using deriv_rescaledIterate c r i n 0 hr

theorem rescaledIterate_add (c : ℂ) (r : ℕ → ℝ) (i j : ℕ → ℕ) (n : ℕ)
    (hr : r n ≠ 0) :
    rescaledIterate c r (fun k => i k + j k) n =
      rescaledIterate c r i n ∘ rescaledIterate c r j n := by
  have h : (r n : ℂ) ≠ 0 := by exact_mod_cast hr
  funext z
  simp [rescaledIterate, Function.iterate_add_apply, mul_div_cancel₀ _ h]

theorem rescaledIterate_sub_comp (c : ℂ) (U : FreeUltrafilter) (r : ℕ → ℝ)
    (i j : ℕ → ℕ) (hr : IsScale U r) (hij : ∀ᶠ n in freeFilter U, i n ≤ j n) :
    ∀ᶠ n in freeFilter U, rescaledIterate c r j n =
      rescaledIterate c r (fun k => j k - i k) n ∘ rescaledIterate c r i n := by
  filter_upwards [hij] with n hn
  funext z
  simpa only [rescaledIterate, Nat.sub_add_cancel hn] using
    congrFun (rescaledIterate_add c r (fun k => j k - i k) i n (hr.1 n).ne') z

theorem rescaledIterate_congr (c : ℂ) (U : FreeUltrafilter) (r : ℕ → ℝ) (i j : ℕ → ℕ)
    (hij : i =ᶠ[freeFilter U] j) :
    rescaledIterate c r i =ᶠ[freeFilter U] rescaledIterate c r j :=
  hij.mono fun n hn => by
    funext z
    simp [rescaledIterate, hn]

theorem zero_mem_effectiveTimes (c : ℂ) (U : FreeUltrafilter) (r : ℕ → ℝ) :
    (fun _ => 0) ∈ effectiveTimes c U r := by
  refine ⟨1, zero_lt_one, Eventually.of_forall fun n => ?_⟩
  simp [b]

theorem mem_effectiveTimes_congr (c : ℂ) (U : FreeUltrafilter) (r : ℕ → ℝ)
    (i j : ℕ → ℕ) (hij : i =ᶠ[freeFilter U] j) :
    i ∈ effectiveTimes c U r ↔ j ∈ effectiveTimes c U r := by
  constructor
  · rintro ⟨δ, hδ, h⟩
    exact ⟨δ, hδ, (h.and hij).mono fun n ⟨hn, heq⟩ => heq ▸ hn⟩
  · rintro ⟨δ, hδ, h⟩
    exact ⟨δ, hδ, (h.and hij.symm).mono fun n ⟨hn, heq⟩ => heq ▸ hn⟩

/-- Every positive time through an effective time has rescaled modulus bounded below
by a single positive constant along the chosen ultrafilter. -/
theorem mem_effectiveTimes_iff (c : ℂ) (U : FreeUltrafilter) (r : ℕ → ℝ) (i : ℕ → ℕ)
    (hr : IsScale U r) :
    i ∈ effectiveTimes c U r ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in freeFilter U,
        ∀ j : ℕ, 1 ≤ j → j ≤ i n → δ ≤ ‖rescaledOrbit c r (fun _ => j) n‖ := by
  change (∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in freeFilter U, ENNReal.ofReal (δ * r n) ≤ b c (i n)) ↔ _
  refine exists_congr fun δ => and_congr_right fun _ => eventually_congr ?_
  exact Eventually.of_forall fun n => by
    simp only [b, Finset.le_inf_iff, Finset.mem_Icc, and_imp,
      ENNReal.ofReal_le_ofReal_iff (norm_nonneg _), rescaledOrbit, norm_div,
      Complex.norm_real, Real.norm_of_nonneg (hr.1 n).le, le_div_iff₀ (hr.1 n)]

end YeChenExp
