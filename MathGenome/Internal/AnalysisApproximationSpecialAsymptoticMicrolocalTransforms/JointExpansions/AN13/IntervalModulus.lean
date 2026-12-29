import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.IntervalModulus
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.Linarith

namespace JointExpansions.AN13

noncomputable abbrev uniformIntervalModulus := @intervalModulus

variable {E : Type} [NormedAddCommGroup E] {a b : ℝ} (f : ℝ → E)
  (hf : ContinuousOn f (Set.Icc a b)) {δ x y : ℝ}

include hf in
theorem norm_sub_le_intervalModulus (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b)
    (h : |x - y| ≤ δ) : ‖f x - f y‖ ≤ intervalModulus a b f δ := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine le_csSup ⟨C + C, ?_⟩ ⟨x, hx, y, hy, h, rfl⟩
  rintro r ⟨u, hu, v, hv, -, rfl⟩
  exact (norm_sub_le _ _).trans (add_le_add (hC u hu) (hC v hv))

include hf in
theorem intervalModulus_nonneg (hab : a ≤ b) (hd : 0 ≤ δ) :
    0 ≤ intervalModulus a b f δ := by
  have ha : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  exact (norm_nonneg _).trans (norm_sub_le_intervalModulus f hf ha ha (by simpa using hd))

include hf in
private theorem subdivision_ordered (hab : a < b) (hd : 0 < δ)
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (hxy : x ≤ y) :
    ‖f x - f y‖ ≤ (1 + |x - y| / δ) * intervalModulus a b f δ := by
  let w := intervalModulus a b f δ
  have hw : 0 ≤ w := intervalModulus_nonneg f hf hab.le hd.le
  -- Peel off a piece of length δ until only a short final piece remains.
  have chain (n : ℕ) (u : ℝ) (hu : u ∈ Set.Icc a b) (huy : u ≤ y)
      (hlen : y - u ≤ (n : ℝ) * δ) : ‖f u - f y‖ ≤ (n : ℝ) * w := by
    induction n generalizing u with
    | zero =>
      simp only [Nat.cast_zero, zero_mul] at hlen
      have : u = y := by linarith
      simp [this]
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul] at hlen ⊢
      by_cases h : y - u ≤ δ
      · have hshort : |u - y| ≤ δ := by rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huy)]
        exact (norm_sub_le_intervalModulus f hf hu hy hshort).trans
          (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hw))
      have hv : u + δ ∈ Set.Icc a b :=
        ⟨by linarith [hu.1], by linarith [hy.2]⟩
      have hstep : ‖f u - f (u + δ)‖ ≤ w :=
        norm_sub_le_intervalModulus f hf hu hv (by simp [abs_of_pos hd])
      rw [add_comm]
      exact (norm_sub_le_norm_sub_add_norm_sub (f u) (f (u + δ)) (f y)).trans
        (add_le_add hstep (ih _ hv (by linarith) (by linarith)))
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
  let r := (y - x) / δ
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr hxy) hd.le
  refine (chain (⌊r⌋₊ + 1) x hx hxy ?_).trans (mul_le_mul_of_nonneg_right ?_ hw)
  · rw [Nat.cast_succ]
    exact (div_le_iff₀ hd).mp (Nat.lt_floor_add_one r).le
  · rw [Nat.cast_succ, add_comm]
    exact add_le_add_right (Nat.floor_le hr) _

theorem norm_sub_le_intervalModulus_mul {E : Type} [NormedAddCommGroup E]
    {a b : ℝ} (hab : a < b) (f : ℝ → E) (hf : ContinuousOn f (Set.Icc a b))
    {δ : ℝ} (hd : 0 < δ) {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    ‖f x - f y‖ ≤ (1 + |x - y| / δ) * intervalModulus a b f δ := by
  rcases le_total x y with h | h
  · exact subdivision_ordered f hf hab hd hx hy h
  · rw [norm_sub_rev, abs_sub_comm]
    exact subdivision_ordered f hf hab hd hy hx h

end JointExpansions.AN13
