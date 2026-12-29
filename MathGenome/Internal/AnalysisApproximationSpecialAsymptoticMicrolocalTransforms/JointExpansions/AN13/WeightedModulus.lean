import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.WeightedModulus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace JointExpansions.AN13

theorem intervalPoint_weightedSample (r : ℕ) (t : ℝ) (x : SymmInterval) (h : ℝ)
    (ha : weightedAdmissible r t x h) (i : ℕ) (hi : i ≤ r) :
    let z := x.val + ((i : ℝ) - r / 2) * h * endpointWeight x
    (intervalPoint z).val = z := by
  intro z
  have hw := mul_nonneg ha.1.le (show 0 ≤ endpointWeight x from Real.sqrt_nonneg _)
  have hlo := mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hw
  have hhi := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hi) hw
  have hz : z ∈ Set.Icc (-1 : ℝ) 1 := by
    dsimp [z]
    constructor
    · linarith only [ha.2.2.1.1, hlo]
    · linarith only [ha.2.2.2.2, hhi]
  unfold intervalPoint
  rw [Set.projIcc_of_mem _ hz]

theorem weightedAdmissible_endpoints (r : ℕ) (t : ℝ) (x : SymmInterval) (h : ℝ)
    (hp : 0 < h) (ht : h ≤ t) (hx : x.val = -1 ∨ x.val = 1) :
    weightedAdmissible r t x h ∧ h * endpointWeight x = 0 := by
  have hw : endpointWeight x = 0 := by
    rcases hx with hx | hx <;> simp [endpointWeight, hx]
  simp only [weightedAdmissible, hw, mul_zero, zero_div, sub_zero, add_zero]
  exact ⟨⟨hp, ht, x.property, x.property⟩, True.intro⟩

variable {𝕂 : Type*} [RCLike 𝕂]

private theorem cancelSum (r : ℕ) (hr : 1 ≤ r) (c : 𝕂) :
    (∑ i ∈ Finset.range (r + 1), (-1 : 𝕂) ^ (r - i) * (r.choose i : 𝕂) * c) = 0 := by
  rw [← Finset.sum_mul]
  have he := add_pow (1 : 𝕂) (-1) r
  simp only [add_neg_cancel, zero_pow (Nat.ne_of_gt hr), one_pow, one_mul] at he
  rw [← he, zero_mul]

theorem weightedDiff_zero_step (r : ℕ) (hr : 1 ≤ r) (f : C(SymmInterval, 𝕂))
    (x : SymmInterval) (h : ℝ) (hw : h * endpointWeight x = 0) :
    weightedDiff r f x h = 0 := by
  simp only [weightedDiff, mul_assoc _ h (endpointWeight x), hw, mul_zero, add_zero]
  exact cancelSum r hr _

theorem weightedDiff_norm_le (r : ℕ) (f : C(SymmInterval, 𝕂)) (x : SymmInterval) (h : ℝ) :
    ‖weightedDiff r f x h‖ ≤ 2 ^ r * ‖f‖ := by
  unfold weightedDiff
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ) * ‖f‖ := by
      apply Finset.sum_le_sum
      intro i _
      simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, RCLike.norm_natCast]
      exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (Nat.cast_nonneg _)
    _ = _ := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]

theorem weightedModulus_one (f : C(SymmInterval, 𝕂)) (t : ℝ) :
    weightedModulus 1 f t = firstWeightedModulus f t := by
  have hd (x : SymmInterval) (h : ℝ) : weightedDiff 1 f x h =
      f (intervalPoint (x.val + h * endpointWeight x / 2)) -
      f (intervalPoint (x.val - h * endpointWeight x / 2)) := by
    have hl : x.val + ((0 : ℝ) - 1 / 2) * h * endpointWeight x =
        x.val - h * endpointWeight x / 2 := by ring
    have hu : x.val + ((1 : ℝ) - 1 / 2) * h * endpointWeight x =
        x.val + h * endpointWeight x / 2 := by ring
    simp only [weightedDiff, Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_one,
      Nat.cast_zero, hl, hu]
    simp [sub_eq_add_neg, add_comm]
  simp only [weightedModulus, weightedValues, firstWeightedModulus, hd]

private theorem weightedValues_nonempty (r : ℕ) (f : C(SymmInterval, 𝕂)) (t : ℝ)
    (ht : 0 < t) : (weightedValues r f t).Nonempty := by
  let x : SymmInterval := ⟨1, neg_le_self zero_le_one, le_rfl⟩
  exact ⟨_, x, t, (weightedAdmissible_endpoints r t x t ht le_rfl (.inr rfl)).1, rfl⟩

private theorem weightedValues_upper (r : ℕ) (f : C(SymmInterval, 𝕂)) (t : ℝ) :
    2 ^ r * ‖f‖ ∈ upperBounds (weightedValues r f t) := by
  rintro _ ⟨x, h, _, rfl⟩
  exact weightedDiff_norm_le r f x h

theorem weightedModulus_isLUB (r : ℕ) (f : C(SymmInterval, 𝕂)) (t : ℝ) (ht : 0 < t) :
    IsLUB (weightedValues r f t) (weightedModulus r f t) :=
  isLUB_csSup (weightedValues_nonempty r f t ht) ⟨_, weightedValues_upper r f t⟩

theorem weightedModulus_le (r : ℕ) (f : C(SymmInterval, 𝕂)) (t : ℝ) (ht : 0 < t) :
    weightedModulus r f t ≤ 2 ^ r * ‖f‖ :=
  (weightedModulus_isLUB r f t ht).2 (weightedValues_upper r f t)

theorem weightedModulus_add_le (r : ℕ) (f g : C(SymmInterval, 𝕂)) (t : ℝ) (ht : 0 < t) :
    weightedModulus r (f + g) t ≤ weightedModulus r f t + weightedModulus r g t := by
  apply (weightedModulus_isLUB r (f + g) t ht).2
  rintro _ ⟨x, h, ha, rfl⟩
  have hd : weightedDiff r (f + g) x h = weightedDiff r f x h + weightedDiff r g x h := by
    simp only [weightedDiff, ContinuousMap.add_apply, mul_add, Finset.sum_add_distrib]
  rw [hd]
  exact (norm_add_le _ _).trans (add_le_add
    ((weightedModulus_isLUB r f t ht).1 ⟨x, h, ha, rfl⟩)
    ((weightedModulus_isLUB r g t ht).1 ⟨x, h, ha, rfl⟩))

theorem weightedModulus_const (r : ℕ) (hr : 1 ≤ r) (c : 𝕂) (t : ℝ) (ht : 0 < t) :
    weightedModulus r (ContinuousMap.const SymmInterval c) t = 0 := by
  let f := ContinuousMap.const SymmInterval c
  have hz : ∀ y ∈ weightedValues r f t, y = 0 := by
    rintro _ ⟨x, h, _, rfl⟩
    have hd : weightedDiff r f x h = 0 := cancelSum r hr c
    rw [hd, norm_zero]
  have hs := weightedModulus_isLUB r f t ht
  obtain ⟨y, hy⟩ := weightedValues_nonempty r f t ht
  exact le_antisymm (hs.2 fun z h => (hz z h).le) ((hz y hy).ge.trans (hs.1 hy))

end JointExpansions.AN13
