import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.Scheme
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.RealMethod
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.BernsteinToK
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace JointExpansions.AN13

variable {𝕜 : Type*} [RCLike 𝕜]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (S : Scheme 𝕜 X) (i : InterpolationInclusion 𝕜 Y X)

private theorem nearLevel (inc : ∀ n, S.V n ⊆ Set.range i.val)
    (f : X) (n : ℕ+) :
    ∃ y : Y, i.val y ∈ S.V n ∧ ‖f - i.val y‖ ≤ 2 * schemeError S n f := by
  have ne : (S.V n).Nonempty := ⟨0, S.zero_mem n⟩
  change ∃ y : Y, i.val y ∈ S.V n ∧ ‖f - i.val y‖ ≤ 2 * Metric.infDist f (S.V n)
  rcases (Metric.infDist_nonneg (x := f) (s := S.V n)).eq_or_lt with h | h
  · have hf := ((S.closed n).mem_iff_infDist_zero ne).mpr h.symm
    obtain ⟨y, hy⟩ := inc n hf
    exact ⟨y, hy.symm ▸ hf, by rw [hy, ← h]; simp⟩
  · obtain ⟨x, hx, hd⟩ := (Metric.infDist_lt_iff (x := f) (r := 2 * Metric.infDist f (S.V n))
      ne).mp (by linarith)
    obtain ⟨y, rfl⟩ := inc n hx
    exact ⟨y, hx, by rw [← dist_eq_norm]; exact hd.le⟩

private theorem levelNorm (r B : ℝ) (hB : 0 < B)
    (bern : ∀ (n : ℕ+) (y : Y), i.val y ∈ S.V n →
      ‖y‖ ≤ B * (n.val : ℝ) ^ r * ‖i.val y‖)
    (f : X) (g : ℕ → Y) (hg : ∀ j, i.val (g j) ∈ S.V (2 ^ j))
    (he : ∀ j, ‖f - i.val (g j)‖ ≤ 2 * schemeError S (2 ^ j) f) (k : ℕ) :
    ‖g k‖ ≤ 3 * B * ‖f‖ + ∑ m ∈ Finset.range k,
      4 * B * (S.κ.val : ℝ) ^ r * (2 : ℝ) ^ (((m : ℝ) + 1) * r) *
        schemeError S (2 ^ m) f := by
  induction k with
  | zero =>
    have h := norm_le_norm_sub_add (i.val (g 0)) f
    rw [norm_sub_rev] at h
    have h0 : ‖i.val (g 0)‖ ≤ 3 * ‖f‖ := by
      linarith [he 0, schemeError_le_norm S f (2 ^ 0)]
    refine (bern _ _ (hg 0)).trans ?_
    simp
    linarith [mul_le_mul_of_nonneg_left h0 hB.le]
  | succ m ih =>
    have hmn : (2 : ℕ+) ^ m ≤ 2 ^ (m+1) := by
      change ((2 ^ m : ℕ+).val) ≤ (2 ^ (m+1) : ℕ+).val
      simp only [PNat.pow_coe]
      exact Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    have hmem : i.val (g (m+1) - g m) ∈ S.V (S.κ * 2 ^ (m+1)) := by
      rw [map_sub, sub_eq_add_neg]
      apply S.add_mem _ (hg _)
      simpa using S.smul_mem _ (-1 : 𝕜) (by simp) (S.nested hmn (hg m))
    have hd : ‖i.val (g (m+1) - g m)‖ ≤ 4 * schemeError S (2 ^ m) f := by
      rw [map_sub, ← dist_eq_norm]
      refine (dist_triangle _ f _).trans ?_
      rw [dist_comm _ f, dist_eq_norm, dist_eq_norm]
      linarith [he (m+1), he m, schemeError_antitone S f hmn]
    rw [Finset.sum_range_succ, ← add_assoc]
    refine (norm_le_insert' _ (g m)).trans (add_le_add ih ((bern _ _ hmem).trans ?_))
    refine (mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq ?_
    have hp : ((S.κ * 2 ^ (m+1) : ℕ+).val : ℝ) =
        (S.κ.val : ℝ) * (2 : ℝ) ^ (m+1) := by simp
    rw [hp, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast
    ring

private theorem weightIdentity (k m r s : ℝ) :
    (2 : ℝ) ^ (-(k * (r-s))) * 2 ^ ((m+1)*r) =
      2 ^ s * (2 ^ (-((k-(m+1))*(r-s))) * 2 ^ (m*s)) := by
  simp only [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 1
  ring

private theorem weightedBound (r B s D F : ℝ) (hB : 0 < B) (hD : 0 ≤ D) (hF : 0 ≤ F)
    (E : ℕ → ℝ) (hE : ∀ j, 0 ≤ E j) (k : ℕ) :
    let C := 2 + 3 * B + D * (2 : ℝ) ^ s
    let a := fun j : ℕ => (2 : ℝ) ^ ((j : ℝ) * s) * E j
    (2 : ℝ) ^ ((k : ℝ) * s) * (2 * E k + 2 ^ (-((k : ℝ) * r)) *
      (3 * B * F + ∑ m ∈ Finset.range k, D * 2 ^ (((m : ℝ) + 1) * r) * E m)) ≤
      C * (a k + 2 ^ (-((k : ℝ) * (r - s))) * F +
        ∑ m ∈ Finset.range k, (2 : ℝ) ^ (-(((k : ℝ) - (m + 1 : ℝ)) * (r - s))) * a m) := by
  intro C a
  have h : 0 ≤ D * (2 : ℝ) ^ s := by positivity
  have h₂ : 2 ≤ C := by unfold C; linarith
  have h₃ : 3 * B ≤ C := by unfold C; linarith
  have h₄ : D * (2 : ℝ) ^ s ≤ C := by unfold C; linarith
  have ha (j : ℕ) : 0 ≤ a j := mul_nonneg (by positivity) (hE j)
  rw [mul_add, ← mul_assoc _ ((2 : ℝ) ^ (-((k : ℝ) * r))),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    show (k : ℝ) * s + -(k * r) = -(k * (r-s)) by ring,
    mul_add _ (3 * B * F), ← add_assoc, mul_add C, mul_add C,
    Finset.mul_sum, Finset.mul_sum]
  refine add_le_add (add_le_add ?_ ?_) (Finset.sum_le_sum ?_)
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_right h₂ (ha k)
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_right h₃ (by positivity)
  · intro m _
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h₄
      (mul_nonneg (by positivity) (ha m)))
    dsimp [a]
    rw [← mul_assoc, mul_left_comm _ D, weightIdentity]
    ring

/-- Bernstein's estimate on a possibly nonlinear scheme controls the dyadic
K-functional, with a constant uniform in the input and the scale. -/
theorem bernsteinToK (S : Scheme 𝕜 X) (i : InterpolationInclusion 𝕜 Y X)
    (r B s : ℝ) (_hr : 0 < r) (hB : 0 < B) (_hs : 0 < s) (_hsr : s < r)
    (inc : ∀ n, S.V n ⊆ Set.range i.val)
    (bern : ∀ (n : ℕ+) (y : Y), i.val y ∈ S.V n →
      ‖y‖ ≤ B * (n.val : ℝ) ^ r * ‖i.val y‖) :
    let C := 2 + 3 * B + 4 * B * (S.κ.val : ℝ) ^ r * (2 : ℝ) ^ s
    0 < C ∧ ∀ (f : X) (k : ℕ),
      let a := fun j : ℕ => (2 : ℝ) ^ ((j : ℝ) * s) * schemeError S (2 ^ j) f
      (2 : ℝ) ^ ((k : ℝ) * s) * kFunctional i f (2 ^ (-((k : ℝ) * r))) ≤
        C * (a k + 2 ^ (-((k : ℝ) * (r - s))) * ‖f‖ +
          ∑ m ∈ Finset.range k, (2 : ℝ) ^ (-(((k : ℝ) - (m + 1 : ℝ)) * (r - s))) * a m) := by
  intro C
  refine ⟨by unfold C; positivity, ?_⟩
  intro f k
  choose g hg he using fun j : ℕ => nearLevel S i inc f (2 ^ j)
  have ht : 0 ≤ (2 : ℝ) ^ (-((k : ℝ) * r)) := by positivity
  refine le_trans (mul_le_mul_of_nonneg_left
    ((kFunctional_le_cost i f ht (g k)).trans (add_le_add (he k)
      (mul_le_mul_of_nonneg_left (levelNorm S i r B hB bern f g hg he k) ht)))
    (by positivity)) ?_
  exact weightedBound r B s (4 * B * (S.κ.val : ℝ) ^ r) ‖f‖ hB (by positivity)
    (norm_nonneg _) (fun j => schemeError S (2 ^ j) f) (fun _ => Metric.infDist_nonneg) k

end JointExpansions.AN13
