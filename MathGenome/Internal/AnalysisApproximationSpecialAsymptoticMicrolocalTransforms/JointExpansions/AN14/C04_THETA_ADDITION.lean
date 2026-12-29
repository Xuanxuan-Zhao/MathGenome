import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C04_THETA_PRODUCT
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C04_THETA_ADDITION

noncomputable section
open Complex
open scoped Real
namespace JointExpansions.AN14
namespace Addition

private abbrev Pair := ℤ × ℤ

-- The two cosets of the image of (a,b) ↦ (a+b,a-b).
private def indices (d : ℤ) : Pair ⊕ Pair ≃ Pair where
  toFun := Sum.elim (fun p => (p.1 + p.2, p.1 - p.2))
    (fun p => (p.1 + p.2 + 1 - d, p.1 - p.2 - d))
  invFun p := if (p.1 + p.2) % 2 = 0 then .inl ((p.1 + p.2) / 2, (p.1 - p.2) / 2)
    else .inr ((p.1 + p.2 - 1) / 2 + d, (p.1 - p.2 - 1) / 2)
  left_inv := by
    rintro (⟨a,b⟩|⟨a,b⟩)
    · simp only [Sum.elim_inl]
      erw [ite_eq_left (by omega)]
      congr 2 <;> omega
    · simp only [Sum.elim_inr]
      erw [ite_eq_right (by omega)]
      congr 2 <;> omega
  right_inv := by
    rintro ⟨j,k⟩
    dsimp only; split_ifs <;> simp only [Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] <;> omega

private lemma splitProduct (d : ℤ) {f g : ℤ → ℂ}
    (hf : Summable f) (hg : Summable g) (u v w t : ℤ → ℂ)
    (he : ∀ a b, f (a+b) * g (a-b) = u a * v b)
    (ho : ∀ a b, f (a+b+1-d) * g (a-b-d) = -(w a * t b)) :
    (∑' j, f j) * (∑' j, g j) =
    (∑' j, u j) * (∑' j, v j) - (∑' j, w j) * (∑' j, t j) := by
  let F : Pair → ℂ := fun p => f p.1 * g p.2
  have hs : Summable F := summable_mul_of_summable_norm hf.norm hg.norm
  have h := (indices d).summable_iff.mpr hs
  erw [hf.tsum_mul_tsum hg hs, ← (indices d).tsum_eq F,
    Summable.tsum_sum (h.comp_injective Sum.inl_injective)
      (h.comp_injective Sum.inr_injective)]
  erw [(h.comp_injective Sum.inl_injective).tsum_prod,
    (h.comp_injective Sum.inr_injective).tsum_prod]
  change (∑' a, ∑' b, f (a+b) * g (a-b)) +
    (∑' a, ∑' b, f (a+b+1-d) * g (a-b-d)) = _
  simp only [he, ho, tsum_neg, tsum_mul_left, tsum_mul_right]
  rw [sub_eq_add_neg]

private lemma point {f : ℂ → ℂ → ℤ → ℂ} (hn : ThetaNormal f)
    {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) : Summable (f τ z) := by
  obtain ⟨b,hb,h⟩ := hn {(τ,z)} isCompact_singleton (by simp [hτ])
  exact .of_norm_bounded hb (h (τ,z) (by simp))

private def wave (τ z s : ℂ) (j : ℤ) :=
  exp (π * I * τ * (j + s : ℂ)^2 + 2 * I * (j + s : ℂ) * z)

private lemma fourTerm (τ z : ℂ) (j : ℤ) :
    theta3Term τ (z + π / 2) j = (-1 : ℂ)^j * wave τ z 0 j := by
  rw [theta3Term, nome, wave, ← exp_pi_mul_I, ← exp_int_mul, ← exp_int_mul,
    Int.cast_pow, ← exp_add, ← exp_add]
  congr 1
  ring

private lemma oneTerm (τ z : ℂ) (j : ℤ) :
    theta1Term τ z j = (-1 : ℂ)^j * wave τ z (1/2) j := by
  rw [theta1Term, wave, mul_assoc, ← exp_add]
  congr 2
  ring

private lemma sign (j k : ℤ) (u v : ℂ) :
    (-1 : ℂ)^j * u * ((-1 : ℂ)^k * v) =
      (if (j+k)%2 = 0 then 1 else -1 : ℂ) * (u*v) := by
  rw [mul_mul_mul_comm, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
    neg_one_zpow_eq_ite]
  simp only [Int.even_iff]

private def A (τ z : ℂ) := ∑' j, wave (2*τ) (2*z) 0 j
private def B (τ z : ℂ) := ∑' j, wave (2*τ) (2*z) (1/2) j

private lemma four {τ : ℂ} (hτ : 0 < τ.im) (x y : ℂ) :
    theta4 τ (x+y) * theta4 τ (x-y) = A τ x * A τ y - B τ x * B τ y := by
  apply splitProduct 0 (point theta_normal.2.2.2 hτ (x+y))
    (point theta_normal.2.2.2 hτ (x-y))
    (wave (2*τ) (2*x) 0) (wave (2*τ) (2*y) 0)
    (wave (2*τ) (2*x) (1/2)) (wave (2*τ) (2*y) (1/2))
  · intro a b
    rw [fourTerm, fourTerm, sign, ite_eq_left (by omega), one_mul]
    simp only [wave, ← exp_add, Int.cast_add, Int.cast_sub]
    congr 1
    ring
  · intro a b
    rw [fourTerm, fourTerm, sign, ite_eq_right (by omega), neg_one_mul]
    simp only [wave, ← exp_add, Int.cast_add, Int.cast_sub, Int.cast_one, Int.cast_zero]
    congr 2
    ring

private lemma one {τ : ℂ} (hτ : 0 < τ.im) (x y : ℂ) :
    theta1 τ (x+y) * theta1 τ (x-y) = A τ x * B τ y - B τ x * A τ y := by
  rw [theta1, theta1, mul_mul_mul_comm, neg_mul_neg, I_mul_I, neg_one_mul,
    neg_eq_iff_eq_neg, neg_sub]
  apply splitProduct 1 (point theta_normal.1 hτ (x+y))
    (point theta_normal.1 hτ (x-y))
    (wave (2*τ) (2*x) (1/2)) (wave (2*τ) (2*y) 0)
    (wave (2*τ) (2*x) 0) (wave (2*τ) (2*y) (1/2))
  · intro a b
    rw [oneTerm, oneTerm, sign, ite_eq_left (by omega), one_mul]
    simp only [wave, ← exp_add, Int.cast_add, Int.cast_sub]
    congr 1
    ring
  · intro a b
    rw [oneTerm, oneTerm, sign, ite_eq_right (by omega), neg_one_mul]
    simp only [wave, ← exp_add, Int.cast_add, Int.cast_sub, Int.cast_one]
    congr 2
    ring

private lemma sqOne {τ : ℂ} (hτ : 0 < τ.im) (x : ℂ) :
    theta1 τ x ^ 2 = A τ x * B τ 0 - B τ x * A τ 0 := by
  simpa only [add_zero, sub_zero, pow_two] using one hτ x 0

private lemma sqFour {τ : ℂ} (hτ : 0 < τ.im) (x : ℂ) :
    theta4 τ x ^ 2 = A τ x * A τ 0 - B τ x * B τ 0 := by
  simpa only [add_zero, sub_zero, pow_two] using four hτ x 0

end Addition

theorem thetaAddition : Specs.thetaAddition := by
  intro τ hτ x y
  rw [Addition.one hτ, Addition.sqFour hτ, Addition.sqOne hτ, Addition.sqFour hτ,
    Addition.sqFour hτ, Addition.sqOne hτ]
  ring

end JointExpansions.AN14
