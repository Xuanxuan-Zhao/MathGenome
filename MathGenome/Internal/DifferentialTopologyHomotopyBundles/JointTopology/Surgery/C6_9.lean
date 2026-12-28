import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C6_9
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCharacter
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SWhiteheadMoves
import Mathlib.Tactic.NoncommRing

namespace JointTopology.Surgery.C6_9
open KTheoryFoundations
open scoped MonoidAlgebra
universe u
variable {G : Type u} [Group G]

private lemma inverse_identity {R : Type u} [Ring R] (x : R) (hx : x ^ 5 = 1) :
    (1 - x - x^4) * (1 - x^2 - x^3) = 1 ∧
    (1 - x^2 - x^3) * (1 - x - x^4) = 1 := by
  have h : 1 + (x^5 - 1) * (x + x^2) = 1 := by rw [hx, sub_self, zero_mul, add_zero]
  constructor <;> refine Eq.trans ?_ h <;> noncomm_ring

private lemma fifthRoot_norm :
    ‖1 - Complex.exp (2 * Real.pi * Complex.I / 5) -
      (Complex.exp (2 * Real.pi * Complex.I / 5))⁻¹‖ < 1 := by
  let θ := 2 * Real.pi / 5
  have he : 2 * Real.pi * Complex.I / 5 = (θ : ℂ) * Complex.I := by
    unfold θ
    push_cast
    ring
  have hv : 1 - Complex.exp (θ * Complex.I) - (Complex.exp (θ * Complex.I))⁻¹ =
      ((1 - 2 * Real.cos θ : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_cos,
      Complex.cos, neg_mul, Complex.exp_neg]
    push_cast
    ring
  have hp := Real.pi_pos
  have hpos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo (by
    unfold θ
    constructor <;> linarith)
  have hlt : Real.cos θ < 1 / 2 := by
    rw [← Real.cos_pi_div_three]
    unfold θ
    apply Real.cos_lt_cos_of_nonneg_of_le_pi <;> linarith
  rw [he, hv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  linarith

theorem whitehead_example : Expected.Example.{u} := by
  intro G inst t hc ht
  have ht5 : t ^ 5 = 1 := by rw [← hc, pow_card_eq_one']
  have hi : t⁻¹ = t ^ 4 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ', ht5])
  let x : ℤ[G] := MonoidAlgebra.single t 1
  have hx : x ^ 5 = 1 := by
    unfold x
    rw [MonoidAlgebra.single_pow, ht5, one_pow]
    rfl
  obtain ⟨hab, hba⟩ := inverse_identity x hx
  let a : (ℤ[G])ˣ := ⟨_, _, hab, hba⟩
  have ha : a.val = 1 - MonoidAlgebra.single t 1 - MonoidAlgebra.single t⁻¹ 1 := by
    change 1 - x - x^4 = _
    rw [hi]
    simp only [x, MonoidAlgebra.single_pow, one_pow]
  refine ⟨a, ha, ?_, ?_⟩
  · change 1 - x^2 - x^3 = _
    simp only [x, MonoidAlgebra.single_pow, one_pow]
  obtain ⟨ρ, f, _, χ, hz, hf, _, _, _, _, _, hu⟩ :=
    SCharacter.exists_character t hc ht
  let w := WhiteheadGroup.mk G (KOne.of (StableGL.ofUnit ℤ[G] a))
  have hlt : (χ w).val < 1 := by
    unfold w
    rw [hu, ha, map_sub, map_sub, map_one, hf, hf, Int.cast_one, one_mul, one_mul,
      map_inv, Units.val_inv_eq_inv_val, hz]
    exact fifthRoot_norm
  have hn (n : ℕ) (hn : 0 < n) : w ^ n ≠ 1 := by
    intro he
    have he' := congrArg χ he
    rw [map_pow, map_one] at he'
    have he'' : (χ w).val ^ n = 1 := congrArg Subtype.val he'
    exact (pow_lt_one₀ (χ w).property.le hlt hn.ne').ne he''
  refine ⟨hn, fun hr => hn 1 (by decide) ?_⟩
  have he := Whitehead.matrixClass_eq_one_of_reducesToIdentity hr
  rw [Whitehead.matrixClass, StableGL.ofFinite_unitDiagonal] at he
  rw [pow_one]
  exact he

end JointTopology.Surgery.C6_9
