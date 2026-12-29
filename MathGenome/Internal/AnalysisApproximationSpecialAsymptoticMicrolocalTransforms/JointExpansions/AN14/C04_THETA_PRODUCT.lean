import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C04_THETA_PRODUCT
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.ThetaFactors
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

noncomputable section
open Complex
open scoped Real
namespace JointExpansions.AN14
namespace ThetaZeros

def Simple (f : ℂ → ℂ) (z : ℂ) := f z = 0 ∧ deriv f z ≠ 0

variable {f g a : ℂ → ℂ} {d z τ c : ℂ}

lemma times (ha : DifferentiableAt ℂ a z) (hn : a z ≠ 0) (hf : Simple f z) :
    Simple (fun w => a w * f w) z := by
  refine ⟨by simp [hf.1], ?_⟩
  rw [deriv_fun_mul ha (differentiableAt_of_deriv_ne_zero hf.2), hf.1, mul_zero, zero_add]
  exact mul_ne_zero hn hf.2

lemma translate (ha : Differentiable ℂ a) (hn : ∀ w, a w ≠ 0)
    (he : ∀ w, g (w + d) = a w * f w) (w : ℂ) :
    Simple g (w + d) = Simple f w := by
  have eq : (fun x => g (x + d)) = fun x => a x * f x := funext he
  unfold Simple
  rw [← deriv_comp_add_const, eq, he]
  apply propext
  refine ⟨fun H => ?_, times (ha w) (hn w)⟩
  have ht := times (f := fun x => a x * f x) ((ha w).inv (hn w)) (inv_ne_zero (hn w)) H
  rw [show (fun x => a⁻¹ x * (a x * f x)) = f from funext fun x => inv_mul_cancel_left₀ (hn x) _] at ht
  exact ht

lemma shiftClass (hf : Specs.simpleClass τ c f) (ha : Differentiable ℂ a)
    (hn : ∀ w, a w ≠ 0) (he : ∀ w, g (w + d) = a w * f w) :
    Specs.simpleClass τ (c + d) g := by
  intro z
  obtain ⟨w, rfl⟩ : ∃ w, z = w + d := ⟨z - d, by ring⟩
  have hz : g (w + d) = 0 ↔ f w = 0 := by simp [he, hn]
  constructor
  · rw [hz, (hf w).1]
    constructor <;> rintro ⟨m,n,h⟩ <;> exact ⟨m,n,by linear_combination h⟩
  · intro h
    have hw := hz.mp h
    have hs : Simple g (w + d) := (translate ha hn he w).symm ▸
      (show Simple f w from ⟨hw, (hf w).2 hw⟩)
    exact hs.2

lemma factorization (h : 0 < τ.im) (z : ℂ) :
    theta1 τ z = (2 * quarterNome τ * Triple.value (nome τ ^ 2) (nome τ ^ 2) (thetaX z)) *
      sin z := by
  have H := Triple.evenUniform (Triple.small (nome_small h)) thetaX
    (by unfold thetaX; fun_prop) (fun _ => exp_ne_zero _)
  rw [(theta1Product h).2, (H.hasProd (Set.mem_univ z)).tprod_eq]
  ring

lemma base_ne {Q : ℂ} (h : ‖Q‖ < 1) : qProdInf Q Q ≠ 0 := by
  apply qProdInf_ne_zero h
  intro j
  rw [← pow_succ', sub_ne_zero]
  intro he
  have hl := pow_lt_one₀ (norm_nonneg Q) h (Nat.succ_ne_zero j)
  rw [← norm_pow, ← he, norm_one] at hl
  exact lt_irrefl _ hl

lemma origin (h : 0 < τ.im) : Simple (theta1 τ) 0 := by
  rw [show theta1 τ = _ from funext (factorization h)]
  have hQ := Triple.small (nome_small h)
  apply times
  · unfold Triple.value thetaX
    have hd := qProdInf_entire hQ
    have h₁ := hd.comp (show Differentiable ℂ
      (fun z : ℂ => nome τ ^ 2 * exp (2 * I * z)) by fun_prop)
    have h₂ := hd.comp (show Differentiable ℂ
      (fun z : ℂ => nome τ ^ 2 * (exp (2 * I * z))⁻¹) by
        exact differentiable_const _ |>.mul
          (Differentiable.inv (by fun_prop) (fun _ => exp_ne_zero _)))
    exact (differentiable_const _ |>.mul
      (((differentiable_const _).mul h₁).mul h₂)) 0
  · simp [Triple.value, thetaX, base_ne hQ, quarterNome, exp_ne_zero]
  · exact ⟨sin_zero, by rw [Complex.deriv_sin, cos_zero]; exact one_ne_zero⟩

lemma fromFactor (h : 0 < τ.im)
    (hz : qProdInf (nome τ ^ 2 * thetaX z) (nome τ ^ 2) = 0) :
    ∃ m n : ℤ, z = m * (π : ℂ) + n * (π * τ) := by
  have hx : ¬ ∀ j : ℕ, 1 - nome τ ^ 2 * thetaX z * (nome τ ^ 2)^j ≠ 0 :=
    fun H => qProdInf_ne_zero (Triple.small (nome_small h)) H hz
  push Not at hx
  obtain ⟨j, hj⟩ := hx
  have he := (sub_eq_zero.mp hj).symm
  unfold nome thetaX at he
  rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add] at he
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp he
  refine ⟨m, -((j : ℤ) + 1), ?_⟩
  push_cast at hm ⊢
  apply mul_left_cancel₀ (show (2 : ℂ) * I ≠ 0 from mul_ne_zero two_ne_zero I_ne_zero)
  linear_combination hm

lemma onlyLattice (h : 0 < τ.im) (hz : theta1 τ z = 0) :
    ∃ m n : ℤ, z = m * (π : ℂ) + n * (π * τ) := by
  rw [factorization h, Triple.value] at hz
  simp only [mul_eq_zero, two_ne_zero, quarterNome, exp_ne_zero, false_or,
    base_ne (Triple.small (nome_small h))] at hz
  rcases hz with (hz | hz) | hz
  · exact fromFactor h hz
  · rw [show (thetaX z)⁻¹ = thetaX (-z) by
      unfold thetaX; rw [mul_neg, exp_neg]] at hz
    obtain ⟨m,n,he⟩ := fromFactor h hz
    exact ⟨-m,-n,by push_cast; linear_combination -he⟩
  · obtain ⟨m,hm⟩ := Complex.sin_eq_zero_iff.mp hz
    exact ⟨m,0,by simp [hm]⟩

lemma firstClass (h : 0 < τ.im) : Specs.simpleClass τ 0 (theta1 τ) := by
  have hp : Function.Periodic (Simple (theta1 τ)) (π : ℂ) :=
    translate (a := fun _ => -1) (differentiable_const _) (by simp)
      (fun w => by rw [(theta_realPeriod τ h w).1, neg_one_mul])
  have ht : Function.Periodic (Simple (theta1 τ)) (π * τ) :=
    translate (a := fun w => -((nome τ)⁻¹ * exp (-2 * I * w))) (by fun_prop)
      (by simp [nome, exp_ne_zero]) (fun w => (theta_tauPeriod τ h w).1)
  intro z
  have hs : (∃ m n : ℤ, z = 0 + m * (π : ℂ) + n * (π * τ)) → Simple (theta1 τ) z := by
    rintro ⟨m,n,rfl⟩
    rw [← zsmul_eq_mul, ← zsmul_eq_mul, ht.zsmul n, hp.zsmul m]
    exact origin h
  have hz : theta1 τ z = 0 → ∃ m n : ℤ, z = 0 + m * (π : ℂ) + n * (π * τ) := by
    simpa only [zero_add] using (fun H : theta1 τ z = 0 => onlyLattice h H)
  exact ⟨⟨hz, fun H => (hs H).1⟩, fun H => (hs (hz H)).2⟩

end ThetaZeros

open ThetaZeros

theorem thetaProductTheorem : Specs.thetaProductTheorem := by
  refine ⟨theta_normal, theta_realPeriod, theta_tauPeriod, theta3Product, theta1Product, ?_⟩
  intro τ h
  have h₁ := firstClass h
  have h₂ : Specs.simpleClass τ (π / 2) (theta2 τ) := by
    rw [← zero_add ((π : ℂ) / 2)]
    apply shiftClass h₁ (a := fun _ => -1) (differentiable_const _) (by simp)
    intro w
    rw [theta2, show w + π / 2 + π / 2 = w + π by ring,
      (theta_realPeriod τ h w).1, neg_one_mul]
  have h₄ : Specs.simpleClass τ (π * τ / 2) (theta4 τ) := by
    rw [← zero_add (π * τ / 2)]
    exact shiftClass h₁ (a := fun w => I * (quarterNome τ)⁻¹ * exp (-I * w))
      (by fun_prop) (by simp [I_ne_zero, quarterNome, exp_ne_zero])
      (fun w => (theta_halfShift τ h w).2)
  refine ⟨h₁, h₂, ?_, h₄⟩
  rw [show ((π : ℂ) + π * τ) / 2 = π * τ / 2 + π / 2 by ring]
  exact shiftClass h₄ (a := fun _ => 1) (differentiable_const _) (by simp)
    (fun w => by rw [one_mul, theta4])

end JointExpansions.AN14
