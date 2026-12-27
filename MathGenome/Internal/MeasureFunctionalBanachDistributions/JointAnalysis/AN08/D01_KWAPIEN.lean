import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.FiniteHilbert
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.GlobalHilbert
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.HilbertSigns
import Mathlib.Algebra.Order.BigOperators.Expect

namespace JointAnalysis.AN08
open Rademacher SignLaw
universe u

theorem kwapienNorm (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {T C : ℝ} (ht : hasType X 2 T) (hc : hasCotype X 2 C) :
    ∃ b : InnerProductSpace.Core ℝ X, HilbertBounds (Real.sqrt (Real.pi / 2) * T * C) b ∧
      @CompleteSpace X b.toNormedAddCommGroup.toMetricSpace.toUniformSpace := by
  cases subsingleton_or_nontrivial X with
  | inl h =>
    let b : InnerProductSpace.Core ℝ X :=
      { inner := fun _ _ => 0
        conj_inner_symm := by simp
        re_inner_nonneg := by simp
        add_left := by simp
        smul_left := by simp
        definite := fun x _ => h.elim x 0 }
    refine ⟨b, fun x => ?_, ?_⟩
    · rw [h.elim x 0]
      simp only [show b.inner 0 0 = 0 from rfl, Real.sqrt_zero, norm_zero, mul_zero, le_refl, and_self]
    · let := b.toNormedAddCommGroup
      infer_instance
  | inr h =>
    obtain ⟨hT,hC⟩ := type_constants_ge_one ht hc
    apply globalHilbert
    · exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])) hT) hC
    intro E hE
    obtain ⟨B, symm, pos, bounds⟩ := finiteHilbert ht hc E
    refine ⟨{ inner := fun x y => B x y
              conj_inner_symm := fun x y => symm y x
              re_inner_nonneg := fun x => (sq_nonneg _).trans (bounds x).1
              add_left := ?_
              smul_left := ?_
              definite := ?_ }, fun x => (bounds x).2.2⟩
    · intros; simp
    · intro x y r
      change B (r • x) y = r * B x y
      simp
    · intro x hx
      exact by_contra fun hn => (pos x hn).ne' hx

private lemma mappedBounds {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : X →L[ℝ] Y) {n : ℕ} (x : Fin n → X) :
    listNorm 2 (fun i => f (x i)) ≤ ‖f‖ * listNorm 2 x ∧
    quadraticMean (fun i => f (x i)) ≤ ‖f‖ * quadraticMean x := by
  have sq (z : X) : ‖f z‖ ^ 2 ≤ ‖f‖ ^ 2 * ‖z‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (f.le_opNorm z) _
  have root (a b : ℝ) (h : a ≤ ‖f‖ ^ 2 * b) :
      Real.sqrt a ≤ ‖f‖ * Real.sqrt b := by
    simpa only [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
      using Real.sqrt_le_sqrt h
  simp only [listNorm, quadraticMean, moment, Real.rpow_two, ← Real.sqrt_eq_rpow]
  constructor
  · apply root
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => sq _
  · apply root
    unfold expectation
    rw [Finset.mul_expect]
    apply Finset.expect_le_expect
    intro ω _
    simpa only [signSum, map_sum, map_smul] using sq (signSum x ω)

private lemma boundedIso {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (e : X ≃ₗ[ℝ] Y) (D : ℝ)
    (h : ∀ x, ‖x‖ ≤ ‖e x‖ ∧ ‖e x‖ ≤ D * ‖x‖) : Nonempty (X ≃L[ℝ] Y) := by
  refine ⟨e.toContinuousLinearEquivOfBounds D 1 (fun x => (h x).2) fun y => ?_⟩
  simpa using (h (e.symm y)).1

theorem kwapien (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] :
    (∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H), Nonempty (X ≃L[ℝ] H)) ↔
    ∃ T C : ℝ, hasType X 2 T ∧ hasCotype X 2 C := by
  constructor
  · rintro ⟨H, g, ip, _, ⟨e⟩⟩
    let f := e.toContinuousLinearMap
    let r := e.symm.toContinuousLinearMap
    have both {n : ℕ} (x : Fin n → X) :
        quadraticMean x ≤ ‖r‖ * ‖f‖ * listNorm 2 x ∧
        listNorm 2 x ≤ ‖r‖ * ‖f‖ * quadraticMean x := by
      obtain ⟨a,b⟩ := mappedBounds f x
      obtain ⟨c,d⟩ := mappedBounds r (fun i => f (x i))
      have inv (i : Fin n) : r (f (x i)) = x i := e.symm_apply_apply _
      simp only [inv, quadraticMean_eq_listNorm_two] at b c d
      rw [mul_assoc, mul_assoc]
      exact ⟨d.trans (mul_le_mul_of_nonneg_left a (norm_nonneg _)),
        c.trans (mul_le_mul_of_nonneg_left b (norm_nonneg _))⟩
    refine ⟨‖r‖ * ‖f‖, ‖r‖ * ‖f‖, ⟨by norm_num, fun x => (both x).1⟩, le_rfl, ?_⟩
    intro n x
    simpa [cotypeNorm] using (both x).2
  · rintro ⟨T,C,ht,hc⟩
    obtain ⟨b,hb,hcomp⟩ := kwapienNorm X ht hc
    refine ⟨X, b.toNormedAddCommGroup, InnerProductSpace.ofCore b.toCore, hcomp, ?_⟩
    exact @boundedIso X X _ _ b.toNormedAddCommGroup (InnerProductSpace.ofCore b.toCore)
      (LinearEquiv.refl ℝ X) (Real.sqrt (Real.pi / 2) * T * C) hb

end JointAnalysis.AN08
