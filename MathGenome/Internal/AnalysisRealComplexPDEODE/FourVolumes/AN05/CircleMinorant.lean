import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.CircleMinorant
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Tactic.Linarith

noncomputable section
namespace FourVolumes.AN05
open scoped ComplexConjugate

private def wave (a : ℂ) (n : ℤ) : Circle → ℝ := fun z =>
  (a * (↑(z ^ n) : ℂ)).re

private inductive Trig : (Circle → ℝ) → Prop
  | term (a : ℂ) (n : ℤ) : Trig (wave a n)
  | add {f g} : Trig f → Trig g → Trig (f + g)

private lemma wave_mul (a b : ℂ) (m n : ℤ) :
    Trig (wave a m * wave b n) := by
  have e : wave a m * wave b n =
      wave (a * b / 2) (m + n) + wave (a * conj b / 2) (m + -n) := by
    funext z
    simp only [Pi.mul_apply, Pi.add_apply, wave, zpow_add, zpow_neg, Circle.coe_mul,
      Circle.coe_inv_eq_conj]
    simp only [Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.mul_im, Complex.div_ofReal_re, Complex.div_ofReal_im,
      show (2 : ℂ) = ↑(2 : ℝ) by norm_num]
    ring
  rw [e]
  exact .add (.term ..) (.term ..)

private lemma Trig.mul {f g} (hf : Trig f) (hg : Trig g) : Trig (f * g) := by
  induction hf with
  | term a m =>
    induction hg with
    | term b n => exact wave_mul a b m n
    | add _ _ ih jk => rw [mul_add]; exact .add ih jk
  | add _ _ ih jk => rw [add_mul]; exact .add ih jk

private lemma trig_const (r : ℝ) : Trig (fun _ => r) := by
  rw [show (fun _ : Circle => r) = wave r 0 by funext z; simp [wave]]
  exact .term ..

private def trigAlgebra : Subalgebra ℝ C(Circle, ℝ) where
  carrier := {f | Trig f}
  add_mem' := fun hf hg => Trig.add hf hg
  mul_mem' := fun hf hg => Trig.mul hf hg
  zero_mem' := trig_const 0
  one_mem' := trig_const 1
  algebraMap_mem' := trig_const

private lemma trig_sep : trigAlgebra.SeparatesPoints := by
  intro x y h
  have hc : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtype_val
  by_cases hr : (x : ℂ).re = (y : ℂ).re
  · let g : C(Circle, ℝ) := ⟨fun z => (z : ℂ).im, Complex.continuous_im.comp hc⟩
    refine ⟨_, ⟨g, ?_, rfl⟩, fun he => h (Circle.ext (Complex.ext hr he))⟩
    change Trig (fun z => (z : ℂ).im)
    rw [show (fun z : Circle => (z : ℂ).im) = wave (-Complex.I) 1 by
      funext z; simp [wave, Complex.mul_re]]
    exact .term ..
  · let g : C(Circle, ℝ) := ⟨fun z => (z : ℂ).re, Complex.continuous_re.comp hc⟩
    refine ⟨_, ⟨g, ?_, rfl⟩, hr⟩
    change Trig (fun z => (z : ℂ).re)
    rw [show (fun z : Circle => (z : ℂ).re) = wave 1 1 by funext z; simp [wave]]
    exact .term ..

private lemma Trig.polynomial {f} (hf : Trig f) :
    ∃ p : Polynomial ℂ, ∀ z : Circle, (p.eval (z : ℂ)).re = f z := by
  induction hf with
  | add _ _ ih jk =>
    obtain ⟨p, hp⟩ := ih
    obtain ⟨q, hq⟩ := jk
    exact ⟨p + q, fun z => by simp [hp, hq]⟩
  | term a n =>
    cases n with
    | ofNat k =>
      refine ⟨Polynomial.C a * Polynomial.X ^ k, fun z => ?_⟩
      simp [wave]
    | negSucc k =>
      refine ⟨Polynomial.C (conj a) * Polynomial.X ^ (k+1), fun z => ?_⟩
      rw [show Int.negSucc k = -((k+1 : ℕ) : ℤ) by omega]
      simp only [wave, zpow_neg, Circle.coe_inv_eq_conj, zpow_natCast, Circle.coe_pow]
      simp only [Polynomial.eval_mul_X_pow, Polynomial.eval_C, Complex.mul_re,
        Complex.conj_re, Complex.conj_im]
      ring

theorem circleMinorant (h : C(Circle, ℝ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ g : Polynomial ℂ, ∀ z : Circle,
      h z - ε < (g.eval (z : ℂ)).re ∧ (g.eval (z : ℂ)).re < h z := by
  obtain ⟨f, hf⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    trigAlgebra trig_sep h h.continuous (ε / 2) (half_pos hε)
  obtain ⟨p, hp⟩ := Trig.polynomial (f := (f.val : Circle → ℝ)) f.property
  refine ⟨p - Polynomial.C (↑(ε / 2) : ℂ), fun z => ?_⟩
  have hz := hf z
  rw [Real.norm_eq_abs, abs_lt] at hz
  simp only [Polynomial.eval_sub, Polynomial.eval_C, Complex.sub_re, Complex.ofReal_re, hp]
  constructor <;> linarith

end FourVolumes.AN05
