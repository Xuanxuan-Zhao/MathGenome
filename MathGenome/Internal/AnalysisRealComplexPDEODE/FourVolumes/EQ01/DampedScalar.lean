import Mathlib.Tactic.LinearCombination
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.DampedModes
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.DampedScalar
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

noncomputable section
namespace FourVolumes.EQ01
open scoped Matrix.Norms.Operator
open NormedSpace

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
private def M (z r : ℝ) := exp (r • dampedGenerator z)

private lemma entry {f : ℝ → Mat} {v : Mat} {r : ℝ} (h : HasDerivAt f v r)
    (i j : Fin 2) : HasDerivAt (fun t => f t i j) (v i j) r := by
  let L := (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
  exact L.hasFDerivAt.comp_hasDerivAt r h

private lemma f0 (z : ℝ) : F₀ z = fun r => M z r 0 0 := by
  funext r
  simp [F₀, dampedF₀, M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma f1 (z : ℝ) : F₁ z = fun r => M z r 0 1 := by
  funext r
  simp [F₁, dampedF₁, M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma column (z : ℝ) (j : Fin 2) :
    DampedIVP z ((1 : Mat) 0 j) ((1 : Mat) 1 j) (fun r => M z r 0 j) := by
  have h (r : ℝ) : HasDerivAt (M z) (dampedGenerator z * M z r) r :=
    hasDerivAt_exp_smul_const' (dampedGenerator z) r
  have d (r : ℝ) : HasDerivAt (fun t => M z t 0 j) (M z r 1 j) r := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, dampedGenerator] using entry (h r) 0 j
  have dd (r : ℝ) : HasDerivAt (fun t => M z t 1 j)
      (-M z r 1 j - z * M z r 0 j) r := by
    convert entry (h r) 1 j using 1
    simp [Matrix.mul_apply, Fin.sum_univ_two, dampedGenerator]
    ring
  unfold DampedIVP
  rw [show deriv (fun t => M z t 0 j) = fun t => M z t 1 j from funext fun r => (d r).deriv]
  refine ⟨by simp [M], by simp [M], fun r => ⟨d r, dd r, ?_⟩⟩
  simp only [sq_abs]
  convert ((dd r).pow 2).add (((d r).pow 2).const_mul z) using 1
  ring

theorem dampedIVPs (z : ℝ) : DampedIVP z 1 0 (F₀ z) ∧ DampedIVP z 0 1 (F₁ z) := by
  rw [f0, f1]
  simpa [Matrix.one_apply] using And.intro (column z 0) (column z 1)

private lemma eigen (z r c : ℝ) (hc : z = c - c^2) :
    F₀ z r - c * F₁ z r = Real.exp (-c*r) := by
  have h (t : ℝ) : HasDerivAt (M z) (M z t * dampedGenerator z) t :=
    hasDerivAt_exp_smul_const (dampedGenerator z) t
  have d (t : ℝ) : HasDerivAt
      (fun s => (F₀ z s - c * F₁ z s) * Real.exp (c*s)) 0 t := by
    rw [f0, f1]
    convert ((entry (h t) 0 0).sub ((entry (h t) 0 1).const_mul c)).mul
      (((hasDerivAt_id' t).const_mul c).exp) using 1
    simp [Matrix.mul_apply, Fin.sum_univ_two, dampedGenerator]
    rw [hc]
    ring
  have e := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt)
    (fun t => (d t).deriv) r 0
  rw [neg_mul, Real.exp_neg, ← one_div, eq_div_iff (Real.exp_pos _).ne']
  simpa [(dampedIVPs z).1.1, (dampedIVPs z).2.1] using e

private lemma roots {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1/8) :
    let a := (1 - Real.sqrt (1 - 4*z))/2
    z = a - a^2 ∧ 0 ≤ a ∧ a ≤ 2*z ∧ 1/2 ≤ (1-a)-a := by
  let s := Real.sqrt (1-4*z)
  have hs : s^2 = 1-4*z := Real.sq_sqrt (by linarith)
  have hp : 0 ≤ s := Real.sqrt_nonneg _
  have h1 : s ≤ 1 := by nlinarith
  have h2 : 1/2 ≤ s := by nlinarith
  change z = (1-s)/2 - ((1-s)/2)^2 ∧ 0 ≤ (1-s)/2 ∧
    (1-s)/2 ≤ 2*z ∧ 1/2 ≤ (1-(1-s)/2)-(1-s)/2
  exact ⟨by linarith, by linarith, by nlinarith, by linarith⟩

theorem dampedFormulas (z r : ℝ) (hz : 0 ≤ z) (hu : z ≤ 1/8) (_hr : 0 ≤ r) :
    let a := (1 - Real.sqrt (1 - 4*z))/2
    let b := 1 - a
    F₁ z r = (Real.exp (-a*r) - Real.exp (-b*r))/(b-a) ∧
    F₀ z r = Real.exp (-a*r) + a * F₁ z r := by
  intro a b
  obtain ⟨ha, _, _, hg⟩ := roots hz hu
  have ea := eigen z r a ha
  have hb : z = b - b^2 := by unfold b; linear_combination ha
  have eb := eigen z r b hb
  have gap : 1/2 ≤ b-a := hg
  constructor
  · rw [eq_div_iff (show b-a ≠ 0 by linarith)]
    linarith
  · linarith

private lemma energyBound {z x y r : ℝ} {f : ℝ → ℝ} (h : DampedIVP z x y f)
    (hr : 0 ≤ r) : z * |f r|^2 ≤ |y|^2 + z * |x|^2 := by
  have mono : Antitone (fun s => |deriv f s|^2 + z * |f s|^2) :=
    antitone_of_deriv_nonpos (fun s => (h.2.2 s).2.2.differentiableAt)
      (fun s => by rw [(h.2.2 s).2.2.deriv]; nlinarith [sq_nonneg |deriv f s|])
  have e := mono hr
  dsimp only at e
  rw [h.1, h.2.1] at e
  exact le_trans (le_add_of_nonneg_left (sq_nonneg _)) e

private lemma heatError {z r a : ℝ} (hz : 0 ≤ z) (hr : 0 ≤ r)
    (ha : z = a - a^2) (_ha0 : 0 ≤ a) (ha2 : a ≤ 2*z) :
    Real.exp (-z*r) - Real.exp (-a*r) ≤ 4*z := by
  have he : Real.exp (-a*r) = Real.exp (-z*r) * Real.exp (-(a^2*r)) := by
    rw [← Real.exp_add]
    congr 1
    linear_combination r * ha
  have h1 : 1 - Real.exp (-(a^2*r)) ≤ a^2*r := by
    linarith [Real.add_one_le_exp (-(a^2*r))]
  have h2 : a^2*r ≤ 4*z*Real.exp (z*r) := by
    calc
      _ ≤ (2*z)^2*r := mul_le_mul_of_nonneg_right (by nlinarith) hr
      _ = 4*z*(z*r) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (z*r)]) (by positivity)
  rw [he, neg_mul, Real.exp_neg]
  calc
    _ = (1 - Real.exp (-(a^2*r))) / Real.exp (z*r) := by ring
    _ ≤ _ := (div_le_iff₀ (Real.exp_pos _)).mpr (h1.trans h2)

private lemma lowBounds {z r : ℝ} (hz : 0 ≤ z) (hr : 0 ≤ r) (hu : z ≤ 1/8) :
    |F₀ z r - Real.exp (-z*r)| ≤ 16 * min z 1 ∧ |F₁ z r| ≤ 16 := by
  let a := (1 - Real.sqrt (1 - 4*z))/2
  let b := 1-a
  obtain ⟨ha, ha0, ha2, hg⟩ := roots hz hu
  obtain ⟨e1, e0⟩ := dampedFormulas z r hz hu hr
  have gap : 1/2 ≤ b-a := hg
  have h0 : 0 ≤ a := ha0
  have h2 : a ≤ 2*z := ha2
  have hza : z ≤ a := by
    have : z = a - a^2 := ha
    nlinarith
  have hle : Real.exp (-b*r) ≤ Real.exp (-a*r) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hr)
  have hup : Real.exp (-a*r) ≤ Real.exp (-z*r) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hr)
  have hone : Real.exp (-z*r) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hr)
  have hf : 0 ≤ F₁ z r ∧ F₁ z r ≤ 2 := by
    change F₁ z r = (Real.exp (-a*r) - Real.exp (-b*r))/(b-a) at e1
    rw [e1]
    have gp : 0 < b-a := by linarith
    exact ⟨div_nonneg (sub_nonneg.mpr hle) gp.le,
      (div_le_iff₀ gp).mpr (by linarith [Real.exp_pos (-b*r)])⟩
  change F₀ z r = Real.exp (-a*r) + a * F₁ z r at e0
  rw [min_eq_left (show z ≤ 1 by linarith), abs_of_nonneg hf.1]
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, by linarith [hf.2]⟩
  · linarith [heatError hz hr ha h0 h2, mul_nonneg h0 hf.1]
  · linarith [mul_le_mul_of_nonneg_left hf.2 h0]

theorem dampedBounds (z r : ℝ) (hz : 0 ≤ z) (hr : 0 ≤ r) :
    |F₀ z r - Real.exp (-z*r)| ≤ 16 * min z 1 ∧
    |F₁ z r| ≤ 16 ∧ |F₀ z r| ≤ 1 ∧ Real.sqrt z * |F₁ z r| ≤ 1 := by
  have h0 : |F₀ z r| ≤ 1 := by
    rcases hz.eq_or_lt with h | h
    · subst z
      have e := eigen 0 r 0 (by norm_num)
      simp at e
      simp [e]
    · have e : z * |F₀ z r|^2 ≤ z * 1 := by
        simpa using energyBound (dampedIVPs z).1 hr
      have := (mul_le_mul_iff_right₀ h).mp e
      nlinarith
  have e1 : z * |F₁ z r|^2 ≤ 1 := by
    simpa using energyBound (dampedIVPs z).2 hr
  have h1 : Real.sqrt z * |F₁ z r| ≤ 1 := by
    have e : (Real.sqrt z * |F₁ z r|)^2 ≤ 1 := by
      rw [mul_pow, Real.sq_sqrt hz]
      exact e1
    nlinarith
  rcases le_total z (1/8) with hu | hu
  · obtain ⟨d, b⟩ := lowBounds hz hr hu
    exact ⟨d, b, h0, h1⟩
  refine ⟨?_, ?_, h0, h1⟩
  · have hm : 1/8 ≤ min z 1 := le_min hu (by norm_num)
    have he : Real.exp (-z*r) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hr)
    have ht := abs_sub (F₀ z r) (Real.exp (-z*r))
    rw [abs_of_pos (Real.exp_pos _)] at ht
    linarith
  · have h := mul_le_mul_of_nonneg_right hu (sq_nonneg |F₁ z r|)
    nlinarith

end FourVolumes.EQ01
