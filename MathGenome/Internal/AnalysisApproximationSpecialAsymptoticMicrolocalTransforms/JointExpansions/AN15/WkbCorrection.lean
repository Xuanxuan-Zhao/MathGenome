import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.LinearIVP
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.WkbCorrection
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace JointExpansions.AN15
open Set

private lemma rootFacts {σ z : ℂ} (hs : σ = 1 ∨ σ = -1) (hz : z ^ 2 = σ) :
    ‖z‖ = 1 ∧ (z = -1 ∨ 0 ≤ z.re) := by
  rcases hs with rfl | rfl
  · rw [← one_pow 2 (M := ℂ), sq_eq_sq_iff_eq_or_eq_neg] at hz
    rcases hz with rfl | rfl <;> simp
  · rw [← Complex.I_sq, sq_eq_sq_iff_eq_or_eq_neg] at hz
    rcases hz with rfl | rfl <;> simp

private noncomputable def wt (z : ℂ) (h s : ℝ) := ‖Complex.exp (z * s / h)‖

private lemma wt_pos (z : ℂ) (h s : ℝ) : 0 < wt z h s :=
  norm_pos_iff.mpr (Complex.exp_ne_zero _)

private lemma directed {S h s t : ℝ} {z w : ℂ} (hh : 0 < h)
    (hs : s ∈ Icc 0 S) (hz : z = -1 ∨ 0 ≤ z.re)
    (hw : w = z ∨ w = -z)
    (ht : t ∈ uIcc (if z = -1 then S else 0) s) :
    ‖Complex.exp (w * (s - (t : ℂ)) / h)‖ * wt z h t ≤ wt z h s := by
  have hd : 0 ≤ z.re * (s - t) := by
    split at ht
    · rename_i he
      rw [uIcc_of_ge hs.2] at ht
      simp [he, ht.1]
    · rename_i he
      rw [uIcc_of_le hs.1] at ht
      exact mul_nonneg (hz.resolve_left he) (sub_nonneg.mpr ht.2)
  simp only [wt, Complex.norm_exp, ← Real.exp_add, Real.exp_le_exp,
    Complex.div_ofReal_re, Complex.mul_re, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, sub_self, mul_zero, sub_zero, ← add_div]
  apply div_le_div_of_nonneg_right _ hh.le
  rcases hw with rfl | rfl
  · linarith
  · rw [Complex.neg_re]
    linarith

set_option maxHeartbeats 800000 in
private lemma mode {S h s B a : ℝ} {z w σ : ℂ} {D V R F : ℝ → ℂ}
    (hh : 0 < h) (hs : s ∈ Icc 0 S) (ha : a ∈ Icc 0 S)
    (he : a = if z = -1 then S else 0)
    (hz : z = -1 ∨ 0 ≤ z.re) (hw : w = z ∨ w = -z) (hw2 : w ^ 2 = σ)
    (d0 : D a = 0) (v0 : V a = 0)
    (d : C1OnInterval 0 S D V)
    (v : C1OnInterval 0 S V (fun t => (σ / (h : ℂ)^2 + R t) * D t + F t))
    (hb : 0 ≤ B) (bound : ∀ t ∈ Icc 0 S, ‖R t * D t + F t‖ ≤ B * wt z h t) :
    ‖(h : ℂ) * V s + w * D s‖ ≤ h * B * wt z h s * S := by
  let K := fun t : ℝ => Complex.exp (w * (s - (t : ℂ)) / h)
  let g := fun t : ℝ => K t * (h * V t + w * D t)
  let dg := fun t : ℝ => K t * (h * (R t * D t + F t))
  have sub := uIcc_subset_Icc ha hs
  have der : ∀ t ∈ uIcc a s, HasDerivWithinAt g (dg t) (uIcc a s) t := by
    intro t ht
    have dt := (hasDerivWithinAt_id t (uIcc a s)).ofReal_comp
    have dk := (((dt.const_sub (s : ℂ)).const_mul w).div_const (h : ℂ)).cexp
    have H := dk.mul ((((v.2 t (sub ht)).mono sub).const_mul (h : ℂ)).add
      (((d.2 t (sub ht)).mono sub).const_mul w))
    refine H.congr_deriv ?_
    dsimp [dg, K]
    rw [← hw2]
    have hn : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    field_simp
    ring
  have est : ∀ t ∈ uIcc a s, ‖dg t‖ ≤ h * B * wt z h s := by
    intro t ht
    have hk : ‖K t‖ * wt z h t ≤ wt z h s := directed hh hs hz hw (he ▸ ht)
    simp only [dg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
    calc
      _ ≤ ‖K t‖ * (h * (B * wt z h t)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (bound t (sub ht)) hh.le) (norm_nonneg _)
      _ = h * B * (‖K t‖ * wt z h t) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hk (mul_nonneg hh.le hb)
  have H := (convex_uIcc a s).norm_image_sub_le_of_norm_hasDerivWithin_le der est
    left_mem_uIcc right_mem_uIcc
  have dist : ‖s - a‖ ≤ S := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [ha.1, ha.2, hs.1, hs.2]
  have H' := H.trans (mul_le_mul_of_nonneg_left dist
    (mul_nonneg (mul_nonneg hh.le hb) (wt_pos z h s).le))
  simpa [g, K, d0, v0] using H'

private lemma combineModes {z D V : ℂ} {h L : ℝ} (hz : ‖z‖ = 1) (hh : 0 < h)
    (hp : ‖(h : ℂ) * V + z * D‖ ≤ L) (hm : ‖(h : ℂ) * V + -z * D‖ ≤ L) :
    ‖D‖ + h * ‖V‖ ≤ 2 * L := by
  have p := (norm_add_le _ _).trans (add_le_add hp hm)
  have m := (norm_sub_le _ _).trans (add_le_add hp hm)
  rw [show (h : ℂ) * V + z * D + (h * V + -z * D) = 2 * (h * V) by ring] at p
  rw [show (h : ℂ) * V + z * D - (h * V + -z * D) = 2 * (z * D) by ring] at m
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh, hz,
    one_mul, Complex.norm_ofNat] at p m
  linarith

private lemma solveCorrection {S a : ℝ} (hs : 0 < S) (ha : a ∈ Icc 0 S)
    (p F : ℝ → ℂ) (hp : ContinuousOn p (Icc 0 S)) (hf : ContinuousOn F (Icc 0 S)) :
    ∃ D V : ℝ → ℂ, D a = 0 ∧ V a = 0 ∧ C1OnInterval 0 S D V ∧
      C1OnInterval 0 S V (fun t => p t * D t + F t) := by
  obtain ⟨x, hx, _⟩ := secondOrderIVP hs ha p (fun _ => 0) F 0 0 hp continuousOn_const hf
  let P := ContinuousLinearMap.fst ℝ ℂ ℂ
  let Q := ContinuousLinearMap.snd ℝ ℂ ℂ
  refine ⟨fun t => (x t).1, fun t => (x t).2, congrArg Prod.fst hx.2.1,
    congrArg Prod.snd hx.2.1, ⟨hx.2.2.1.fst, fun t ht => ?_⟩, ?_⟩
  · exact P.hasFDerivAt.comp_hasDerivWithinAt t (hx.2.2.2 t ht)
  · have eq : (fun t => p t * (x t).1 + 0 * (x t).2 + F t) =
        fun t => p t * (x t).1 + F t := by simp
    rw [← eq]
    exact ⟨hx.2.2.1.snd, fun t ht => Q.hasFDerivAt.comp_hasDerivWithinAt t (hx.2.2.2 t ht)⟩

set_option maxHeartbeats 1000000 in
theorem wkbCorrection : ODE.WkbCorrection := by
  intro S hS R hR
  obtain ⟨b, hb⟩ := isCompact_Icc.exists_bound_of_continuousOn hR
  let A := |b| + 1
  have hA : 0 < A := by unfold A; positivity
  refine ⟨4 * S, 1 / (4 * S * A), by positivity, by positivity, ?_⟩
  intro σ z hσ hz h hh hsmall E M F hf hF
  obtain ⟨zn, zr⟩ := rootFacts hσ hz
  let a := if z = -1 then S else 0
  have ha : a ∈ Icc 0 S := by
    unfold a
    split <;> simp [hS.le]
  obtain ⟨D, V, d0, v0, d, v⟩ := solveCorrection hS ha
    (fun t => σ / (h : ℂ)^2 + R t) F (continuousOn_const.add hR) hf
  refine ⟨D, V, d0, v0, d, v, ?_⟩
  have cE : Continuous E := by unfold E; fun_prop
  have ep : ∀ t, 0 < E t := wt_pos z h
  have m0 : 0 ≤ M := nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (hF a ha)) (ep a)
  obtain ⟨u, hu, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, ha⟩
    (d.continuousOn.norm.div cE.continuousOn (fun t _ => (ep t).ne'))
  let L := ‖D u‖ / E u
  have l0 : 0 ≤ L := div_nonneg (norm_nonneg _) (ep u).le
  have b0 : 0 ≤ A * L + M := by positivity
  have bound : ∀ t ∈ Icc 0 S, ‖R t * D t + F t‖ ≤ (A * L + M) * wt z h t := by
    intro t ht
    have hD : ‖D t‖ ≤ L * E t := (div_le_iff₀ (ep t)).mp (hmax ht)
    have r : ‖R t‖ ≤ A := (hb t ht).trans (by unfold A; linarith [le_abs_self b])
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, add_mul, mul_assoc A]
    exact add_le_add (mul_le_mul r hD (norm_nonneg _) hA.le) (hF t ht)
  have est (s : ℝ) (hs : s ∈ Icc 0 S) :
      ‖D s‖ + h * ‖V s‖ ≤ 2 * h * (A * L + M) * S * E s := by
    have plus := mode hh hs ha (z := z) rfl
      zr (Or.inl rfl) hz d0 v0 d v b0 bound
    have minus := mode hh hs ha (z := z) rfl
      zr (Or.inr rfl) (by rw [neg_sq, hz]) d0 v0 d v b0 bound
    exact (combineModes zn hh plus minus).trans_eq (by
      change 2 * (h * (A * L + M) * E s * S) = _
      ring)
  have hl : L ≤ 2 * h * (A * L + M) * S :=
    (div_le_iff₀ (ep u)).mpr ((le_add_of_nonneg_right
      (mul_nonneg hh.le (norm_nonneg _))).trans (est u hu))
  have small := (lt_div_iff₀ (by positivity : 0 < 4 * S * A)).mp hsmall
  have absorb : 2 * h * (A * L + M) * S ≤ 4 * S * h * M := by
    linarith only [hl, mul_le_mul_of_nonneg_right small.le l0]
  exact fun s hs => (est s hs).trans (mul_le_mul_of_nonneg_right absorb (ep s).le)

end JointExpansions.AN15
