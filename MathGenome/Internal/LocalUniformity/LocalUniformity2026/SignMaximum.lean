import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SignMaximum
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

open scoped BigOperators
open Finset

namespace LocalUniformity

open SignMaximumSpec (sign)

private theorem signExpMoment {J : ℕ} (u : Fin J → ℝ) (hu : ∀ j, |u j| ≤ 1)
    (s : ℝ) :
    (𝔼 σ : Fin J → Bool, Real.exp (s * ∑ j, sign (σ j) * u j)) ≤
      Real.exp (s ^ 2 * (J : ℝ) / 2) := by
  classical
  -- Uniform averaging over all Boolean words factors coordinate by coordinate.
  have hfactor :
      (𝔼 σ : Fin J → Bool, Real.exp (s * ∑ j, sign (σ j) * u j)) =
        ∏ j, Real.cosh (s * u j) := by
    simp_rw [Fintype.expect_eq_sum_div_card, Finset.mul_sum, Real.exp_sum]
    rw [← Fintype.prod_sum (fun j (b : Bool) => Real.exp (s * (sign b * u j)))]
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat]
    have htwo : (∏ _ : Fin J, (2 : ℝ)) = 2 ^ J := by simp
    rw [← htwo, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro j _
    rw [Real.cosh_eq, Fintype.sum_bool]
    simp [sign, mul_neg]
  rw [hfactor]
  calc
    (∏ j, Real.cosh (s * u j)) ≤ ∏ _j : Fin J, Real.exp (s ^ 2 / 2) := by
      refine Finset.prod_le_prod₀ (fun j _ => (Real.cosh_pos _).le) (fun j _ => ?_)
      refine (Real.cosh_le_exp_half_sq _).trans (Real.exp_le_exp.mpr ?_)
      have huSq : u j ^ 2 ≤ 1 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg (u j), hu j]
      calc
        (s * u j) ^ 2 / 2 = s ^ 2 * (u j ^ 2) / 2 := by ring
        _ ≤ s ^ 2 / 2 := by
          simpa using (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left huSq (sq_nonneg s)) (by norm_num : (0 : ℝ) ≤ 2))
    _ = Real.exp (s ^ 2 * (J : ℝ) / 2) := by
      rw [← Real.exp_sum]
      simp only [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

private theorem exp_expect_le_expect_exp {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) :
    Real.exp (𝔼 i, f i) ≤ 𝔼 i, Real.exp (f i) := by
  have hc : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hw : (∑ _i : ι, (Fintype.card ι : ℝ)⁻¹) = 1 := by simp [hc]
  have hj := convexOn_exp.map_sum_le
    (t := (univ : Finset ι)) (w := fun _ => (Fintype.card ι : ℝ)⁻¹) (p := f)
    (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)) hw (fun _ _ => Set.mem_univ _)
  simpa only [Fintype.expect_eq_sum_div_card, div_eq_inv_mul, ← Finset.mul_sum, smul_eq_mul]
    using hj

private def component (b : Bool) (z : ℂ) : ℝ := if b then z.re else z.im

private theorem abs_component_le_norm (b : Bool) (z : ℂ) : |component b z| ≤ ‖z‖ := by
  cases b
  · exact Complex.abs_im_le_norm z
  · exact Complex.abs_re_le_norm z

private theorem component_signedSum {J : ℕ} (b : Bool) (σ : Fin J → Bool) (v : Fin J → ℂ) :
    component b (∑ j, (sign (σ j) : ℂ) * v j) =
      ∑ j, sign (σ j) * component b (v j) := by
  cases b <;> simp [component, Complex.mul_re, Complex.mul_im]

private theorem exists_signedComponent_ge_halfNorm (z : ℂ) :
    ∃ p : Bool × Bool, ‖z‖ / 2 ≤ sign p.2 * component p.1 z := by
  have habs : ∀ b : Bool, ∃ c : Bool, |component b z| = sign c * component b z := by
    intro b
    rcases le_total 0 (component b z) with h | h
    · exact ⟨true, by simp [sign, abs_of_nonneg h]⟩
    · exact ⟨false, by simp [sign, abs_of_nonpos h]⟩
  have hz := Complex.norm_le_abs_re_add_abs_im z
  rcases le_total |z.re| |z.im| with h | h
  · obtain ⟨c, hc⟩ := habs false
    refine ⟨(false, c), ?_⟩
    rw [← hc]
    change ‖z‖ / 2 ≤ |z.im|
    linarith
  · obtain ⟨c, hc⟩ := habs true
    refine ⟨(true, c), ?_⟩
    rw [← hc]
    change ‖z‖ / 2 ≤ |z.re|
    linarith

theorem signMaximum : SignMaximumSpec.signMaximumStatement := by
  classical
  intro J hJ V hV hbound
  let Z (σ : Fin J → Bool) (v : Fin J → ℂ) : ℂ :=
    ∑ j, (sign (σ j) : ℂ) * v j
  let M (σ : Fin J → Bool) : ℝ := V.sup' hV (fun v => ‖Z σ v‖ / 2)
  let T : Finset ((Fin J → ℂ) × (Bool × Bool)) := V ×ˢ univ
  let u (a : (Fin J → ℂ) × (Bool × Bool)) (j : Fin J) : ℝ :=
    sign a.2.2 * component a.2.1 (a.1 j)
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  have hN : 1 ≤ (V.card : ℝ) := by exact_mod_cast hV.card_pos
  let L : ℝ := Real.log (4 * (V.card : ℝ))
  have hL : 0 < L := Real.log_pos (by linarith)
  let s : ℝ := Real.sqrt (2 * L / (J : ℝ))
  have hs : 0 < s := Real.sqrt_pos_of_pos (by positivity)
  have hsSq : s ^ 2 = 2 * L / (J : ℝ) := Real.sq_sqrt (by positivity)
  let F (σ : Fin J → Bool) (a : (Fin J → ℂ) × (Bool × Bool)) : ℝ :=
    Real.exp (s * ∑ j, sign (σ j) * u a j)
  have hu : ∀ a ∈ T, ∀ j, |u a j| ≤ 1 := by
    intro a ha j
    have hav : a.1 ∈ V := (mem_product.mp ha).1
    have hsign : |sign a.2.2| = 1 := by cases a.2.2 <;> simp [sign]
    simpa only [u, abs_mul, hsign, one_mul] using
      (abs_component_le_norm a.2.1 (a.1 j)).trans (hbound a.1 hav j)
  -- One of the four signed coordinates is at least half the complex norm.
  have hpoint (σ : Fin J → Bool) :
      Real.exp (s * M σ) ≤ ∑ a ∈ T, F σ a := by
    obtain ⟨v, hv, hmax⟩ := Finset.exists_mem_eq_sup' hV (fun v => ‖Z σ v‖ / 2)
    have hMv : M σ = ‖Z σ v‖ / 2 := hmax
    obtain ⟨p, hp⟩ := exists_signedComponent_ge_halfNorm (Z σ v)
    have hcoord : sign p.2 * component p.1 (Z σ v) =
        ∑ j, sign (σ j) * u (v, p) j := by
      rw [show component p.1 (Z σ v) =
          ∑ j, sign (σ j) * component p.1 (v j) from component_signedSum _ _ _]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      dsimp [u]
      ring
    have hmem : (v, p) ∈ T := mem_product.mpr ⟨hv, mem_univ _⟩
    calc
      Real.exp (s * M σ) ≤ F σ (v, p) := by
        change Real.exp (s * M σ) ≤ Real.exp (s * ∑ j, sign (σ j) * u (v, p) j)
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by rwa [hMv, ← hcoord]) hs.le)
      _ ≤ ∑ a ∈ T, F σ a :=
        Finset.single_le_sum (f := F σ) (fun _ _ => (Real.exp_pos _).le) hmem
  have hmoment : Real.exp (s * (𝔼 σ, M σ)) ≤ (4 * (V.card : ℝ)) *
      Real.exp (s ^ 2 * (J : ℝ) / 2) := by
    calc
      Real.exp (s * (𝔼 σ, M σ)) ≤ 𝔼 σ, Real.exp (s * M σ) := by
        rw [Finset.mul_expect univ M s]
        exact exp_expect_le_expect_exp (fun σ => s * M σ)
      _ ≤ 𝔼 σ, ∑ a ∈ T, F σ a :=
        Finset.expect_le_expect (f := fun σ => Real.exp (s * M σ))
          (g := fun σ => ∑ a ∈ T, F σ a) (fun σ _ => hpoint σ)
      _ = ∑ a ∈ T, 𝔼 σ, F σ a := Finset.expect_sum_comm univ T F
      _ ≤ ∑ _a ∈ T, Real.exp (s ^ 2 * (J : ℝ) / 2) :=
        Finset.sum_le_sum (fun a ha => signExpMoment (u a) (hu a ha) s)
      _ = (4 * (V.card : ℝ)) * Real.exp (s ^ 2 * (J : ℝ) / 2) := by
        simp [T, Fintype.card_prod, mul_comm]
  have hscale : s ^ 2 * (J : ℝ) = 2 * L := by
    rw [hsSq, div_mul_cancel₀ _ hJr.ne']
  have hmean : (𝔼 σ, M σ) ≤ s * (J : ℝ) := by
    apply le_of_mul_le_mul_left _ hs
    have hlog : Real.exp L = 4 * (V.card : ℝ) := Real.exp_log (by positivity)
    rw [← hlog, ← Real.exp_add, Real.exp_le_exp] at hmoment
    calc
      s * (𝔼 σ, M σ) ≤ L + s ^ 2 * (J : ℝ) / 2 := hmoment
      _ = s * (s * (J : ℝ)) := by
        have hLhalf : L = s ^ 2 * (J : ℝ) / 2 := by linarith only [hscale]
        rw [hLhalf]
        ring
  have hnorm (σ : Fin J → Bool) :
      V.sup' hV (fun v => ‖Z σ v / (J : ℂ)‖) ≤ M σ * (2 / (J : ℝ)) := by
    apply Finset.sup'_le
    intro v hv
    have hMv : ‖Z σ v‖ / 2 ≤ M σ :=
      Finset.le_sup' (fun v => ‖Z σ v‖ / 2) hv
    rw [norm_div, Complex.norm_natCast]
    calc
      ‖Z σ v‖ / (J : ℝ) = (‖Z σ v‖ / 2) * (2 / (J : ℝ)) := by ring
      _ ≤ M σ * (2 / (J : ℝ)) := mul_le_mul_of_nonneg_right hMv (by positivity)
  change (𝔼 σ, V.sup' hV (fun v => ‖Z σ v / (J : ℂ)‖)) ≤ 2 * s
  calc
    _ ≤ 𝔼 σ, M σ * (2 / (J : ℝ)) := Finset.expect_le_expect (fun σ _ => hnorm σ)
    _ = (𝔼 σ, M σ) * (2 / (J : ℝ)) := (Finset.expect_mul univ M (2 / (J : ℝ))).symm
    _ ≤ (s * (J : ℝ)) * (2 / (J : ℝ)) := mul_le_mul_of_nonneg_right hmean (by positivity)
    _ = 2 * s := by field_simp [hJr.ne']

end LocalUniformity
