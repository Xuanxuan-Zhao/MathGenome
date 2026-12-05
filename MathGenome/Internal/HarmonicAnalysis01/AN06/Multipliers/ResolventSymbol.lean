import MathGenome.Internal.HarmonicAnalysis01.AN06.Multipliers.MihlinData
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Multipliers.ResolventSymbol

/-! The uniform Mihlin estimate for the Laplacian resolvent symbol. -/

namespace AN06.Multipliers.Resolvent

open AN06.Fourier (Euclidean)
open scoped ContDiff Nat

noncomputable section

/-- The frequency-side symbol of the Laplacian resolvent with parameter `s`. -/
def symbol {d : ℕ} (s : ℝ) (ξ : Euclidean d) : ℂ :=
  Complex.ofReal ((1 + s * ‖ξ‖ ^ 2)⁻¹)

private theorem realSymbol_eq_scaled {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (x : Euclidean d) :
    (1 + s * ‖x‖ ^ 2)⁻¹ = (1 + ‖Real.sqrt s • x‖ ^ 2) ^ (-1 : ℝ) := by
  rw [Real.rpow_neg_one, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg s), mul_pow,
    Real.sq_sqrt hs]

/-- For positive `s` the symbol is smooth with polynomially bounded derivatives. -/
theorem hasTemperateGrowth {d : ℕ} {s : ℝ} (hs : 0 < s) :
    (symbol (d := d) s).HasTemperateGrowth := by
  have hscale : (fun x : Euclidean d => Real.sqrt s • x).HasTemperateGrowth := by
    exact ((Real.sqrt s) • ContinuousLinearMap.id ℝ (Euclidean d)).hasTemperateGrowth
  have hreal : (fun x : Euclidean d => (1 + s * ‖x‖ ^ 2)⁻¹).HasTemperateGrowth := by
    simpa only [Function.comp_def, ← realSymbol_eq_scaled hs.le] using
      (Function.hasTemperateGrowth_one_add_norm_sq_rpow (Euclidean d) (-1)).comp hscale
  change (Complex.ofReal ∘ _).HasTemperateGrowth
  exact Complex.hasTemperateGrowth_ofReal.comp hreal

section RealInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Only the linear and quadratic derivatives of the normalized denominator
contribute to the quantitative chain rule. -/
private theorem norm_iteratedFDeriv_quadratic_le (a b : ℝ) (x : E) (hx : 0 < ‖x‖)
    (hb : 0 ≤ b) (hb' : b * ‖x‖ ^ 2 ≤ 1) (i : ℕ) (hi : 1 ≤ i) :
    ‖iteratedFDeriv ℝ i (fun y : E => a + b * ‖y‖ ^ 2) x‖ ≤ (2 / ‖x‖) ^ i := by
  let K : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  let L : E →L[ℝ] E →L[ℝ] ℝ := (2 * b) • K
  have hderiv : fderiv ℝ (fun y : E => a + b * ‖y‖ ^ 2) = ⇑L := by
    funext y
    have h := (((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_smul b).const_add a).fderiv
    change fderiv ℝ (fun y : E => a + b * ‖y‖ ^ 2) y = b • (2 : ℕ) • K y at h
    change _ = (2 * b) • K y
    rw [h, two_nsmul, ← two_smul ℝ, smul_smul, mul_comm b]
  rcases i with _ | _ | _ | i
  · omega
  · rw [pow_one, norm_iteratedFDeriv_one, hderiv]
    change ‖(2 * b) • K x‖ ≤ _
    have hK : ‖K x‖ = ‖x‖ := innerSL_apply_norm ℝ x
    rw [norm_smul, Real.norm_of_nonneg (by positivity), hK]
    apply (le_div_iff₀ hx).2
    nlinarith only [hb']
  · rw [← norm_iteratedFDeriv_fderiv, hderiv, norm_iteratedFDeriv_one, L.fderiv]
    calc
      ‖L‖ ≤ 2 * b := by
        apply L.opNorm_le_bound (by positivity)
        intro y
        change ‖(2 * b) • K y‖ ≤ _
        have hK : ‖K y‖ = ‖y‖ := innerSL_apply_norm ℝ y
        rw [norm_smul, Real.norm_of_nonneg (by positivity), hK]
      _ ≤ (2 / ‖x‖) ^ 2 := by
        rw [div_pow]
        apply (le_div_iff₀ (sq_pos_of_pos hx)).2
        nlinarith only [hb']
  · rw [← norm_iteratedFDeriv_fderiv, hderiv, ← norm_iteratedFDeriv_fderiv]
    have hL : fderiv ℝ (⇑L) = fun _ => L := funext fun _ => L.fderiv
    rw [hL, iteratedFDeriv_succ_const]
    simp only [Pi.zero_apply, norm_zero]
    positivity

/-- A bound on the outer inverse function's derivatives at the normalized
denominator value `1`. -/
private def inverseDerivativeBound (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (N + 1),
    ‖iteratedFDerivWithin ℝ j (Inv.inv : ℝ → ℝ) ({0}ᶜ : Set ℝ) 1‖

private theorem inverseDerivativeBound_nonneg (N : ℕ) : 0 ≤ inverseDerivativeBound N :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

private theorem norm_iteratedFDeriv_realSymbol_le (N n : ℕ) (hn : n ≤ N) {s : ℝ}
    (hs : 0 < s) (x : E) (hx : 0 < ‖x‖) :
    ‖iteratedFDeriv ℝ n (fun y : E => (1 + s * ‖y‖ ^ 2)⁻¹) x‖ ≤
      (N ! : ℝ) * inverseDerivativeBound N * 2 ^ N * ‖x‖ ^ (-(n : ℤ)) := by
  let q : ℝ := 1 + s * ‖x‖ ^ 2
  have hq : 0 < q := by dsimp [q]; positivity
  have hq1 : 1 ≤ q := le_add_of_nonneg_right (by positivity)
  let f : E → ℝ := fun y => q⁻¹ + (s / q) * ‖y‖ ^ 2
  have hf_formula (y : E) : f y = (1 + s * ‖y‖ ^ 2) / q := by
    dsimp [f]
    ring
  have hfx : f x = 1 := by rw [hf_formula, ← show q = 1 + s * ‖x‖ ^ 2 from rfl,
    div_self hq.ne']
  have hfpos (y : E) : 0 < f y := by rw [hf_formula]; positivity
  have hf : ContDiff ℝ ∞ f :=
    contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ))
  have hqinv : q⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq1
  have hc : (s / q) * ‖x‖ ^ 2 ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hq, one_mul]
    exact le_add_of_nonneg_left zero_le_one
  have hinv : ContDiffOn ℝ ∞ (Inv.inv : ℝ → ℝ) ({0}ᶜ : Set ℝ) := contDiffOn_inv ℝ
  have hbound := norm_iteratedFDeriv_comp_le'
    (f := f) (g := Inv.inv) (D := 2 / ‖x‖) (C := inverseDerivativeBound N)
    (n := n) (t := ({0}ᶜ : Set ℝ))
    (by rintro _ ⟨y, rfl⟩; simpa using (hfpos y).ne')
    (isClosed_singleton.isOpen_compl.uniqueDiffOn) hinv hf (by simp) x
    (fun j hj => by
      rw [hfx]
      exact Finset.single_le_sum (f := fun k =>
        ‖iteratedFDerivWithin ℝ k (Inv.inv : ℝ → ℝ) ({0}ᶜ : Set ℝ) 1‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_range_succ_iff.mpr (hj.trans hn)))
    (fun i hi _ => norm_iteratedFDeriv_quadratic_le _ _ x hx (by positivity) hc i hi)
  have hscaled : (fun y : E => (1 + s * ‖y‖ ^ 2)⁻¹) = q⁻¹ • (Inv.inv ∘ f) := by
    funext y
    change (1 + s * ‖y‖ ^ 2)⁻¹ = q⁻¹ * (f y)⁻¹
    rw [hf_formula, inv_div, ← mul_div_assoc, inv_mul_cancel₀ hq.ne', one_div]
  have hcomp : ContDiff ℝ ∞ (Inv.inv ∘ f) := hf.inv (fun y => (hfpos y).ne')
  rw [hscaled, iteratedFDeriv_const_smul_apply (hcomp.of_le (by simp)).contDiffAt,
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hq.le)]
  calc
    _ ≤ ‖iteratedFDeriv ℝ n (Inv.inv ∘ f) x‖ :=
      mul_le_of_le_one_left (norm_nonneg _) hqinv
    _ ≤ (n ! : ℝ) * inverseDerivativeBound N * (2 / ‖x‖) ^ n := hbound
    _ = (n ! : ℝ) * inverseDerivativeBound N * 2 ^ n * ‖x‖ ^ (-(n : ℤ)) := by
      rw [div_pow, zpow_neg, zpow_natCast, div_eq_mul_inv]
      ring
    _ ≤ _ := by
      have hC : 0 ≤ inverseDerivativeBound N := inverseDerivativeBound_nonneg N
      have hfac : (n ! : ℝ) ≤ (N ! : ℝ) := by exact_mod_cast Nat.factorial_le hn
      have hpow : (2 : ℝ) ^ n ≤ 2 ^ N := pow_le_pow_right₀ (by norm_num) hn
      gcongr

end RealInnerProduct

/-- A single Mihlin constant works for every positive resolvent parameter. -/
theorem symbolBound (d : ℕ) (_hd : 1 ≤ d) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ s : ℝ, 0 < s → Mihlin.SymbolBound (symbol (d := d) s) A := by
  let N := Mihlin.order d
  let A : ℝ := (N ! : ℝ) * inverseDerivativeBound N * 2 ^ N
  have hA : 0 ≤ A := by
    have hC := inverseDerivativeBound_nonneg N
    dsimp [A]
    positivity
  refine ⟨A, hA, ?_⟩
  intro s hs
  refine ⟨((hasTemperateGrowth hs).1.of_le (by simp)).contDiffOn, ?_⟩
  intro n hn β ξ hξ
  have hreal : ContDiff ℝ ∞ (fun y : Euclidean d => (1 + s * ‖y‖ ^ 2)⁻¹) :=
    (contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ))).inv
      (fun y => ne_of_gt (by positivity))
  calc
    _ ≤ ‖iteratedFDeriv ℝ n (symbol s) ξ‖ := by
      simpa [Function.comp_def, P102.U3.coordinateVector, OrthonormalBasis.norm_eq_one]
        using (iteratedFDeriv ℝ n (symbol s) ξ).le_opNorm (P102.U3.coordinateVector ∘ β)
    _ = ‖iteratedFDeriv ℝ n (fun y : Euclidean d => (1 + s * ‖y‖ ^ 2)⁻¹) ξ‖ := by
      exact Complex.ofRealLI.norm_iteratedFDeriv_comp_left hreal.contDiffAt (by simp)
    _ ≤ A * ‖ξ‖ ^ (-(n : ℤ)) :=
      norm_iteratedFDeriv_realSymbol_le N n hn hs ξ (norm_pos_iff.mpr hξ)

end

end AN06.Multipliers.Resolvent
