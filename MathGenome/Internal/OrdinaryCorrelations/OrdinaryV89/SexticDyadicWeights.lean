import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticDyadicWeights
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticInverseSeries
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticIdealSizes
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Batteries.Tactic.OpenPrivate

namespace OrdinaryV89.SexticDyadicWeights

open LocalUniformity.Eisenstein Spec
open scoped ContDiff Topology
open Set Filter

noncomputable section

theorem cutoff_property : Spec.cutoffStatement := by
  refine ⟨contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (contDiff_id.sub contDiff_const)), ?_, ?_, ?_⟩
  · intro x y h
    unfold cutoff
    linarith [Real.smoothTransition.monotone (sub_le_sub_right h 1)]
  · intro x hx
    simp [cutoff, Real.smoothTransition.zero_of_nonpos (show x - 1 ≤ 0 by linarith)]
  · intro x hx
    simp [cutoff, Real.smoothTransition.one_of_one_le (show 1 ≤ x - 1 by linarith)]

private theorem window_small {x : ℝ} (hx : x ≤ 1 / 2) : window x = 0 := by
  rw [window, cutoff_property.2.2.1 _ (by linarith),
    cutoff_property.2.2.1 _ (by linarith), sub_self]

private theorem window_large {x : ℝ} (hx : 2 ≤ x) : window x = 0 := by
  rw [window, cutoff_property.2.2.2 _ hx, cutoff_property.2.2.2 _ (by linarith), sub_self]

private theorem window_nonneg (x : ℝ) : 0 ≤ window x := by
  by_cases hx : x ≤ 1 / 2
  · rw [window_small hx]
  exact sub_nonneg.mpr (cutoff_property.2.1 (by linarith))

private theorem scale_pos (l : ℤ) : 0 < scale l := by
  dsimp [scale]
  positivity

private theorem scale_succ (l : ℤ) : scale (l + 1) = scale l * 2 :=
  zpow_add_one₀ (by norm_num) _

private theorem scale_mono : Monotone scale :=
  fun _ _ h => zpow_le_zpow_right₀ (by norm_num) h

theorem partition : Spec.partitionStatement := by
  refine ⟨cutoff_property.1.sub (cutoff_property.1.comp
    (contDiff_const.mul contDiff_id)), window_nonneg, ?_, ?_⟩
  · intro x hx
    exact ⟨le_of_not_ge fun h => hx (window_small h), le_of_not_ge fun h => hx (window_large h)⟩
  · intro x hx
    classical
    obtain ⟨a, ha, hb⟩ := exists_mem_Ico_zpow hx (show (1 : ℝ) < 2 by norm_num)
    change scale a ≤ x at ha
    change x < scale (a + 1) at hb
    have h₁ : 1 ≤ x / scale a := (le_div_iff₀ (scale_pos a)).2 (by simpa using ha)
    have h₂ : 2 * (x / scale (a + 1)) = x / scale a := by
      rw [scale_succ]
      ring
    have h₃ : 2 ≤ 2 * (x / scale a) := by linarith
    have h₄ : x / scale (a + 1) ≤ 1 :=
      (div_le_iff₀ (scale_pos _)).2 (by simpa using hb.le)
    have heq : window (x / scale a) + window (x / scale (a + 1)) = 1 := by
      simp only [window, h₂, cutoff_property.2.2.2 _ h₃, cutoff_property.2.2.1 _ h₄]
      ring
    rw [← heq]
    have hpair := Finset.sum_pair (f := fun l => window (x / scale l))
      (show a ≠ a + 1 by omega)
    rw [← hpair]
    apply hasSum_sum_of_ne_finset_zero
    intro l hl
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
    by_cases h : l < a
    · apply window_large
      rw [le_div_iff₀ (scale_pos l)]
      calc
        2 * scale l = scale (l + 1) := by rw [scale_succ, mul_comm]
        _ ≤ scale a := scale_mono (by omega)
        _ ≤ x := ha
    · apply window_small
      rw [div_le_iff₀ (scale_pos l)]
      calc
        x ≤ scale (a + 1) := hb.le
        _ = 1 / 2 * scale (a + 1 + 1) := by rw [scale_succ (a + 1)]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (scale_mono (by omega)) (by norm_num)

theorem piece_property : Spec.pieceStatement := by
  intro q hq ψ v k l
  unfold piece
  rw [← tsum_mul_left]
  apply tsum_congr
  intro I
  have hD := (scale_pos l).ne'
  have hn : (idealNorm I.val : ℝ) ≠ 0 := by
    exact_mod_cast (ZCount.ideal_norm_pos I.val).ne'
  have hlog : scale l * ((idealNorm I.val : ℝ) / scale l) = idealNorm I.val := by
    field_simp
  simp only [atom, weight, hlog, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_pow, Complex.ofReal_natCast]
  have hDc : (scale l : ℂ) ≠ 0 := by exact_mod_cast hD
  have hnc : (idealNorm I.val : ℂ) ≠ 0 := by exact_mod_cast (ZCount.ideal_norm_pos I.val).ne'
  have hkc : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  field_simp

private def SmoothWindow (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ Function.support f ⊆ Icc (1 / 2 : ℝ) 2

private theorem near_zero_of_outside {f : ℝ → ℝ} (hf : SmoothWindow f) {x : ℝ}
    (hx : x ∉ Icc (1 / 2 : ℝ) 2) : f =ᶠ[𝓝 x] fun _ => 0 :=
  Filter.mem_of_superset (isClosed_Icc.isOpen_compl.mem_nhds hx) fun _y hy =>
    Function.notMem_support.mp (fun h => hy (hf.2 h))

private theorem smoothWindow_deriv {f : ℝ → ℝ} (hf : SmoothWindow f) :
    SmoothWindow (deriv f) := by
  refine ⟨(contDiff_infty_iff_deriv.mp hf.1).2, fun x hx => ?_⟩
  by_contra h
  exact hx (by simpa using (near_zero_of_outside hf h).deriv_eq)

private theorem smoothWindow_div {f : ℝ → ℝ} (hf : SmoothWindow f) (m : ℕ) :
    SmoothWindow (fun x => f x / x ^ m) := by
  refine ⟨contDiff_iff_contDiffAt.mpr fun x => ?_, fun x hx => hf.2 ?_⟩
  · by_cases hx : x = 0
    · subst x
      apply (contDiff_const (c := (0 : ℝ))).contDiffAt.congr_of_eventuallyEq
      filter_upwards [near_zero_of_outside hf (by simp : (0 : ℝ) ∉ Icc (1 / 2 : ℝ) 2)] with y hy
      simp [hy]
    · exact hf.1.contDiffAt.div (contDiffAt_id.pow m) (pow_ne_zero _ hx)
  · contrapose hx
    simp [Function.notMem_support.mp hx]

/-- The cutoff absorbs the inverse powers of the real variable under differentiation. -/
private def logWindow (f : ℝ → ℝ) (D : ℝ) (k : ℕ) (x : ℝ) :=
  f x * (Real.log (D * x)) ^ k / (D * (k.factorial : ℝ))

private theorem logWindow_smooth {f : ℝ → ℝ} (hf : SmoothWindow f) (D : ℝ) (k : ℕ) :
    SmoothWindow (logWindow f D k) := by
  refine ⟨contDiff_iff_contDiffAt.mpr fun x => ?_, fun x hx => hf.2 ?_⟩
  · by_cases hx : x ∈ Icc (1 / 2 : ℝ) 2
    · by_cases hD : D = 0
      · subst D
        have h : logWindow f 0 k = fun _ => 0 := by funext y; simp [logWindow]
        rw [h]
        exact contDiffAt_const
      · have hlog : ContDiffAt ℝ ∞ (fun y => Real.log (D * y)) x :=
          (contDiffAt_const.mul contDiffAt_id).log (mul_ne_zero hD (show x ≠ 0 by linarith [hx.1]))
        exact (hf.1.contDiffAt.mul (hlog.pow k)).div_const _
    · apply (contDiff_const (c := (0 : ℝ))).contDiffAt.congr_of_eventuallyEq
      filter_upwards [near_zero_of_outside hf hx] with y hy
      simp [logWindow, hy]
  · contrapose hx
    simp [logWindow, Function.notMem_support.mp hx]

private theorem logWindow_deriv {f : ℝ → ℝ} (hf : SmoothWindow f) {D : ℝ} (hD : 0 < D)
    (k : ℕ) :
    deriv (logWindow f D k) =
      logWindow (deriv f) D k + (if k = 0 then 0 else logWindow (fun x => f x / x) D (k - 1)) := by
  funext x
  by_cases hx : x ∈ Icc (1 / 2 : ℝ) 2
  · have hx0 : x ≠ 0 := by linarith [hx.1]
    have hd := hf.1.differentiable (by simp) x |>.hasDerivAt
    have hl : HasDerivAt (fun y => Real.log (D * y)) x⁻¹ x := by
      have hd' : HasDerivAt (fun y : ℝ => D * y) D x := by
        simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul D
      convert hd'.log (mul_ne_zero hD.ne' hx0) using 1
      field_simp
    cases k with
    | zero =>
      have h : logWindow f D 0 = fun y => f y / D := by funext y; simp [logWindow]
      simp [h, Pi.add_apply, logWindow]
    | succ k =>
      have he := ((hd.mul (hl.pow (k + 1))).div_const (D * ((k + 1).factorial : ℝ))).deriv
      change deriv (logWindow f D (k + 1)) x = _ at he
      rw [he]
      simp [logWindow, Nat.factorial_succ, Pi.add_apply]
      have hk : (k.factorial : ℝ) ≠ 0 := by positivity
      field_simp
  · have h := near_zero_of_outside hf hx
    have h' : deriv f x = 0 := by simpa using h.deriv_eq
    have h'' : deriv (logWindow f D k) x = 0 := by
      simpa using (near_zero_of_outside (logWindow_smooth hf D k) hx).deriv_eq
    rw [h'']
    by_cases hk : k = 0 <;> simp [logWindow, hk, h', h.eq_of_nhds]

private theorem logWindow_bound (j : ℕ) :
    ∀ f : ℝ → ℝ, SmoothWindow f → ∃ C : ℝ, 0 < C ∧ ∀ D ≥ 2, ∀ k x,
      ‖iteratedDeriv j (logWindow f D k) x‖ ≤ C := by
  induction j with
  | zero =>
    intro f hf
    obtain ⟨y, hy, hmax⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr (by norm_num : (1 / 2 : ℝ) ≤ 2)) hf.1.continuous.norm.continuousOn
    refine ⟨2 * ‖f y‖ + 1, by positivity, fun D hD k x => ?_⟩
    rw [iteratedDeriv_zero]
    by_cases hx : x ∈ Icc (1 / 2 : ℝ) 2
    · have hDx : 1 ≤ D * x := by
        have hx' : (1 / 2 : ℝ) ≤ x := hx.1
        nlinarith [mul_nonneg (sub_nonneg.mpr hD) (sub_nonneg.mpr hx')]
      have hpos : 0 < D := by linarith
      have hfac : 0 < (k.factorial : ℝ) := by positivity
      have hl := Real.log_nonneg hDx
      have he := Real.pow_div_factorial_le_exp _ hl k
      rw [Real.exp_log (show 0 < D * x by linarith)] at he
      calc
        ‖logWindow f D k x‖ = ‖f x‖ * ((Real.log (D * x)) ^ k / (k.factorial : ℝ)) / D := by
          simp only [logWindow, norm_div, norm_mul, norm_pow, Real.norm_eq_abs,
            abs_of_nonneg hl, abs_of_pos hpos, abs_of_pos hfac]
          ring
        _ ≤ ‖f x‖ * (D * x) / D := by gcongr
        _ = ‖f x‖ * x := by field_simp
        _ ≤ 2 * ‖f y‖ + 1 := by
          have h := hmax hx
          have hb := mul_le_mul h hx.2 (by linarith [hx.1]) (norm_nonneg (f y))
          linarith
    · rw [Function.notMem_support.mp (fun h => hx ((logWindow_smooth hf D k).2 h)), norm_zero]
      positivity
  | succ j ih =>
    intro f hf
    obtain ⟨A, hA, hA'⟩ := ih _ (smoothWindow_deriv hf)
    have hd : SmoothWindow (fun x => f x / x) := by simpa using smoothWindow_div hf 1
    obtain ⟨B, hB, hB'⟩ := ih _ hd
    refine ⟨A + B, by positivity, fun D hD k x => ?_⟩
    rw [iteratedDeriv_succ', logWindow_deriv hf (by linarith : 0 < D) k]
    by_cases hk : k = 0
    · rw [ite_eq_left hk, add_zero]
      exact (hA' D hD k x).trans (by linarith)
    · rw [ite_eq_right hk, iteratedDeriv_add
        ((logWindow_smooth (smoothWindow_deriv hf) D k).1.of_le (by simp)).contDiffAt
        ((logWindow_smooth hd D (k - 1)).1.of_le (by simp)).contDiffAt]
      exact (norm_add_le _ _).trans (add_le_add (hA' D hD k x) (hB' D hD _ x))

theorem weight_property : Spec.weightStatement := by
  have hf := smoothWindow_div (show SmoothWindow window from ⟨partition.1, partition.2.2.1⟩) 2
  have heq (D : ℝ) (k : ℕ) : weight D k = logWindow (fun x => window x / x ^ 2) D k := by
    funext x
    simp [weight, logWindow, div_eq_mul_inv]
  refine ⟨fun D k => (heq D k).symm ▸ logWindow_smooth hf D k, ?_⟩
  intro j
  have h (i : ℕ) := logWindow_bound i _ hf
  choose C hC hBound using h
  refine ⟨1 + ∑ i ∈ Finset.range (j + 1), C i, by have := Finset.sum_nonneg (s := Finset.range (j + 1)) (fun i _ => (hC i).le); linarith, fun D hD k i hi x => ?_⟩
  rw [heq]
  refine (hBound i D hD k x).trans ?_
  have hi' : i ∈ Finset.range (j + 1) := Finset.mem_range.mpr (by omega)
  have hh := Finset.single_le_sum (f := C) (fun n _ => (hC n).le) hi'
  linarith


theorem weight_bound_retained (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 8 ≤ N → ∀ l ∈ retained N, ∀ k i : ℕ, i ≤ j →
      ∀ x : ℝ, ‖iteratedDeriv i (weight (scale l) k) x‖ ≤ C := by
  obtain ⟨C, hC, h⟩ := weight_property.2 j
  refine ⟨C, hC, fun N hN l hl k i hi x => h _ ?_ k i hi x⟩
  have hN' : (8 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have he : Real.exp (2 * Real.log 2) ≤ Real.exp ((N : ℝ) / 4) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [mul_comm (2 : ℝ) (Real.log 2), Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_two] at he
  have hlower : Real.exp ((N : ℝ) / 4) / 2 ≤ scale l := hl.1
  linarith

open private mobius_norm_le summable_unweighted from
  MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZZeta
open private ideal_count_linear from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticIdealSizes

private theorem norm_one_le (I : NonzeroIdeal) : 1 ≤ (idealNorm I : ℝ) := by
  exact_mod_cast ZCount.ideal_norm_pos I

private theorem summable_ideal_rpow {s : ℝ} (hs : 1 < s) :
    Summable (fun I : NonzeroIdeal => (idealNorm I : ℝ) ^ (-s)) := by
  have h := summable_unweighted (s := (s : ℂ)) (by simpa)
  convert h using 1
  funext I
  rw [ZZetaSpec.dirichletTerm, one_mul, ← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le (norm_one_le I))]
  simp

private theorem twist_norm_le {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (v : ℝ) (I : StarredIdeal ψ) : ‖twist ψ v I‖ ≤ 1 := by
  have hψ : ‖characterSequence ψ (idealNorm I.val)‖ ≤ 1 := ψ.norm_le_one _
  have hv (n : ℕ) : ‖LocalUniformity.archimedeanTwist v n‖ = 1 := by
    simp only [LocalUniformity.archimedeanTwist, Complex.norm_exp, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, sub_zero, Real.exp_zero]
  simp only [twist, norm_mul, hv, mul_one]
  calc
    _ ≤ 1 * ‖characterSequence ψ (idealNorm I.val)‖ :=
      mul_le_mul_of_nonneg_right (mobius_norm_le _) (norm_nonneg _)
    _ ≤ _ := by simpa using hψ

private def coefficientTerm {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (v : ℝ) (k : ℕ) (I : StarredIdeal ψ) : ℂ :=
  twist ψ v I * (Real.log (idealNorm I.val : ℝ) : ℂ) ^ k /
    (idealNorm I.val : ℂ) ^ 2 / (k.factorial : ℂ)

private theorem norm_coefficientTerm_le {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (v : ℝ) (k : ℕ) (I : StarredIdeal ψ) {a : ℝ} (ha : 0 < a) :
    ‖coefficientTerm ψ v k I‖ ≤ (1 / a) ^ k * (idealNorm I.val : ℝ) ^ (a - 2) := by
  let x : ℝ := idealNorm I.val
  have hx := norm_one_le I.val
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
  have he := Real.pow_div_factorial_le_exp _ (mul_nonneg ha.le hlog) k
  rw [mul_comm a (Real.log x), ← Real.rpow_def_of_pos hx0, mul_pow] at he
  have hfac : 0 < (k.factorial : ℝ) := by positivity
  have hp : 0 < a ^ k := pow_pos ha _
  calc
    ‖coefficientTerm ψ v k I‖
        = ‖twist ψ v I‖ * (Real.log x ^ k / (k.factorial : ℝ)) / x ^ 2 := by
          simp only [coefficientTerm, norm_div, norm_mul, norm_pow, Complex.norm_natCast,
            Complex.norm_real, Real.norm_of_nonneg hlog, x]
          ring
    _ ≤ 1 * ((1 / a) ^ k * x ^ a) / x ^ 2 := by
      gcongr
      · exact twist_norm_le ψ v I
      · rw [one_div, inv_pow, ← div_eq_inv_mul, le_div_iff₀ hp]
        convert he using 1
        ring
    _ = _ := by
      rw [one_mul, mul_div_assoc, ← Real.rpow_natCast x 2, ← Real.rpow_sub hx0]
      norm_num [x]

private theorem atom_norm {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (v : ℝ) (k : ℕ) (l : ℤ) (I : StarredIdeal ψ) :
    ‖atom ψ v k l I‖ = ‖coefficientTerm ψ v k I‖ * window ((idealNorm I.val : ℝ) / scale l) := by
  simp [atom, coefficientTerm, Complex.norm_real, Real.norm_of_nonneg (window_nonneg _)]

private theorem row_norm_hasSum {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (v : ℝ) (k : ℕ) (I : StarredIdeal ψ) :
    HasSum (fun l => ‖atom ψ v k l I‖) ‖coefficientTerm ψ v k I‖ := by
  simp_rw [atom_norm]
  simpa using (partition.2.2.2 _ (zero_lt_one.trans_le (norm_one_le I.val))).mul_left
    ‖coefficientTerm ψ v k I‖

private theorem absolute_summable {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (v : ℝ) (k : ℕ) : Summable (fun p : StarredIdeal ψ × ℤ => ‖atom ψ v k p.2 p.1‖) := by
  apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
  refine ⟨fun I => (row_norm_hasSum ψ v k I).summable, ?_⟩
  simp_rw [(row_norm_hasSum ψ v k _).tsum_eq]
  have hs : Summable (fun I : StarredIdeal ψ => (idealNorm I.val : ℝ) ^ (-(3 / 2) : ℝ)) :=
    (show Summable _ from SexticIdealSizes.norm_series).subtype _
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun I => ?_) (hs.mul_left ((2 : ℝ) ^ k))
  convert norm_coefficientTerm_le ψ v k I (show (0 : ℝ) < 1 / 2 by norm_num) using 1
  norm_num

theorem decomposition : Spec.decompositionStatement := by
  intro q hq ψ v k
  have ha := absolute_summable ψ v k
  have hb := (Equiv.prodComm ℤ (StarredIdeal ψ)).summable_iff.mpr ha
  refine ⟨hb, ?_⟩
  have hf (I : StarredIdeal ψ) :
      HasSum (fun l => atom ψ v k l I) (coefficientTerm ψ v k I) := by
    have h := (Complex.hasSum_ofReal.mpr (partition.2.2.2 _
      (zero_lt_one.trans_le (norm_one_le I.val)))).mul_left (coefficientTerm ψ v k I)
    simpa [atom, coefficientTerm] using h
  have hsum := hb.of_norm.hasSum.prod_fiberwise (fun l => (hb.of_norm.prod_factor l).hasSum)
  change HasSum (piece ψ v k) _ at hsum
  convert hsum using 1
  change SexticInverseSeriesSpec.mobiusCoefficient ψ v k =
    ∑' p : ℤ × StarredIdeal ψ, atom ψ v k p.1 p.2
  have he : (∑' p : StarredIdeal ψ × ℤ, atom ψ v k p.2 p.1) =
      ∑' p : ℤ × StarredIdeal ψ, atom ψ v k p.1 p.2 :=
    (Equiv.prodComm (StarredIdeal ψ) ℤ).tsum_eq (fun p => atom ψ v k p.1 p.2)
  rw [← he, ha.of_norm.tsum_prod]
  simp_rw [(hf _).tsum_eq]
  unfold SexticInverseSeriesSpec.mobiusCoefficient
  rw [← tsum_div_const]
  rfl

theorem retainedCount : Spec.retainedCountStatement := by
  refine ⟨25, by norm_num, fun N hN => ?_⟩
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog₁ : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog₂ : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hsub : retained N ⊆ Icc (-(12 * (N : ℤ))) (12 * N) := by
    intro l hl
    have hl' := hl
    change Real.exp ((N : ℝ) / 4) / 2 ≤ scale l ∧
      scale l ≤ 2 * Real.exp (5 * N) at hl'
    have h₁ := Real.log_le_log (by positivity) hl'.1
    have h₂ := Real.log_le_log (scale_pos l) hl'.2
    rw [Real.log_div (by positivity) (by norm_num), Real.log_exp, scale, Real.log_zpow] at h₁
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_exp, scale, Real.log_zpow] at h₂
    refine ⟨?_, ?_⟩
    · by_contra! hn
      have hn' : (l : ℝ) < -(12 * (N : ℝ)) := by exact_mod_cast hn
      nlinarith [mul_lt_mul_of_pos_right hn' (show 0 < Real.log 2 by linarith),
        mul_pos (show 0 < (N : ℝ) by linarith) (sub_pos.mpr hlog₁)]
    · by_contra! hn
      have hn' : (12 * (N : ℝ)) < (l : ℝ) := by exact_mod_cast hn
      nlinarith [mul_lt_mul_of_pos_right hn' (show 0 < Real.log 2 by linarith),
        mul_pos (show 0 < (N : ℝ) by linarith) (sub_pos.mpr hlog₁)]
  have hc : (Nat.card (Icc (-(12 * (N : ℤ))) (12 * N)) : ℝ) = 24 * N + 1 := by
    let hf := finite_Icc (-(12 * (N : ℤ))) (12 * N)
    have he : hf.toFinset = Finset.Icc (-(12 * (N : ℤ))) (12 * N) := by
      ext l
      simp
    rw [Nat.card_eq_card_finite_toFinset hf, he, Int.card_Icc]
    have h : 0 ≤ 12 * (N : ℤ) + 1 - -(12 * N) := by omega
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h]
    push_cast
    ring
  refine ⟨(finite_Icc _ _).subset hsub, ?_⟩
  have hle := Nat.card_le_card_of_injective (Set.inclusion hsub) (Set.inclusion_injective hsub)
  calc
    _ ≤ (Nat.card (Icc (-(12 * (N : ℤ))) (12 * N)) : ℝ) := by exact_mod_cast hle
    _ ≤ _ := by rw [hc]; linarith

private theorem window_zero_of_discarded {N : ℕ} {l : ℤ} (hl : l ∉ retained N)
    {x : ℝ} (hlo : Real.exp ((N : ℝ) / 4) ≤ x) (hhi : x ≤ Real.exp (5 * N)) :
    window (x / scale l) = 0 := by
  change ¬ (Real.exp ((N : ℝ) / 4) / 2 ≤ scale l ∧ scale l ≤ 2 * Real.exp (5 * N)) at hl
  rcases not_and_or.mp hl with h | h
  · apply window_large
    rw [le_div_iff₀ (scale_pos l)]
    linarith
  · apply window_small
    rw [div_le_iff₀ (scale_pos l)]
    linarith

private theorem low_decay (N k : ℕ) (hk : N ≤ k) :
    Real.exp ((N : ℝ) / 4) * (1 / 2 : ℝ) ^ k ≤ Real.exp (-(N : ℝ) / 3) := by
  have hk' : (N : ℝ) ≤ k := by exact_mod_cast hk
  have hn : 0 ≤ (N : ℝ) := by positivity
  have hlog : (7 / 12 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  rw [one_div, ← Real.exp_log (show (0 : ℝ) < 2 by norm_num), ← Real.exp_neg,
    ← Real.exp_nat_mul, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hk') (show 0 ≤ Real.log 2 by linarith),
    mul_nonneg hn (sub_nonneg.mpr hlog)]

/-- Extract the convergent ideal series of exponent 33/32 from the upper tail. -/
private theorem high_decay (N k : ℕ) (hk : k ≤ 2 * N) {x : ℝ}
    (hx : Real.exp (5 * N) ≤ x) :
    (1 / (3 / 4) : ℝ) ^ k * x ^ ((3 / 4 : ℝ) - 2) ≤
      Real.exp (-(N : ℝ) / 3) * x ^ (-(33 / 32) : ℝ) := by
  have hx0 : 0 < x := (Real.exp_pos _).trans_le hx
  have hk' : (k : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hk
  have hlog : Real.log (1 / (3 / 4) : ℝ) ≤ 1 / 3 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / (3 / 4) by norm_num)
    linarith
  have hxlog := Real.log_le_log (Real.exp_pos _) hx
  rw [Real.log_exp] at hxlog
  rw [← Real.exp_log (show (0 : ℝ) < 1 / (3 / 4) by norm_num), ← Real.exp_nat_mul,
    Real.rpow_def_of_pos hx0, Real.rpow_def_of_pos hx0, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg (show 0 ≤ (k : ℝ) by positivity) (sub_nonneg.mpr hlog)]

theorem tail : Spec.tailStatement := by
  classical
  obtain ⟨B, hB, hCount⟩ := ideal_count_linear
  let Z : ℝ := ∑' I : NonzeroIdeal, (idealNorm I : ℝ) ^ (-(33 / 32) : ℝ)
  have hZ : 0 ≤ Z := tsum_nonneg fun _ => by positivity
  refine ⟨B + Z, by linarith, 0, ?_⟩
  intro N _ k hk hK q hq ψ v
  let Bad : Set ℤ := (retained N)ᶜ
  let F (I : StarredIdeal ψ) (l : Bad) := ‖atom ψ v k l.val I‖
  let embed : StarredIdeal ψ × Bad → StarredIdeal ψ × ℤ :=
    Prod.map id (fun l : Bad => l.val)
  have hembed : Function.Injective embed :=
    Function.Injective.prodMap Function.injective_id Subtype.val_injective
  have hsub := (absolute_summable ψ v k).comp_injective hembed
  have hF : Summable (fun p : StarredIdeal ψ × Bad => F p.1 p.2) := hsub
  have hswap : (∑' l : Bad, ∑' I : StarredIdeal ψ, F I l) = ∑' I, ∑' l : Bad, F I l :=
    Summable.tsum_comm (f := F) hF
  change (∑' l : Bad, ∑' I : StarredIdeal ψ, F I l) ≤ _
  rw [hswap]
  let Low : Set (StarredIdeal ψ) := {I | (idealNorm I.val : ℝ) ≤ Real.exp ((N : ℝ) / 4)}
  let lo : StarredIdeal ψ → ℝ := Low.indicator (fun _ => (1 / 2 : ℝ) ^ k)
  let hi (I : StarredIdeal ψ) : ℝ :=
    Real.exp (-(N : ℝ) / 3) * (idealNorm I.val : ℝ) ^ (-(33 / 32) : ℝ)
  have hfinite : Low.Finite :=
    Set.Finite.preimage (f := fun I : StarredIdeal ψ => I.val)
      Subtype.val_injective.injOn (ZCount.ideals_up_to_finite _)
  let : Fintype Low := hfinite.fintype
  have hlo : Summable lo := by
    rw [← summable_subtype_iff_indicator]
    exact (hasSum_fintype _).summable
  have hhi : Summable hi := ((summable_ideal_rpow (show (1 : ℝ) < 33 / 32 by norm_num)).subtype
    (SexticIdeals.Spec.starValue (SexticInverseSeriesSpec.excludedIdeals ψ))).mul_left
      (Real.exp (-(N : ℝ) / 3))
  have hh : ∀ I : StarredIdeal ψ, (∑' l : Bad, F I l) ≤ lo I + hi I := by
    intro I
    let x : ℝ := idealNorm I.val
    have htotal : (∑' l : Bad, F I l) ≤ ‖coefficientTerm ψ v k I‖ := by
      rw [← (row_norm_hasSum ψ v k I).tsum_eq]
      exact Summable.tsum_le_tsum_of_inj (f := F I) (g := fun l : ℤ => ‖atom ψ v k l I‖)
        Subtype.val Subtype.val_injective (fun _ _ => norm_nonneg _) (fun _ => le_rfl)
        (hF.prod_factor I) (row_norm_hasSum ψ v k I).summable
    by_cases hlow : I ∈ Low
    · have hnorm := norm_coefficientTerm_le ψ v k I (show (0 : ℝ) < 2 by norm_num)
      have hlow' : ‖coefficientTerm ψ v k I‖ ≤ (1 / 2 : ℝ) ^ k := by simpa using hnorm
      have hhin : 0 ≤ hi I := by dsimp [hi]; positivity
      simpa [lo, hlow] using htotal.trans (hlow'.trans (le_add_of_nonneg_right hhin))
    · have hlow' : Real.exp ((N : ℝ) / 4) ≤ x := le_of_not_ge hlow
      by_cases hhigh : Real.exp (5 * N) ≤ x
      · have hnorm := norm_coefficientTerm_le ψ v k I (show (0 : ℝ) < 3 / 4 by norm_num)
        simpa [lo, hlow, hi] using htotal.trans (hnorm.trans (high_decay N k hK hhigh))
      · have hz (l : Bad) : F I l = 0 := by
          have hw : window (x / scale l.val) = 0 :=
            window_zero_of_discarded l.property hlow' (le_of_not_ge hhigh)
          change ‖atom ψ v k l.val I‖ = 0
          rw [atom_norm]
          change ‖coefficientTerm ψ v k I‖ * window (x / scale l.val) = 0
          rw [hw, mul_zero]
        simp only [hz, tsum_zero, lo, indicator_of_notMem hlow, zero_add]
        dsimp [hi]
        positivity
  have hs : Summable (fun I : StarredIdeal ψ => ∑' l : Bad, F I l) :=
    (hF.hasSum.prod_fiberwise fun I => (hF.prod_factor I).hasSum).summable
  refine (hs.tsum_mono (hlo.add hhi) hh).trans ?_
  rw [Summable.tsum_add hlo hhi]
  have hlowSum : (∑' I, lo I) ≤ B * Real.exp (-(N : ℝ) / 3) := by
    rw [show (∑' I, lo I) = ∑' _ : Low, (1 / 2 : ℝ) ^ k from (tsum_subtype Low _).symm,
      tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card]
    let disk := idealsUpTo (Real.exp ((N : ℝ) / 4))
    let : Finite disk := (ZCount.ideals_up_to_finite _).to_subtype
    let includeLow (I : Low) : disk := ⟨I.val.val, I.property⟩
    have hinj : Function.Injective includeLow := by
      intro a b hab
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun I : disk => I.val) hab
    have hle : Nat.card Low ≤ Nat.card disk := Nat.card_le_card_of_injective includeLow hinj
    have hex : 1 ≤ Real.exp ((N : ℝ) / 4) := Real.one_le_exp (by positivity)
    have hc : (Nat.card Low : ℝ) ≤ B * Real.exp ((N : ℝ) / 4) :=
      (show (Nat.card Low : ℝ) ≤ (Nat.card disk : ℝ) by exact_mod_cast hle).trans (hCount _ hex)
    calc
      _ ≤ (B * Real.exp ((N : ℝ) / 4)) * (1 / 2) ^ k :=
        mul_le_mul_of_nonneg_right hc (by positivity)
      _ = B * (Real.exp ((N : ℝ) / 4) * (1 / 2) ^ k) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (low_decay N k hk) hB.le
  have hhighSum : (∑' I, hi I) ≤ Z * Real.exp (-(N : ℝ) / 3) := by
    rw [mul_comm Z, ← tsum_mul_left]
    exact Summable.tsum_le_tsum_of_inj (f := hi)
      (g := fun I : NonzeroIdeal => Real.exp (-(N : ℝ) / 3) * (idealNorm I : ℝ) ^ (-(33 / 32) : ℝ))
      Subtype.val Subtype.val_injective (fun _ _ => by positivity) (fun _ => le_rfl)
      hhi ((summable_ideal_rpow (show (1 : ℝ) < 33 / 32 by norm_num)).mul_left _)
  linarith [mul_add (Real.exp (-(N : ℝ) / 3)) B Z,
    mul_comm (Real.exp (-(N : ℝ) / 3)) B, mul_comm (Real.exp (-(N : ℝ) / 3)) Z,
    mul_comm (Real.exp (-(N : ℝ) / 3)) (B + Z)]

end

end OrdinaryV89.SexticDyadicWeights
