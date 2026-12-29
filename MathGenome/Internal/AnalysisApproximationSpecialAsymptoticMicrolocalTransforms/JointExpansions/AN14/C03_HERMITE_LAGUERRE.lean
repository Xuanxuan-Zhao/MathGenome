import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C03_HERMITE_LAGUERRE
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.HermiteRodrigues
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.LaguerreRodrigues
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.MomentDensity
import Mathlib.Algebra.Polynomial.Sequence

open MeasureTheory Polynomial Real Set
noncomputable section
namespace JointExpansions.AN14

private lemma represent {μ : Measure ℝ} (S : Polynomial.Sequence ℝ)
    (f : ℕ → Lp ℂ 2 μ) (hf : ∀ n, ⇑(f n) =ᵐ[μ] fun x => Complex.ofReal ((S n).eval x))
    (q : ℝ[X]) :
    ∃ g ∈ Submodule.span ℂ (range f), ⇑g =ᵐ[μ] fun x => Complex.ofReal (q.eval x) := by
  have hq : q ∈ Submodule.span ℝ (range S) := by
    rw [S.span (fun i => isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (S.ne_zero i)))]
    trivial
  let T := Submodule.span ℂ (range f)
  induction hq using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨n, rfl⟩ := hp
    exact ⟨f n, Submodule.subset_span (mem_range_self n), hf n⟩
  | zero =>
    refine ⟨0, T.zero_mem, ?_⟩
    filter_upwards [Lp.coeFn_zero ℂ 2 μ] with x hx
    rw [hx]
    simp
  | add p q _ _ hp hq =>
    obtain ⟨u, hu, eu⟩ := hp
    obtain ⟨v, hv, ev⟩ := hq
    refine ⟨u+v, T.add_mem hu hv, ?_⟩
    filter_upwards [Lp.coeFn_add u v, eu, ev] with x hx h1 h2
    rw [hx]
    simp [h1, h2]
  | smul c p _ hp =>
    obtain ⟨u, hu, eu⟩ := hp
    refine ⟨(c : ℂ) • u, T.smul_mem _ hu, ?_⟩
    filter_upwards [Lp.coeFn_smul (c : ℂ) u, eu] with x hx h1
    rw [hx]
    simp [h1]

private lemma system_of_degree (w : ℝ → ℝ) (P : ℕ → ℝ[X]) (N : ℕ → ℝ)
    (hw : Measurable w) (h0 : ∀ x, 0 ≤ w x)
    (he : Integrable (fun x => w x * exp (2*(1/4)*|x|)))
    (hd : ∀ n, (P n).degree = n)
    (ho : ∀ m n, m ≠ n → (∫ x : ℝ, (P m).eval x * (P n).eval x * w x) = 0)
    (hn : ∀ n, (∫ x : ℝ, (P n).eval x * (P n).eval x * w x) = N n) :
    completeWeightedSystem w P N := by
  let μ : Measure ℝ := volume.withDensity (fun x => ENNReal.ofReal (w x))
  have hm : Integrable (fun x => exp (2*(1/4)*|x|)) μ := by
    apply (integrable_withDensity_iff_integrable_smul' hw.ennreal_ofReal (by simp)).mpr
    simpa [ENNReal.toReal_ofReal, h0] using he
  obtain ⟨p, hp, dense, _⟩ := momentDensity w hw h0 (1/4) (by norm_num) hm
  let Xs : Polynomial.Sequence ℝ := ⟨fun n => X^n, fun n => degree_X_pow n⟩
  have hx : ∀ n, ⇑(p n) =ᵐ[μ] fun x => Complex.ofReal ((Xs n).eval x) := by
    intro n
    simpa [Xs] using hp n
  choose f _ hf using fun n => represent Xs p hx (P n)
  have pair (m n : ℕ) : inner ℂ (f m) (f n) =
      Complex.ofReal (∫ x : ℝ, (P m).eval x * (P n).eval x * w x) := by
    rw [L2.inner_def, ← integral_complex_ofReal]
    refine Eq.trans (integral_congr_ae (show _ =ᵐ[μ] fun x =>
      inner ℂ (Complex.ofReal ((P m).eval x)) (Complex.ofReal ((P n).eval x)) from ?_)) ?_
    · filter_upwards [hf m, hf n] with x h1 h2
      rw [h1,h2]
    · rw [integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal (by simp)]
      apply integral_congr_ae
      filter_upwards with x
      simp [ENNReal.toReal_ofReal, h0, Complex.real_smul, mul_comm, mul_left_comm, mul_assoc]
  refine ⟨hm, f, hf, ?_, ?_, ?_⟩
  · intro m n h
    rw [pair, ho m n h, Complex.ofReal_zero]
  · intro n
    have h := pair n n
    rw [hn, inner_self_eq_norm_sq_to_K] at h
    exact Complex.ofReal_injective (by simpa using h)
  · apply dense.mono
    apply SetLike.coe_subset_coe.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨n, rfl⟩
    obtain ⟨g, hg, eg⟩ := represent ⟨P, hd⟩ f hf (X^n)
    have eq : p n = g := by
      apply Lp.ext
      exact (hp n).trans (by simpa using eg.symm)
    rwa [eq]

theorem hermite_system :
    Specs.hermitePhys_rodrigues ∧ completeWeightedSystem hermiteWeight hermitePhys
      (fun n => 2^n * n.factorial * √π) := by
  refine ⟨hermitePhys_rodrigues, system_of_degree _ _ _ ?_ (fun x => exp_pos _ |>.le)
    ?_ (fun n => (hermitePhys_degree n).1) hermitePhys_orthogonal ?_⟩
  · unfold hermiteWeight
    fun_prop
  · apply ((integrable_exp_neg_mul_sq (b := 1/2) (by norm_num)).const_mul (exp 1)).mono'
      (by unfold hermiteWeight; fun_prop)
    filter_upwards with x
    simp only [hermiteWeight, Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _),
      ← exp_add, exp_le_exp]
    nlinarith [sq_nonneg (|x| - 1), sq_abs x]
  · intro n
    simpa only [hermiteWeight, sq] using hermitePhys_norm n

private lemma lag_integral (a : ℝ) (q : ℝ → ℝ) :
    (∫ x, q x * laguerreWeight a x) =
      ∫ x in Ioi (0 : ℝ), q x * (x ^ a * exp (-x)) := by
  rw [← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with x
  by_cases h : x ∈ Ioi (0 : ℝ) <;> simp [laguerreWeight, h]

theorem laguerre_system :
    Specs.laguerre_rodrigues ∧ ∀ a : ℝ, -1 < a →
      completeWeightedSystem (laguerreWeight a) (laguerre a)
        (fun n => Gamma (n+a+1) / n.factorial) := by
  refine ⟨laguerre_rodrigues, ?_⟩
  intro a ha
  refine system_of_degree _ _ _ ?_ ?_ ?_ (fun n => (laguerre_degree a n).1) ?_ ?_
  · apply Measurable.indicator _ measurableSet_Ioi
    fun_prop
  · intro x
    by_cases h : x ∈ Ioi (0 : ℝ)
    · rw [laguerreWeight, indicator_of_mem h]
      exact mul_nonneg (rpow_nonneg (le_of_lt h) _) (exp_pos _).le
    · simp [laguerreWeight, h]
  · have h := integrableOn_rpow_mul_exp_neg_mul_rpow ha (p := 1) (b := 1/2)
      (by norm_num) (by norm_num)
    apply ((integrable_indicator_iff measurableSet_Ioi).mpr h).congr
    filter_upwards with x
    by_cases hx : x ∈ Ioi (0 : ℝ)
    · rw [laguerreWeight, indicator_of_mem hx, indicator_of_mem hx, abs_of_pos hx,
        Real.rpow_one, mul_assoc, ← exp_add]
      ring_nf
    · simp [laguerreWeight, hx]
  · intro m n h
    rw [lag_integral a (fun x => (laguerre a m).eval x * (laguerre a n).eval x)]
    exact laguerre_orthogonal a ha m n h
  · intro n
    rw [lag_integral a (fun x => (laguerre a n).eval x * (laguerre a n).eval x)]
    exact laguerre_norm a ha n

end JointExpansions.AN14
