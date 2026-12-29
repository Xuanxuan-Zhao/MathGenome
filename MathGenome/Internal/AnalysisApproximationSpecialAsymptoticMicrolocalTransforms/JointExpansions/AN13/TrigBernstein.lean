import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.TrigBernstein
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.PeriodicError
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.FejerKernel

noncomputable section
open MeasureTheory
open scoped ENNReal ComplexConjugate
namespace JointExpansions.AN13.Periodic
open FejerKernel
local notation "𝕋" => Periodic.Circle
local notation "τ" => (2 * Real.pi)
local notation "B" => C(𝕋, ℂ)

private def shift (T : B) (y : 𝕋) : B :=
  ⟨fun x => T (x - y), T.continuous.comp (continuous_id.sub continuous_const)⟩

private def sectionMap (m : ℕ) (j : ℤ) (T : B) (y : 𝕋) : B :=
  (kernel m y * mode j y) • shift T y

private lemma section_int (m : ℕ) (j : ℤ) (T : B) :
    Integrable (sectionMap m j T) haar := by
  let A : C(𝕋 × 𝕋, ℂ) :=
    ⟨fun z => kernel m z.1 * mode j z.1 * T (z.2 - z.1),
      (((P102.Periodic.fejerKernel_continuous τ m).comp continuous_fst).mul
        ((mode j).continuous.comp continuous_fst)).mul
        (T.continuous.comp (continuous_snd.sub continuous_fst))⟩
  exact A.curry.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private def avg (m : ℕ) (j : ℤ) : B →ₗ[ℂ] B where
  toFun T := ∫ y, sectionMap m j T y ∂haar
  map_add' T U := by
    rw [← integral_add (section_int m j T) (section_int m j U)]
    congr 1
    funext y
    exact smul_add _ (shift T y) (shift U y)
  map_smul' a T := by
    change _ = a • ∫ y, sectionMap m j T y ∂haar
    rw [← integral_smul]
    congr 1
    funext y
    exact smul_comm _ a (shift T y)

private lemma avg_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (L : B →L[ℂ] E) (T : B) (hs : ∀ y, ‖L (shift T y)‖ ≤ ‖L T‖) (m : ℕ) (j : ℤ) :
    ‖L (avg m j T)‖ ≤ ‖L T‖ := by
  change ‖L (∫ y, sectionMap m j T y ∂haar)‖ ≤ _
  rw [← L.integral_comp_comm (section_int m j T)]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hi := section_int m j T
  calc
    _ ≤ ∫ y, (kernel m y).re * ‖L T‖ ∂haar := by
      apply integral_mono (L.integrable_comp hi).norm
        ((P102.Periodic.fejerKernel_integrable τ m).re.mul_const _)
      intro y
      have he : ‖kernel m y‖ = (kernel m y).re := by
        change ‖((kernel m y).re : ℂ)‖ = _
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (nonnegative m y).2]
      change ‖L (sectionMap m j T y)‖ ≤ (kernel m y).re * ‖L T‖
      rw [sectionMap, map_smul, norm_smul, norm_mul, he,
        show ‖mode j y‖ = 1 from _root_.Circle.norm_coe _, mul_one]
      exact mul_le_mul_of_nonneg_left (hs y) (nonnegative m y).2
    _ = _ := by
      rw [integral_mul_const, show (∫ y, (kernel m y).re ∂haar) = 1 from
        P102.Periodic.fejerKernel_re_mass τ m, one_mul]

private lemma phase (k j : ℤ) (x y : 𝕋) :
    mode j y * mode k (x - y) = conj (mode (k-j) y) * mode k x := by
  have h : mode k (x-y) = mode k x * mode (-k) y := by
    simp only [mode, P102.Periodic.mode, fourier_apply, sub_eq_add_neg, zsmul_add,
      zsmul_neg, neg_zsmul, AddCircle.toCircle_add, _root_.Circle.coe_mul]
  rw [h]
  change _ = conj (fourier (k-j) y) * _
  rw [← fourier_neg, show -(k-j) = j + -k by omega, fourier_add]
  change _ = mode j y * mode (-k) y * mode k x
  ring

private lemma avg_mode (m : ℕ) (j k : ℤ) :
    avg m j (mode k) = coefficient (kernel m) (k-j) • mode k := by
  ext x : 1
  change (∫ y, sectionMap m j (mode k) y ∂haar) x =
    (∫ y, kernel m y * conj (mode (k-j) y) ∂haar) * mode k x
  rw [ContinuousMap.integral_apply (section_int m j _), ← integral_mul_const]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    change kernel m y * mode j y * mode k (x-y) = _
    rw [mul_assoc, phase]
    exact (mul_assoc _ _ _).symm

private lemma triangle_coeff (m : ℕ) (k : ℤ) (hk : k ≤ ↑(m+1 : ℕ)) :
    coefficient (kernel m) (k - ↑(m+1 : ℕ)) =
      ((max 0 (k : ℝ) / ((m : ℝ)+1) : ℝ) : ℂ) := by
  rw [coefficients]
  have h : (((k - ↑(m+1 : ℕ)).natAbs : ℕ) : ℝ) = (m : ℝ)+1-k := by
    have hh : (((k - ↑(m+1 : ℕ)).natAbs : ℕ) : ℤ) = (m : ℤ)+1-k := by omega
    simpa only [Int.cast_natCast, Int.cast_sub, Int.cast_add, Int.cast_one] using
      congrArg (fun z : ℤ => (z : ℝ)) hh
  rw [h, show 1 - ((m : ℝ)+1-k) / (m+1) = k / ((m : ℝ)+1) by field_simp; ring]
  have hp : 0 < (m : ℝ)+1 := by positivity
  rcases le_total 0 (k : ℝ) with h | h
  · rw [max_eq_right h, max_eq_right (div_nonneg h hp.le)]
  · rw [max_eq_left h, max_eq_left (div_nonpos_of_nonpos_of_nonneg h hp.le), zero_div]

-- The two translated Fejér triangles have difference k/(m+1) on the
-- entire frequency interval, including its two endpoints.
private def diffOp (m : ℕ) : B →ₗ[ℂ] B :=
  (Complex.I * (↑(m+1 : ℕ) : ℂ)) • (avg m ↑(m+1 : ℕ) - avg m (-↑(m+1 : ℕ)))

private lemma diff_mode (m : ℕ) (k : ℤ) (hk : k ∈ Set.Icc (-↑(m+1 : ℕ)) ↑(m+1 : ℕ)) :
    diffOp m (mode k) = (Complex.I * k) • mode k := by
  obtain ⟨hl, hu⟩ := hk
  have e : coefficient (kernel m) (k - -↑(m+1 : ℕ)) =
      coefficient (kernel m) (-k - ↑(m+1 : ℕ)) := by
    rw [coefficients, coefficients, show (k - -↑(m+1 : ℕ)).natAbs =
      (-k - ↑(m+1 : ℕ)).natAbs by omega]
  rw [diffOp, LinearMap.smul_apply, LinearMap.sub_apply, avg_mode, avg_mode, e,
    triangle_coeff m k hu, triangle_coeff m (-k) (by omega), ← sub_smul, smul_smul]
  congr 1
  have eq : max 0 (k : ℝ) - max 0 ((-k : ℤ) : ℝ) = k := by
    push_cast
    rcases le_total 0 (k : ℝ) with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_left h, max_eq_right (neg_nonneg.mpr h), zero_sub, neg_neg]
  rw [← Complex.ofReal_sub, ← sub_div, eq]
  push_cast
  field_simp

private lemma diff_step (m : ℕ) (T : B) (ht : T ∈ complexTrigDegree (m+1)) :
    diffOp m T ∈ complexTrigDegree (m+1) ∧
    ∀ t : ℝ, HasDerivAt (fun u : ℝ => T (u : 𝕋)) (diffOp m T (t : 𝕋)) t := by
  induction ht using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k,hk,rfl⟩ := hf
    rw [diff_mode m k hk]
    refine ⟨Submodule.smul_mem _ _ (Submodule.subset_span ⟨k,hk,rfl⟩), fun t => ?_⟩
    simp only [ContinuousMap.smul_apply, smul_eq_mul, mode_coe]
    simpa only [id_eq, Complex.ofReal_one, mul_one, mul_comm] using
      ((hasDerivAt_id t).ofReal_comp.const_mul (Complex.I * k)).cexp
  | zero =>
    rw [map_zero]
    exact ⟨Submodule.zero_mem _, fun t => hasDerivAt_const t (0 : ℂ)⟩
  | add f g _ _ hf hg =>
    rw [map_add]
    exact ⟨Submodule.add_mem _ hf.1 hg.1, fun t => (hf.2 t).add (hg.2 t)⟩
  | smul a f _ hf =>
    rw [map_smul]
    exact ⟨Submodule.smul_mem _ _ hf.1, fun t => (hf.2 t).const_mul a⟩

private lemma iter_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (L : B →L[ℂ] E) (hs : ∀ (T : B) y, ‖L (shift T y)‖ ≤ ‖L T‖) (m r : ℕ) (T : B) :
    ‖L ((diffOp m)^[r] T)‖ ≤ (10 * (↑(m+1 : ℕ) : ℝ)) ^ r * ‖L T‖ := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (by positivity))
    generalize (diffOp m)^[r] T = U
    rw [diffOp, LinearMap.smul_apply, LinearMap.sub_apply, map_smul, map_sub,
      norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add (avg_bound L U (hs U) m _) (avg_bound L U (hs U) m _))) (by positivity)).trans ?_
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (m+1)) (norm_nonneg (L U))]

private lemma iter_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ℂ →L[ℝ] E) (m r : ℕ) (T : B) (ht : T ∈ complexTrigDegree (m+1)) :
    ∀ t : ℝ, iteratedDeriv r (fun u : ℝ => L (T (u : 𝕋))) t =
      L (((diffOp m)^[r] T) (t : 𝕋)) := by
  induction r generalizing T with
  | zero => simp
  | succ r ih =>
    obtain ⟨hd,hh⟩ := diff_step m T ht
    have he : deriv (fun u : ℝ => L (T (u : 𝕋))) =
        fun u : ℝ => L (diffOp m T (u : 𝕋)) := by
      funext u
      exact (L.hasFDerivAt.comp_hasDerivAt u (hh u)).deriv
    intro t
    rw [iteratedDeriv_succ', he, Function.iterate_succ_apply]
    exact ih _ hd t

private lemma lp_shift (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : B) (y : 𝕋) :
    ‖ContinuousMap.toLp p haar ℂ (shift T y)‖ ≤ ‖ContinuousMap.toLp p haar ℂ T‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (ContinuousMap.coeFn_toLp (p := p) haar (𝕜 := ℂ) _),
    eLpNorm_congr_ae (ContinuousMap.coeFn_toLp (p := p) haar (𝕜 := ℂ) T)]
  exact le_of_eq (congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving
    T.continuous.aestronglyMeasurable (measurePreserving_sub_right haar y) (p := p)))

private lemma sup_shift (U : B) (y : 𝕋) : ‖shift U y‖ ≤ ‖U‖ :=
  (ContinuousMap.norm_le (shift U y) (norm_nonneg U)).mpr fun x =>
    U.norm_coe_le_norm (x-y)

theorem complexTrigBernstein : Specs.JointExpansions.AN13.Periodic.complexTrigBernstein := by
  intro n r hn _ T ht
  cases n with
  | zero => omega
  | succ m =>
    refine ⟨(diffOp m)^[r] T, iter_deriv (ContinuousLinearMap.id ℝ ℂ) m r T ht,
      iter_bound (ContinuousLinearMap.id ℂ B) sup_shift m r T, fun p _ _ =>
        iter_bound (ContinuousMap.toLp p haar ℂ) (lp_shift p) m r T⟩

private def liftReal (T : C(𝕋, ℝ)) : B :=
  ⟨fun x => (T x : ℂ), Complex.continuous_ofReal.comp T.continuous⟩

private lemma lift_mem (n : ℕ) (T : C(𝕋, ℝ)) (ht : T ∈ realTrigDegree n) :
    liftReal T ∈ complexTrigDegree n := by
  have hm (k : ℤ) (h : -(n : ℤ) ≤ k ∧ k ≤ n) : mode k ∈ complexTrigDegree n :=
    Submodule.subset_span ⟨k,h,rfl⟩
  induction ht using Submodule.span_induction with
  | mem f hf =>
    rcases hf with rfl | (⟨k,hk,rfl⟩ | ⟨k,hk,rfl⟩)
    · have e : liftReal 1 = mode 0 := by
        ext x : 1
        exact (Complex.ofReal_one.trans fourier_zero.symm)
      rw [e]
      exact hm _ (by omega)
    · obtain ⟨_,hu⟩ := hk
      have e : liftReal (cosMode k) = (2 : ℂ)⁻¹ • (mode k + mode (-↑k)) := by
        ext x : 1
        change ((fourier (k : ℤ) x).re : ℂ) =
          (2 : ℂ)⁻¹ * (fourier k x + fourier (-↑k) x)
        rw [fourier_neg]
        apply Complex.ext <;> simp <;> ring
      rw [e]
      exact Submodule.smul_mem _ _ (Submodule.add_mem _ (hm _ (by omega)) (hm _ (by omega)))
    · obtain ⟨_,hu⟩ := hk
      have e : liftReal (sinMode k) = (-Complex.I / 2) • (mode k - mode (-↑k)) := by
        ext x : 1
        change ((fourier (k : ℤ) x).im : ℂ) =
          (-Complex.I / 2) * (fourier k x - fourier (-↑k) x)
        rw [fourier_neg]
        apply Complex.ext <;> simp [Complex.div_re, Complex.div_im] <;> ring
      rw [e]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (hm _ (by omega)) (hm _ (by omega)))
  | zero =>
    rw [show liftReal 0 = 0 by ext x : 1; exact Complex.ofReal_zero]
    exact Submodule.zero_mem _
  | add f g _ _ hf hg =>
    rw [show liftReal (f+g) = liftReal f + liftReal g by
      ext x : 1; exact Complex.ofReal_add (f x) (g x)]
    exact Submodule.add_mem _ hf hg
  | smul a f _ hf =>
    rw [show liftReal (a • f) = (a : ℂ) • liftReal f by
      ext x : 1; exact Complex.ofReal_mul a (f x)]
    exact Submodule.smul_mem _ _ hf

private lemma lp_mono {K F : Type} [RCLike K] [RCLike F]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (U : C(𝕋, K)) (V : C(𝕋, F)) (h : ∀ x, ‖U x‖ ≤ ‖V x‖) :
    ‖ContinuousMap.toLp p haar K U‖ ≤ ‖ContinuousMap.toLp p haar F V‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [ContinuousMap.coeFn_toLp (p := p) haar (𝕜 := K) U,
    ContinuousMap.coeFn_toLp (p := p) haar (𝕜 := F) V] with x hx hy
  rw [hx, hy]
  exact h x

theorem realTrigBernstein : Specs.JointExpansions.AN13.Periodic.realTrigBernstein := by
  intro n r hn _ T ht
  cases n with
  | zero => omega
  | succ m =>
    let U := liftReal T
    let V := (diffOp m)^[r] U
    let D : C(𝕋, ℝ) := ⟨fun x => (V x).re, Complex.continuous_re.comp V.continuous⟩
    have hd (x : 𝕋) : ‖D x‖ ≤ ‖V x‖ := Complex.abs_re_le_norm _
    have hu (x : 𝕋) : ‖U x‖ ≤ ‖T x‖ := (Complex.norm_real _).le
    refine ⟨D, iter_deriv Complex.reCLM m r U (lift_mem _ T ht), ?_, ?_⟩
    · have hD : ‖D‖ ≤ ‖V‖ := (ContinuousMap.norm_le D (norm_nonneg V)).mpr
        fun x => (hd x).trans (V.norm_coe_le_norm x)
      have hU : ‖U‖ ≤ ‖T‖ := (ContinuousMap.norm_le U (norm_nonneg T)).mpr
        fun x => (hu x).trans (T.norm_coe_le_norm x)
      exact hD.trans ((iter_bound (ContinuousLinearMap.id ℂ B) sup_shift m r U).trans
        (mul_le_mul_of_nonneg_left hU (by positivity)))
    · intro p _ _
      exact (lp_mono p D V hd).trans
        ((iter_bound (ContinuousMap.toLp p haar ℂ) (lp_shift p) m r U).trans
          (mul_le_mul_of_nonneg_left (lp_mono p U T hu) (by positivity)))

end JointExpansions.AN13.Periodic
