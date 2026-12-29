import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C06_MODULUS
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.PeriodicError
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace JointExpansions.AN13.Periodic
variable {𝕂 : Type} [RCLike 𝕂]

theorem norm_translateSup (h : ℝ) (f : XSup 𝕂) : ‖translateSup h f‖ = ‖f‖ := by
  apply le_antisymm
  · exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun x => f.norm_coe_le_norm _
  · refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun x => ?_
    simpa using (translateSup h f).norm_coe_le_norm (x - (h : Circle))

variable (p : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (p < ∞)]

theorem norm_translateLp (h : ℝ) (f : XLp 𝕂 p) : ‖translateLp p h f‖ = ‖f‖ :=
  Lp.norm_compMeasurePreserving f (measurePreserving_add_right haar (h : Circle))

theorem translateSup_add (a b : ℝ) :
    translateSup (𝕂 := 𝕂) (a+b) = translateSup a * translateSup b := by
  ext f x
  simp [Module.End.mul_apply, add_assoc]

theorem translateLp_add (a b : ℝ) :
    translateLp (𝕂 := 𝕂) p (a+b) = translateLp p a * translateLp p b := by
  apply LinearMap.ext
  intro f
  apply Lp.ext
  refine (translateLp_ae p _ f).trans ((Filter.EventuallyEq.trans
    (translateLp_ae p a (translateLp p b f)) ?_).symm)
  filter_upwards [(measurePreserving_add_right haar (a : Circle)).quasiMeasurePreserving.ae
    (translateLp_ae p b f)] with x hx
  simpa only [AddCircle.coe_add, add_assoc] using hx

theorem translateLp_toLp (h : ℝ) (f : XSup 𝕂) :
    translateLp p h (ContinuousMap.toLp p haar 𝕂 f) =
      ContinuousMap.toLp p haar 𝕂 (translateSup h f) := by
  apply Lp.ext
  refine (translateLp_ae p _ _).trans (Filter.EventuallyEq.trans ?_
    (ContinuousMap.coeFn_toLp haar _).symm)
  filter_upwards [(measurePreserving_add_right haar (h : Circle)).quasiMeasurePreserving.ae
    (ContinuousMap.coeFn_toLp (p := p) (𝕜 := 𝕂) haar f)] with x hx
  exact hx

variable {E : Type} [NormedAddCommGroup E] [NormedSpace 𝕂 E]

private lemma power_bound (A : Module.End 𝕂 E) (c : ℝ) (hc : 0 ≤ c)
    (ha : ∀ f, ‖A f‖ ≤ c * ‖f‖) (r : ℕ) (f : E) :
    ‖(A ^ r) f‖ ≤ c ^ r * ‖f‖ := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', Module.End.mul_apply, pow_succ' c, mul_assoc]
    exact (ha _).trans (mul_le_mul_of_nonneg_left ih hc)

private lemma subdivide (T : ℝ → Module.End 𝕂 E)
    (ha : ∀ a b, T (a+b) = T a * T b) (hn : ∀ a f, ‖T a f‖ = ‖f‖)
    (v : ℝ) (q r : ℕ) (f : E) :
    ‖((T (q * v) - 1) ^ r) f‖ ≤ (q : ℝ) ^ r * ‖((T v - 1) ^ r) f‖ := by
  have hp (n : ℕ) (g : E) : ‖((T v)^n) g‖ = ‖g‖ := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Module.End.mul_apply, hn, ih]
  have hz : T 0 = 1 := by
    apply LinearMap.ext
    intro g
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    rw [← hn 0, map_sub, ← Module.End.mul_apply, ← ha, zero_add, Module.End.one_apply, sub_self, norm_zero]
  have hpow : T (q * v) = T v ^ q := by
    induction q with
    | zero => simp [hz]
    | succ q ih => rw [Nat.cast_succ, add_mul, one_mul, ha, ih, pow_succ]
  let S := ∑ i ∈ Finset.range q, T v ^ i
  have hcomm : Commute S (T v - 1) :=
    Commute.sum_left _ _ _ fun i _ =>
      ((Commute.refl (T v)).pow_left i).sub_right (Commute.one_right _)
  rw [hpow, ← geom_sum_mul, hcomm.mul_pow, Module.End.mul_apply]
  refine power_bound S q (by positivity) ?_ r _
  intro g
  unfold S
  rw [LinearMap.sum_apply]
  exact (norm_sum_le _ _).trans (by simp [hp])

private lemma bounds (T : ℝ → Module.End 𝕂 E)
    (ha : ∀ a b, T (a+b) = T a * T b) (hn : ∀ a f, ‖T a f‖ = ‖f‖)
    (r : ℕ) (f : E) (u t : ℝ) (hu : 0 ≤ u) (ht : 0 < t) :
    (⨆ h : {h : ℝ // |h| ≤ u}, ‖((T h - 1)^r) f‖) ≤
      (1 + u / t)^r * (⨆ h : {h : ℝ // |h| ≤ t}, ‖((T h - 1)^r) f‖) ∧
    (⨆ h : {h : ℝ // |h| ≤ t}, ‖((T h - 1)^r) f‖) ≤ 2^r * ‖f‖ := by
  have : Nonempty {h : ℝ // |h| ≤ u} := ⟨0, by simpa using hu⟩
  have : Nonempty {h : ℝ // |h| ≤ t} := ⟨0, by simpa using ht.le⟩
  have hb (h : ℝ) : ‖((T h - 1)^r) f‖ ≤ 2^r * ‖f‖ := by
    refine power_bound _ _ (by norm_num) ?_ _ _
    intro g
    simpa only [LinearMap.sub_apply, Module.End.one_apply, hn, two_mul] using
      (norm_sub_le (T h g) g)
  refine ⟨ciSup_le fun h => ?_, ciSup_le fun h => hb h⟩
  let q := ⌊u/t⌋₊ + 1
  have hq : 0 < (q : ℝ) := by unfold q; positivity
  have hqu : (q : ℝ) ≤ 1 + u/t := by
    rw [add_comm]
    simpa [q] using Nat.floor_le (div_nonneg hu ht.le)
  let v := h.val / q
  have hv : |v| ≤ t := by
    rw [show v = h.val / q from rfl, abs_div, abs_of_pos hq, div_le_iff₀ hq, mul_comm]
    exact h.property.trans ((div_le_iff₀ ht).mp (by simpa [q] using (Nat.lt_floor_add_one (u/t)).le))
  have he := subdivide T ha hn v q r f
  rw [show (q : ℝ) * v = h.val from mul_div_cancel₀ _ hq.ne'] at he
  refine he.trans (mul_le_mul (pow_le_pow_left₀ hq.le hqu r) ?_ (norm_nonneg _) (by positivity))
  exact le_ciSup (f := fun a : {h : ℝ // |h| ≤ t} => ‖((T a - 1)^r) f‖)
    ⟨_, by rintro _ ⟨a, rfl⟩; exact hb a⟩ ⟨v,hv⟩

theorem modulusSup_bounds : Specs.JointExpansions.AN13.Periodic.modulusSup_bounds := by
  intro K _ r _ f u t hu ht
  exact bounds (translateSup (𝕂 := K)) translateSup_add norm_translateSup r f u t hu ht

theorem modulusLp_bounds : Specs.JointExpansions.AN13.Periodic.modulusLp_bounds := by
  intro K _ p _ _ r _ f u t hu ht
  exact bounds (translateLp (𝕂 := K) p) (translateLp_add p) (norm_translateLp p) r f u t hu ht

private lemma continuous_shift (f : XSup 𝕂) :
    Continuous (fun a : ℝ => translateSup a f) := by
  have hc : Continuous (fun a : ℝ => (a : Circle)) := AddCircle.continuous_mk' _
  let A : C(ℝ × Circle, 𝕂) :=
    ⟨fun z => f (z.2 + (z.1 : Circle)), f.continuous.comp
      (continuous_snd.add (hc.comp continuous_fst))⟩
  exact A.curry.continuous

theorem translateSup_sub_eq_integral (f g : XSup 𝕂)
    (hd : ∀ x : ℝ, HasDerivAt (fun y : ℝ => f (y : Circle)) (g (x : Circle)) x)
    (h : ℝ) :
    translateSup h f - f = ∫ a in (0 : ℝ)..h, translateSup a g := by
  apply ContinuousMap.ext
  intro z
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  let L : XSup 𝕂 →L[ℝ] 𝕂 := ContinuousMap.evalCLM ℝ (x : Circle)
  change f ((x : Circle) + (h : Circle)) - f (x : Circle) =
    L (∫ a in (0 : ℝ)..h, translateSup a g)
  rw [← L.intervalIntegral_comp_comm ((continuous_shift g).intervalIntegrable 0 h)]
  have hc : Continuous (fun a : ℝ => (a : Circle)) := AddCircle.continuous_mk' _
  have hi : IntervalIntegrable (fun a : ℝ => g ((x+a : ℝ) : Circle)) volume 0 h :=
    (g.continuous.comp (hc.comp (continuous_const.add continuous_id))).intervalIntegrable _ _
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun a => f ((x+a : ℝ) : Circle))
    (fun a _ => HasDerivAt.comp_const_add x a (hd (x+a))) hi
  change _ = ∫ a in (0 : ℝ)..h, g ((x : Circle) + (a : Circle))
  simpa only [add_zero, AddCircle.coe_add] using he.symm

private lemma derivative_step [NormedSpace ℝ E] [CompleteSpace E]
    (J : XSup 𝕂 →L[𝕂] E) (hn : ∀ a g, ‖J (translateSup a g)‖ = ‖J g‖)
    (f g : XSup 𝕂)
    (hd : ∀ x : ℝ, HasDerivAt (fun y : ℝ => f (y : Circle)) (g (x : Circle)) x)
    (h : ℝ) :
    ‖J (translateSup h f - f)‖ ≤ |h| * ‖J g‖ := by
  rw [translateSup_sub_eq_integral f g hd h,
    ← J.intervalIntegral_comp_comm ((continuous_shift g).intervalIntegrable 0 h), mul_comm |h|]
  simpa only [sub_zero] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := h)
      (f := fun a => J (translateSup a g)) (C := ‖J g‖) fun a _ => (hn a g).le)

private lemma derivative_bound [NormedSpace ℝ E] [CompleteSpace E]
    (J : XSup 𝕂 →L[𝕂] E) (T : ℝ → Module.End 𝕂 E)
    (hj : ∀ h f, T h (J f) = J (translateSup h f))
    (hn : ∀ a f, ‖T a f‖ = ‖f‖)
    (r : ℕ) (F : ℕ → XSup 𝕂)
    (hd : ∀ j < r, ∀ x : ℝ, HasDerivAt (fun y : ℝ => F j (y : Circle))
      (F (j+1) (x : Circle)) x) (t : ℝ) (ht : 0 < t) :
    (⨆ h : {h : ℝ // |h| ≤ t}, ‖((T h - 1)^r) (J (F 0))‖) ≤ t^r * ‖J (F r)‖ := by
  have : Nonempty {h : ℝ // |h| ≤ t} := ⟨0, by simpa using ht.le⟩
  apply ciSup_le
  rintro ⟨h, hh⟩
  induction r generalizing F with
  | zero => simp
  | succ r ih =>
    let G : ℕ → XSup 𝕂 := fun j => translateSup h (F j) - F j
    have hg : ∀ j < r, ∀ x : ℝ, HasDerivAt (fun y : ℝ => G j (y : Circle))
        (G (j+1) (x : Circle)) x := by
      intro j hj' x
      have d := hd j (Nat.lt_succ_of_lt hj')
      simpa only [G, ContinuousMap.sub_apply, translateSup_apply, AddCircle.coe_add, Pi.sub_def] using
        (HasDerivAt.comp_add_const x h (d (x+h))).sub (d x)
    have hs := derivative_step J (fun a g => by rw [← hj, hn])
      (F r) (F (r+1)) (hd r (Nat.lt_succ_self _)) h
    change ‖((T h - 1)^(r+1)) (J (F 0))‖ ≤ _
    rw [pow_succ, Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply,
      hj, ← map_sub, pow_succ t, mul_assoc]
    exact (ih G hg).trans (mul_le_mul_of_nonneg_left
      (hs.trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _))) (pow_nonneg ht.le _))

theorem modulusSup_deriv : Specs.JointExpansions.AN13.Periodic.modulusSup_deriv := by
  intro K _ r _ F hd t ht
  exact derivative_bound (ContinuousLinearMap.id K (XSup K)) translateSup
    (fun _ _ => rfl) norm_translateSup r F hd t ht

theorem modulusLp_deriv : Specs.JointExpansions.AN13.Periodic.modulusLp_deriv := by
  intro K _ p _ _ r _ F hd t ht
  exact derivative_bound (ContinuousMap.toLp p haar K) (translateLp p)
    (translateLp_toLp p) (norm_translateLp p) r F hd t ht

end JointExpansions.AN13.Periodic
