import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.BMultiplier
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PeriodicFourier

noncomputable section
open MeasureTheory AN06.Fourier Complex FourierTransform Filter
open scoped ENat ENNReal SchwartzMap TemperedDistribution LineDeriv
namespace JointExpansions.AN19.BModel
variable {q : ℕ}

private lemma weightedDeriv (δ s : ℝ) (u : ℝ → ℂ) (v : ℂ) (h : HasDerivAt u v s) :
    HasDerivAt (fun t => (Real.exp t ^ δ : ℝ) • u t)
      ((Real.exp s ^ δ : ℝ) • (v + δ • u s)) s := by
  simp_rw [← Real.exp_mul]
  convert ((((hasDerivAt_id' s).mul_const δ).exp).smul h) using 1
  simp [smul_add, mul_smul]

theorem logarithm : Expected.logarithm := by
  refine ⟨fun F => integral_comp_log_Ioi_zero F, ?_⟩
  intro δ s u v h
  apply weightedDeriv
  exact h.scomp s (Real.hasDerivAt_exp s)

theorem twice : Expected.twice := by
  intro δ s u v w hu hv
  rw [show deriv (fun t => (Real.exp t ^ δ : ℝ) • u t) =
      fun t => (Real.exp t ^ δ : ℝ) • (v t + δ • u t) from
    funext fun t => (weightedDeriv δ t u _ (hu t)).deriv]
  convert weightedDeriv δ s _ _ (hv.add ((hu s).const_smul δ)) using 1
  simp [smul_add, pow_two, mul_smul, two_smul, add_assoc]

private lemma distMul (f g : Line) (m : ℝ → ℂ) (hm : m.HasTemperateGrowth) :
    (g : 𝓢'(ℝ, ℂ)) = TemperedDistribution.smulLeftCLM ℂ m f ↔
    ∀ᵐ x : ℝ, g x = m x * f x := by
  constructor
  · intro h
    refine ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp g).locallyIntegrable (by simp))
      (LocallyIntegrable.continuous_mul hm.1.continuous
        ((Lp.memLp f).locallyIntegrable (by simp))) ?_
    intro a ha hc
    have h1 : HasCompactSupport (ofRealCLM ∘ a) := hc.comp_left rfl
    have h2 : ContDiff ℝ (↑(⊤ : ℕ∞)) (ofRealCLM ∘ a) := (ofRealCLM.contDiff).comp ha
    have e := congrArg (fun T : 𝓢'(ℝ, ℂ) => T (h1.toSchwartzMap h2)) h
    simpa [hm, Complex.real_smul, mul_assoc, mul_left_comm, mul_comm] using e
  · intro h
    ext1 φ
    simp only [Lp.toTemperedDistribution_apply, TemperedDistribution.smulLeftCLM_apply_apply]
    apply integral_congr_ae
    filter_upwards [h] with x hx
    simp [hx, hm, mul_left_comm, mul_assoc]

def freq (a : Option (Fin q)) (k : Frequency q) (ξ : ℝ) : ℝ :=
  match a with
  | none => tau ξ
  | some j => k j

def symb (a : Option (Fin q)) (k : Frequency q) (ξ : ℝ) : ℂ := I * freq a k ξ

theorem weak_iff (a : Option (Fin q)) (f g : Modes q) :
    Weak a f g ↔ Product (symb a) f g := by
  unfold Weak Product hat
  apply forall_congr'
  intro k
  cases a with
  | none =>
    change (g k : 𝓢'(ℝ, ℂ)) = ∂_{(1 : ℝ)} (f k : 𝓢'(ℝ, ℂ)) ↔ _
    rw [← (fourierEquiv ℂ 𝓢'(ℝ, ℂ)).injective.eq_iff]
    simp only [fourierEquiv_apply, TemperedDistribution.fourier_lineDerivOp_eq,
      Lp.fourier_toTemperedDistribution_eq]
    have hg : Function.HasTemperateGrowth (fun x : ℝ => (inner ℝ x 1 : ℂ)) := by fun_prop
    rw [← distMul _ _ _ (by unfold symb freq tau; fun_prop)]
    have e : symb (q := q) none k =
        (2 * Real.pi * I) • (fun x : ℝ => (inner ℝ x 1 : ℂ)) := by
      ext1 x
      simp [symb, freq, tau]
      ring
    rw [e, TemperedDistribution.smulLeftCLM_smul hg]
    rfl
  | some j =>
    change g k = (I * (k j : ℂ)) • f k ↔ _
    rw [← (Lp.fourierTransformₗᵢ ℝ ℂ).injective.eq_iff, map_smul]
    change 𝓕 (g k) = (I * (k j : ℂ)) • 𝓕 (f k) ↔ _
    have h := Lp.coeFn_smul (I * (k j : ℂ)) (𝓕 (f k))
    simp only [symb, freq, ofReal_intCast]
    exact ⟨fun he => he ▸ h, fun he => Lp.ext (EventuallyEq.trans he h.symm)⟩
private lemma squares (f : Modes q) : HasSum (fun k => ‖f k‖^2) (‖f‖^2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    lp.hasSum_norm (by simp : 0 < (2 : ℝ≥0∞).toReal) f

def transform (q : ℕ) : Modes q ≃ₗᵢ[ℂ] Modes q where
  toFun f := ⟨hat f, (lp.memℓp f).mono' (by intro k; simp [hat])⟩
  invFun f := ⟨fun k => 𝓕⁻ (f k), (lp.memℓp f).mono' (by
    intro k; exact ((Lp.fourierTransformₗᵢ ℝ ℂ).symm.norm_map _).le)⟩
  left_inv f := lp.ext (funext fun k => fourierInv_fourier_eq (f k))
  right_inv f := lp.ext (funext fun k => fourier_fourierInv_eq (f k))
  map_add' f g := lp.ext (funext fun k => fourier_add (f k) (g k))
  map_smul' c f := lp.ext (funext fun k => fourier_smul c (f k))
  norm_map' f := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    apply HasSum.unique (squares _)
    simpa [hat] using (squares f)

private lemma dominant (m : Frequency q → ℝ → ℂ) (hm : ∀ k, Continuous (m k))
    (f g : Modes q) (h : ∀ k, ∀ᵐ ξ : ℝ, ‖m k ξ * hat f k ξ‖ ≤ ‖hat g k ξ‖) :
    ∃ u, Product m f u := by
  have hh (k : Frequency q) : MemLp (fun ξ => m k ξ * hat f k ξ) 2 volume :=
    (Lp.memLp (hat g k)).mono ((hm k).aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)) (h k)
  let v : Modes q := ⟨fun k => (hh k).toLp _, (lp.memℓp (transform q g)).mono' (by
    intro k
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [(hh k).coeFn_toLp, h k] with x hx he
    rw [hx]; exact he)⟩
  refine ⟨(transform q).symm v, fun k => ?_⟩
  change ⇑(transform q ((transform q).symm v) k) =ᵐ[volume] _
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact (hh k).coeFn_toLp

private lemma hatSub (f g : Modes q) (k : Frequency q) :
    ∀ᵐ ξ : ℝ, hat (f-g) k ξ = hat f k ξ - hat g k ξ := by
  change ⇑(transform q (f-g) k) =ᵐ[volume] _
  rw [map_sub]
  exact Lp.coeFn_sub _ _

private lemma hatSmul (c : ℂ) (f : Modes q) (k : Frequency q) :
    ∀ᵐ ξ : ℝ, hat (c • f) k ξ = c * hat f k ξ := by
  change ⇑(transform q (c • f) k) =ᵐ[volume] _
  rw [map_smul]
  exact Lp.coeFn_smul _ _

private lemma hatSum (f : Fin q → Modes q) (k : Frequency q) (s : Finset (Fin q)) :
    ∀ᵐ ξ : ℝ, hat (∑ j ∈ s, f j) k ξ = ∑ j ∈ s, hat (f j) k ξ := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change ⇑(transform q 0 k) =ᵐ[volume] _
    rw [map_zero]
    exact Lp.coeFn_zero _ _ _
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have e : hat (f a + ∑ j ∈ s, f j) k = hat (f a) k + hat (∑ j ∈ s, f j) k :=
      fourier_add _ _
    rw [e]
    filter_upwards [Lp.coeFn_add (hat (f a) k) (hat (∑ j ∈ s, f j) k), ih] with x hx hy
    rw [hx, Pi.add_apply, hy]

theorem Product.unique {m : Frequency q → ℝ → ℂ} {f g h : Modes q}
    (hg : Product m f g) (hh : Product m f h) : g = h := by
  apply (transform q).injective
  apply lp.ext
  funext k
  exact Lp.ext ((show ⇑(hat g k) =ᵐ[volume] _ from hg k).trans
    (show ⇑(hat h k) =ᵐ[volume] _ from hh k).symm)

private theorem graphProduct {c δ : ℝ} {f g : Modes q} (hg : Graph c δ f g) :
    Product (multiplier c δ) f g := by
  obtain ⟨d,h,J,rfl⟩ := hg
  intro k
  have hd (a) := (weak_iff a _ _).mp (J a).1 k
  have hh (a) : ∀ᵐ ξ : ℝ, hat (h a a) k ξ = -(freq a k ξ : ℂ)^2 * hat f k ξ := by
    filter_upwards [(weak_iff a _ _).mp ((J a).2 a) k, hd a] with x hx hy
    rw [hx, hy, symb]
    linear_combination (freq a k x : ℂ)^2 * hat f k x * I_sq
  let A := ((c:ℂ)^2 - (δ:ℂ)^2) • f
  let B := (2 * (δ:ℂ)) • d none
  let Y := fun j : Fin q => h (some j) (some j)
  filter_upwards [hatSub (A-B-h none none) (∑ j, Y j) k, hatSub (A-B) (h none none) k,
    hatSub A B k, hatSmul ((c:ℂ)^2 - (δ:ℂ)^2) f k, hatSmul (2 * (δ:ℂ)) (d none) k,
    hd none, hh none, hatSum Y k Finset.univ, ae_all_iff.mpr hh] with x h1 h2 h3 h4 h5 h6 h7 h8 h9
  unfold A B Y at *
  rw [h1,h2,h3,h4,h5,h6,h7,h8]
  simp only [h9, symb, freq, multiplier, principal, ← Finset.sum_mul, Finset.sum_neg_distrib]
  push_cast
  ring

theorem operator : Expected.operator := by
  intro q c δ f g
  constructor
  · intro h
    refine ⟨?_, graphProduct h⟩
    obtain ⟨d,r,J,_⟩ := h
    exact ⟨d,r,J⟩
  · rintro ⟨⟨d,r,J⟩,hg⟩
    refine ⟨d,r,J, hg.unique (graphProduct ?_)⟩
    exact ⟨d,r,J,rfl⟩

theorem total : Expected.total := by
  rintro q c δ f ⟨d,r,J⟩
  have h : ∃ g, Graph c δ f g := ⟨_,d,r,J,rfl⟩
  obtain ⟨g,hg⟩ := h
  exact ⟨g,hg,fun u hu => (graphProduct hu).unique (graphProduct hg)⟩

private lemma freqBound (a : Option (Fin q)) (k : Frequency q) (x : ℝ) :
    freq a k x ^ 2 ≤ principal (tau x) (fun j => k j) := by
  cases a with
  | none => exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  | some j =>
    exact le_add_of_nonneg_of_le (sq_nonneg _) (Finset.single_le_sum
      (f := fun i => (k i : ℝ)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j))

private lemma symbSq (a : Option (Fin q)) (k : Frequency q) (x : ℝ) :
    ‖symb a k x‖ ^ 2 ≤ principal (tau x) (fun j => k j) := by
  simpa [symb, norm_mul, sq_abs] using freqBound a k x

theorem domain : Expected.domain := by
  intro q f
  constructor
  · intro hf
    obtain ⟨g,hg,_⟩ := total q 1 0 f hf
    refine ⟨g, ?_⟩
    have e : multiplier (q := q) 1 0 = fun k ξ => (weight k ξ : ℂ) := by
      funext k x
      simp [multiplier, weight, add_comm]
    rw [← e]
    exact graphProduct hg
  · rintro ⟨g,hg⟩
    have make (m : Frequency q → ℝ → ℂ) (hm : ∀ k, Continuous (m k))
        (hb : ∀ k x, ‖m k x‖ ≤ weight k x) : ∃ u, Product m f u := by
      apply dominant m hm f g
      intro k
      filter_upwards [hg k] with x hx
      rw [hx, norm_mul, norm_mul, norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right ((hb k x).trans (le_abs_self _)) (norm_nonneg _)
    have hc (a : Option (Fin q)) (k : Frequency q) : Continuous (symb a k) := by
      cases a <;> unfold symb freq <;> simp only <;> first | fun_prop | (unfold tau; fun_prop)
    have first (a : Option (Fin q)) : ∃ u, Product (symb a) f u := by
      apply make _ (hc a)
      intro k x
      unfold weight
      nlinarith [symbSq a k x, sq_nonneg (‖symb a k x‖ - 1)]
    choose d hd using first
    have second (a b : Option (Fin q)) : ∃ u, Product (symb b) (d a) u := by
      obtain ⟨u,hu⟩ := make (fun k x => symb b k x * symb a k x)
        (fun k => (hc b k).mul (hc a k)) (by
          intro k x
          rw [norm_mul, weight]
          nlinarith [symbSq a k x, symbSq b k x, sq_nonneg (‖symb b k x‖ - ‖symb a k x‖)])
      refine ⟨u, fun k => ?_⟩
      filter_upwards [hu k, hd a k] with x hx hy
      rw [hx, hy, mul_assoc]
    choose h hh using second
    exact ⟨d,h,fun a => ⟨(weak_iff _ _ _).mpr (hd a), fun b => (weak_iff _ _ _).mpr (hh a b)⟩⟩

private def coeff (k : Frequency q) : Cylinder q →L[ℂ] Line :=
  (innerSL ℂ (modeL2 period q k)).compLpL 2 volume

private lemma coeff_ae (k : Frequency q) (f : Cylinder q) :
    ⇑(coeff k f) =ᵐ[volume] fun s => coefficient period q (f s) k := by
  simp_rw [Periodic.coeff_inner]
  exact (innerSL ℂ (modeL2 period q k)).coeFn_compLpL f

private lemma normInt {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (f : Lp V 2 (volume : Measure ℝ)) : (∫ x : ℝ, ‖f x‖ ^ 2) = ‖f‖ ^ 2 := by
  simp_rw [← real_inner_self_eq_norm_sq]
  exact (L2.inner_def f f).symm

private lemma parseval (f : Cylinder q) : HasSum (fun k => ‖coeff k f‖^2) (‖f‖^2) := by
  let F := fun k (x : ℝ) => ‖coeff k f x‖^2
  have h : ∀ᵐ x : ℝ, HasSum (fun k => F k x) (‖f x‖^2) := by
    filter_upwards [ae_all_iff.mpr (fun k => coeff_ae k f)] with x hx
    exact (hasSum_sq_torusFourierCoefficient period q (f x)).congr_fun
      (fun k => by simp only [F, hx k])
  have hi : Integrable (fun x : ℝ => ‖f x‖ ^ 2) volume :=
    ((Lp.memLp f).norm).integrable_sq
  have H := hasSum_integral_of_dominated_convergence (F := F) F
    (fun k => ((Lp.memLp (coeff k f)).norm.integrable_sq).1)
    (fun k => Eventually.of_forall fun x => (Real.norm_of_nonneg (sq_nonneg _)).le)
    (h.mono fun _ hx => hx.summable)
    (hi.congr (h.mono fun _ hx => hx.tsum_eq.symm)) h
  simpa only [F, normInt] using H

def analysisMap (q : ℕ) : Cylinder q →ₗᵢ[ℂ] Modes q where
  toFun f := ⟨fun k => coeff k f, by
    apply (memℓp_gen_iff (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (parseval f).summable⟩
  map_add' f g := lp.ext (funext fun k => map_add (coeff k) f g)
  map_smul' c f := lp.ext (funext fun k => map_smul (coeff k) c f)
  norm_map' f := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    exact (squares _).unique (parseval f)

private lemma single_mem (k : Frequency q) (v : Line) :
    lp.single 2 k v ∈ Set.range (analysisMap q) := by
  let L := ContinuousLinearMap.toSpanSingleton ℂ (modeL2 period q k)
  refine ⟨L.compLp v, lp.ext (funext fun j => ?_)⟩
  change coeff j (L.compLp v) = (lp.single 2 k v : Modes q) j
  apply Lp.ext
  by_cases e : j = k
  · subst j
    rw [lp.single_apply_self]
    filter_upwards [coeff_ae k (L.compLp v), L.coeFn_compLp v] with x hx hy
    rw [hx, hy, Periodic.coeff_inner]
    simp [L, inner_smul_right, (orthonormal_modeL2 period q).1 k]
  · rw [lp.single_apply_ne _ _ _ e]
    filter_upwards [coeff_ae j (L.compLp v), L.coeFn_compLp v, Lp.coeFn_zero ℂ 2
      (volume : Measure ℝ)] with x hx hy hz
    rw [hx, hy, Periodic.coeff_inner,hz]
    simp [L, inner_smul_right, orthonormal_iff_ite.mp (orthonormal_modeL2 period q), e]

private lemma onto (q : ℕ) : Function.Surjective (analysisMap q) := by
  intro g
  apply (analysisMap q).isometry.isClosedEmbedding.isClosed_range.mem_of_tendsto
    (lp.hasSum_single (by simp) g)
  filter_upwards with s
  change ∑ i ∈ s, lp.single 2 i (g i) ∈ LinearMap.range (analysisMap q).toLinearMap
  exact Submodule.sum_mem _ fun i _ => single_mem i (g i)

theorem mixed : Expected.mixed := by
  intro q
  let A := LinearIsometryEquiv.ofSurjective (analysisMap q) (onto q)
  refine ⟨A,transform q,fun f k => coeff_ae k f,fun _ _ => rfl,fun f => ?_⟩
  have volEq (s : ℝ) : (∫ y, ‖f s y‖^2 ∂Periodic.vol period q) =
      period ^ q * ‖f s‖^2 := by
    rw [Periodic.vol, integral_smul_measure, ENNReal.toReal_ofReal
      (pow_nonneg periodPos.out.le q), smul_eq_mul]
    congr 1
    simp_rw [← real_inner_self_eq_norm_sq]
    exact (L2.inner_def _ _).symm
  simp_rw [volEq]
  rw [logarithm.1 (fun s => period ^ q * ‖f s‖ ^ 2), integral_const_mul, normInt]
  simpa only [LinearIsometryEquiv.norm_map] using
    (squares (transform q (A f))).mul_left (period ^ q)

theorem coordinates_exist (δ : ℝ) (f : Modes q) : ∃ u, Coordinates δ u f := by
  obtain ⟨v,rfl⟩ := onto q f
  refine ⟨fun x => (x ^ δ : ℝ) • v (Real.log x), v, ?_, fun k => coeff_ae k v⟩
  filter_upwards with s
  simp

theorem Coordinates.unique {δ : ℝ} {u : ℝ → Slice q} {f g : Modes q}
    (hf : Coordinates δ u f) (hg : Coordinates δ u g) : f = g := by
  obtain ⟨v,hv,hf⟩ := hf
  obtain ⟨w,hw,hg⟩ := hg
  have e : v = w := by
    apply Lp.ext
    filter_upwards [hv,hw] with s h1 h2
    exact smul_right_injective _ (by positivity : (Real.exp s ^ δ : ℝ) ≠ 0) (h1.symm.trans h2)
  subst w
  exact lp.ext (funext fun k => Lp.ext ((hf k).trans (hg k).symm))

theorem weighted_domain {δ : ℝ} {u : ℝ → Slice q} {f : Modes q}
    (hf : Coordinates δ u f) :
    WeightedH2 δ u ↔ ∃ g, Product (fun k ξ => (weight k ξ : ℂ)) f g := by
  rw [← domain]
  exact ⟨fun ⟨_,h,e⟩ => h.unique hf ▸ e, fun h => ⟨f,hf,h⟩⟩

theorem weighted_operator (c : ℝ) {δ : ℝ} {u v : ℝ → Slice q} {f g : Modes q}
    (hf : Coordinates δ u f) (hg : Coordinates δ v g) :
    WeightedGraph c δ u v ↔ WeightedH2 δ u ∧ Product (multiplier c δ) f g := by
  rw [weighted_domain hf, ← domain, ← operator]
  constructor
  · rintro ⟨a,b,ha,hb,h⟩
    rwa [← ha.unique hf, ← hb.unique hg]
  · exact fun h => ⟨f,g,hf,hg,h⟩

/-- The discrete derivative used in Jet agrees with integration by parts
against all differentiable translation tests on almost every slice. -/
theorem weak_tangent (j : Fin q) (v w : Cylinder q) :
    Weak (some j) (analysisMap q v) (analysisMap q w) ↔
      ∀ᵐ s : ℝ, Periodic.Weak period q j (v s) (w s) := by
  have e (k : Frequency q) : Periodic.freq period q k j = k j := by
    unfold Periodic.freq period
    have hp := Real.pi_pos
    field_simp
  simp_rw [Periodic.weak period q j, e, ofReal_intCast]
  rw [ae_all_iff]
  apply forall_congr'
  intro k
  change coeff k w = (I * (k j : ℂ)) • coeff k v ↔ _
  have hs := Lp.coeFn_smul (I * (k j : ℂ)) (coeff k v)
  constructor
  · intro h
    filter_upwards [hs, coeff_ae k v, coeff_ae k w] with s h1 h2 h3
    rw [← h3, h, h1, Pi.smul_apply, h2, smul_eq_mul]
  · intro h
    apply Lp.ext
    filter_upwards [hs, coeff_ae k v, coeff_ae k w, h] with s h1 h2 h3 h4
    rw [h1, Pi.smul_apply, h2, h3, smul_eq_mul,h4]


open scoped Topology ContDiff

private lemma smoothAverage {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : E × ℝ → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x : E => ∫ t in (0:ℝ)..1, f (x,t)) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x t => f (x,t)) hf.continuous 0 1
  | succ m ih =>
    have h := contDiff_infty_iff_fderiv.mp hf
    let D := fun p : E × ℝ => (fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ E ℝ)
    have hd : ContDiff ℝ ∞ D := h.2.clm_comp contDiff_const
    have H (x : E) : HasFDerivAt (fun z => ∫ t in (0:ℝ)..1, f (z,t))
        (∫ t in (0:ℝ)..1, D (x,t)) x := by
      obtain ⟨C,hC⟩ := ((isCompact_closedBall x 1).prod
        (isCompact_uIcc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn hd.continuous.continuousOn
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le''
        (F := fun z t => f (z,t)) (F' := fun z t => D (z,t)) (bound := fun _ => C)
        (Metric.closedBall_mem_nhds x zero_lt_one) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_
      · exact Eventually.of_forall fun z =>
          (hf.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      · exact (hf.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
      · exact (hd.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
        exact fun z hz => hC (z,t) ⟨hz, Set.uIoc_subset_uIcc ht⟩
      · exact Eventually.of_forall fun t z _ =>
          (h.1 (z,t)).hasFDerivAt.comp z (hasFDerivAt_prodMk_left z t)
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (H x).differentiableAt, by simp, ?_⟩
    rw [show fderiv ℝ (fun z => ∫ t in (0:ℝ)..1, f (z,t)) =
      fun x => ∫ t in (0:ℝ)..1, D (x,t) from funext fun x => (H x).fderiv]
    exact ih hd

private lemma normalDivision {a : ℝ × (Fin q → ℝ) → ℝ} (ha : ContDiff ℝ ∞ a)
    (h0 : ∀ y, a (0,y) = 0) :
    ∃ b, ContDiff ℝ ∞ b ∧ ∀ z : ℝ × (Fin q → ℝ), z.1 * b z = a z := by
  let D := fun p : (ℝ × (Fin q → ℝ)) × ℝ =>
    fderiv ℝ a (p.2 * p.1.1, p.1.2) (1,0)
  have h := contDiff_infty_iff_fderiv.mp ha
  have hd : ContDiff ℝ ∞ D :=
    (h.2.comp (f := fun p : (ℝ × (Fin q → ℝ)) × ℝ =>
      (p.2 * p.1.1, p.1.2)) (by fun_prop)).clm_apply contDiff_const
  refine ⟨_, smoothAverage hd, ?_⟩
  rintro ⟨x,y⟩
  change x * (∫ t in (0:ℝ)..1, D ((x,y),t)) = a (x,y)
  rw [← intervalIntegral.integral_const_mul]
  have H (t : ℝ) : HasDerivAt (fun s => a (s*x,y)) (x * D ((x,y),t)) t := by
    have ht : HasDerivAt (fun s => (s*x,y)) (x,0) t := by
      simpa using (((hasDerivAt_id' t).mul_const x).prodMk (hasDerivAt_const t y))
    have e : (x, (0 : Fin q → ℝ)) = x • ((1 : ℝ), (0 : Fin q → ℝ)) := by simp
    have hh := (h.1 (t*x,y)).hasFDerivAt.comp_hasDerivAt t ht
    rw [e, map_smul] at hh
    exact hh
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => H t)
    ((continuous_const.mul (hd.continuous.comp
      (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)]
  simp [h0]

theorem localGeneration : Expected.localGeneration := by
  intro q y U V hU hy hV h0
  obtain ⟨g,hg,_,gs,_,gy⟩ := exists_contDiff_tsupport_subset (n := ⊤) (hU.mem_nhds hy)
  let f := fun z => Real.smoothTransition (2 * g z)
  have fs : ContDiff ℝ ∞ f := Real.smoothTransition.contDiff.comp (contDiff_const.mul gs)
  let A := fun z => f z • V z
  have hz (z) (h : z ∉ tsupport g) : A z = 0 := by
    simp [A, f, image_eq_zero_of_notMem_tsupport h]
  have As : ContDiff ℝ ∞ A := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases h : z ∈ tsupport g
    · exact fs.contDiffAt.smul (hV.contDiffAt (hU.mem_nhds (hg h)))
    · apply (contDiffAt_const (c := (0 : ℝ × (Fin q → ℝ)))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds h] with w hw
      exact hz w hw
  obtain ⟨b,hb,he⟩ := normalDivision As.fst (by
    intro w
    by_cases hw : (0,w) ∈ tsupport g
    · simp [A, h0 w (hg hw)]
    · rw [hz _ hw]; rfl)
  refine ⟨⟨b,fun z => (A z).2,hb,As.snd⟩, ?_⟩
  filter_upwards [gs.continuous.continuousAt.eventually
    (lt_mem_nhds (show (1:ℝ)/2 < g (0,y) by rw [gy]; norm_num))] with z h
  have e : f z = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  change (z.1 * b z, (A z).2) = V z
  rw [he, Prod.mk.eta]
  simp [A, e]

end JointExpansions.AN19.BModel
