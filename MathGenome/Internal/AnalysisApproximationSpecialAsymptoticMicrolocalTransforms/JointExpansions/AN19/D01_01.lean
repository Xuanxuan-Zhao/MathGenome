import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.D01_01
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.BoundaryInversion
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.BoundaryRemainder
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Filter Topology Complex
open scoped ContDiff
namespace JointExpansions.AN19.D01_01
open Flat Transmission BoundaryJets BoundaryInversion BoundaryRemainder
open private splitMeas split_volume split_symm from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.BoundaryJets
variable {n : ℕ} {m : ℤ} {p : Sym (n+1)} {u : E (n+1) → ℂ}

def flipFreq (n : ℕ) : (E (n+1) × E (n+1)) →L[ℝ] (E (n+1) × E (n+1)) :=
  (ContinuousLinearMap.fst ℝ _ _).prod (-(ContinuousLinearMap.snd ℝ _ _))

lemma reflect_step {f : Sym (n+1)} (hf : ContDiffOn ℝ ∞ f (dom n))
    {c : ℂ} (he : ∀ z ∈ dom n, f (flipFreq n z) = c * f z)
    (v : E (n+1) × E (n+1)) (z) (hz : z ∈ dom n) :
    fderivWithin ℝ f (dom n) (flipFreq n z) (flipFreq n v) =
      c * fderivWithin ℝ f (dom n) z v := by
  have hm : Set.MapsTo (flipFreq n) (dom n) (dom n) := fun _ h => ⟨h.1,trivial⟩
  have hd := hf.differentiableOn (by simp)
  have h := ((hd _ (hm hz)).hasFDerivWithinAt.comp z
    (flipFreq n).hasFDerivAt.hasFDerivWithinAt hm).congr (fun x hx => (he x hx).symm)
      (he z hz).symm
  exact congrArg (fun L : E (n+1) × E (n+1) →L[ℝ] ℂ => L v)
    (let hU := ((closed_unique n).prod isOpen_univ.uniqueDiffOn) z hz
     (h.fderivWithin hU).symm.trans (((hd z hz).hasFDerivWithinAt.const_mul c).fderivWithin hU))

lemma reflected {f : Sym (n+1)} (hf : ContDiffOn ℝ ∞ f (dom n))
    {d : ℤ} (he : ∀ z ∈ dom n, f (flipFreq n z) = (-1 : ℂ)^d * f z)
    (k : ℕ) (l : List (E n)) :
    let g := closedPartials (normalWord n k ++ l.map (fun v => (0,point v 0))) f
    ∀ z ∈ dom n, g (flipFreq n z) = (-1 : ℂ)^(d - l.length) * g z := by
  induction k with
  | succ k ih =>
    intro g z hz
    have h := reflect_step (smooth_closedPartials isOpen_univ hf _) ih
      (point (0 : E n) 1,0) z hz
    rw [show flipFreq n (point (0 : E n) 1,0) = (point (0 : E n) 1,0) by
      change (_, -(0 : E (n+1))) = _; rw [neg_zero]; rfl] at h
    unfold g normalWord
    rw [List.replicate_succ, List.cons_append]
    exact h
  | zero =>
    induction l with
    | nil => simpa [normalWord,closedPartials] using he
    | cons v l ih =>
      intro g z hz
      have h := reflect_step (smooth_closedPartials isOpen_univ hf _) ih
        (0,point v 0) z hz
      rw [show flipFreq n (0,point v 0) = -(0,point v 0) by
        simp [flipFreq], map_neg, neg_eq_iff_eq_neg] at h
      rw [List.length_cons, Nat.cast_succ, ← sub_sub, zpow_sub₀ (by norm_num : (-1:ℂ) ≠ 0)]
      simpa [div_eq_mul_inv] using! h

theorem differential : Expected.differential := by
  intro n ι inst m a β ha _ y α k j
  have hs : ContDiffOn ℝ ∞ (differentialTerms m a β j) (dom n) := by
    unfold differentialTerms
    apply ContDiffOn.sum
    intro i _
    split_ifs
    · apply ((ha i).comp contDiffOn_fst (fun z hz => hz.1)).mul
      apply ContDiff.contDiffOn
      simp only [← ofRealCLM_apply]
      fun_prop
    · exact contDiffOn_const
  have he : ∀ z ∈ dom n, differentialTerms m a β j (flipFreq n z) =
      (-1:ℂ)^((m:ℤ)-j) * differentialTerms m a β j z := by
    intro z _
    unfold differentialTerms
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs with hi
    · rw [show (m:ℤ)-j = ↑(∑ l, β i l) by omega, zpow_natCast]
      change a i z.1 * (∏ l, ((-z.2) l : ℂ) ^ β i l) = _
      simp only [PiLp.neg_apply, ofReal_neg, show ∀ x : ℝ, -(x:ℂ) = (-1:ℂ) * x by intro; ring,
        mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      ring
    · simp
  have h := reflected hs he k (coords α) (point y 0,point 0 1)
    ⟨by simp [Xclosed,point_last],trivial⟩
  have hn : -(point (0 : E n) 1) = point 0 (-1) := by
    ext i
    induction i using Fin.lastCases <;> simp [point_cast,point_last]
  rw [show flipFreq n (point y 0,point 0 1) = (point y 0,point 0 (-1)) from
    Prod.ext rfl hn, show (coords α).length = ∑ i, α i by
      simp [coords, List.length_flatMap, ← List.sum_toFinset _ (List.nodup_finRange n)]] at h
  exact h

lemma rho_inv_int (n : ℕ) : Integrable (fun η : E n => (rho η ^ B n)⁻¹) := by
  have h := KernelLimit.rho_int (n := n) (s := -(B n : ℝ)) (by unfold B; push_cast; linarith)
  simpa only [Real.rpow_neg (rho_pos _).le, Real.rpow_natCast] using h

lemma coeff_int {b : Coeff n} (hb : Rapid b) (j : ℕ) (y : E n) :
    Integrable (fun η => b j η y) := by
  obtain ⟨C,h⟩ := (hb.2 j y).2 {y} isCompact_singleton 0 (B n)
  apply ((rho_inv_int n).const_mul C).mono' (hb.2 j y).1.aestronglyMeasurable
  filter_upwards with η
  rw [← div_eq_mul_inv,le_div_iff₀ (pow_pos (rho_pos _) _)]
  specialize h η y rfl
  rw [show coords (0 : MI n) = [] by simp [coords]] at h
  exact h

/- The normal frequency is represented in E 1 to reuse the cutoff integration
by parts formula with zero tangential dimensions. -/
def mon (j : ℕ) (x : E 1) := (I * (x 0 : ℂ))^j

lemma mon_smooth (j : ℕ) : ContDiff ℝ ∞ (mon j) :=
  (contDiff_const.mul (ofRealCLM.contDiff.comp (EuclideanSpace.proj (0 : Fin 1) :
    E 1 →L[ℝ] ℝ).contDiff)).pow _

lemma nmon (j : ℕ) : normal (n := 0) (mon (j+1)) =
    fun x => ((j+1:ℕ):ℂ) * I * mon j x := by
  funext x
  have h := (((ofRealCLM.comp (height 0)).hasFDerivAt (x := x)).const_mul I).pow (j+1)
  unfold normal mon
  rw [show (fun x : E 1 => (I * (x 0 : ℂ))^(j+1)) =
    (fun x => (I * (ofRealCLM.comp (height 0)) x)^(j+1)) from rfl,h.fderiv]
  simp [height, Fin.last_zero]
  ring

lemma nconst (c : ℂ) (f : E (n+1) → ℂ) (hf : ContDiff ℝ ∞ f) (i : ℕ) :
    normal^[i] (fun x => c * f x) = fun x => c * normal^[i] f x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply' normal i f]
    funext x
    exact congrArg (fun L : E (n+1) →L[ℝ] ℂ => L (ax (Fin.last n)))
      ((((normal_smooth hf i).differentiable (by simp) x).hasFDerivAt.const_mul c).fderiv)

lemma mon_high (j i : ℕ) (hi : j < i) : (normal (n := 0))^[i] (mon j) = 0 := by
  induction j generalizing i with
  | zero =>
    obtain _|i := i
    · omega
    rw [Function.iterate_succ_apply]
    have h : normal (n := 0) (mon 0) = 0 := by rw [show mon 0 = fun _ => 1 by ext; simp [mon]]; ext; simp [normal]
    rw [h]
    exact Function.iterate_fixed (f := normal (n := 0)) (x := (0 : E 1 → ℂ))
      (by ext; simp [normal]) i
  | succ j ih =>
    obtain _|i := i
    · omega
    rw [Function.iterate_succ_apply,nmon,nconst _ _ (mon_smooth j),ih i (by omega)]
    ext; simp

lemma mon_int (j i k : ℕ) (h : j+2 = i+k) :
    Integrable (fun ξ => ‖(normal (n := 0))^[i] (mon j) ξ‖ / rho ξ ^ k) := by
  induction i generalizing j with
  | zero =>
    simp only [Function.iterate_zero_apply]
    refine (rho_inv_int 1).mono' ?_ ?_
    · exact (((mon_smooth j).continuous.norm.div (by unfold rho; fun_prop) (fun ξ => (pow_pos (rho_pos ξ) _).ne')).aestronglyMeasurable)
    filter_upwards with ξ
    have hr := rho_pos ξ
    rw [Real.norm_of_nonneg (by positivity),mon,norm_pow,norm_mul,norm_I,one_mul,norm_real,
      show k = j+2 by omega, pow_add, show B 1 = 2 by simp [B], ← one_div]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ((PiLp.norm_apply_le ξ 0).trans
      (Real.le_sqrt_of_sq_le (by linarith) : ‖ξ‖ ≤ rho ξ)) j) (by positivity) |>.trans
        (le_of_eq (by field_simp; rfl))
  | succ i ih =>
    cases j with
    | zero => simp [mon_high 0 (i+1) (by omega)]
    | succ j =>
      simp only [Function.iterate_succ_apply normal i (mon (j+1)),nmon,nconst _ _ (mon_smooth j),
        norm_mul, mul_div_assoc]
      exact (ih j (by omega)).const_mul _

def line (s : ℝ) : E 1 := WithLp.toLp 2 (fun _ => s)
def poleF (j : ℕ) (x : E 1) := multiplier j (x 0)

lemma pole_smooth (j : ℕ) : ContDiff ℝ ∞ (poleF j) :=
  ((contDiff_const.add (contDiff_const.mul (zeta 0).contDiff)).pow (j+1)).inv
    (fun x => pow_ne_zero _ (pole_ne (x 0)))

lemma pole_int {j : ℕ} (hj : 0 < j) : Integrable (poleF j) := by
  have hv : MeasurePreserving (fun x : E 1 => x 0) :=
    (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp _)
  exact hv.integrable_comp_of_integrable (multiplier_integrable hj)

lemma npole : normal (n := 0) (poleF 0) = fun x => -I * poleF 1 x := by
  funext x
  have hd := (((zeta 0).hasFDerivAt (x := x)).const_mul I).const_add 1
  have h := (hasFDerivAt_inv' (𝕜 := ℝ) (pole_ne (x 0))).comp x hd
  rw [show poleF 0 = fun x => (1 + I * zeta 0 x)⁻¹ by funext x; simp [poleF,multiplier]; rfl]
  change fderiv ℝ (fun x => (1 + I * zeta 0 x)⁻¹) x (ax (Fin.last 0)) = _
  rw [show fderiv ℝ (fun x => (1 + I * zeta 0 x)⁻¹) x = _ from h.fderiv]
  simp [poleF,multiplier,zeta,height,ax,KernelLimit.axis,Fin.last_zero,sq]
  ring

lemma pole_weight : Integrable (fun x => ‖poleF 0 x‖ / rho x ^ 1) := by
  refine (rho_inv_int 1).mono' ?_ ?_
  · exact (((pole_smooth 0).continuous.norm.div (by unfold rho; fun_prop) (fun ξ => (pow_pos (rho_pos ξ) _).ne')).aestronglyMeasurable)
  filter_upwards with x
  have he : ‖1 + I * x 0‖^2 = rho x ^ 2 := by
    rw [← normSq_eq_norm_sq,normSq_apply,rho,Real.sq_sqrt (by positivity),
      EuclideanSpace.norm_sq_eq]
    simp [sq,Real.norm_eq_abs]
  have hr := rho_pos x
  have he' : ‖1 + I * x 0‖ = rho x := by nlinarith [norm_nonneg (1 + I * x 0)]
  rw [Real.norm_of_nonneg (by positivity),poleF,multiplier,norm_inv,norm_pow,he',
    show B 1 = 2 by simp [B]]
  exact le_of_eq (by field_simp; ring)

lemma remove_factor {c l : ℂ} {f : ℝ → ℂ} (hc : c ≠ 0)
    (h : Tendsto (fun ε => c * f ε) (𝓝[>] 0) (𝓝 (c*l))) :
    Tendsto f (𝓝[>] 0) (𝓝 l) := by
  simpa only [inv_mul_cancel_left₀ hc] using h.const_mul c⁻¹

variable {χ : E 1 → ℂ} {t : ℝ}

lemma poly_lim (hχ : FrequencyCutoff χ) (ht : 0 < t) (j : ℕ) :
    Tendsto (cut (n := 0) (mon j) χ (line t)) (𝓝[>] 0) (𝓝 0) := by
  have h := cut_power (n := 0) (mon_smooth j) hχ.1 hχ.2.1 (line t) 0 (j+2)
    (fun i k hik => mon_int j i k (by omega))
  apply remove_factor (c := (-I * (t:ℂ))^(j+2)) (pow_ne_zero _ (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (ofReal_ne_zero.mpr ht.ne')))
  simpa only [pow_zero,mul_one,one_mul,mon_high j (j+2) (by omega),cut,Pi.zero_apply,
    zero_mul,mul_zero,inverseFourier,integral_zero] using! h

/-- The simple pole is only conditionally invertible. One normal derivative
reduces it to the absolutely integrable double pole. -/
lemma pole_lim (hχ : FrequencyCutoff χ) (ht : 0 < t) (j : ℕ) :
    Tendsto (cut (n := 0) (poleF j) χ (line t)) (𝓝[>] 0) (𝓝 (profile j t)) := by
  have he (k : ℕ) (hk : 0 < k) : cut (n := 0) (poleF k) χ (line t) 0 = profile k t := by
    simp only [cut,zero_smul,show χ 0 = 1 from hχ.2.2.self_of_nhds,mul_one]
    exact (FourierScale.realCoordinates (multiplier k) (line t)).2.trans (inverse_pole hk ht.le)
  by_cases hj : 0 < j
  · have h := cut_base (n := 0) (pole_smooth j) hχ.1 hχ.2.1 (line t) 0
      (by simpa using (pole_int hj).norm)
    simpa only [pow_zero, one_mul,he j hj] using h
  obtain rfl : j = 0 := by omega
  have h := cut_power (n := 0) (pole_smooth 0) hχ.1 hχ.2.1 (line t) 0 1 (by
    intro i k hik
    rcases show i = 0 ∧ k = 1 ∨ i = 1 ∧ k = 0 by omega with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact pole_weight
    · simpa [npole] using (pole_int (j := 1) one_pos).norm)
  have h1 : cut (n := 0) (normal (poleF 0)) χ (line t) 0 = -I * (t:ℂ) * profile 0 t := by
    rw [npole,show -I * (t:ℂ) * profile 0 t = -I * profile 1 t by simp [profile,mul_assoc],
      ← he 1 one_pos]
    unfold cut inverseFourier
    simp_rw [mul_assoc (-I),mul_left_comm _ (-I),integral_const_mul]
    ring
  apply remove_factor (c := -I * (t:ℂ))
    (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (ofReal_ne_zero.mpr ht.ne'))
  simpa only [pow_zero,pow_one,mul_one,one_mul,Function.iterate_one,h1] using! h

def blend (ψ : E n → ℂ) (χ : E 1 → ℂ) (ξ : E (n+1)) :=
  ψ (tangential n ξ) * χ (line (height n ξ))

lemma blend_cut {ψ : E n → ℂ} (hψ : FrequencyCutoff ψ) (hχ : FrequencyCutoff χ) :
    FrequencyCutoff (blend ψ χ) := by
  have hl : ContDiff ℝ ∞ (fun ξ : E (n+1) => line (height n ξ)) :=
    (contDiff_piLp 2).mpr fun _ => (height n).contDiff
  refine ⟨(hψ.1.comp (tangential n).contDiff).mul (hχ.1.comp hl),?_,?_⟩
  · have hc := (hψ.2.1.prod (hχ.2.1.image (height 0).continuous)).image (point_cont n)
    apply HasCompactSupport.intro hc
    intro ξ hξ
    by_contra h
    apply hξ
    refine ⟨(tangential n ξ,height n ξ),⟨subset_tsupport _ (left_ne_zero_of_mul h),
      ⟨line (height n ξ),subset_tsupport _ (right_ne_zero_of_mul h),rfl⟩⟩, point_recover ξ⟩
  · have h1 := (tangential n).continuous.tendsto 0
    rw [map_zero] at h1
    have h2 := hl.continuous.tendsto 0
    simp only [map_zero,show line 0 = 0 by rfl] at h2
    filter_upwards [h1.eventually hψ.2.2,h2.eventually hχ.2.2] with ξ a b
    exact (congrArg₂ (· * ·) a b).trans (one_mul _)

lemma wave_int {f : E n → ℂ} (hf : Integrable f) (x : E n) :
    Integrable (fun ξ => KernelLimit.wave x ξ * f ξ) :=
  hf.bdd_mul (KernelLimit.wave_freq x).continuous.aestronglyMeasurable (c := 1)
    (.of_forall fun ξ => by unfold KernelLimit.wave; rw [mul_comm I,norm_exp_ofReal_mul_I])

lemma cut_int {ψ : E n → ℂ} (hψ : FrequencyCutoff ψ) {f : E n → ℂ}
    (hf : Integrable f) (ε : ℝ) : Integrable (fun ξ => f ξ * ψ (ε • ξ)) := by
  obtain ⟨C,hC⟩ := hψ.2.1.exists_bound_of_continuous hψ.1.continuous
  simp_rw [mul_comm (f _)]
  exact hf.bdd_mul (show Continuous (fun ξ => ψ (ε • ξ)) by have := hψ.1.continuous; fun_prop).aestronglyMeasurable
    (.of_forall fun ξ => hC _)

lemma dct {ψ : E n → ℂ} (hψ : FrequencyCutoff ψ) {f : E n → ℂ}
    (hf : Integrable f) (x : E n) :
    Tendsto (fun ε : ℝ => inverseFourier (fun ξ => f ξ * ψ (ε • ξ)) x)
      (𝓝[>] 0) (𝓝 (inverseFourier f x)) := by
  obtain ⟨C,hC⟩ := hψ.2.1.exists_bound_of_continuous hψ.1.continuous
  unfold inverseFourier euclideanVolume
  apply Tendsto.const_mul
  apply tendsto_integral_filter_of_dominated_convergence _ _ _ ((wave_int hf x).norm.mul_const C)
  · filter_upwards with ξ
    have he : Continuous (fun ε : ℝ => KernelLimit.wave x ξ * (f ξ * ψ (ε • ξ))) :=
      continuous_const.mul (continuous_const.mul (hψ.1.continuous.comp
        (continuous_id.smul continuous_const)))
    simpa only [zero_smul,show ψ 0 = 1 from hψ.2.2.self_of_nhds,mul_one] using!
      (he.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  · exact .of_forall fun ε => (wave_int (cut_int hψ hf ε) x).aestronglyMeasurable
  · filter_upwards with ε
    filter_upwards with ξ
    rw [← mul_assoc,norm_mul]
    exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)

variable {ψ : E n → ℂ} {φ : E (n+1) → ℂ} {x : E (n+1)}

/-- Keep integrability at every nonzero scale so that finite sums can be
taken before passing to the limit. -/
def Converges (φ : E (n+1) → ℂ) (x : E (n+1)) (f : E (n+1) → ℂ) (a : ℂ) :=
  (∀ ε : ℝ, ε ≠ 0 → Integrable (fun ξ => f ξ * φ (ε • ξ))) ∧
    Tendsto (cut f φ x) (𝓝[>] 0) (𝓝 a)

variable {f g : E (n+1) → ℂ} {a b : ℂ}

lemma Converges.add (hf : Converges φ x f a) (hg : Converges φ x g b) :
    Converges φ x (fun ξ => f ξ + g ξ) (a+b) := by
  constructor
  · intro ε he
    simp_rw [add_mul]
    exact (hf.1 ε he).add (hg.1 ε he)
  apply (hf.2.add hg.2).congr'
  filter_upwards [self_mem_nhdsWithin] with ε he
  unfold cut inverseFourier euclideanVolume
  simp_rw [add_mul,mul_add]
  erw [integral_add (wave_int (hf.1 ε (ne_of_gt he)) x) (wave_int (hg.1 ε (ne_of_gt he)) x),mul_add]
  rfl

lemma Converges.scale (c : ℂ) (hf : Converges φ x f a) :
    Converges φ x (fun ξ => c * f ξ) (c*a) := by
  constructor
  · intro ε he
    simp_rw [mul_assoc]
    exact (hf.1 ε he).const_mul c
  apply (hf.2.const_mul c).congr'
  filter_upwards with ε
  unfold cut inverseFourier
  simp_rw [mul_assoc c, mul_left_comm _ c, integral_const_mul]
  ring

lemma conv_sum (r : ℕ) {F : ℕ → E (n+1) → ℂ} {A : ℕ → ℂ}
    (h : ∀ j, Converges φ x (F j) (A j)) :
    Converges φ x (fun ξ => ∑ j ∈ Finset.range r, F j ξ) (∑ j ∈ Finset.range r, A j) := by
  induction r with
  | zero =>
    simp [Converges]
    unfold cut
    simp [inverseFourier]
  | succ r ih => simp only [Finset.sum_range_succ]; exact ih.add (h r)

lemma compact_int {d : ℕ} {φ f : E d → ℂ} (hc : FrequencyCutoff φ)
    (hf : Continuous f) {ε : ℝ} (he : ε ≠ 0) :
    Integrable (fun ξ => f ξ * φ (ε • ξ)) := by
  have hs : HasCompactSupport (fun ξ => φ (ε • ξ)) :=
    hc.2.1.comp_homeomorph (Homeomorph.smulOfNeZero ε he)
  exact Continuous.integrable_of_hasCompactSupport (by have := hc.1.continuous; fun_prop)
    (hs.mul_left)

def liftF (F : E n × ℝ → ℂ) (ξ : E (n+1)) := F (tangential n ξ, height n ξ)

lemma split_int (F : E (n+1) → ℂ) :
    Integrable F ↔ Integrable (fun w : E n × ℝ => F (point w.1 w.2)) := by
  rw [← ((split_volume n).symm (splitMeas n)).integrable_comp_emb
    (splitMeas n).symm.measurableEmbedding]
  simp only [Function.comp_def,show ∀ w : E n × ℝ, (splitMeas n).symm w = point w.1 w.2 from fun w => split_symm _ _]

lemma split_inv (F : E (n+1) → ℂ) (y : E n) (t : ℝ) :
    inverseFourier F (point y t) =
      invert (fun w _ => F (point w.1 w.2)) y t := by
  unfold inverseFourier euclideanVolume invert
  rw [← ((split_volume n).symm (splitMeas n)).integral_comp']
  simp only [show ∀ w : E n × ℝ, (splitMeas n).symm w = point w.1 w.2 from fun w => split_symm _ _]

lemma tensor (hψ : FrequencyCutoff ψ) (hχ : FrequencyCutoff χ)
    {b : E n → ℂ} (hb : Integrable b) (y : E n)
    {G : E 1 → ℂ} (hg : Continuous G) {l : ℂ}
    (hl : Tendsto (cut (n := 0) G χ (line t)) (𝓝[>] 0) (𝓝 l)) :
    Converges (blend ψ χ) (point y t) (liftF (fun w => b w.1 * G (line w.2)))
      (inverseFourier b y * l) := by
  let B := fun (ε : ℝ) η => b η * ψ (ε • η)
  let D := fun (ε : ℝ) (s : ℝ) => G (line s) * χ (ε • line s)
  have eq (ε : ℝ) (η : E n) (s : ℝ) :
      liftF (fun w => b w.1 * G (line w.2)) (point η s) * blend ψ χ (ε • point η s) =
        B ε η * D ε s := by
    simp only [liftF,blend,map_smul,tangential_point,height_point,B,D,
      show line (ε • s) = ε • line s from rfl]
    ring
  constructor
  · intro ε he
    rw [split_int,Measure.volume_eq_prod]
    simp_rw [eq]
    have hv : MeasurePreserving line := by
      have h : MeasurePreserving (fun x : E 1 => x 0) :=
        (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp _)
      exact h.symm ((MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans
        (MeasurableEquiv.funUnique (Fin 1) ℝ))
    exact (cut_int hψ hb ε).mul_prod (hv.integrable_comp_of_integrable (compact_int hχ hg he))
  apply ((dct hψ hb y).mul hl).congr'
  filter_upwards with ε
  unfold cut
  rw [split_inv]
  simp_rw [eq]
  have hh := (FourierScale.realCoordinates (D ε) (line t)).2
  have ed : (fun x : E 1 => D ε (x 0)) = fun ξ => G ξ * χ (ε • ξ) := by
    funext ξ
    unfold D
    rw [show line (ξ 0) = ξ by ext i; fin_cases i; rfl]
  rw [ed] at hh
  rw [hh]
  unfold invert inverseFourier euclideanVolume
  rw [pow_succ,mul_inv,Measure.volume_eq_prod]
  simp only [dot_point,mul_comm t,ofReal_add,mul_add,exp_add,
    show line t 0 = t from rfl]
  simp_rw [mul_mul_mul_comm (exp _) (exp _) (B ε _) (D ε _)]
  rw [integral_prod_mul (fun η => exp (I * (dot y η : ℂ)) * B ε η)
    (fun s => exp (I * (↑(s*t) : ℂ)) * D ε s)]
  unfold B
  push_cast
  ring

/-- Reassemble the integrable residual, poles and polynomial in the normal
frequency. Only this calculation needs a product cutoff. -/
lemma jet_limit (hp : Transmitting m p) (hu : compactSmoothUpTo u) (k : ℕ) :
    ∃ v, smoothUpTo (n := n) v ∧ ∀ y : E n, ∀ t : ℝ, 0 < t →
      ∀ ψ : E n → ℂ, FrequencyCutoff ψ → ∀ χ : E 1 → ℂ, FrequencyCutoff χ →
      Converges (blend ψ χ) (point y t)
        (product (dt^[k] p) u (point y 0)) (v (point y t)) := by
  obtain ⟨v,hv,h⟩ := inversion m p u hp hu k
  refine ⟨v,hv,?_⟩
  intro y t ht ψ hψ χ hχ
  obtain ⟨b,c,Q,hb,hc,hi,he⟩ := h 0
  obtain ⟨_,_,hs,_⟩ := hp
  let r := residual p u k b c m.toNat Q
  let R := liftF (fun w => r w y)
  have hr : Integrable R := by
    rw [split_int]
    simp only [R,liftF,tangential_point,height_point]
    obtain ⟨g,hg,hg'⟩ := hi {y} isCompact_singleton 0 (by simp)
    have H := (hg' y rfl).1
    rw [show coords (0 : MI n) = [] by simp [coords]] at H
    exact hg.mono' ((residual_regular hs.1 hu hb hc k m.toNat Q).2 y).aestronglyMeasurable
      (.of_forall fun w => by simpa only [pow_zero,mul_one] using! H w)
  have hR : Converges (blend ψ χ) (point y t) R (invert r y t) := by
    have eq : inverseFourier R (point y t) = invert r y t := by
      rw [split_inv]
      simp only [R,liftF,tangential_point,height_point]
      rfl
    rw [← eq]
    exact ⟨fun ε _ => cut_int (blend_cut hψ hχ) hr ε,dct (blend_cut hψ hχ) hr _⟩
  let P := fun j => liftF (fun w : E n × ℝ => b j w.1 y * mon j (line w.2))
  let D := fun j => liftF (fun w : E n × ℝ => c j w.1 y * poleF j (line w.2))
  have hP := conv_sum m.toNat (F := P) (A := fun _ => 0) (fun j => by
    simpa only [mul_zero] using tensor hψ hχ (coeff_int hb j y) y
      (mon_smooth j).continuous (poly_lim hχ ht j))
  have hD := conv_sum Q (F := D) (A := fun j =>
    inverseFourier (fun η => c j η y) y * profile j t) (fun j =>
      tensor hψ hχ (coeff_int hc j y) y (pole_smooth j).continuous (pole_lim hχ ht j))
  have H := (hR.add hD).add hP
  rw [Finset.sum_const_zero,add_zero] at H
  rw [he y t ht.le]
  convert H using 1
  funext ξ
  simp only [R,r,BoundaryInversion.residual,P,D,liftF,mon,poleF,show ∀ s, line s 0 = s from fun _ => rfl,multiplier,jet,input,
    point_recover,product,dt_word,normalWord,show height n ξ = ξ (Fin.last n) from rfl]
  ring

lemma trunc_eq (hp : IsClosedSymbol m p) (hu : compactSmoothUpTo u)
    (hφ : FrequencyCutoff φ) (x : ↥(X n)) {ε : ℝ} (he : ε ≠ 0) :
    cutoffTruncation p φ ε u x = cut (product p u x.val) φ x.val ε := by
  let U := ePlus (rPlus u)
  let A := fun ξ => p (x.val,ξ) * φ (ε • ξ)
  have hi : Integrable U := weighted_integrable hu (fun _ z => z)
    continuous_snd (fun _ => rfl)
  have hx : x.val ∈ Xclosed n := (show 0 < x.val (Fin.last n) from x.property).le
  have ha : Integrable A := compact_int hφ (slice_smooth hp hx).continuous he
  let F := fun z ξ => KernelLimit.wave (x.val-z) ξ * (U z * A ξ)
  have hf : Integrable (Function.uncurry F) (volume.prod volume) := by
    have hc : Continuous (fun w : E (n+1) × E (n+1) =>
        KernelLimit.wave (x.val-w.1) w.2) := by unfold KernelLimit.wave dot; fun_prop
    exact (hi.mul_prod ha).bdd_mul hc.aestronglyMeasurable (c := 1)
      (.of_forall fun w => by unfold KernelLimit.wave; rw [mul_comm I,norm_exp_ofReal_mul_I])
  calc
    _ = KernelLimit.coeff (n+1) * ∫ z, ∫ ξ, F z ξ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      change (KernelLimit.coeff (n+1) * ∫ ξ, KernelLimit.wave (x.val-z) ξ * A ξ) * U z = _
      rw [mul_assoc,← integral_mul_const]
      congr 1
      apply integral_congr_ae
      filter_upwards with ξ
      unfold F
      ring
    _ = _ := by
      rw [integral_integral_swap hf]
      unfold cut inverseFourier euclideanVolume KernelLimit.coeff
      congr 1
      apply integral_congr_ae
      filter_upwards with ξ
      unfold product fourier euclideanVolume
      rw [← mul_assoc,← integral_const_mul,← integral_const_mul,← integral_mul_const]
      apply integral_congr_ae
      filter_upwards with z
      unfold F A U KernelLimit.wave dot
      rw [inner_sub_left,ofReal_sub,mul_sub,sub_eq_add_neg,exp_add,neg_mul]
      ring

/-- For positive height the integration by parts factor can be cancelled. -/
lemma any_cut (hp : IsClosedSymbol m p) (hu : compactSmoothUpTo u)
    {x : E (n+1)} (hx : x ∈ X n) (hφ : FrequencyCutoff φ)
    (hc : Converges φ x (product p u x) a) {ψ : E (n+1) → ℂ} (hψ : FrequencyCutoff ψ) :
    Tendsto (cut (product p u x) ψ x) (𝓝[>] 0) (𝓝 a) := by
  let N := m.toNat + 3
  have ht : 0 < x (Fin.last n) := hx
  have hi := (integrations m p u hp hu 0 N (by unfold N; omega) x ht.le).2
  let c := (-I * (x (Fin.last n) : ℂ))^N
  have he := tendsto_nhds_unique (hi φ hφ) (hc.2.const_mul c)
  apply remove_factor (c := c) (pow_ne_zero _ (mul_ne_zero (neg_ne_zero.mpr I_ne_zero)
    (ofReal_ne_zero.mpr ht.ne')))
  rw [← he]
  exact hi ψ hψ

lemma finite_order (hp : Transmitting m p) (hu : compactSmoothUpTo u) (a : ℕ) :
    ∃ v, ContDiffOn ℝ a v (Xclosed n) ∧ TruncatedAction p u (rPlus v) := by
  choose V hV hlim using jet_limit hp hu
  have hs : IsClosedSymbol m p := by obtain ⟨_,_,h,_⟩ := hp; exact h.1
  let N := m.toNat + a + 3
  let K := N+a+2
  obtain ⟨w,hw,_,_,hwlim⟩ := estimate m p u hs hu a N K (by unfold N; omega) (by unfold K; omega)
  let v := fun x => w x + ∑ j ∈ Finset.range K, (zeta n x)^j / j.factorial * V j x
  refine ⟨v,hw.contDiffOn.add (ContDiffOn.sum fun j _ =>
    (((zeta n).contDiff.pow j).div_const _).contDiffOn.mul
      (contDiffOn_infty.mp (hV j) a)),?_⟩
  intro φ hφ x
  suffices Tendsto (cut (product p u x.val) φ x.val) (𝓝[>] 0) (𝓝 (v x.val)) by
    apply this.congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (trunc_eq hs hu hφ x (ne_of_gt hε)).symm
  obtain ⟨ψ,hψ⟩ := KernelLimit.exists_cutoff n
  obtain ⟨χ,hχ⟩ := KernelLimit.exists_cutoff 1
  have hb := blend_cut hψ hχ
  apply any_cut hs hu x.property hb _ hφ
  generalize hx : x.val = z
  have hz : z ∈ X n := hx ▸ x.property
  obtain ⟨y,t,rfl⟩ := exists_pair z
  have ht : 0 < t := by simpa [X,point_last] using hz
  have hc : point y t ∈ Xclosed n := by simp [Xclosed,point_last,ht.le]
  have hr : Converges (blend ψ χ) (point y t) (fun ξ => remF p u 0 K ξ (point y t))
      (w (point y t)) := by
    refine ⟨fun ε he => compact_int hb (rem_cont hs hu hc 0 K) he,?_⟩
    unfold cut
    simp_rw [raw_eq]
    exact hwlim _ hb y t ht
  have hh := conv_sum K (F := fun j ξ => term p u 0 ξ j (point y t))
    (A := fun j => (zeta n (point y t))^j / j.factorial * V j (point y t)) (fun j => by
      have h := (hlim j y t ht ψ hψ χ hχ).scale ((zeta n (point y t))^j / j.factorial)
      simpa only [term,face,foot_point,R,Function.iterate_zero_apply,div_eq_mul_inv,mul_assoc] using h)
  have H := hr.add hh
  simp only [remF,sub_add_cancel,R,Function.iterate_zero_apply] at H
  exact H

/-- Continuous extensions of the cutoff limit agree even at the face. -/
lemma agree {v w : E (n+1) → ℂ} (hv : ContinuousOn v (Xclosed n))
    (hw : ContinuousOn w (Xclosed n)) (ha : TruncatedAction p u (rPlus v))
    (hb : TruncatedAction p u (rPlus w)) : Set.EqOn v w (Xclosed n) := by
  obtain ⟨φ,hφ⟩ := KernelLimit.exists_cutoff (n+1)
  have he (x : E (n+1)) (hx : x ∈ X n) : v x = w x :=
    tendsto_nhds_unique (ha φ hφ ⟨x,hx⟩) (hb φ hφ ⟨x,hx⟩)
  intro z hz
  obtain ⟨y,t,rfl⟩ := exists_pair z
  have ht : 0 ≤ t := by simpa [Xclosed,point_last] using hz
  rcases ht.eq_or_lt with e|h
  · subst t
    have hm : Tendsto (point y) (𝓝[>] 0) (𝓝[Xclosed n] (point y 0)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (point y)
        ((point_smooth y).continuous.continuousWithinAt.tendsto)
      filter_upwards [self_mem_nhdsWithin] with s hs
      simpa [Xclosed,point_last] using (show 0 < s from hs).le
    apply tendsto_nhds_unique ((hv _ hz).tendsto.comp hm)
    apply ((hw _ hz).tendsto.comp hm).congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (he _ (by simpa [X,point_last] using (show 0 < s from hs))).symm
  · exact he _ (by simpa [X,point_last] using h)

theorem transmission : Expected.transmission := by
  intro n m p hp u hu
  obtain ⟨v,hv,ha⟩ := finite_order hp hu 0
  refine ⟨rPlus v,ha,v,contDiffOn_infty.mpr ?_,fun _ => rfl⟩
  intro a
  obtain ⟨w,hw,hb⟩ := finite_order hp hu a
  exact hw.congr (agree hv.continuousOn hw.continuousOn ha hb)

end JointExpansions.AN19.D01_01
