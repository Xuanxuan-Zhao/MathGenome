import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.LinearCombination
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.BoundaryJets
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.FourierScale
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.TransmissionData
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Fourier.FourierTransformDeriv

noncomputable section
open MeasureTheory Complex
open scoped ContDiff
namespace JointExpansions.AN19.BoundaryJets
open Flat Transmission
variable {n : ℕ}

lemma point_last (y : E n) (t : ℝ) : point y t (Fin.last n) = t := by
  change Fin.append (fun i => y i) (fun _ : Fin 1 => t) (Fin.last n) = t
  rw [show Fin.last n = Fin.natAdd n (0 : Fin 1) by ext; simp, Fin.append_right]

private def splitIso (n : ℕ) : E (n+1) ≃ₗᵢ[ℝ] WithLp 2 (E n × E 1) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm).trans
    (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ => ℝ))

private lemma split_point (y : E n) (s : ℝ) :
    splitIso n (point y s) = WithLp.toLp 2 (y, WithLp.toLp 2 (fun _ : Fin 1 => s)) := by
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  · ext i
    change Fin.append (fun j => y j) (fun _ : Fin 1 => s) (Fin.castAdd 1 i) = y i
    rw [Fin.append_left]
  · ext i
    change Fin.append (fun j => y j) (fun _ : Fin 1 => s) (Fin.natAdd n i) = s
    rw [Fin.append_right]

lemma dot_point (y η : E n) (s τ : ℝ) :
    dot (point y s) (point η τ) = dot y η + s * τ := by
  unfold dot
  rw [← (splitIso n).inner_map_map, split_point, split_point, WithLp.prod_inner_apply]
  simp [PiLp.inner_apply, mul_comm]

lemma weighted_integrable {u : E (n+1) → ℂ} (hu : compactSmoothUpTo u)
    {V : Type} [NormedAddCommGroup V] (w : E (n+1) → ℂ → V)
    (hw : Continuous (Function.uncurry w)) (hz : ∀ x, w x 0 = 0) :
    Integrable (fun x => w x (ePlus (rPlus u) x)) := by
  obtain ⟨hs, K, hK, hk⟩ := hu
  have hc : IsClosed (Xclosed n) := isClosed_le continuous_const (by fun_prop)
  have ho : IsOpen (X n) := isOpen_lt continuous_const (by fun_prop)
  have hsub : X n ⊆ Xclosed n := fun x h => (show 0 < x (Fin.last n) from h).le
  have hi : IntegrableOn (fun x => w x (u x)) (K ∩ Xclosed n) := by
    apply ContinuousOn.integrableOn_compact (hK.inter_right hc)
    exact hw.comp_continuousOn (continuousOn_id.prodMk (hs.continuousOn.mono Set.inter_subset_right))
  have ht := (hi.mono_set (Set.inter_subset_inter_right K hsub)).integrable_indicator
    (hK.measurableSet.inter ho.measurableSet)
  refine ht.congr (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ X n
  · by_cases h : x ∈ K
    · simp [Set.indicator, hx, h, ePlus, rPlus]
    · simp [Set.indicator, hx, h, ePlus, rPlus, hk x (hsub hx) h, hz]
  · simp [Set.indicator, hx, ePlus, hz]

lemma smooth_input {u : E (n+1) → ℂ} (hu : compactSmoothUpTo u) (η : E n) :
    ContDiff ℝ ∞ (input u η) := by
  have hf := Real.contDiff_fourier (N := ⊤) (f := ePlus (rPlus u))
    (fun j _ => weighted_integrable hu (fun x z => ‖x‖ ^ j * ‖z‖)
      (by unfold Function.uncurry; fun_prop) (by simp))
  have hp : ContDiff ℝ ∞ (point η) := by
    apply (contDiff_piLp 2).2
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [point_last]; exact contDiff_id
    · change ContDiff ℝ ∞ (fun s : ℝ => Fin.append (fun k => η k) (fun _ : Fin 1 => s) (Fin.castAdd 1 j))
      simp only [Fin.append_left]; exact contDiff_const
  have he : input u η = fun τ => Specs.AN06.Fourier.integralFourier (ePlus (rPlus u))
      ((2 * Real.pi)⁻¹ • point η τ) := funext fun τ => (FourierScale.scaling _ _).1
  rw [he]
  apply hf.comp
  fun_prop

private def splitMeas (n : ℕ) : E (n+1) ≃ᵐ E n × ℝ :=
  ((splitIso n).toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 (E n × E 1)).symm).trans
    ((MeasurableEquiv.refl (E n)).prodCongr
      ((MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans
        (MeasurableEquiv.funUnique (Fin 1) ℝ)))

private lemma split_volume (n : ℕ) : MeasurePreserving (splitMeas n) := by
  exact ((MeasurePreserving.id volume).prod
    ((volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp _))).comp
      ((WithLp.volume_preserving_ofLp _ _).comp (splitIso n).measurePreserving)

private lemma split_symm (y : E n) (s : ℝ) : (splitMeas n).symm (y,s) = point y s := by
  apply (splitMeas n).injective
  rw [MeasurableEquiv.apply_symm_apply]
  change (y,s) = ((splitIso n (point y s)).ofLp.1, (splitIso n (point y s)).ofLp.2 0)
  rw [split_point]

lemma input_eq_integral {u : E (n+1) → ℂ} (hu : compactSmoothUpTo u) (η : E n) (τ : ℝ) :
    input u η τ = ∫ s in Set.Ioi (0 : ℝ), exp (-I * (s * τ : ℝ)) * tangentialFourier u η s := by
  let g := fun x => exp (-I * (dot x (point η τ) : ℂ)) * ePlus (rPlus u) x
  have hg : Integrable g := weighted_integrable hu
    (fun x z => exp (-I * (dot x (point η τ) : ℂ)) * z)
    (by unfold Function.uncurry dot; fun_prop) (by simp)
  have he := (split_volume n).symm (splitMeas n)
  change (∫ x, g x) = _
  rw [← he.integral_comp' g]
  refine (integral_prod_symm _ (he.integrable_comp_of_integrable hg)).trans ?_
  simp only [Function.comp_apply]
  rw [← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards [] with s
  by_cases hs : 0 < s
  · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hs), tangentialFourier, fourier,
      euclideanVolume, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with y
    simp only [g, split_symm, dot_point, ofReal_add, mul_add, exp_add]
    have hx : point y s ∈ X n := by simpa [X, point_last] using hs
    simp only [ePlus, hx, ↓reduceDIte, rPlus]
    ring
  · rw [Set.indicator_of_notMem (show s ∉ Set.Ioi 0 from hs)]
    simp [g, split_symm, ePlus, X, point_last, hs]
open Filter Topology
lemma jet_support {u : E (n+1) → ℂ} (hu : compactSmoothUpTo u) :
    ∃ R : ℝ, 0 < R ∧ ∀ l η s, R ≤ s → sliceJet u l η s = 0 := by
  obtain ⟨_, K, hK, hk⟩ := hu
  obtain ⟨b, hb⟩ := (hK.image (show Continuous (fun x : E (n+1) => x (Fin.last n))
    by fun_prop)).bddAbove
  refine ⟨max 0 b + 1, by positivity, ?_⟩
  intro l η s hs
  have ht : max 0 b < s := by linarith
  have hz (t : ℝ) (ht' : max 0 b < t) : tangentialFourier u η t = 0 := by
    have h (y : E n) : u (point y t) = 0 := by
      apply hk
      · simpa [Xclosed, point_last] using (le_max_left 0 b).trans ht'.le
      · intro hy
        have hh : point y t (Fin.last n) ≤ b := hb (Set.mem_image_of_mem _ hy)
        rw [point_last] at hh
        exact ht'.not_ge (hh.trans (le_max_right _ _))
    simp [tangentialFourier, fourier, h]
  have he : tangentialFourier u η =ᶠ[𝓝 s] (fun _ => 0) := by
    filter_upwards [lt_mem_nhds ht] with t h using hz t h
  unfold sliceJet
  rw [(he.filter_mono nhdsWithin_le_nhds).iteratedDerivWithin_eq (hz s ht),
    iteratedDerivWithin_fun_const_zero]

def osc (τ s : ℝ) : ℂ := exp (-I * (s * τ : ℝ))

def tailIntegral (u : E (n+1) → ℂ) (R : ℝ) (l : ℕ) (η : E n) (τ : ℝ) :=
  ∫ s in (0 : ℝ)..R, osc τ s * sliceJet u l η s

lemma tail_zero {u : E (n+1) → ℂ} (hu : compactSmoothUpTo u)
    {R : ℝ} (hR : 0 < R) (hz : ∀ l η s, R ≤ s → sliceJet u l η s = 0)
    (η : E n) (τ : ℝ) : tailIntegral u R 0 η τ = input u η τ := by
  rw [input_eq_integral hu, tailIntegral, intervalIntegral.integral_of_le hR.le,
    ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards [] with s
  by_cases h : s ≤ R
  · simp [Set.indicator, h, osc, sliceJet, iteratedDerivWithin_zero]
  · have ht := hz 0 η s (le_of_not_ge h)
    simp only [sliceJet, iteratedDerivWithin_zero] at ht
    simp [Set.indicator, h, ht]

lemma tail_step {u : E (n+1) → ℂ} {η : E n}
    (hd : ContDiffOn ℝ ∞ (tangentialFourier u η) (Set.Ici 0))
    {R : ℝ} (hR : 0 < R) (hz : ∀ l η s, R ≤ s → sliceJet u l η s = 0)
    (l : ℕ) (τ : ℝ) :
    I * τ * tailIntegral u R l η τ = sliceJet u l η 0 + tailIntegral u R (l+1) η τ := by
  let f := fun j s => osc τ s * sliceJet u j η s
  have hc (j) : ContinuousOn (f j) (Set.Icc 0 R) := by
    apply ContinuousOn.mul
    · unfold osc; fun_prop
    exact (hd.continuousOn_iteratedDerivWithin (m := j) (by simp)
      (uniqueDiffOn_Ici _)).mono Set.Icc_subset_Ici_self
  have hi (j) : IntervalIntegrable (f j) volume 0 R :=
    ContinuousOn.intervalIntegrable (by rw [Set.uIcc_of_le hR.le]; exact hc j)
  have hd' (s : ℝ) (hs : s ∈ Set.Ioo 0 R) :
      HasDerivAt (f l) (f (l+1) s - I * τ * f l s) s := by
    have hj : HasDerivAt (sliceJet u l η) (sliceJet u (l+1) η s) s := by
      unfold sliceJet
      rw [iteratedDerivWithin_succ]
      exact ((hd.differentiableOn_iteratedDerivWithin (m := l) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top l))
        (uniqueDiffOn_Ici _)) s hs.1.le).hasDerivWithinAt.hasDerivAt (Ici_mem_nhds hs.1)
    have he := (((hasDerivAt_id' s).mul_const τ).ofReal_comp.const_mul (-I)).cexp
    convert (he.mul hj) using 1
    · rfl
    unfold f osc
    push_cast
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le (hc l) hd'
    ((hi (l+1)).sub ((hi l).const_mul (I * τ)))
  rw [intervalIntegral.integral_sub (hi (l+1)) ((hi l).const_mul (I * τ)),
    intervalIntegral.integral_const_mul] at he
  have h0 : f l 0 = sliceJet u l η 0 := by simp [f, osc]
  have h1 : f l R = 0 := by simp [f, hz l η R le_rfl]
  rw [h0, h1] at he
  change I * τ * (∫ s in (0 : ℝ)..R, f l s) = _ + (∫ s in (0 : ℝ)..R, f (l+1) s)
  linear_combination -he

lemma error_identity {u : E (n+1) → ℂ} (hu : compactSmoothUpTo u) {η : E n}
    (hd : ContDiffOn ℝ ∞ (tangentialFourier u η) (Set.Ici 0))
    {R : ℝ} (hR : 0 < R) (hz : ∀ l η s, R ≤ s → sliceJet u l η s = 0)
    (L : ℕ) {τ : ℝ} (ht : τ ≠ 0) :
    inputError u L η τ * (I * τ) ^ L = tailIntegral u R L η τ := by
  induction L with
  | zero => simp [inputError, tail_zero hu hR hz]
  | succ L ih =>
    have hn : I * (τ : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr ht)
    have h : inputError u (L+1) η τ =
        inputError u L η τ - sliceJet u L η 0 / (I * τ) ^ (L+1) := by
      simp [inputError, Finset.sum_range_succ, sub_sub]
    rw [h, sub_mul, div_mul_cancel₀ _ (pow_ne_zero _ hn), pow_succ, ← mul_assoc, ih,
      mul_comm, tail_step hd hR hz, add_sub_cancel_left]

lemma input_bound_of_slices {u : E (n+1) → ℂ} (hu : compactSmoothUpTo u)
    (hd : ∀ η, ContDiffOn ℝ ∞ (tangentialFourier u η) (Set.Ici 0))
    (hb : ∀ l B : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ η s, 0 ≤ s →
      ‖sliceJet u l η s‖ * rho η ^ B ≤ C)
    (L B : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ η τ, 1 ≤ |τ| →
      ‖inputError u L η τ‖ * rho η ^ B * |τ| ^ (L+1) ≤ C := by
  obtain ⟨R,hR,hz⟩ := jet_support hu
  obtain ⟨A,hA,ha⟩ := hb L B
  obtain ⟨D,hD,hd'⟩ := hb (L+1) B
  refine ⟨A + D * R, by positivity, ?_⟩
  intro η τ ht
  have ht' : τ ≠ 0 := abs_pos.mp (lt_of_lt_of_le zero_lt_one ht)
  have hw : 0 < rho η ^ B := by unfold rho; positivity
  have hi : ‖tailIntegral u R (L+1) η τ‖ ≤ D / rho η ^ B * |R - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro s hs
    rw [Set.uIoc_of_le hR.le] at hs
    rw [norm_mul, osc, norm_exp]
    simp only [neg_mul, neg_re, mul_re, I_re, I_im, ofReal_re, ofReal_im,
      zero_mul, one_mul, sub_zero, neg_zero, Real.exp_zero]
    exact (le_div_iff₀ hw).mpr (hd' η s hs.1.le)
  rw [sub_zero, abs_of_pos hR, div_mul_eq_mul_div] at hi
  have he : inputError u L η τ * (I * τ) ^ (L+1) =
      sliceJet u L η 0 + tailIntegral u R (L+1) η τ := by
    rw [pow_succ, ← mul_assoc, error_identity hu (hd η) hR hz L ht', mul_comm,
      tail_step (hd η) hR hz]
  have hh := congrArg norm he
  rw [norm_mul, norm_pow, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs] at hh
  rw [mul_right_comm, hh]
  refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) hw.le).trans ?_
  rw [add_mul]
  exact add_le_add (ha η 0 le_rfl) ((le_div_iff₀ hw).mp hi)

lemma norm_osc (τ s : ℝ) : ‖osc τ s‖ = 1 := by
  simp [osc, norm_exp, neg_mul]

def moment (u : E (n+1) → ℂ) (R : ℝ) (l : ℕ) (η : E n) (k : ℕ) (τ : ℝ) :=
  ∫ s in Set.Ioc (0 : ℝ) R, osc τ s * (-I * s) ^ k * sliceJet u l η s

lemma moment_deriv {u : E (n+1) → ℂ} {η : E n}
    (hd : ContDiffOn ℝ ∞ (tangentialFourier u η) (Set.Ici 0))
    (R : ℝ) (l k : ℕ) (τ : ℝ) :
    HasDerivAt (moment u R l η k) (moment u R l η (k+1) τ) τ := by
  let F := fun (j : ℕ) (t s : ℝ) => osc t s * (-I * s) ^ j * sliceJet u l η s
  have hi (j t) : IntegrableOn (F j t) (Set.Ioc 0 R) := by
    apply IntegrableOn.mono_set _ Set.Ioc_subset_Icc_self
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    apply ContinuousOn.mul
    · unfold osc; fun_prop
    exact (hd.continuousOn_iteratedDerivWithin (m := l) (by simp)
      (uniqueDiffOn_Ici _)).mono Set.Icc_subset_Ici_self
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Set.Ioc 0 R)) (F := F k) (F' := F (k+1))
    (s := Set.univ) (x₀ := τ) univ_mem
    (Eventually.of_forall fun t => (hi k t).aestronglyMeasurable) (hi k τ)
    (hi (k+1) τ).aestronglyMeasurable ?_ (hi (k+1) τ).norm ?_).2
  · filter_upwards [] with s t _
    simp [F, norm_mul, norm_osc]
  · filter_upwards [] with s t _
    have he := (((hasDerivAt_id' t).const_mul s).ofReal_comp.const_mul (-I)).cexp
    convert ((he.mul_const ((-I * (s : ℂ)) ^ k)).mul_const (sliceJet u l η s)) using 1
    · rfl
    simp only [F, osc, mul_one, pow_succ]
    ring

lemma tail_deriv {u : E (n+1) → ℂ} {η : E n}
    (hd : ContDiffOn ℝ ∞ (tangentialFourier u η) (Set.Ici 0))
    {R : ℝ} (hR : 0 < R) (l k : ℕ) :
    iteratedDeriv k (tailIntegral u R l η) = moment u R l η k := by
  induction k with
  | zero =>
    ext τ : 1
    simp [tailIntegral, moment, intervalIntegral.integral_of_le hR.le]
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun t => (moment_deriv hd R l k t).deriv

lemma smooth_tail {u : E (n+1) → ℂ} {η : E n}
    (hd : ContDiffOn ℝ ∞ (tangentialFourier u η) (Set.Ici 0))
    {R : ℝ} (hR : 0 < R) (l : ℕ) : ContDiff ℝ ∞ (tailIntegral u R l η) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro j _
  rw [tail_deriv hd hR]
  exact fun t => (moment_deriv hd R l j t).differentiableAt

private lemma jet_deriv {f : ℝ → ℂ} {x : ℝ} (hf : ContDiffAt ℝ ∞ f x) (k : ℕ) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k+1) f x) x := by
  have hi : ContDiffAt ℝ ∞ (iteratedDeriv k f) x := by
    induction k with
    | zero => simpa using hf
    | succ k ih =>
      rw [iteratedDeriv_succ]
      exact ih.derivWithin (by simp)
  rw [iteratedDeriv_succ]
  exact (hi.differentiableAt (by simp)).hasDerivAt

lemma differentiate_step {f g : ℝ → ℂ} {a : ℂ}
    (hf : ∀ t, t ≠ 0 → ContDiffAt ℝ ∞ f t)
    (hg : ∀ t, t ≠ 0 → ContDiffAt ℝ ∞ g t)
    (h : ∀ t : ℝ, t ≠ 0 → I * t * f t = a + g t)
    (k : ℕ) (t : ℝ) (ht : t ≠ 0) :
    I * t * iteratedDeriv (k+1) f t =
      iteratedDeriv (k+1) g t - ((k+1 : ℕ) : ℂ) * I * iteratedDeriv k f t := by
  have hi : HasDerivAt (fun x : ℝ => I * x) I t := by
    simpa using ((hasDerivAt_id' t).ofReal_comp.const_mul I)
  induction k generalizing t with
  | zero =>
    have he : (fun x : ℝ => I * x * f x) =ᶠ[𝓝 t] fun x => a + g x := by
      filter_upwards [eventually_ne_nhds ht] with x hx using h x hx
    have hh := he.deriv_eq
    rw [(hi.fun_mul (show HasDerivAt f (iteratedDeriv 1 f t) t by
      simpa using jet_deriv (hf t ht) 0)).deriv,
      ((show HasDerivAt g (iteratedDeriv 1 g t) t by
      simpa using jet_deriv (hg t ht) 0).const_add a).deriv] at hh
    simp only [iteratedDeriv_zero, Nat.cast_zero, Nat.cast_add, Nat.cast_one, zero_add, one_mul]
    linear_combination hh
  | succ k ih =>
    have he : (fun x : ℝ => I * x * iteratedDeriv (k+1) f x) =ᶠ[𝓝 t]
        fun x => iteratedDeriv (k+1) g x - ((k+1 : ℕ) : ℂ) * I * iteratedDeriv k f x := by
      filter_upwards [eventually_ne_nhds ht] with x hx
      apply ih x hx
      simpa using ((hasDerivAt_id' x).ofReal_comp.const_mul I)
    have hh := he.deriv_eq
    rw [(hi.fun_mul (jet_deriv (hf t ht) (k+1))).deriv,
      ((jet_deriv (hg t ht) (k+1)).fun_sub
        ((jet_deriv (hf t ht) k).const_mul (((k+1 : ℕ) : ℂ) * I))).deriv] at hh
    push_cast at *
    linear_combination hh

def Decay (B d : ℕ) (f : E n → ℝ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ η τ, 1 ≤ |τ| → ‖f η τ‖ * rho η ^ B * |τ| ^ d ≤ C

lemma decay_step {B d : ℕ} {f g h : E n → ℝ → ℂ} {c : ℂ}
    (hg : Decay B d g) (hh : Decay B d h)
    (he : ∀ η t, t ≠ 0 → I * t * f η t = g η t - c * h η t) :
    Decay B (d+1) f := by
  obtain ⟨A,hA,ha⟩ := hg
  obtain ⟨D,hD,hd⟩ := hh
  refine ⟨A + ‖c‖ * D, by positivity, ?_⟩
  intro η t ht
  have ht' := abs_pos.mp (lt_of_lt_of_le zero_lt_one ht)
  have hw : 0 ≤ rho η ^ B := by unfold rho; positivity
  have hx := congrArg norm (he η t ht')
  rw [norm_mul, norm_mul, norm_I, norm_real, Real.norm_eq_abs, one_mul] at hx
  rw [pow_succ', ← mul_assoc, mul_comm _ |t|, ← mul_assoc, hx]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (norm_sub_le _ _) hw) (by positivity)).trans ?_
  rw [add_mul, add_mul, norm_mul, mul_assoc ‖c‖, mul_assoc ‖c‖]
  exact add_le_add (ha η t ht) (mul_le_mul_of_nonneg_left (hd η t ht) (norm_nonneg _))

variable {u : E (n+1) → ℂ} {R : ℝ}

lemma tail_decay
    (hd : ∀ η, ContDiffOn ℝ ∞ (tangentialFourier u η) (Set.Ici 0))
    (hb : ∀ l B : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ η s, 0 ≤ s →
      ‖sliceJet u l η s‖ * rho η ^ B ≤ C)
    (hR : 0 < R) (hz : ∀ l η s, R ≤ s → sliceJet u l η s = 0)
    (B k d : ℕ) (hle : d ≤ k+1) (l : ℕ) :
    Decay B d (fun η => iteratedDeriv k (tailIntegral u R l η)) := by
  induction d generalizing l k with
  | zero =>
    obtain ⟨C,hC,hc⟩ := hb l B
    refine ⟨R ^ k * C * R, by positivity, ?_⟩
    intro η t _
    have hw : 0 < rho η ^ B := by unfold rho; positivity
    dsimp only
    rw [tail_deriv (hd η) hR, pow_zero, mul_one, moment,
      ← intervalIntegral.integral_of_le hR.le]
    have hi : ‖∫ s in (0 : ℝ)..R, osc t s * (-I * s) ^ k * sliceJet u l η s‖ ≤
        R ^ k * (C / rho η ^ B) * |R - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro s hs
      rw [Set.uIoc_of_le hR.le] at hs
      simp only [norm_mul, norm_pow, norm_neg, norm_I, norm_osc, one_mul,
        norm_real, Real.norm_eq_abs, abs_of_pos hs.1]
      exact mul_le_mul (pow_le_pow_left₀ hs.1.le hs.2 k)
        ((le_div_iff₀ hw).mpr (hc η s hs.1.le)) (norm_nonneg _) (by positivity)
    rw [sub_zero, abs_of_pos hR, ← mul_div_assoc, div_mul_eq_mul_div] at hi
    exact (le_div_iff₀ hw).mp hi
  | succ d ih =>
    cases k with
    | zero =>
      have hd0 : d = 0 := by omega
      subst d
      obtain ⟨A,hA,ha⟩ := hb l B
      obtain ⟨D,hD,hh⟩ := ih 0 (by decide) (l+1)
      refine ⟨A + D, by positivity, ?_⟩
      intro η t ht
      have hw : 0 ≤ rho η ^ B := by unfold rho; positivity
      have he := congrArg norm (tail_step (hd η) hR hz l t)
      rw [norm_mul, norm_mul, norm_I, norm_real, Real.norm_eq_abs, one_mul] at he
      dsimp only
      rw [iteratedDeriv_zero, pow_one, mul_comm _ |t|, ← mul_assoc, he]
      refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) hw).trans ?_
      rw [add_mul]
      exact add_le_add (ha η 0 le_rfl) (by simpa using hh η t ht)
    | succ k =>
      refine decay_step (ih (k+1) (by omega) (l+1)) (ih k (by omega) l)
        (c := ((k+1 : ℕ) : ℂ) * I) ?_
      intro η t ht
      exact differentiate_step (fun _ _ => (smooth_tail (hd η) hR l).contDiffAt)
        (fun _ _ => (smooth_tail (hd η) hR (l+1)).contDiffAt)
        (fun x _ => tail_step (hd η) hR hz l x) k t ht

def divided (f : E n → ℝ → ℂ) (j : ℕ) (η : E n) (t : ℝ) :=
  f η t / (I * t) ^ j

lemma divided_decay {B : ℕ} {f : E n → ℝ → ℂ}
    (hf : ∀ η, ContDiff ℝ ∞ (f η))
    (hb : ∀ k, Decay B (1+k) (fun η => iteratedDeriv k (f η)))
    (j k : ℕ) : Decay B (j+1+k) (fun η => iteratedDeriv k (divided f j η)) := by
  have hs (i : ℕ) (η : E n) (t : ℝ) (ht : t ≠ 0) : ContDiffAt ℝ ∞ (divided f i η) t := by
    unfold divided
    have hn : (I * (t : ℂ)) ^ i ≠ 0 := pow_ne_zero _ (mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr ht))
    have hg : ContDiffAt ℝ ∞ (fun t : ℝ => (I * t) ^ i) t := by
      exact (contDiffAt_const.mul ofRealCLM.contDiff.contDiffAt).pow i
    simp only [div_eq_mul_inv]
    exact (hf η).contDiffAt.mul (hg.inv hn)
  have he (i : ℕ) (η : E n) (t : ℝ) (ht : t ≠ 0) :
      I * t * divided f (i+1) η t = 0 + divided f i η t := by
    have ht' := ofReal_ne_zero.mpr ht
    have hn := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr ht)
    unfold divided
    rw [zero_add, pow_succ]
    field_simp
  induction j generalizing k with
  | zero =>
    have h : divided f 0 = f := by ext; simp [divided]
    rw [h]
    exact hb k
  | succ j ih =>
    induction k with
    | zero =>
      have hh : Decay B (j+1+0) (fun η => iteratedDeriv 0 (divided f j η)) := ih 0
      refine decay_step hh hh (c := 0) ?_
      intro η t ht
      simpa using he j η t ht
    | succ k hk =>
      rw [show j+1+1+(k+1) = j+1+(k+1)+1 by omega]
      rw [show j+1+1+k = j+1+(k+1) by omega] at hk
      refine decay_step (ih (k+1)) hk (c := ((k+1 : ℕ) : ℂ) * I) ?_
      intro η t ht
      exact differentiate_step (hs (j+1) η) (hs j η) (he j η) k t ht

lemma inputExpansion_of_slices (hs : Expected.slices) : Expected.inputExpansion := by
  intro n u hu
  obtain ⟨hd,hb⟩ := hs u hu
  obtain ⟨R,hR,hz⟩ := jet_support hu
  refine ⟨smooth_input hu, ?_⟩
  intro L k B
  obtain ⟨C,hC,hc⟩ := divided_decay (fun η => smooth_tail (hd η) hR L)
    (fun j => tail_decay hd hb hR hz B j (1+j) (by omega) L) L k
  refine ⟨C,hC,?_⟩
  intro η τ ht
  have ht' := abs_pos.mp (lt_of_lt_of_le zero_lt_one ht)
  have he : inputError u L η =ᶠ[𝓝 τ] divided (tailIntegral u R L) L η := by
    filter_upwards [eventually_ne_nhds ht'] with t h
    exact (eq_div_iff (pow_ne_zero L (mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr h)))).mpr
      (error_identity hu (hd η) hR hz L h)
  rw [he.iteratedDeriv_eq]
  exact hc η τ ht


/- Split spatial coordinates make both the within derivative and the tangential
Fourier multiplier rule available without any extension across the boundary. -/
def half (n : ℕ) : Set (E n × ℝ) := Set.univ ×ˢ Set.Ici 0

def Test (v : E n × ℝ → ℂ) : Prop :=
  ContDiffOn ℝ ∞ v (half n) ∧ ∃ K, IsCompact K ∧ ∀ x ∈ half n, x ∉ K → v x = 0

lemma test_of_input (hu : compactSmoothUpTo u) :
    Test (fun x => u (point x.1 x.2)) := by
  obtain ⟨hd,K,hK,hk⟩ := hu
  have hp : ContDiff ℝ ∞ (fun x : E n × ℝ => point x.1 x.2) := by
    apply (contDiff_piLp 2).2
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [point_last]; exact contDiff_snd
    · change ContDiff ℝ ∞ (fun x : E n × ℝ =>
        Fin.append (fun k => x.1 k) (fun _ : Fin 1 => x.2) (Fin.castAdd 1 j))
      simp only [Fin.append_left]
      fun_prop
  have hm : Set.MapsTo (fun x : E n × ℝ => point x.1 x.2) (half n) (Xclosed n) := by
    intro x hx
    simpa [Xclosed, point_last] using (show 0 ≤ x.2 from hx.2)
  have hc : Continuous (splitMeas n) := by
    change Continuous (fun x => ((splitIso n x).ofLp.1, (splitIso n x).ofLp.2 0))
    fun_prop
  refine ⟨hd.comp hp.contDiffOn hm, _, hK.image hc, ?_⟩
  intro x hx hn
  apply hk _ (hm hx)
  intro hy
  apply hn
  refine ⟨_,hy,?_⟩
  change splitMeas n (point x.1 x.2) = x
  rw [← split_symm, MeasurableEquiv.apply_symm_apply]

lemma half_unique (n : ℕ) : UniqueDiffOn ℝ (half n) :=
  uniqueDiffOn_univ.prod (uniqueDiffOn_Ici _)

def dir (w : E n × ℝ) (v : E n × ℝ → ℂ) (x : E n × ℝ) :=
  fderivWithin ℝ v (half n) x w

variable {v : E n × ℝ → ℂ}

lemma Test.direction (hv : Test v) (w : E n × ℝ) : Test (dir w v) := by
  obtain ⟨hd,K,hK,hk⟩ := hv
  refine ⟨(hd.fderivWithin (half_unique n) (by simp)).clm_apply contDiffOn_const,
    K,hK,?_⟩
  intro x hx hn
  have he : v =ᶠ[𝓝[half n] x] (fun _ => 0) := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (hK.isClosed.isOpen_compl.mem_nhds hn)] with z hz hz'
    exact hk z hz hz'
  unfold BoundaryJets.dir
  rw [he.fderivWithin_eq (hk x hx hn)]
  simp

lemma Test.bounds (hv : Test v) : ∃ K : Set (E n), IsCompact K ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ s : ℝ, 0 ≤ s → ∀ y, ‖v (y,s)‖ ≤ K.indicator (fun _ => C) y := by
  obtain ⟨hd,K,hK,hk⟩ := hv
  have hc : IsClosed (half n) := isClosed_univ.prod isClosed_Ici
  obtain ⟨C,hC⟩ := (hK.inter_right hc).exists_bound_of_continuousOn
    (hd.continuousOn.mono Set.inter_subset_right)
  refine ⟨_, hK.image continuous_fst, max 0 C, le_max_left _ _, ?_⟩
  intro s hs y
  have hx : (y,s) ∈ half n := ⟨Set.mem_univ _,hs⟩
  by_cases hy : (y,s) ∈ K
  · rw [Set.indicator_of_mem (show y ∈ Prod.fst '' K from ⟨_,hy,rfl⟩)]
    exact (hC _ ⟨hy,hx⟩).trans (le_max_right _ _)
  · rw [hk _ hx hy, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => le_max_left _ _) _

lemma Test.slice (hv : Test v) {s : ℝ} (hs : 0 ≤ s) :
    ContDiff ℝ ∞ (fun y => v (y,s)) ∧ HasCompactSupport (fun y => v (y,s)) := by
  refine ⟨hv.1.comp_contDiff (f := fun y => (y,s)) (by fun_prop)
    (fun _ => ⟨Set.mem_univ _,hs⟩), ?_⟩
  obtain ⟨K,hK,hk⟩ := hv.2
  exact HasCompactSupport.intro (hK.image continuous_fst)
    (fun y hy => hk _ ⟨Set.mem_univ _,hs⟩ (fun hx => hy ⟨_,hx,rfl⟩))

def tf (v : E n × ℝ → ℂ) (η : E n) (s : ℝ) := fourier (fun y => v (y,s)) η

lemma Test.multiplier (hv : Test v) (i : Fin n) (η : E n) {s : ℝ} (hs : 0 ≤ s) :
    tf (dir (EuclideanSpace.single i 1,0) v) η s = I * (η i) * tf v η s := by
  obtain ⟨hd,hc⟩ := hv.slice hs
  let f := hc.toSchwartzMap hd
  have he : D i f = fun y => -I * BoundaryJets.dir (EuclideanSpace.single i 1,0) v (y,s) := by
    funext y
    have hh := ((hv.1.differentiableOn (by simp)) (y,s) ⟨Set.mem_univ _,hs⟩).hasFDerivWithinAt
    have h := hh.comp y (hasFDerivAt_prodMk_left (𝕜 := ℝ) y s).hasFDerivWithinAt
      (show Set.MapsTo (fun z => (z,s)) Set.univ (half n) from
        fun _ _ => ⟨Set.mem_univ _,hs⟩)
    rw [hasFDerivWithinAt_univ] at h
    unfold D
    rw [show fderiv ℝ (⇑f) y = _ from h.fderiv]
    rfl
  have hh := (FourierScale.schwartz f).2.2.2.2.1 i η
  change fourier (D i f) η = (η i : ℂ) * tf v η s at hh
  rw [he] at hh
  have hmul (g : E n → ℂ) : fourier (fun y => -I * g y) η = -I * fourier g η := by
    unfold fourier
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with y
    ring
  rw [hmul] at hh
  rw [mul_assoc, ← hh, ← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]
  rfl

lemma rho_sq_sum (η : E n) : rho η ^ 2 = 1 + ∑ i, |η i| ^ 2 := by
  unfold rho
  rw [Real.sq_sqrt (by positivity), EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp

lemma Test.rapid_even (hv : Test v) (b : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η s, 0 ≤ s → ‖tf v η s‖ * rho η ^ (2*b) ≤ C := by
  induction b generalizing v with
  | zero =>
    obtain ⟨K,hK,C,hC,hb⟩ := hv.bounds
    have hi := (continuousOn_const (c := C)).integrableOn_compact (μ := volume) hK
    refine ⟨∫ y, K.indicator (fun _ => C) y, integral_nonneg
      (Set.indicator_nonneg (fun _ _ => hC)), ?_⟩
    intro η s hs
    obtain ⟨hd,hc⟩ := hv.slice hs
    have hu := hd.continuous.integrable_of_hasCompactSupport (μ := volume) hc
    simp only [Nat.mul_zero, pow_zero, mul_one]
    exact ((FourierScale.l1 _ hu).2.1 η).trans
      (integral_mono hu.norm (hi.integrable_indicator hK.measurableSet) (hb s hs))
  | succ b ih =>
    obtain ⟨C,hC,hc⟩ := ih hv
    let w : Fin n → E n × ℝ := fun i => (EuclideanSpace.single i 1, 0)
    choose A hA ha using fun i => ih ((hv.direction (w i)).direction (w i))
    refine ⟨C + ∑ i, A i, add_nonneg hC (Finset.sum_nonneg fun i _ => hA i), ?_⟩
    intro η s hs
    rw [Nat.mul_succ, pow_add, rho_sq_sum, ← mul_assoc, mul_add, mul_one, Finset.mul_sum]
    refine add_le_add (hc η s hs) (Finset.sum_le_sum ?_)
    intro i _
    have h := ha i η s hs
    unfold w at h
    rw [(hv.direction _).multiplier i η hs, hv.multiplier i η hs] at h
    simp only [norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs] at h
    convert h using 1
    ring

lemma Test.rapid (hv : Test v) (b : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η s, 0 ≤ s → ‖tf v η s‖ * rho η ^ b ≤ C := by
  obtain ⟨C,hC,hc⟩ := hv.rapid_even b
  refine ⟨C,hC,fun η s hs => le_trans ?_ (hc η s hs)⟩
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply pow_le_pow_right₀ _ (by omega)
  exact Real.one_le_sqrt.mpr (by simp)

def ker (v : E n × ℝ → ℂ) (η : E n) (s : ℝ) (y : E n) :=
  exp (-I * (dot y η : ℂ)) * v (y,s)

lemma Test.int_ker (hv : Test v) (η : E n) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (ker v η s) := by
  obtain ⟨hd,hc⟩ := hv.slice hs
  exact ((show Continuous (fun y => exp (-I * (dot y η : ℂ))) by
    unfold dot; fun_prop).mul hd.continuous).integrable_of_hasCompactSupport hc.mul_left

lemma Test.deriv_ker (hv : Test v) (η y : E n) (s : ℝ) (hs : s ∈ Set.Ici (0 : ℝ)) :
    HasDerivWithinAt (fun t => ker v η t y) (ker (dir (0,1) v) η s y) (Set.Ici 0) s := by
  have hh := ((hv.1.differentiableOn (by simp)) (y,s) ⟨Set.mem_univ _,hs⟩).hasFDerivWithinAt
  have h := hh.comp_hasDerivWithinAt s
    (((hasDerivAt_const s y).prodMk (hasDerivAt_id' s)).hasDerivWithinAt)
    (show Set.MapsTo (fun t => (y,t)) (Set.Ici 0) (half n) from
      fun _ h => ⟨Set.mem_univ _,h⟩)
  exact h.const_mul _

lemma Test.deriv_tf (hv : Test v) (η : E n) (s : ℝ) (hs : s ∈ Set.Ici (0 : ℝ)) :
    HasDerivWithinAt (tf v η) (tf (dir (0,1) v) η s) (Set.Ici 0) s := by
  obtain ⟨K,hK,C,hC,hb⟩ := (hv.direction (0,1)).bounds
  let b := K.indicator (fun _ => C)
  have hi : Integrable b := ((continuousOn_const (c := C)).integrableOn_compact hK
    ).integrable_indicator hK.measurableSet
  let L := 𝓝[Set.Ici (0 : ℝ) \ {s}] s
  let F := fun t y => slope (fun r => ker v η r y) s t
  have hm : ∀ᶠ t in L, t ∈ Set.Ici (0 : ℝ) \ {s} := self_mem_nhdsWithin
  have hmeas : ∀ᶠ t in L, AEStronglyMeasurable (F t) volume := by
    filter_upwards [hm] with t ht
    simp only [F, slope_def_module]
    exact (((hv.int_ker η ht.1).sub (hv.int_ker η hs)).smul (t-s)⁻¹).aestronglyMeasurable
  have hbound : ∀ᶠ t in L, ∀ᵐ y ∂volume, ‖F t y‖ ≤ b y := by
    filter_upwards [hm] with t ht
    filter_upwards [] with y
    have hh (r : ℝ) (hr : r ∈ Set.Ici (0 : ℝ)) : ‖ker (dir (0,1) v) η r y‖ ≤ b y := by
      rw [ker, norm_mul, show ‖exp (-I * (dot y η : ℂ))‖ = 1 by simp [norm_exp, neg_mul],
        one_mul]
      exact hb r hr y
    have h := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (hv.deriv_ker η y) hh hs ht.1
    have hn : 0 < ‖t-s‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ht.2)
    rw [show F t y = _ from slope_def_module (fun r => ker v η r y) s t, norm_smul,
      norm_inv, inv_mul_le_iff₀ hn, mul_comm]
    exact h
  have hl : Tendsto (fun t => ∫ y, F t y) L (𝓝 (∫ y, ker (dir (0,1) v) η s y)) :=
    tendsto_integral_filter_of_dominated_convergence b hmeas hbound hi
      (Eventually.of_forall fun y => hasDerivWithinAt_iff_tendsto_slope.mp (hv.deriv_ker η y s hs))
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  refine hl.congr' ?_
  filter_upwards [hm] with t ht
  simp only [F, slope_def_module]
  rw [integral_smul, integral_sub (hv.int_ker η ht.1) (hv.int_ker η hs)]
  rfl

lemma Test.iterate_tf (hv : Test v) (l : ℕ) :
    ∃ w : E n × ℝ → ℂ, Test w ∧ ∀ η,
      Set.EqOn (iteratedDerivWithin l (tf v η) (Set.Ici 0)) (tf w η) (Set.Ici 0) := by
  induction l with
  | zero => exact ⟨v,hv,fun η => by rw [iteratedDerivWithin_zero]; exact Set.eqOn_refl _ _⟩
  | succ l ih =>
    obtain ⟨w,hw,he⟩ := ih
    refine ⟨dir (0,1) w,hw.direction _,?_⟩
    intro η s hs
    rw [iteratedDerivWithin_succ]
    exact ((hw.deriv_tf η s hs).congr (fun t ht => he η ht) (he η hs)).derivWithin
      (uniqueDiffOn_Ici _ s hs)

theorem slices : Expected.slices := by
  intro n u hu
  have hv := test_of_input hu
  constructor
  · intro η
    have hd (l : ℕ) : DifferentiableOn ℝ
        (iteratedDerivWithin l (tangentialFourier u η) (Set.Ici 0)) (Set.Ici 0) := by
      obtain ⟨w,hw,he⟩ := hv.iterate_tf l
      exact (show DifferentiableOn ℝ (tf w η) (Set.Ici 0) from
        fun s hs => (hw.deriv_tf η s hs).differentiableWithinAt).congr (he η)
    exact (contDiffOn_iff_continuousOn_differentiableOn_deriv (uniqueDiffOn_Ici _)).mpr
      ⟨fun l _ => (hd l).continuousOn, fun l _ => hd l⟩
  · intro l B
    obtain ⟨w,hw,he⟩ := hv.iterate_tf l
    obtain ⟨C,hC,hb⟩ := hw.rapid B
    refine ⟨C,hC,?_⟩
    intro η s hs
    rw [show sliceJet u l η s = tf w η s from he η hs]
    exact hb η s hs

theorem inputExpansion : Expected.inputExpansion := inputExpansion_of_slices slices


/-- Cauchy product in decreasing powers, using the same sequence on both rays. -/
def coeff (u : E (n+1) → ℂ) (b : ℕ → E n → E n → ℂ) (j : ℕ) (η y : E n) :=
  ∑ i ∈ Finset.range (j+1), b i η y * sliceJet u (j-i) η 0

def symbolError (m : ℤ) (p : Sym (n+1)) (k : ℕ) (b : ℕ → E n → E n → ℂ)
    (L : ℕ) (η : E n) (t : ℝ) (y : E n) :=
  jet p k η t y - ∑ i ∈ Finset.range L, b i η y * (I * t) ^ (m - i)

lemma triangle (f : ℕ → ℕ → ℂ) (L : ℕ) :
    (∑ j ∈ Finset.range L, ∑ i ∈ Finset.range (j+1), f i (j-i)) =
      ∑ i ∈ Finset.range L, ∑ l ∈ Finset.range (L-i), f i l := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun i =>
      ∑ l ∈ Finset.range (L+1-i), f i l), Finset.sum_range_succ (fun i => f i (L-i)),
      ← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      rw [show L+1-i = L-i+1 by have := Finset.mem_range.mp hi; omega,
        Finset.sum_range_succ]
    · simp

lemma product_identity (m : ℤ) (p : Sym (n+1)) (u : E (n+1) → ℂ)
    (k : ℕ) (b : ℕ → E n → E n → ℂ) (L : ℕ) (η : E n) {t : ℝ} (ht : t ≠ 0) :
    productError m p u k (coeff u b) L η t = fun y =>
      symbolError m p k b L η t y * input u η t +
      ∑ i ∈ Finset.range L, b i η y * ((I * t) ^ (m - i) * inputError u (L-i) η t) := by
  funext y
  let z := I * (t : ℂ)
  have hn : z ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr ht)
  have aux :
      (∑ j ∈ Finset.range L, coeff u b j η y * z ^ (m - 1 - j)) =
      ∑ i ∈ Finset.range L, b i η y * (z ^ (m-i) *
        ∑ l ∈ Finset.range (L-i), sliceJet u l η 0 / z ^ (l+1)) := by
    let f (i l : ℕ) := b i η y * (z ^ (m-i) * (sliceJet u l η 0 / z ^ (l+1)))
    refine Eq.trans ?_ ((triangle f L).trans ?_)
    · apply Finset.sum_congr rfl
      intro j _
      rw [coeff, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      have hij : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hpow : z ^ (m-1-j) = z ^ (m-i) / z ^ (j-i+1) := by
        rw [← zpow_natCast, ← zpow_sub₀ hn]
        congr 1
        omega
      unfold f
      rw [hpow]
      ring
    · simp only [f, Finset.mul_sum]
  unfold productError symbolError inputError
  dsimp [z] at aux
  rw [aux, sub_mul, Finset.sum_mul]
  simp only [mul_sub, Finset.sum_sub_distrib, mul_assoc]
  ring

lemma smooth_partials {f : E n → ℂ} (hf : ContDiff ℝ ∞ f) (ds : List (E n)) :
    ContDiff ℝ ∞ (partials ds f) := by
  induction ds with
  | nil => exact hf
  | cons v ds ih =>
    exact (ih.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const (c := v))

lemma partials_mul_const {f : E n → ℂ} (hf : ContDiff ℝ ∞ f) (ds : List (E n)) (c : ℂ) :
    partials ds (fun y => f y * c) = fun y => partials ds f y * c := by
  induction ds with
  | nil => rfl
  | cons v ds ih =>
    funext y
    change fderiv ℝ (partials ds _) y v = fderiv ℝ (partials ds f) y v * c
    rw [ih, fderiv_mul_const ((smooth_partials hf ds).differentiable (by simp) y)]
    simp [mul_comm]

lemma partials_sum (s : Finset ℕ) (f : ℕ → E n → ℂ) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (ds : List (E n)) :
    partials ds (fun y => ∑ i ∈ s, f i y) = fun y => ∑ i ∈ s, partials ds (f i) y := by
  induction ds with
  | nil => rfl
  | cons v ds ih =>
    funext y
    change fderiv ℝ (partials ds _) y v = ∑ i ∈ s, fderiv ℝ (partials ds (f i)) y v
    rw [ih, fderiv_fun_sum (fun i _ => (smooth_partials (hf i) ds).differentiable (by simp) y)]
    simp

lemma partials_add {f g : E n → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (ds : List (E n)) :
    partials ds (fun y => f y + g y) = fun y => partials ds f y + partials ds g y := by
  induction ds with
  | nil => rfl
  | cons v ds ih =>
    funext y
    change fderiv ℝ (partials ds _) y v = fderiv ℝ (partials ds f) y v + fderiv ℝ (partials ds g) y v
    rw [ih, fderiv_fun_add ((smooth_partials hf ds).differentiable (by simp) y)
      ((smooth_partials hg ds).differentiable (by simp) y)]
    rfl

def JetExpansion (m : ℤ) (p : Sym (n+1)) (k : ℕ) (b : ℕ → E n → E n → ℂ) : Prop :=
  (∀ i η, ContDiff ℝ ∞ (b i η)) ∧
  (∀ L η t, 2 * rho η ≤ |t| → ContDiff ℝ ∞ (symbolError m p k b L η t)) ∧
  ∀ K : Set (E n), IsCompact K → ∀ α : MI n,
    (∀ i : ℕ, ∃ (A : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ η, ∀ y ∈ K,
      ‖partials (coords α) (b i η) y‖ ≤ C * rho η ^ A) ∧
    ∀ L : ℕ, ∃ (A : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ η t, 2 * rho η ≤ |t| → ∀ y ∈ K,
      ‖partials (coords α) (symbolError m p k b L η t) y‖ ≤
        C * rho η ^ A * |t| ^ (m - L)

lemma cone_one {η : E n} {t : ℝ} (ht : 2 * rho η ≤ |t|) : 1 ≤ |t| := by
  have h : 1 ≤ rho η := Real.one_le_sqrt.mpr (by simp)
  linarith

lemma input_zbound (hu : compactSmoothUpTo u) (L B : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η t, 2 * rho η ≤ |t| →
    ‖inputError u L η t‖ * rho η ^ B ≤ C * |t| ^ (-(L : ℤ)-1) := by
  obtain ⟨C,hC,hb⟩ := (inputExpansion u hu).2 L 0 B
  refine ⟨C,hC,?_⟩
  intro η t ht
  have h1 := cone_one ht
  have ht' := lt_of_lt_of_le zero_lt_one h1
  rw [show -(L : ℤ)-1 = -((L+1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast,
    ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  simpa using hb η t h1

lemma combine_bound {η : E n} {A B : ℕ} {a b : ℂ} {C D X Y : ℝ}
    (hC : 0 ≤ C) (hX : 0 ≤ X)
    (ha : ‖a‖ ≤ C * rho η ^ A * X) (hb : ‖b‖ * rho η ^ (A+B) ≤ D * Y) :
    ‖a * b‖ * rho η ^ B ≤ C * D * (X * Y) := by
  have hr : 0 ≤ rho η := Real.sqrt_nonneg _
  rw [norm_mul]
  calc
    _ ≤ C * rho η ^ A * X * ‖b‖ * rho η ^ B := by gcongr
    _ = C * X * (‖b‖ * rho η ^ (A+B)) := by rw [pow_add]; ring
    _ ≤ C * X * (D * Y) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring

lemma coeff_bound (hu : compactSmoothUpTo u) {m : ℤ} {p : Sym (n+1)} {k : ℕ}
    {b : ℕ → E n → E n → ℂ} (he : JetExpansion m p k b)
    {K : Set (E n)} (hK : IsCompact K) (α : MI n) (B j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η, ∀ y ∈ K,
    ‖partials (coords α) (coeff u b j η) y‖ * rho η ^ B ≤ C := by
  choose A C hC hc using (he.2.2 K hK α).1
  choose D hD hd using fun i => (slices u hu).2 (j-i) (A i+B)
  refine ⟨∑ i ∈ Finset.range (j+1), C i * D i,
    Finset.sum_nonneg (fun i _ => mul_nonneg (hC i) (hD i)), ?_⟩
  intro η y hy
  have hr : 0 ≤ rho η := Real.sqrt_nonneg _
  unfold coeff
  rw [partials_sum _ (fun i y => b i η y * sliceJet u (j-i) η 0)
    (fun i => (he.1 i η).mul contDiff_const)]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [partials_mul_const (he.1 i η)]
  simpa using combine_bound (A := A i) (B := B) (η := η) (X := 1) (Y := 1)
    (a := partials (coords α) (b i η) y) (b := sliceJet u (j-i) η 0) (D := D i)
    (hC i) zero_le_one (by simpa using hc i η y hy) (by simpa using hd i η 0 le_rfl)

lemma weighted_input (hu : compactSmoothUpTo u) (m : ℤ) (L B i : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ η t, 2 * rho η ≤ |t| → i < L →
      ‖(I * t) ^ (m-i) * inputError u (L-i) η t‖ * rho η ^ B ≤
        D * |t| ^ (m-1-L) := by
  obtain ⟨D,hD,hd⟩ := input_zbound hu (L-i) B
  refine ⟨D,hD,?_⟩
  intro η t ht hi
  have ht' := lt_of_lt_of_le zero_lt_one (cone_one ht)
  rw [norm_mul, norm_zpow, norm_mul, norm_I, norm_real, Real.norm_eq_abs, one_mul, mul_assoc]
  refine (mul_le_mul_of_nonneg_left (hd η t ht) (by positivity : 0 ≤ |t| ^ (m-i))).trans ?_
  rw [mul_left_comm, ← zpow_add₀ ht'.ne', show m - (i : ℤ) + (-((L-i : ℕ) : ℤ)-1) =
    m-1-L by omega]

lemma product_of_jetExpansion {m : ℤ} {p : Sym (n+1)} (hu : compactSmoothUpTo u)
    {k : ℕ} {b : ℕ → E n → E n → ℂ} (he : JetExpansion m p k b)
    {K : Set (E n)} (hK : IsCompact K) (α : MI n) (B L : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η t, 2 * rho η ≤ |t| → ∀ y ∈ K,
      ‖partials (coords α) (productError m p u k (coeff u b) L η t) y‖ * rho η ^ B ≤
        C * |t| ^ (m - 1 - L) := by
  choose A C hC hc using (he.2.2 K hK α).1
  choose D hD hd using fun i => weighted_input hu m L (A i+B) i
  obtain ⟨a,c,hc0,hc'⟩ := (he.2.2 K hK α).2 L
  obtain ⟨d,hd0,hd'⟩ := input_zbound hu 0 (a+B)
  refine ⟨c*d + ∑ i ∈ Finset.range L, C i * D i,
    add_nonneg (mul_nonneg hc0 hd0) (Finset.sum_nonneg fun i _ => mul_nonneg (hC i) (hD i)), ?_⟩
  intro η t ht y hy
  have hr : 0 ≤ rho η := Real.sqrt_nonneg _
  have ht' := lt_of_lt_of_le zero_lt_one (cone_one ht)
  let w := fun i : ℕ => (I * t) ^ (m-i) * inputError u (L-i) η t
  have hs (i) : ContDiff ℝ ∞ (fun y => b i η y * w i) := (he.1 i η).mul contDiff_const
  have hr' := he.2.1 L η t ht
  rw [product_identity m p u k b L η (abs_pos.mp ht'),
    partials_add (hr'.mul (contDiff_const (c := input u η t)))
      (ContDiff.sum (fun i (_ : i ∈ Finset.range L) => hs i)),
    partials_mul_const hr', partials_sum _ (fun i y => b i η y * w i) hs]
  refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)).trans ?_
  rw [add_mul, add_mul]
  apply add_le_add
  · have hh := combine_bound hc0 (by positivity : 0 ≤ |t| ^ (m-L)) (hc' η t ht y hy) (hd' η t ht)
    rw [← zpow_add₀ ht'.ne', show m - (L : ℤ) + (-((0 : ℕ) : ℤ)-1) = m-1-L by omega] at hh
    simpa [inputError] using hh
  · refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    rw [partials_mul_const (he.1 i η)]
    have hh := combine_bound (hC i) zero_le_one
      (show ‖partials (coords α) (b i η) y‖ ≤ C i * rho η ^ A i * 1 by simpa using hc i η y hy)
      (hd i η t ht (Finset.mem_range.mp hi))
    simpa [w] using hh

theorem productExpansion_of_symbol
    (h : ∀ {n : ℕ} (m : ℤ) (p : Sym (n+1)), Transmitting m p →
      ∀ k, ∃ b, JetExpansion m p k b) : Expected.productExpansion := by
  intro n m p u hp hu k
  obtain ⟨b,he⟩ := h m p hp k
  refine ⟨coeff u b, ?_, fun K hK α B =>
    ⟨coeff_bound hu he hK α B, product_of_jetExpansion hu he hK α B⟩⟩
  intro j η
  unfold coeff
  exact ContDiff.sum fun i _ => (he.1 i η).mul contDiff_const


lemma closed_unique (n : ℕ) : UniqueDiffOn ℝ (Xclosed n) := by
  have hc : Convex ℝ (Xclosed n) := by
    intro x hx y hy a b ha hb _
    exact add_nonneg (mul_nonneg ha (show 0 ≤ x (Fin.last n) from hx))
      (mul_nonneg hb (show 0 ≤ y (Fin.last n) from hy))
  have ho : IsOpen (X n) := isOpen_lt continuous_const (by fun_prop)
  have hs : X n ⊆ Xclosed n := fun x hx => (show 0 < x (Fin.last n) from hx).le
  exact uniqueDiffOn_convex hc ⟨point 0 1, interior_maximal hs ho
    (by simp [X, point_last])⟩

lemma smooth_closedPartials {p : Sym (n+1)} {U : Set (E (n+1))} (ho : IsOpen U)
    (hp : ContDiffOn ℝ ∞ p (Xclosed n ×ˢ U)) (ds : List (E (n+1) × E (n+1))) :
    ContDiffOn ℝ ∞ (closedPartials ds p) (Xclosed n ×ˢ U) := by
  induction ds with
  | nil => exact hp
  | cons v ds ih =>
    have hu := (closed_unique n).prod ho.uniqueDiffOn
    refine ((ih.fderivWithin hu (m := ∞) (by simp)).clm_apply
      (contDiffOn_const (c := v))).congr ?_
    intro z hz
    change fderivWithin ℝ (closedPartials ds p) (Xclosed n ×ˢ Set.univ) z v =
      fderivWithin ℝ (closedPartials ds p) (Xclosed n ×ˢ U) z v
    have he : Xclosed n ×ˢ U = (Xclosed n ×ˢ Set.univ) ∩ (Prod.snd ⁻¹' U) := by
      ext; simp
    rw [he, fderivWithin_inter ((ho.preimage continuous_snd).mem_nhds hz.2)]

lemma point_base_smooth (n : ℕ) : ContDiff ℝ ∞ (fun y : E n => point y 0) := by
  apply (contDiff_piLp 2).2
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [point_last]; exact contDiff_const
  · change ContDiff ℝ ∞ (fun x : E n =>
      Fin.append (fun k => x k) (fun _ : Fin 1 => (0 : ℝ)) (Fin.castAdd 1 j))
    simp only [Fin.append_left]
    fun_prop

lemma smooth_normalJet {p : Sym (n+1)}
    (hp : ContDiffOn ℝ ∞ p (Xclosed n ×ˢ {ξ | ξ ≠ 0}))
    (k : ℕ) (α : MI n) {t : ℝ} (ht : t ≠ 0) :
    ContDiff ℝ ∞ (fun y => normalJet k α p y t) := by
  have hξ : point (0 : E n) t ≠ 0 := by
    intro h
    apply ht
    rw [← point_last (0 : E n) t, h]
    rfl
  exact (smooth_closedPartials (isOpen_ne_fun continuous_id continuous_const) hp
    (List.replicate k (point (0 : E n) 1, 0) ++
      (coords α).map (fun v => (0, point v 0)))).comp_contDiff
        ((point_base_smooth n).prodMk (contDiff_const (c := point (0 : E n) t)))
        (fun y => ⟨by simp [Xclosed, point_last],hξ⟩)

lemma smooth_jet {p : Sym (n+1)} {m : ℤ} (hp : IsClosedSymbol m p)
    (k : ℕ) (η : E n) (t : ℝ) : ContDiff ℝ ∞ (jet p k η t) :=
  (smooth_closedPartials isOpen_univ hp.1
    (List.replicate k (point (0 : E n) 1, 0))).comp_contDiff
      ((point_base_smooth n).prodMk (contDiff_const (c := point η t)))
      (fun y => ⟨by simp [Xclosed, point_last],Set.mem_univ _⟩)

def degree (m : ℤ) (j : ℕ) (α : MI n) : ℤ := m - j - ((∑ i, α i : ℕ) : ℤ)

def rayCoeff (m : ℤ) (b : ℕ → Sym (n+1)) (k j : ℕ) (α : MI n) (y : E n) :=
  normalJet k α (b j) y 1 / I ^ (degree m j α)

/-- The parity sign cancels exactly the sign of the integer Laurent monomial,
including for negative degrees. -/
lemma match_rays {m : ℤ} {b : ℕ → Sym (n+1)} (hb : Parity m b)
    (k j : ℕ) (α : MI n) (y : E n) {t : ℝ} (ht : t ≠ 0) :
    normalJet k α (b j) y (if t < 0 then -1 else 1) *
      (↑|t| : ℂ) ^ degree m j α =
      rayCoeff m b k j α y * (I * t) ^ degree m j α := by
  have hn := zpow_ne_zero (degree m j α) I_ne_zero
  rw [rayCoeff, mul_zpow, ← mul_assoc, div_mul_cancel₀ _ hn]
  split_ifs with hs
  · rw [hb, abs_of_neg hs, ofReal_neg, ← neg_one_mul (t : ℂ), mul_zpow]
    change (-1 : ℂ) ^ degree m j α * _ * _ = _
    have h : (-1 : ℂ) ^ degree m j α * (-1 : ℂ) ^ degree m j α = 1 := by
      rw [← mul_zpow, neg_mul_neg, one_mul, one_zpow]
    calc
      _ = ((-1 : ℂ) ^ degree m j α * (-1 : ℂ) ^ degree m j α) *
          (normalJet k α (b j) y 1 * (t : ℂ) ^ degree m j α) := by ring
      _ = _ := by rw [h, one_mul]
  · rw [abs_of_pos (lt_of_le_of_ne (le_of_not_gt hs) ht.symm)]


lemma point_cast (y : E n) (t : ℝ) (i : Fin n) : point y t i.castSucc = y i := by
  change Fin.append (fun j => y j) (fun _ : Fin 1 => t) (Fin.castAdd 1 i) = y i
  rw [Fin.append_left]

def baseInclusion (n : ℕ) : E n →L[ℝ] E (n+1) where
  toFun y := point y 0
  map_add' x y := by
    ext i
    induction i using Fin.lastCases <;> simp [point_cast, point_last]
  map_smul' c y := by
    ext i
    induction i using Fin.lastCases <;> simp [point_cast, point_last]
  cont := (point_base_smooth n).continuous

lemma point_single (i : Fin n) :
    point (EuclideanSpace.single i (1 : ℝ)) 0 =
      EuclideanSpace.single i.castSucc (1 : ℝ) := by
  ext j
  induction j using Fin.lastCases <;> simp [point_cast, point_last]

lemma point_normal (n : ℕ) :
    point (0 : E n) 1 = EuclideanSpace.single (Fin.last n) (1 : ℝ) := by
  ext j
  induction j using Fin.lastCases <;> simp [point_cast, point_last]

def extendMI (α : MI n) (k : ℕ) : MI (n+1) := Fin.snoc (α := fun _ => ℕ) α k

lemma coords_extend (α : MI n) (k : ℕ) :
    coords (extendMI α k) = (coords α).map (fun y => point y 0) ++
      List.replicate k (point (0 : E n) 1) := by
  simp [coords, List.finRange_succ_last, extendMI, List.map_flatMap, List.flatMap_map,
    point_single, point_normal]

lemma restrict_partials {p : Sym (n+1)} {U : Set (E (n+1))} (ho : IsOpen U)
    (hp : ContDiffOn ℝ ∞ p (Xclosed n ×ˢ U)) (ds : List (E n))
    {ξ : E (n+1)} (hξ : ξ ∈ U) :
    partials ds (fun y => p (point y 0, ξ)) = fun y =>
      closedPartials (ds.map (fun v => (point v 0,0))) p (point y 0,ξ) := by
  induction ds with
  | nil => rfl
  | cons v ds ih =>
    funext y
    let q := closedPartials (ds.map (fun v => (point v 0,0))) p
    let z := (point y 0,ξ)
    have hz : z ∈ Xclosed n ×ˢ U := ⟨by simp [z,Xclosed,point_last],hξ⟩
    have hq : ContDiffOn ℝ ∞ q (Xclosed n ×ˢ U) := smooth_closedPartials ho hp _
    have h : HasFDerivWithinAt q (fderivWithin ℝ q (Xclosed n ×ˢ Set.univ) z)
        (Xclosed n ×ˢ U) z := by
      have he : Xclosed n ×ˢ U = (Xclosed n ×ˢ Set.univ) ∩ (Prod.snd ⁻¹' U) := by
        ext; simp
      have hh := (hq.differentiableOn (by simp) z hz).hasFDerivWithinAt
      rw [he, fderivWithin_inter ((ho.preimage continuous_snd).mem_nhds hz.2)] at hh
      rw [he]
      exact hh
    have hh := h.comp y (((baseInclusion n).hasFDerivAt.prodMk
      (hasFDerivAt_const ξ y)).hasFDerivWithinAt)
      (show Set.MapsTo (fun x => (baseInclusion n x, ξ)) Set.univ (Xclosed n ×ˢ U)
        from fun x _ => ⟨by change point x 0 ∈ Xclosed n; simp [Xclosed,point_last],hξ⟩)
    rw [hasFDerivWithinAt_univ] at hh
    change fderiv ℝ (partials ds _) y v = _
    rw [ih]
    exact congrArg (fun a : E n →L[ℝ] ℂ => a v) hh.fderiv

lemma jet_mixed {p : Sym (n+1)} {m : ℤ} (hp : IsClosedSymbol m p)
    (k : ℕ) (η : E n) (t : ℝ) (α : MI n) (y : E n) :
    partials (coords α) (jet p k η t) y =
      closedMixed (extendMI α k) 0 p (point y 0, point η t) := by
  let ds := List.replicate k (point (0 : E n) 1, (0 : E (n+1)))
  have hh := restrict_partials isOpen_univ (smooth_closedPartials isOpen_univ hp.1 ds)
    (coords α) (Set.mem_univ (point η t))
  unfold jet
  rw [hh, closedMixed, coords_extend]
  have hz : coords (0 : MI (n+1)) = [] := by simp [coords]
  simp [hz, closedPartials, ds, Function.comp_def, List.foldr_append]

lemma jet_bound {p : Sym (n+1)} {m : ℤ} (hp : IsClosedSymbol m p)
    (k : ℕ) {K : Set (E n)} (hK : IsCompact K) (α : MI n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η t, ∀ y ∈ K,
      ‖partials (coords α) (jet p k η t) y‖ ≤ C * rho (point η t) ^ m := by
  have hs : (fun y => point y 0) '' K ⊆ Xclosed n := by
    rintro _ ⟨y,_,rfl⟩
    simp [Xclosed, point_last]
  obtain ⟨C,hC,hb⟩ := hp.2 _ hs (hK.image (point_base_smooth n).continuous) (extendMI α k) 0
  refine ⟨C,hC,?_⟩
  intro η t y hy
  rw [jet_mixed hp]
  simpa [Real.rpow_intCast] using hb (point y 0) ⟨y,hy,rfl⟩ (point η t)

lemma rho_point_sq (η : E n) (t : ℝ) :
    rho (point η t) ^ 2 = rho η ^ 2 + |t| ^ 2 := by
  rw [rho_sq_sum, rho_sq_sum, Fin.sum_univ_castSucc]
  simp [point_cast, point_last, add_assoc]

lemma rho_cone {η : E n} {t : ℝ} (ht : 2 * rho η ≤ |t|) (m : ℤ) :
    rho (point η t) ^ m ≤ (1 + (2 : ℝ) ^ m) * |t| ^ m := by
  have ht' := lt_of_lt_of_le zero_lt_one (cone_one ht)
  have hr : 0 ≤ rho (point η t) := Real.sqrt_nonneg _
  have hr' : 0 ≤ rho η := Real.sqrt_nonneg _
  have hs := rho_point_sq η t
  have hlo : |t| ≤ rho (point η t) := by nlinarith [sq_nonneg (rho η)]
  have hhi : rho (point η t) ≤ 2 * |t| := by
    nlinarith [mul_nonneg (show 0 ≤ |t| - rho η by linarith) (add_nonneg ht'.le hr')]
  rcases le_total 0 m with hm | hm
  · refine (zpow_le_zpow_left₀ hm hr hhi).trans ?_
    rw [mul_zpow]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · have h := zpow_le_one_of_nonpos₀ (one_le_div ht' |>.mpr hlo) hm
    rw [div_zpow, div_le_iff₀ (by positivity), one_mul] at h
    rw [add_mul, one_mul]
    exact h.trans (le_add_of_nonneg_right (by positivity))

lemma jet_cone_bound {p : Sym (n+1)} {m : ℤ} (hp : IsClosedSymbol m p)
    (k : ℕ) {K : Set (E n)} (hK : IsCompact K) (α : MI n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η t, 2 * rho η ≤ |t| → ∀ y ∈ K,
      ‖partials (coords α) (jet p k η t) y‖ ≤ C * |t| ^ m := by
  obtain ⟨C,hC,hb⟩ := jet_bound hp k hK α
  refine ⟨C * (1 + 2 ^ m), by positivity, ?_⟩
  intro η t ht y hy
  rw [mul_assoc]
  exact (hb η t y hy).trans (mul_le_mul_of_nonneg_left (rho_cone ht m) hC)

lemma full_remainder_bound {p : Sym (n+1)} {m : ℤ} {χ : E (n+1) → ℂ}
    {b : ℕ → Sym (n+1)} (hp : ClosedExpansion m p χ b) (k : ℕ)
    {K : Set (E n)} (hK : IsCompact K) (α : MI n) {L : ℕ} (hL : 0 < L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η t, 2 * rho η ≤ |t| → ∀ y ∈ K,
      ‖partials (coords α) (jet (remainderSym p χ b L) k η t) y‖ ≤ C * |t| ^ (m-L) :=
  jet_cone_bound (hp.2.2.2 L hL) k hK α


lemma point_affine (y : E n) (s : ℝ) :
    point y s = point y 0 + s • point (0 : E n) 1 := by
  ext i
  induction i using Fin.lastCases <;> simp [point_cast, point_last]

lemma point_smooth (y : E n) : ContDiff ℝ ∞ (point y) := by
  rw [show point y = fun s => point y 0 + s • point (0 : E n) 1 from funext (point_affine y)]
  fun_prop

lemma point_deriv (y : E n) (s : ℝ) :
    HasDerivAt (point y) (point (0 : E n) 1) s := by
  rw [show point y = fun t => point y 0 + t • point (0 : E n) 1 from funext (point_affine y)]
  simpa using ((hasDerivAt_id' s).smul_const (point (0 : E n) 1)).const_add (point y 0)

lemma jet_as_deriv {p : Sym (n+1)} {U : Set (E (n+1))} (ho : IsOpen U)
    (hp : ContDiffOn ℝ ∞ p (Xclosed n ×ˢ U)) (k : ℕ)
    (y : E n) {ξ : E (n+1)} (hξ : ξ ∈ U) {s : ℝ} (hs : s ∈ Set.Ici (0 : ℝ)) :
    closedPartials (List.replicate k (point (0 : E n) 1,0)) p (point y s,ξ) =
      iteratedDerivWithin k (fun r => p (point y r,ξ)) (Set.Ici 0) s := by
  induction k generalizing s with
  | zero => rw [iteratedDerivWithin_zero]; rfl
  | succ k ih =>
    let q := closedPartials (List.replicate k (point (0 : E n) 1,0)) p
    let z := (point y s, ξ)
    have hz : z ∈ Xclosed n ×ˢ U := ⟨by simpa [Xclosed,z,point_last] using hs,hξ⟩
    have hq : ContDiffOn ℝ ∞ q (Xclosed n ×ˢ U) := smooth_closedPartials ho hp _
    have h : HasFDerivWithinAt q (fderivWithin ℝ q (Xclosed n ×ˢ Set.univ) z)
        (Xclosed n ×ˢ U) z := by
      have he : Xclosed n ×ˢ U = (Xclosed n ×ˢ Set.univ) ∩ (Prod.snd ⁻¹' U) := by
        ext; simp
      have hh := (hq.differentiableOn (by simp) z hz).hasFDerivWithinAt
      rw [he, fderivWithin_inter ((ho.preimage continuous_snd).mem_nhds hz.2)] at hh
      rw [he]
      exact hh
    have hh := h.comp_hasDerivWithinAt s
      (((point_deriv y s).prodMk (hasDerivAt_const s ξ)).hasDerivWithinAt)
      (show Set.MapsTo (fun t => (point y t,ξ)) (Set.Ici 0) (Xclosed n ×ˢ U)
        from fun r hr => ⟨by simpa [Xclosed,point_last] using hr,hξ⟩)
    rw [iteratedDerivWithin_succ, List.replicate_succ]
    exact ((hh.congr (f₁ := iteratedDerivWithin k (fun r => p (point y r,ξ)) (Set.Ici 0))
      (fun _ hr => (ih hr).symm) (ih hs).symm).derivWithin (uniqueDiffOn_Ici _ s hs)).symm

lemma point_nonzero (η : E n) {t : ℝ} (ht : t ≠ 0) : point η t ≠ 0 := by
  intro h
  apply ht
  rw [← point_last η t, h]
  rfl

lemma jet_remainder {p : Sym (n+1)} {m : ℤ} {χ : E (n+1) → ℂ} {b : ℕ → Sym (n+1)}
    (hp : ClosedExpansion m p χ b) (k : ℕ) {L : ℕ} (hL : 0 < L)
    (η : E n) {t : ℝ} (ht : t ≠ 0) (y : E n) :
    jet (remainderSym p χ b L) k η t y = jet p k η t y -
      ∑ i ∈ Finset.range L, χ (point η t) * jet (b i) k η t y := by
  have ho : IsOpen {ξ : E (n+1) | ξ ≠ 0} := isOpen_ne_fun continuous_id continuous_const
  have hξ : point η t ∈ {ξ | ξ ≠ 0} := point_nonzero η ht
  let z := fun s => (point y s, point η t)
  have hd : ContDiff ℝ ∞ z := (point_smooth y).prodMk contDiff_const
  have hm : Set.MapsTo z (Set.Ici 0) (Xclosed n ×ˢ {ξ | ξ ≠ 0}) :=
    fun s hs => ⟨by simpa [z,Xclosed,point_last] using hs,hξ⟩
  have h0 : (0 : ℝ) ∈ Set.Ici 0 := by simp
  have hf : ContDiffWithinAt ℝ k (p ∘ z) (Set.Ici 0) 0 :=
    ((hp.1.1.comp hd.contDiffOn (fun s hs => ⟨(hm hs).1,Set.mem_univ _⟩)) 0 h0).of_le (by simp)
  let g := fun i s => χ (point η t) * b i (z s)
  have hg (i : ℕ) : ContDiffWithinAt ℝ k (g i) (Set.Ici 0) 0 :=
    contDiffWithinAt_const.mul ((((hp.2.2.1 i).2.comp hd.contDiffOn hm) 0 h0).of_le (by simp))
  unfold jet
  rw [jet_as_deriv isOpen_univ (hp.2.2.2 L hL).1 k y (Set.mem_univ _) h0,
    jet_as_deriv isOpen_univ hp.1.1 k y (Set.mem_univ _) h0]
  have he := iteratedDerivWithin_sub h0 (uniqueDiffOn_Ici _) hf
    (ContDiffWithinAt.sum (s := Finset.range L) (f := g) (fun i _ => hg i))
  refine he.trans ?_
  congr 1
  rw [iteratedDerivWithin_fun_sum h0 (uniqueDiffOn_Ici _) (fun i _ => hg i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [jet_as_deriv ho (hp.2.2.1 i).2 k y hξ h0]
  exact iteratedDerivWithin_const_mul_field _ _

lemma jet_homogeneous {p : Sym (n+1)} {m : ℤ}
    (hh : HomogeneousOn (Xclosed n) (m : ℝ) p)
    (hp : ContDiffOn ℝ ∞ p (Xclosed n ×ˢ {ξ | ξ ≠ 0})) (k : ℕ)
    (η : E n) {t : ℝ} (ht : t ≠ 0) (y : E n) :
    jet p k η t y = (↑|t| : ℂ) ^ m *
      jet p k (|t|⁻¹ • η) (if t < 0 then -1 else 1) y := by
  let σ : ℝ := if t < 0 then -1 else 1
  have hσ : σ ≠ 0 := by unfold σ; split <;> norm_num
  have ha := abs_pos.mpr ht
  let ξ := point (|t|⁻¹ • η) σ
  have hξ : ξ ≠ 0 := point_nonzero _ hσ
  have he : point η t = |t| • ξ := by
    ext i
    induction i using Fin.lastCases with
    | last =>
      simp only [ξ, point_last, PiLp.smul_apply, smul_eq_mul, σ]
      split_ifs with h
      · rw [abs_of_neg h]; ring
      · rw [abs_of_nonneg (le_of_not_gt h), mul_one]
    | cast j =>
      simp only [ξ, point_cast, PiLp.smul_apply]
      rw [smul_inv_smul₀ ha.ne']
  have h : Set.EqOn (fun s => p (point y s, point η t))
      (fun s => (↑|t| : ℂ) ^ m * p (point y s,ξ)) (Set.Ici 0) := by
    intro s hs
    have hy : point y s ∈ Xclosed n := by simpa [Xclosed,point_last] using hs
    dsimp only
    rw [he, hh _ hy _ hξ _ ha, Real.rpow_intCast, Complex.real_smul,
      Complex.ofReal_zpow]
  have ho : IsOpen {ξ : E (n+1) | ξ ≠ 0} := isOpen_ne_fun continuous_id continuous_const
  have h0 : (0 : ℝ) ∈ Set.Ici 0 := by simp
  unfold jet
  rw [jet_as_deriv ho hp k y (point_nonzero η ht) h0, jet_as_deriv ho hp k y hξ h0]
  exact (iteratedDerivWithin_congr (n := k) h h0).trans (iteratedDerivWithin_const_mul_field _ _)


/-- Polynomial losses in η are harmless on multiplication by a rapidly decreasing input. -/
def Growth (K : Set (E n)) (m : ℤ) (f : E n → ℝ → E n → ℂ) : Prop :=
  ∃ (A : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ η t, 2 * rho η ≤ |t| → ∀ y ∈ K,
    ‖f η t y‖ ≤ C * rho η ^ A * |t| ^ m

variable {K : Set (E n)} {m : ℤ} {f g : E n → ℝ → E n → ℂ}

lemma Growth.congr (hf : Growth K m f)
    (he : ∀ η t, 2 * rho η ≤ |t| → ∀ y, g η t y = f η t y) : Growth K m g := by
  obtain ⟨a,C,hC,h⟩ := hf
  exact ⟨a,C,hC,fun η t ht y hy => by rw [he η t ht]; exact h η t ht y hy⟩

lemma Growth.add (hf : Growth K m f) (hg : Growth K m g) :
    Growth K m (fun η t y => f η t y + g η t y) := by
  obtain ⟨a,C,hC,h⟩ := hf
  obtain ⟨b,D,hD,h'⟩ := hg
  refine ⟨max a b,C+D,add_nonneg hC hD,?_⟩
  intro η t ht y hy
  have ht' := lt_of_lt_of_le zero_lt_one (cone_one ht)
  have hr : 1 ≤ rho η := Real.one_le_sqrt.mpr (by simp)
  have hp : 0 ≤ |t| ^ m := by positivity
  rw [add_mul, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ((h η t ht y hy).trans ?_)
    ((h' η t ht y hy).trans ?_))
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (le_max_left _ _)) hC) hp
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (le_max_right _ _)) hD) hp

lemma Growth.sum {F : ℕ → E n → ℝ → E n → ℂ} (s : Finset ℕ)
    (h : ∀ j ∈ s, Growth K m (F j)) :
    Growth K m (fun η t y => ∑ j ∈ s, F j η t y) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,0,le_rfl,by simp⟩
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma partials_sub {f g : E n → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (ds : List (E n)) :
    partials ds (fun y => f y - g y) = fun y => partials ds f y - partials ds g y := by
  induction ds with
  | nil => rfl
  | cons v ds ih =>
    funext y
    change fderiv ℝ (partials ds _) y v = fderiv ℝ (partials ds f) y v - fderiv ℝ (partials ds g) y v
    rw [ih, fderiv_fun_sub ((smooth_partials hf ds).differentiable (by simp) y)
      ((smooth_partials hg ds).differentiable (by simp) y)]
    rfl

lemma smooth_jet_off_zero {p : Sym (n+1)}
    (hp : ContDiffOn ℝ ∞ p (Xclosed n ×ˢ {ξ | ξ ≠ 0}))
    (k : ℕ) (η : E n) {t : ℝ} (ht : t ≠ 0) : ContDiff ℝ ∞ (jet p k η t) :=
  (smooth_closedPartials (isOpen_ne_fun continuous_id continuous_const) hp
    (List.replicate k (point (0 : E n) 1, 0))).comp_contDiff
      ((point_base_smooth n).prodMk (contDiff_const (c := point η t)))
      (fun y => ⟨by simp [Xclosed, point_last],point_nonzero _ ht⟩)

def rowError (m : ℤ) (q : Sym (n+1)) (χ : E (n+1) → ℂ) (k : ℕ)
    (a : ℕ → E n → E n → ℂ) (L : ℕ) (η : E n) (t : ℝ) (y : E n) :=
  χ (point η t) * jet q k η t y -
    ∑ r ∈ Finset.range L, a r η y * (I * t) ^ (m - r)

def diagonals (a : ℕ → ℕ → E n → E n → ℂ) (l : ℕ) (η y : E n) :=
  ∑ j ∈ Finset.range (l+1), a j (l-j) η y

lemma row_identity {p : Sym (n+1)} {χ : E (n+1) → ℂ} {b : ℕ → Sym (n+1)}
    (hp : ClosedExpansion m p χ b) (k : ℕ) (a : ℕ → ℕ → E n → E n → ℂ)
    {L : ℕ} (hL : 0 < L) (η : E n) {t : ℝ} (ht : t ≠ 0) :
    symbolError m p k (diagonals a) L η t = fun y =>
      jet (remainderSym p χ b L) k η t y +
        ∑ j ∈ Finset.range L, rowError (m-j) (b j) χ k (a j) (L-j) η t y := by
  funext y
  unfold symbolError rowError
  rw [jet_remainder hp k hL η ht, Finset.sum_sub_distrib, sub_add_sub_cancel]
  congr 1
  refine Eq.trans ?_ (triangle (fun j r => a j r η y * (I * t) ^ (m-j-r)) L)
  apply Finset.sum_congr rfl
  intro l _
  rw [diagonals, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  rw [show m - (j : ℤ) - ((l-j : ℕ) : ℤ) = m-l by omega]

def RowExpansion (m : ℤ) (q : Sym (n+1)) (χ : E (n+1) → ℂ) (k : ℕ)
    (a : ℕ → E n → E n → ℂ) : Prop :=
  (∀ i η, ContDiff ℝ ∞ (a i η)) ∧
    ∀ K : Set (E n), IsCompact K → ∀ α : MI n,
    (∀ i, Growth K 0 (fun η _ => partials (coords α) (a i η))) ∧
    ∀ L : ℕ, 0 < L → Growth K (m-L)
      (fun η t => partials (coords α) (rowError m q χ k a L η t))

lemma assemble_rows {p : Sym (n+1)} {χ : E (n+1) → ℂ} {b : ℕ → Sym (n+1)}
    (hp : ClosedExpansion m p χ b) (k : ℕ) (a : ℕ → ℕ → E n → E n → ℂ)
    (ha : ∀ j : ℕ, RowExpansion (m-j) (b j) χ k (a j)) :
    JetExpansion m p k (diagonals a) := by
  have hsm (i : ℕ) (η : E n) : ContDiff ℝ ∞ (diagonals a i η) :=
    ContDiff.sum fun j _ => (ha j).1 (i-j) η
  refine ⟨hsm, fun L η t _ => (smooth_jet hp.1 k η t).sub
    (ContDiff.sum fun i _ => (hsm i η).mul contDiff_const), ?_⟩
  intro K hK α
  constructor
  · intro i
    have h := Growth.sum (K := K) (m := 0)
      (F := fun j η _ => partials (coords α) (a j (i-j) η)) (Finset.range (i+1))
      (fun j _ => ((ha j).2 K hK α).1 (i-j))
    obtain ⟨A,C,hC,hb⟩ := h
    refine ⟨A,C,hC,?_⟩
    intro η y hy
    unfold diagonals
    rw [partials_sum _ (fun j => a j (i-j) η) (fun j => (ha j).1 _ _)]
    simpa using hb η (2 * rho η) (le_abs_self _) y hy
  intro L
  by_cases hL : L = 0
  · subst L
    obtain ⟨C,hC,hb⟩ := jet_cone_bound hp.1 k hK α
    refine ⟨0,C,hC,?_⟩
    intro η t ht y hy
    have hz : symbolError m p k (diagonals a) 0 η t = jet p k η t := by
      funext z; simp [symbolError]
    simpa [hz] using hb η t ht y hy
  have hpos := Nat.pos_of_ne_zero hL
  have hg : Growth K (m-L) (fun η t =>
      partials (coords α) (jet (remainderSym p χ b L) k η t)) := by
    obtain ⟨C,hC,hb⟩ := full_remainder_bound hp k hK α hpos
    exact ⟨0,C,hC,by simpa using hb⟩
  let F := fun (j : ℕ) η t => rowError (m-j) (b j) χ k (a j) (L-j) η t
  have hh : ∀ j ∈ Finset.range L, Growth K (m-L)
      (fun η t => partials (coords α) (F j η t)) := by
    intro j hj
    have hlt := Finset.mem_range.mp hj
    have h := ((ha j).2 K hK α).2 (L-j) (by omega)
    rw [show m - (j : ℤ) - ((L-j : ℕ) : ℤ) = m-L by omega] at h
    exact h
  refine (hg.add (Growth.sum (F := fun j η t => partials (coords α) (F j η t))
    (Finset.range L) hh)).congr ?_
  intro η t ht y
  have ht' := abs_pos.mp (lt_of_lt_of_le zero_lt_one (cone_one ht))
  have hs (j) : ContDiff ℝ ∞ (F j η t) :=
    (contDiff_const.mul (smooth_jet_off_zero (hp.2.2.1 j).2 k η ht')).sub
      (ContDiff.sum fun r _ => ((ha j).1 r η).mul contDiff_const)
  rw [row_identity hp k a hpos η ht',
    partials_add (smooth_jet (hp.2.2.2 L hpos) k η t)
      (ContDiff.sum fun j (_ : j ∈ Finset.range L) => hs j),
    partials_sum _ (fun j => F j η t) hs]

/-- Reduction to Taylor expansion on the two unit normal charts. -/
lemma productExpansion_of_rows
    (h : ∀ {n : ℕ} (m : ℤ) (p : Sym (n+1)) (χ : E (n+1) → ℂ)
      (b : ℕ → Sym (n+1)), ClosedExpansion m p χ b → Parity m b →
        ∀ k j : ℕ, ∃ a, RowExpansion (m-j) (b j) χ k a) : Expected.productExpansion := by
  apply productExpansion_of_symbol
  intro n m p hp k
  obtain ⟨χ,b,hp,hb⟩ := hp
  choose a ha using h m p χ b hp hb k
  exact ⟨diagonals a,assemble_rows hp k a ha⟩


abbrev chart (n : ℕ) := Xclosed n ×ˢ {ξ : E (n+1) | ξ ≠ 0}
abbrev Word (n : ℕ) := List (E (n+1) × E (n+1))

lemma freq_open (n : ℕ) : IsOpen {ξ : E (n+1) | ξ ≠ 0} :=
  isOpen_ne_fun continuous_id continuous_const

lemma chart_unique (n : ℕ) : UniqueDiffOn ℝ (chart n) :=
  (closed_unique n).prod (freq_open n).uniqueDiffOn

lemma chart_dense {z : E (n+1) × E (n+1)} (hz : z ∈ chart n) :
    z ∈ closure (interior (chart n)) := by
  have hc : Convex ℝ (Xclosed n) := by
    intro x hx y hy a b ha hb _
    exact add_nonneg (mul_nonneg ha (show 0 ≤ x (Fin.last n) from hx))
      (mul_nonneg hb (show 0 ≤ y (Fin.last n) from hy))
  have ho : IsOpen (X n) := isOpen_lt continuous_const (by fun_prop)
  have hs : X n ⊆ Xclosed n := fun x hx => (show 0 < x (Fin.last n) from hx).le
  have hne : (interior (Xclosed n)).Nonempty := ⟨point 0 1, interior_maximal hs ho
    (by simp [X,point_last])⟩
  rw [chart, interior_prod_eq, (freq_open n).interior_eq, closure_prod_eq,
    hc.closure_interior_eq_closure_of_nonempty_interior hne]
  exact ⟨subset_closure hz.1,subset_closure hz.2⟩

lemma cp_cons (p : Sym (n+1)) (ds : Word n) (v : E (n+1) × E (n+1))
    {z : E (n+1) × E (n+1)} (hz : z ∈ chart n) :
    closedPartials (v :: ds) p z = fderivWithin ℝ (closedPartials ds p) (chart n) z v := by
  have he : chart n = (Xclosed n ×ˢ Set.univ) ∩ (Prod.snd ⁻¹' {ξ | ξ ≠ 0}) := by
    ext; simp [chart]
  rw [he, fderivWithin_inter (((freq_open n).preimage continuous_snd).mem_nhds hz.2)]
  rfl

lemma cp_prepend {p : Sym (n+1)} {ds es : Word n}
    (he : Set.EqOn (closedPartials ds p) (closedPartials es p) (chart n))
    (v : E (n+1) × E (n+1)) :
    Set.EqOn (closedPartials (v :: ds) p) (closedPartials (v :: es) p) (chart n) := by
  intro z hz
  rw [cp_cons _ _ _ hz, cp_cons _ es _ hz,
    he.eventuallyEq_nhdsWithin.fderivWithin_eq (he hz)]

lemma cp_swap_aux {p : Sym (n+1)} (hp : ContDiffOn ℝ ∞ p (chart n))
    (ds : Word n) (v w : E (n+1) × E (n+1)) {z : E (n+1) × E (n+1)}
    (hz : z ∈ chart n) :
    closedPartials (v :: w :: ds) p z =
    fderivWithin ℝ (fderivWithin ℝ (closedPartials ds p) (chart n)) (chart n) z v w := by
  have he : Set.EqOn (closedPartials (w::ds) p)
      (fun x => fderivWithin ℝ (closedPartials ds p) (chart n) x w) (chart n) :=
    fun _ hx => cp_cons _ _ _ hx
  have hd := ((smooth_closedPartials (freq_open n) hp ds).fderivWithin
    (chart_unique n) (m := ∞) (by simp)).differentiableOn (by simp) z hz
  rw [cp_cons _ _ _ hz, he.eventuallyEq_nhdsWithin.fderivWithin_eq (he hz),
    fderivWithin_clm_apply (chart_unique n z hz) hd (differentiableWithinAt_const _)]
  simp

lemma cp_perm {p : Sym (n+1)} (hp : ContDiffOn ℝ ∞ p (chart n))
    {ds es : Word n} (h : ds.Perm es) :
    Set.EqOn (closedPartials ds p) (closedPartials es p) (chart n) := by
  induction h with
  | nil => exact Set.eqOn_refl _ _
  | cons v _ ih => exact cp_prepend ih v
  | trans _ _ ih ih' => exact ih.trans ih'
  | swap v w ds =>
    intro z hz
    rw [cp_swap_aux hp ds w v hz, cp_swap_aux hp ds v w hz]
    exact ((smooth_closedPartials (freq_open n) hp ds z hz).isSymmSndFDerivWithinAt
      (by simp [minSmoothness]) (chart_unique n) (chart_dense hz) hz) w v


def tang (v : E n) : E (n+1) × E (n+1) := (0, point v 0)
def axis (i : Fin n) : E (n+1) × E (n+1) := tang (EuclideanSpace.single i 1)
def normalWord (n k : ℕ) : Word n := List.replicate k (point (0 : E n) 1,0)
def pole (y : E n) (t : ℝ) := (point y 0,point (0 : E n) t)

lemma pole_mem (y : E n) {t : ℝ} (ht : t ≠ 0) : pole y t ∈ chart n :=
  ⟨by simp [pole,Xclosed,point_last],point_nonzero _ ht⟩

lemma axis_order (w : List (Fin n)) :
    (w.map axis).Perm ((coords (fun i => w.count i)).map tang) := by
  let l := (List.finRange n).flatMap fun i => List.replicate (w.count i) i
  have h : w.Perm l := by
    apply List.perm_iff_count.mpr
    intro i
    simp [l, List.count_flatMap, ← List.sum_toFinset _ (List.nodup_finRange _),
      List.count_replicate, Function.comp_def]
  simpa [coords, l, axis, List.map_flatMap, Function.comp_def] using h.map axis

lemma axis_parity {b : ℕ → Sym (n+1)} (hb : Parity m b) (j k : ℕ)
    (hp : ContDiffOn ℝ ∞ (b j) (chart n))
    (w : List (Fin n)) (y : E n) :
    closedPartials (normalWord n k ++ w.map axis) (b j) (pole y (-1)) =
      (-1 : ℂ) ^ (m-j-w.length) *
        closedPartials (normalWord n k ++ w.map axis) (b j) (pole y 1) := by
  have hs : ∑ i, w.count i = w.length := by
    rw [← List.sum_toFinset_count_eq_length w]
    exact (Finset.sum_subset (Finset.subset_univ _) (by simp [List.count_eq_zero])).symm
  have hh := hb y (fun i => w.count i) k j
  rw [hs] at hh
  have he := cp_perm hp ((axis_order w).append_left (normalWord n k))
  rw [he (pole_mem y (by norm_num : (-1 : ℝ) ≠ 0)), he (pole_mem y one_ne_zero)]
  exact hh

lemma tang_sum (v : E n) : tang v = ∑ i, v i • axis i := by
  have h : v = ∑ i, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  have hh := congrArg ((ContinuousLinearMap.inr ℝ (E (n+1)) (E (n+1))).comp
    (baseInclusion n)) h
  rw [map_sum] at hh
  simp only [map_smul] at hh
  exact hh

lemma cp_linear {p : Sym (n+1)} (v : E n) (ds : Word n) (z : E (n+1) × E (n+1)) :
    closedPartials (tang v :: ds) p z = ∑ i, (v i : ℂ) * closedPartials (axis i :: ds) p z := by
  simp only [closedPartials, List.foldr_cons, tang_sum, map_sum, map_smul, Complex.real_smul]

lemma direction_parity {b : ℕ → Sym (n+1)} (hb : Parity m b) (j k : ℕ)
    (hp : ContDiffOn ℝ ∞ (b j) (chart n)) (v y : E n) (r : ℕ) (w : List (Fin n)) :
    let ds := List.replicate r (tang v) ++ (normalWord n k ++ w.map axis)
    closedPartials ds (b j) (pole y (-1)) =
      (-1 : ℂ) ^ (m-j-((r+w.length : ℕ) : ℤ)) * closedPartials ds (b j) (pole y 1) := by
  induction r generalizing w with
  | zero => simpa using axis_parity hb j k hp w y
  | succ r ih =>
    simp only [List.replicate_succ, List.cons_append, cp_linear, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    let u := List.replicate r (tang v)
    let d := normalWord n k
    have hperm : (axis i :: (u ++ (d ++ w.map axis))).Perm
        (u ++ (d ++ (i::w).map axis)) := by
      simp only [List.map_cons, ← List.append_assoc]
      exact List.perm_middle.symm
    have he := cp_perm hp hperm
    have hi := ih (i::w)
    simp only [List.length_cons] at hi
    rw [he (pole_mem y (by norm_num : (-1 : ℝ) ≠ 0)), he (pole_mem y one_ne_zero), hi,
      show r+1+w.length = r+(w.length+1) by omega, mul_left_comm]

def linePoint (y v : E n) (σ s : ℝ) := (point y 0, point (s • v) σ)

lemma line_mem (y v : E n) {σ : ℝ} (hσ : σ ≠ 0) (s : ℝ) :
    linePoint y v σ s ∈ chart n :=
  ⟨by simp [linePoint,Xclosed,point_last],point_nonzero _ hσ⟩

lemma line_affine (y v : E n) (σ s : ℝ) :
    linePoint y v σ s = pole y σ + s • tang v := by
  apply Prod.ext
  · simp [linePoint,pole,tang]
  · ext i
    induction i using Fin.lastCases <;> simp [linePoint,pole,tang,point_last,point_cast]

lemma line_smooth {p : Sym (n+1)} (hp : ContDiffOn ℝ ∞ p (chart n))
    (ds : Word n) (y v : E n) {σ : ℝ} (hσ : σ ≠ 0) :
    ContDiff ℝ ∞ (fun s => closedPartials ds p (linePoint y v σ s)) := by
  refine (smooth_closedPartials (freq_open n) hp ds).comp_contDiff
    (f := linePoint y v σ) ?_ (line_mem y v hσ)
  rw [show linePoint y v σ = fun s => pole y σ + s • tang v from funext (line_affine _ _ _)]
  fun_prop

lemma line_deriv {p : Sym (n+1)} (hp : ContDiffOn ℝ ∞ p (chart n))
    (ds : Word n) (y v : E n) {σ : ℝ} (hσ : σ ≠ 0) (r : ℕ) (s : ℝ) :
    iteratedDeriv r (fun t => closedPartials ds p (linePoint y v σ t)) s =
      closedPartials (List.replicate r (tang v) ++ ds) p (linePoint y v σ s) := by
  induction r generalizing s with
  | zero => simp
  | succ r ih =>
    rw [iteratedDeriv_succ, funext ih, List.replicate_succ, List.cons_append, cp_cons _ _ _
      (line_mem y v hσ s)]
    have hd : HasDerivAt (linePoint y v σ) (tang v) s := by
      rw [show linePoint y v σ = fun s => pole y σ + s • tang v from funext (line_affine _ _ _)]
      simpa using ((hasDerivAt_id' s).smul_const (tang v)).const_add (pole y σ)
    have h := ((smooth_closedPartials (freq_open n) hp
      (List.replicate r (tang v) ++ ds)).differentiableOn (by simp) _
        (line_mem y v hσ s)).hasFDerivWithinAt.comp_hasDerivWithinAt s
          hd.hasDerivWithinAt (show Set.MapsTo (linePoint y v σ) Set.univ (chart n)
            from fun t _ => line_mem y v hσ t)
    rw [hasDerivWithinAt_univ] at h
    exact h.deriv

lemma cp_uniform {p : Sym (n+1)} (hp : ContDiffOn ℝ ∞ p (chart n))
    {S : Set (E (n+1) × E (n+1))} (hS : IsCompact S) (hs : S ⊆ chart n)
    (r : ℕ) (ds : Word n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : E n, ‖v‖ ≤ 1 → ∀ z ∈ S,
      ‖closedPartials (List.replicate r (tang v) ++ ds) p z‖ ≤ C := by
  induction r generalizing ds with
  | zero =>
    obtain ⟨C,h⟩ := hS.exists_bound_of_continuousOn
      ((smooth_closedPartials (freq_open n) hp ds).continuousOn.mono hs)
    exact ⟨max C 0,le_max_right _ _,fun _ _ z hz => (h z hz).trans (le_max_left _ _)⟩
  | succ r ih =>
    choose C hC hc using fun i => ih (axis i :: ds)
    refine ⟨∑ i, C i, Finset.sum_nonneg (fun i _ => hC i), ?_⟩
    intro v hv z hz
    rw [List.replicate_succ, List.cons_append, cp_linear]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro i _
    have hperm : (axis i :: (List.replicate r (tang v) ++ ds)).Perm
        (List.replicate r (tang v) ++ axis i :: ds) := List.perm_middle.symm
    rw [cp_perm hp hperm (hs hz), norm_mul, norm_real]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((PiLp.norm_apply_le v i).trans hv)).trans
      (hc i v hv z hz)

lemma line_uniform {p : Sym (n+1)} (hp : ContDiffOn ℝ ∞ p (chart n))
    (hK : IsCompact K) (r : ℕ) (ds : Word n) {σ : ℝ} (hσ : σ ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, ∀ v : E n, ‖v‖ ≤ 1 → ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖closedPartials (List.replicate r (tang v) ++ ds) p (linePoint y v σ s)‖ ≤ C := by
  let B := Metric.closedBall (0 : E n) 1
  let g := fun x : E n × E n × ℝ => linePoint x.1 x.2.1 σ x.2.2
  have hpt (t : ℝ) : Continuous (fun v : E n => point v t) := by
    have h : (fun v : E n => point v t) = fun v => point v 0 + t • point (0 : E n) 1 :=
      funext fun v => point_affine v t
    rw [h]
    exact (point_base_smooth _).continuous.add continuous_const
  have hg : Continuous g := ((hpt 0).comp continuous_fst).prodMk
    ((hpt σ).comp (continuous_snd.snd.smul continuous_snd.fst))
  have hc : IsCompact (K ×ˢ B ×ˢ Set.Icc (0 : ℝ) 1) :=
    hK.prod ((isCompact_closedBall _ _).prod isCompact_Icc)
  have hs : g '' (K ×ˢ B ×ˢ Set.Icc (0 : ℝ) 1) ⊆ chart n := by
    rintro ⟨_,_⟩ ⟨x,_,hx⟩
    rw [← hx]
    exact line_mem _ _ hσ _
  obtain ⟨C,hC,h⟩ := cp_uniform hp (hc.image hg) hs r ds
  refine ⟨C,hC,?_⟩
  intro y hy v hv s hss
  exact h v hv _ ⟨(y,v,s),⟨hy,by simpa [B] using hv,hss⟩,rfl⟩

def basisTerm (p : Sym (n+1)) (k r : ℕ) (v : E n) (σ : ℝ) (y : E n) :=
  closedPartials (List.replicate r (tang v) ++ normalWord n k) p (pole y σ) *
    (r.factorial : ℂ)⁻¹

def yWord (ds : List (E n)) : Word n :=
  ds.map fun v => (point v 0,0)

lemma cp_append (ds es : Word n) (p : Sym (n+1)) :
    closedPartials (ds ++ es) p = closedPartials ds (closedPartials es p) := by
  simp [closedPartials,List.foldr_append]

lemma basis_smooth {p : Sym (n+1)} (hp : ContDiffOn ℝ ∞ p (chart n))
    (k r : ℕ) (v : E n) {σ : ℝ} (hσ : σ ≠ 0) :
    ContDiff ℝ ∞ (basisTerm p k r v σ) :=
  ((smooth_closedPartials (freq_open n) hp
    (List.replicate r (tang v) ++ normalWord n k)).comp_contDiff
    ((point_base_smooth n).prodMk (contDiff_const (c := point (0 : E n) σ)))
    (fun y => pole_mem y hσ)).mul contDiff_const

lemma basis_partials {p : Sym (n+1)} (hp : ContDiffOn ℝ ∞ p (chart n))
    (k r : ℕ) (v : E n) {σ : ℝ} (hσ : σ ≠ 0) (ds : List (E n)) (y : E n) :
    partials ds (basisTerm p k r v σ) y =
      closedPartials (List.replicate r (tang v) ++ (yWord ds ++ normalWord n k)) p
        (pole y σ) * (r.factorial : ℂ)⁻¹ := by
  let s := List.replicate r (tang v) ++ normalWord n k
  have hs := smooth_closedPartials (freq_open n) hp s
  have hc := hs.comp_contDiff ((point_base_smooth n).prodMk
    (contDiff_const (c := point (0 : E n) σ))) (fun y => pole_mem y hσ)
  have he := restrict_partials (freq_open n) hs ds (point_nonzero (0 : E n) hσ)
  change partials ds (fun y => closedPartials s p (point y 0, point (0 : E n) σ) *
    (r.factorial : ℂ)⁻¹) y = _
  unfold Function.comp at hc
  rw [partials_mul_const hc, he]
  change closedPartials (yWord ds) (closedPartials s p) (pole y σ) * _ = _
  rw [← cp_append]
  exact congrArg (· * (r.factorial : ℂ)⁻¹)
    (cp_perm hp (List.perm_append_comm_assoc _ _ _) (pole_mem y hσ))

lemma jet_partials_line {p : Sym (n+1)} (hp : ContDiffOn ℝ ∞ p (chart n))
    (k : ℕ) (v : E n) {σ : ℝ} (hσ : σ ≠ 0) (ds : List (E n)) (y : E n) (s : ℝ) :
    partials ds (jet p k (s • v) σ) y =
      closedPartials (yWord ds ++ normalWord n k) p (linePoint y v σ s) := by
  rw [cp_append]
  exact congrFun (restrict_partials (freq_open n) (smooth_closedPartials (freq_open n)
    hp (normalWord n k)) ds (point_nonzero (s • v) hσ)) y

lemma line_taylor {p : Sym (n+1)} (hp : ContDiffOn ℝ ∞ p (chart n))
    (hK : IsCompact K) (k : ℕ) (ds : List (E n)) {σ : ℝ} (hσ : σ ≠ 0)
    {L : ℕ} (hL : 0 < L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, ∀ v : E n, ‖v‖ ≤ 1 → ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖partials ds (jet p k (s • v) σ) y -
        ∑ r ∈ Finset.range L, partials ds (basisTerm p k r v σ) y * (s : ℂ) ^ r‖ ≤
        C * s ^ L := by
  cases L with
  | zero => omega
  | succ l =>
    let w := yWord ds ++ normalWord n k
    obtain ⟨C,hC,h⟩ := line_uniform hp hK (l+1) w hσ
    refine ⟨C / l.factorial, by positivity, ?_⟩
    intro y hy v hv s hs
    let f := fun t => closedPartials w p (linePoint y v σ t)
    have hf : ContDiff ℝ ∞ f := line_smooth hp w y v hσ
    have he (r : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
        iteratedDerivWithin r f (Set.Icc 0 1) t =
        closedPartials (List.replicate r (tang v) ++ w) p (linePoint y v σ t) :=
      (iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
        (hf.contDiffAt.of_le (by simp)) ht).trans (line_deriv hp w y v hσ r t)
    have ht := taylor_mean_remainder_bound (n := l) (C := C) zero_le_one
      (hf.contDiffOn.of_le (by simp)) hs (by
        intro t ht
        rw [he _ t ht]
        exact h y hy v hv t ht)
    rw [taylor_within_apply, sub_zero, ← div_mul_eq_mul_div] at ht
    rw [jet_partials_line hp k v hσ]
    refine le_trans (le_of_eq ?_) ht
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    rw [basis_partials hp k i v hσ, he i 0 (by simp), line_affine, zero_smul,
      add_zero, Complex.real_smul]
    push_cast
    unfold w
    ring

def unitDir (η : E n) := (rho η)⁻¹ • η
def side (t : ℝ) : ℝ := if t < 0 then -1 else 1

lemma side_ne (t : ℝ) : side t ≠ 0 := by unfold side; split <;> norm_num

lemma rho_pos (η : E n) : 0 < rho η := by unfold rho; positivity

lemma norm_unitDir (η : E n) : ‖unitDir η‖ ≤ 1 := by
  have h := rho_pos η
  rw [unitDir,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),inv_mul_le_iff₀ h,mul_one]
  unfold rho
  exact Real.le_sqrt_of_sq_le (by linarith)

lemma scale_unitDir (η : E n) (t : ℝ) :
    (rho η / |t|) • unitDir η = |t|⁻¹ • η := by
  rw [unitDir, smul_smul, div_eq_mul_inv, mul_comm (rho η), mul_assoc,
    mul_inv_cancel₀ (rho_pos η).ne', mul_one]

def laurent (m : ℤ) (p : Sym (n+1)) (k r : ℕ) (η y : E n) :=
  basisTerm p k r (unitDir η) 1 y * ((rho η : ℂ) ^ r / I ^ (m-r))

lemma laurent_smooth {p : Sym (n+1)} (hp : ContDiffOn ℝ ∞ p (chart n))
    (d : ℤ) (k r : ℕ) (η : E n) : ContDiff ℝ ∞ (laurent d p k r η) :=
  (basis_smooth hp k r _ one_ne_zero).mul contDiff_const

lemma laurent_growth {p : Sym (n+1)} (hp : ContDiffOn ℝ ∞ p (chart n))
    (hK : IsCompact K) (d : ℤ) (k r : ℕ) (ds : List (E n)) :
    Growth K 0 (fun η _ => partials ds (laurent d p k r η)) := by
  obtain ⟨C,hC,h⟩ := line_uniform hp hK r (yWord ds ++ normalWord n k) one_ne_zero
  refine ⟨r,C * ‖(r.factorial : ℂ)⁻¹‖,by positivity,?_⟩
  intro η t _ y hy
  have hh := h y hy (unitDir η) (norm_unitDir η) 0 (by simp)
  rw [line_affine, zero_smul, add_zero] at hh
  change ‖partials ds (fun y => basisTerm p k r (unitDir η) 1 y *
    ((rho η : ℂ) ^ r / I ^ (d-r))) y‖ ≤ _
  rw [partials_mul_const (basis_smooth hp k r _ one_ne_zero)]
  dsimp only
  rw [basis_partials hp k r _ one_ne_zero, norm_mul, norm_mul, norm_div, norm_pow,
    norm_real, Real.norm_eq_abs, abs_of_pos (rho_pos η), norm_zpow, norm_I, one_zpow, div_one,
    zpow_zero, mul_one]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (norm_nonneg _))
    (pow_nonneg (rho_pos η).le _)

lemma basis_parity {b : ℕ → Sym (n+1)} (hb : Parity m b) (j k r : ℕ)
    (hp : ContDiffOn ℝ ∞ (b j) (chart n)) (v y : E n) :
    basisTerm (b j) k r v (-1) y =
      (-1 : ℂ) ^ (m-j-r) * basisTerm (b j) k r v 1 y := by
  have h := direction_parity hb j k hp v y r []
  simp only [List.map_nil, List.append_nil, List.length_nil, Nat.add_zero] at h
  unfold basisTerm
  rw [h, mul_assoc]

lemma sign_factor (d : ℤ) (t : ℝ) :
    (side t : ℂ) ^ d * (↑|t| : ℂ) ^ d = (t : ℂ) ^ d := by
  rw [← mul_zpow, ← ofReal_mul]
  have h : side t * |t| = t := by
    unfold side
    split_ifs with ht
    · rw [abs_of_neg ht]; ring
    · rw [abs_of_nonneg (le_of_not_gt ht), one_mul]
  rw [h]

lemma laurent_match {b : ℕ → Sym (n+1)} (hb : Parity m b) (j k r : ℕ)
    (hp : ContDiffOn ℝ ∞ (b j) (chart n)) (η y : E n) {t : ℝ} (ht : t ≠ 0) :
    laurent (m-j) (b j) k r η y * (I * t) ^ (m-j-r) =
      (basisTerm (b j) k r (unitDir η) (side t) y * ((rho η / |t| : ℝ) : ℂ) ^ r) *
        (↑|t| : ℂ) ^ (m-j) := by
  have hs : basisTerm (b j) k r (unitDir η) (side t) y =
      (side t : ℂ) ^ (m-j-r) * basisTerm (b j) k r (unitDir η) 1 y := by
    unfold side
    split_ifs
    · push_cast
      exact basis_parity hb j k r hp _ _
    · simp
  have hn := zpow_ne_zero (m-j-r) I_ne_zero
  have ha : (↑|t| : ℂ) ≠ 0 := ofReal_ne_zero.mpr (abs_ne_zero.mpr ht)
  rw [hs, laurent, mul_zpow, ← mul_assoc, mul_assoc _ _ (I ^ _), div_mul_cancel₀ _ hn,
    ← sign_factor (m-j-r) t, zpow_sub₀ ha, zpow_natCast, ofReal_div, div_pow]
  ring

def taylorError (p : Sym (n+1)) (k L : ℕ) (v : E n) (σ s : ℝ) (y : E n) :=
  jet p k (s • v) σ y -
    ∑ r ∈ Finset.range L, basisTerm p k r v σ y * (s : ℂ) ^ r

lemma taylorError_smooth {p : Sym (n+1)} (hp : ContDiffOn ℝ ∞ p (chart n))
    (k L : ℕ) (v : E n) {σ : ℝ} (hσ : σ ≠ 0) (s : ℝ) :
    ContDiff ℝ ∞ (taylorError p k L v σ s) :=
  (smooth_jet_off_zero hp k _ hσ).sub
    (ContDiff.sum fun i _ => (basis_smooth hp k i v hσ).mul contDiff_const)

lemma taylorError_bound {p : Sym (n+1)} (hp : ContDiffOn ℝ ∞ p (chart n))
    (hK : IsCompact K) (k : ℕ) (ds : List (E n)) {σ : ℝ} (hσ : σ ≠ 0)
    {L : ℕ} (hL : 0 < L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, ∀ v : E n, ‖v‖ ≤ 1 → ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖partials ds (taylorError p k L v σ s) y‖ ≤ C * s ^ L := by
  obtain ⟨C,hC,h⟩ := line_taylor hp hK k ds hσ hL
  refine ⟨C,hC,?_⟩
  intro y hy v hv s hs
  let F := fun (r : ℕ) y => basisTerm p k r v σ y * (s : ℂ) ^ r
  have hc (r) : ContDiff ℝ ∞ (F r) := (basis_smooth hp k r v hσ).mul contDiff_const
  unfold taylorError
  rw [partials_sub (smooth_jet_off_zero hp k _ hσ)
    (ContDiff.sum fun r (_ : r ∈ Finset.range L) => hc r)]
  rw [partials_sum _ F hc]
  have he (r : ℕ) : partials ds (F r) = fun z =>
      partials ds (basisTerm p k r v σ) z * (s : ℂ) ^ r :=
    partials_mul_const (basis_smooth hp k r v hσ) ds _
  simp only [he]
  exact h y hy v hv s hs

lemma raw_identity {b : ℕ → Sym (n+1)} (hb : Parity m b) (j k L : ℕ)
    (hp : ContDiffOn ℝ ∞ (b j) (chart n))
    (hh : HomogeneousOn (Xclosed n) ((m-(j : ℤ) : ℤ) : ℝ) (b j))
    (η : E n) {t : ℝ} (ht : t ≠ 0) :
    rowError (m-j) (b j) (fun _ => 1) k (laurent (m-j) (b j) k) L η t =
      fun y => taylorError (b j) k L (unitDir η) (side t) (rho η / |t|) y *
        (↑|t| : ℂ) ^ (m-j) := by
  funext y
  rw [rowError, one_mul, jet_homogeneous hh hp k η ht y,
    taylorError, sub_mul, Finset.sum_mul, scale_unitDir, mul_comm ((↑|t| : ℂ) ^ (m-j))]
  congr 1
  exact Finset.sum_congr rfl fun r _ => laurent_match hb j k r hp η y ht

lemma cone_interval {η : E n} {t : ℝ} (ht : 2 * rho η ≤ |t|) :
    rho η / |t| ∈ Set.Icc (0 : ℝ) 1 := by
  have ht' := lt_of_lt_of_le zero_lt_one (cone_one ht)
  exact ⟨div_nonneg (rho_pos η).le ht'.le, (div_le_one ht').mpr (by linarith [rho_pos η])⟩

lemma raw_bound {b : ℕ → Sym (n+1)} (hb : Parity m b) (j k : ℕ)
    (hp : ContDiffOn ℝ ∞ (b j) (chart n))
    (hh : HomogeneousOn (Xclosed n) ((m-(j : ℤ) : ℤ) : ℝ) (b j))
    (hK : IsCompact K) (ds : List (E n)) {L : ℕ} (hL : 0 < L) :
    Growth K (m-j-L) (fun η t => partials ds
      (rowError (m-j) (b j) (fun _ => 1) k (laurent (m-j) (b j) k) L η t)) := by
  obtain ⟨C,hC,hc⟩ := taylorError_bound hp hK k ds one_ne_zero hL
  obtain ⟨D,hD,hd⟩ := taylorError_bound hp hK k ds (by norm_num : (-1 : ℝ) ≠ 0) hL
  refine ⟨L,C+D,add_nonneg hC hD,?_⟩
  intro η t ht y hy
  have ht' := lt_of_lt_of_le zero_lt_one (cone_one ht)
  have hs := cone_interval ht
  have h : ‖partials ds (taylorError (b j) k L (unitDir η) (side t) (rho η / |t|)) y‖ ≤
      (C+D) * (rho η / |t|) ^ L := by
    unfold side
    split_ifs
    · exact (hd y hy _ (norm_unitDir η) _ hs).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) (pow_nonneg hs.1 _))
    · exact (hc y hy _ (norm_unitDir η) _ hs).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD) (pow_nonneg hs.1 _))
  dsimp only
  rw [raw_identity hb j k L hp hh η (abs_pos.mp ht'),
    partials_mul_const (taylorError_smooth hp k L _ (side_ne t) _)]
  rw [norm_mul, norm_zpow, norm_real, Real.norm_eq_abs, abs_abs]
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ |t| ^ (m-j))).trans ?_
  rw [div_pow, zpow_sub₀ ht'.ne' (m-j) (L : ℤ), zpow_natCast]
  exact le_of_eq (by ring)

lemma cutoff_growth {p : Sym (n+1)} (hp : ContDiffOn ℝ ∞ p (chart n))
    {χ : E (n+1) → ℂ} (hc : SymbolCutoff χ) (hK : IsCompact K)
    (k : ℕ) (ds : List (E n)) (d : ℤ) :
    Growth K d (fun η t => partials ds (fun y => jet p k η t y * (χ (point η t) - 1))) := by
  obtain ⟨R,hR⟩ := hc.2.2
  let B := Metric.closedBall (0 : E (n+1)) R ∩ {ξ : E (n+1) | 1 ≤ |ξ (Fin.last n)|}
  have hB : IsCompact B := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const (by fun_prop))
  let S := ((fun y => point y 0) '' K) ×ˢ B
  have hS : IsCompact S := (hK.image (point_base_smooth n).continuous).prod hB
  have hne (ξ : E (n+1)) (h : ξ ∈ B) : 0 < |ξ (Fin.last n)| :=
    lt_of_lt_of_le zero_lt_one h.2
  have hs : S ⊆ chart n := by
    rintro ⟨x,ξ⟩ ⟨⟨y,_,rfl⟩,hξ⟩
    refine ⟨by simp [Xclosed,point_last], ?_⟩
    intro h
    change ξ = 0 at h
    have h' := hne ξ hξ
    simp [h] at h'
  let w := yWord ds ++ normalWord n k
  let F := fun z : E (n+1) × E (n+1) =>
    ‖closedPartials w p z * (χ z.2 - 1)‖ / |z.2 (Fin.last n)| ^ d
  have hF : ContinuousOn F S := by
    have hq := (smooth_closedPartials (freq_open n) hp w).continuousOn.mono hs
    have hχ := hc.1.continuous.comp (continuous_snd (X := E (n+1)))
    apply ContinuousOn.div (hq.mul (hχ.sub continuous_const).continuousOn).norm
    · have ht : Continuous (fun z : E (n+1) × E (n+1) => |z.2 (Fin.last n)|) := by fun_prop
      apply ContinuousOn.zpow₀ ht.continuousOn
      intro z hz
      exact Or.inl (hne _ hz.2).ne'
    intro z hz
    exact zpow_ne_zero _ (hne _ hz.2).ne'
  obtain ⟨C,h⟩ := hS.exists_bound_of_continuousOn hF
  refine ⟨0,max C 0,le_max_right _ _,?_⟩
  intro η t ht y hy
  have ht' := lt_of_lt_of_le zero_lt_one (cone_one ht)
  have hξ := point_nonzero η (abs_pos.mp ht')
  dsimp only
  rw [partials_mul_const (smooth_jet_off_zero hp k η (abs_pos.mp ht')), pow_zero, mul_one]
  dsimp only
  by_cases hr : R < ‖point η t‖
  · rw [hR _ hr, sub_self, mul_zero, norm_zero]
    exact mul_nonneg (le_max_right _ _) (by positivity)
  have hz : (point y 0,point η t) ∈ S :=
    ⟨⟨y,hy,rfl⟩,by simpa using (le_of_not_gt hr),by simpa [point_last] using cone_one ht⟩
  have hh := (le_abs_self _).trans ((h _ hz).trans (le_max_left C 0))
  simp only [F,point_last] at hh
  have he : partials ds (jet p k η t) y = closedPartials w p (point y 0,point η t) := by
    unfold w
    rw [cp_append]
    exact congrFun (restrict_partials (freq_open n) (smooth_closedPartials (freq_open n)
      hp (normalWord n k)) ds hξ) y
  rw [he]
  exact (div_le_iff₀ (by positivity : 0 < |t| ^ d)).mp hh

theorem productExpansion : Expected.productExpansion := by
  apply productExpansion_of_rows
  intro n m p χ b hp hb k j
  have hq := (hp.2.2.1 j).2
  have hh : HomogeneousOn (Xclosed n) ((m-(j : ℤ) : ℤ) : ℝ) (b j) := by
    simpa using (hp.2.2.1 j).1
  let a := laurent (m-j) (b j) k
  have ha : ∀ i η, ContDiff ℝ ∞ (a i η) := laurent_smooth hq (m-j) k
  refine ⟨a,ha,?_⟩
  intro K hK α
  refine ⟨fun i => laurent_growth hq hK (m-j) k i (coords α),?_⟩
  intro L hL
  have hg := raw_bound hb j k hq hh hK (coords α) hL
  have hc := cutoff_growth hq hp.2.1 hK k (coords α) (m-j-L)
  refine (hg.add hc).congr ?_
  intro η t ht y
  have ht' := abs_pos.mp (lt_of_lt_of_le zero_lt_one (cone_one ht))
  have hs := smooth_jet_off_zero hq k η ht'
  have hr : ContDiff ℝ ∞ (rowError (m-j) (b j) (fun _ => 1) k a L η t) :=
    (contDiff_const.mul hs).sub (ContDiff.sum fun i _ => (ha i η).mul contDiff_const)
  have he : rowError (m-j) (b j) χ k a L η t = fun z =>
      rowError (m-j) (b j) (fun _ => 1) k a L η t z +
      jet (b j) k η t z * (χ (point η t) - 1) := by
    funext z
    unfold rowError
    ring
  rw [he, partials_add hr (hs.mul contDiff_const)]

end JointExpansions.AN19.BoundaryJets
