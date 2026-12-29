import Mathlib.Analysis.Calculus.ContDiff.Deriv
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.CubicExpansion
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.D01_CUBIC_DIVISION
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.D01_CUBIC_BOUND
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.D01_AIRY_MOMENTS
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.CubicTails
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open Filter Topology Set MeasureTheory
open scoped ContDiff
open Specs.JointExpansions.AN15.Division
open Specs.JointExpansions.AN15 (airyPair)
noncomputable section
namespace JointExpansions.AN15
namespace Expansion
open CubicTail

variable {R d Z r z L : ℝ} {F : A} {χ : ℝ → ℂ}

def slice (F : A) (z t : ℝ) := F (z,t)
def osc (F : A) (z L : ℝ) := ∫ t, E z L t * slice F z t

structure Smooth (R d : ℝ) (F : A) : Prop where
  sm : ∀ z t, |z| < d → ContDiffAt ℝ ∞ F (z,t)
  off : ∀ z t, R < |t| → F (z,t) = 0

lemma Smooth.diff (h : Smooth R d F) : Smooth R d (D F) where
  sm z t hz := ((h.sm z t hz).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  off z t ht := by
    have he : F =ᶠ[𝓝 (z,t)] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_snd.abs).mem_nhds ht] with p hp
      exact h.off _ _ hp
    simp [D, he.fderiv_eq]

lemma Smooth.der (h : Smooth R d F) (hz : |z| < d) (t : ℝ) :
    HasDerivAt (slice F z) (D F (z,t)) t := by
  exact ((h.sm z t hz).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    (f := fun u : ℝ => (z,u)) t ((hasDerivAt_const t z).prodMk (hasDerivAt_id' t))

lemma Smooth.cont (h : Smooth R d F) (hz : |z| < d) :
    Continuous (slice F z) := continuous_iff_continuousAt.mpr fun t => (h.der hz t).continuousAt

lemma contE (z L : ℝ) : Continuous (E z L) :=
  continuous_iff_continuousAt.mpr fun t => (derE z L t).continuousAt

lemma Smooth.int (h : Smooth R d F) (hz : |z| < d) {g : ℝ → ℂ} (hg : Continuous g) :
    Integrable (fun t => g t * slice F z t) := by
  apply (hg.mul (h.cont hz)).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc (K := Icc (-R) R)
  intro t ht
  by_contra hn
  exact ht (by simp [slice, h.off z t (lt_of_not_ge (mt abs_le.mp hn))])

def Bound (Z : ℝ) (n : ℕ) (g : ℝ → ℝ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ z L : ℝ, |z| ≤ Z → 1 ≤ L →
    ‖g z L‖ ≤ C / L^n * L ^ (-1 / 3 : ℝ)

lemma Smooth.uniform (h : Smooth R d F) (hd : Z < d) (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z t, |z| ≤ Z → |t| ≤ T → ‖F (z,t)‖ ≤ C := by
  have hc : ContinuousOn F (Icc (-Z) Z ×ˢ Icc (-T) T) :=
    fun p hp => (h.sm _ _ ((abs_le.mpr hp.1).trans_lt hd)).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  exact ⟨|C|,abs_nonneg _,fun z t hz ht =>
    (hC (z,t) ⟨abs_le.mp hz,abs_le.mp ht⟩).trans (le_abs_self _)⟩

lemma Smooth.baseBound (h : Smooth R d F) (hd : Z < d) (hR : 0 < R) :
    Bound Z 0 (osc F) := by
  let T := R+1
  let J := Ioo (-T) T
  have hT : 0 < T := by unfold T; linarith
  obtain ⟨C,hC,hc⟩ := h.uniform hd T
  obtain ⟨B,hB,hb⟩ := h.diff.uniform hd T
  obtain ⟨K,hK,hk⟩ := cubicBound
  let V := (volume.restrict J).real univ
  have hv : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨K * (C + B * V), by positivity, ?_⟩
  intro z L hz hL
  have hz' := hz.trans_lt hd
  have hs : ContDiff ℝ ∞ (slice F z) := contDiff_iff_contDiffAt.mpr fun t =>
    (h.sm z t hz').comp t (contDiffAt_const.prodMk contDiffAt_id)
  have he : EqOn (derivWithin (slice F z) J) (slice (D F) z) J := by
    intro t ht
    rw [derivWithin_of_isOpen isOpen_Ioo ht]
    exact (h.der hz' t).deriv
  have hi : IntegrableOn (derivWithin (slice F z) J) J :=
    ((h.diff.cont hz').integrableOn_Icc (a := -T) (b := T)).mono_set Ioo_subset_Icc_self
      |>.congr_fun he.symm measurableSet_Ioo
  have hu : C ∈ upperBounds ((fun t => ‖slice F z t‖) '' J) := by
    rintro _ ⟨t,ht,rfl⟩
    exact hc z t hz (abs_lt.mpr ht).le
  have ha := hk z L 1 (Subset.refl J) Ioo_subset_Icc_self
    (hs.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contDiffOn ⟨C,hu⟩ hi hL (.inl rfl)
  simp only [one_mul] at ha
  have hj : (∫ t in J, E z L t * slice F z t) = osc F z L := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    have ht' : T ≤ |t| := le_of_not_gt (mt abs_lt.mp ht)
    simp [slice,h.off z t (lt_of_lt_of_le (by unfold T; linarith : R < T) ht')]
  rw [← hj, pow_zero, div_one, mul_right_comm K]
  apply ha.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add (csSup_le ((nonempty_Ioo.mpr (by linarith : -T < T)).image _) hu)
  apply le_trans (le_abs_self _)
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le_const
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := -T) (b := T))] with t ht
  rw [Real.norm_of_nonneg (norm_nonneg _), he ht]
  exact hb z t hz (abs_lt.mpr ht).le

lemma Bound.shift {n : ℕ} {g : ℝ → ℝ → ℂ} (h : Bound Z n g) :
    Bound Z (n+1) (fun z L => Complex.I / L * g z L) := by
  obtain ⟨C,hC,hc⟩ := h
  refine ⟨C,hC,?_⟩
  intro z L hz hL
  have hl : 0 < L := by linarith
  rw [norm_mul,norm_div,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hl]
  apply (mul_le_mul_of_nonneg_left (hc z L hz hL) (by positivity : 0 ≤ 1/L)).trans
  exact le_of_eq (by rw [pow_succ]; ring)

lemma Bound.add {n : ℕ} {g f : ℝ → ℝ → ℂ} (h : Bound Z n g) (k : Bound Z n f) :
    Bound Z n (fun z L => g z L + f z L) := by
  obtain ⟨C,hC,hc⟩ := h
  obtain ⟨B,hB,hb⟩ := k
  refine ⟨C+B,add_nonneg hC hB,?_⟩
  intro z L hz hL
  rw [add_div,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hc z L hz hL) (hb z L hz hL))

lemma Bound.congr {n : ℕ} {g f : ℝ → ℝ → ℂ} (h : Bound Z n g)
    (he : ∀ z L : ℝ, |z| ≤ Z → 1 ≤ L → f z L = g z L) : Bound Z n f := by
  obtain ⟨C,hC,hc⟩ := h
  exact ⟨C,hC,fun z L hz hl => by rw [he z L hz hl]; exact hc z L hz hl⟩

lemma Smooth.parts (h : Smooth R d F) (hz : |z| < d) (hl : 0 < L) :
    (∫ t, E z L t * (P z t * slice F z t)) =
      Complex.I / L * osc (D F) z L := by
  have hp : Continuous (P z) := by unfold P; fun_prop
  let g := fun t => Complex.I * L * E z L t * P z t
  have hg : Continuous g := (continuous_const.mul (contE z L)).mul hp
  have ha := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := E z L) (v := slice F z) (v' := slice (D F) z) (u' := g)
    (fun t _ => derE z L t) (fun t _ => h.der hz t)
    (h.diff.int hz (contE z L)) (h.int hz hg) (h.int hz (contE z L))
  unfold osc
  rw [ha, ← integral_neg, ← integral_const_mul]
  congr 1
  funext t
  have hn : (L:ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  unfold g
  field_simp
  linear_combination E z L t * P z t * slice F z t * Complex.I_sq

def away (r : ℝ) (F : A) : Prop := ∀ z t, |t| < r → F (z,t) = 0

lemma rapid (h : Smooth R d F) (hd : Z < d) (hR : 0 < R) (hr0 : 0 < r) (hr : d < r^2)
    (ho : away r F) (n : ℕ) : Bound Z n (osc F) := by
  induction n generalizing F with
  | zero => exact h.baseBound hd hR
  | succ n ih =>
    let G : A := fun p => F p / P p.1 p.2
    have he (z t : ℝ) (ht : |t| < r) : G =ᶠ[𝓝 (z,t)] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_snd.abs continuous_const).mem_nhds ht] with p hp
      simp [G,ho _ _ hp]
    have hn (z t : ℝ) (hz : |z| < d) (ht : ¬ |t| < r) : P z t ≠ 0 := by
      have ha := le_of_not_gt ht
      have hb := le_abs_self z
      have : 0 < t^2-z := by nlinarith [sq_abs t, mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ |t| + r by positivity), abs_nonneg t, abs_nonneg z]
      exact Complex.ofReal_ne_zero.mpr this.ne'
    have hg : Smooth R d G := by
      constructor
      · intro z t hz
        by_cases ht : |t| < r
        · exact contDiffAt_const.congr_of_eventuallyEq (he z t ht)
        have hp : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => P p.1 p.2) (z,t) :=
          Complex.ofRealCLM.contDiff.contDiffAt.comp _ (by fun_prop :
            ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => p.2^2 - p.1) (z,t))
        unfold G
        simp only [div_eq_mul_inv]
        exact (h.sm z t hz).mul (hp.inv (hn z t hz ht))
      · intro z t ht
        simp [G,h.off z t ht]
    have hh : away r (D G) := by
      intro z t ht
      simp [D,(he z t ht).fderiv_eq]
    apply (ih hg.diff hh).shift.congr
    intro z L hz hl
    rw [← hg.parts (hz.trans_lt hd) (by linarith : 0 < L)]
    unfold osc
    congr 1
    funext t
    by_cases ht : |t| < r
    · simp [slice,G,ho z t ht]
    simp [slice,G,mul_div_cancel₀ _ (hn z t (hz.trans_lt hd) ht)]

lemma limit_sub {f g : ℝ → ℂ} {a b m : ℂ} (hf : Continuous f) (hg : Continuous g)
    (hm : Airy.HasTwoTailIntegral f m)
    (ha : Tendsto (fun u => ∫ t in u..(0:ℝ), g t) atBot (𝓝 a))
    (hb : Tendsto (fun u => ∫ t in (0:ℝ)..u, g t) atTop (𝓝 b))
    (hi : Integrable (fun t => f t - g t)) :
    (∫ t, f t - g t) - m = -(a+b) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := hm
  have hn : Tendsto (fun x : ℝ => -x) atTop atBot := tendsto_neg_atTop_atBot
  have hh := (hu.add hv).sub ((ha.comp hn).add hb)
  have ht := intervalIntegral_tendsto_integral hi hn tendsto_id
  have he : (∫ t, f t - g t) = u+v-(a+b) := by
    apply tendsto_nhds_unique ht
    apply hh.congr
    intro x
    simp only [Function.comp_apply,id_eq]
    rw [intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
          (hf.intervalIntegrable _ _),
        intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable _ _)
          (hg.intervalIntegrable _ _),
        intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  rw [he]
  ring

def mon (χ : ℝ → ℂ) (k : ℕ) : A := fun p => χ p.2 * (p.2:ℂ)^k

structure Cut (χ : ℝ → ℂ) (r R : ℝ) : Prop where
  pos : 0 < r
  lt : r < R
  sm : ContDiff ℝ ∞ χ
  supp : tsupport χ ⊆ Ioo (-R) R
  one : ∀ t, |t| ≤ r → χ t = 1

lemma outside (hs : tsupport χ ⊆ Ioo (-R) R) {t : ℝ} (ht : R ≤ |t|) : χ t = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => ht.not_gt (abs_lt.mpr (hs h))

lemma Cut.monSm (h : Cut χ r R) (d : ℝ) (k : ℕ) : Smooth R d (mon χ k) where
  sm z t _ := (h.sm.contDiffAt.comp _ contDiffAt_snd).mul
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp _ contDiffAt_snd).pow _)
  off z t ht := by simp [mon,outside h.supp ht.le]

lemma moment (h : Cut χ r R) (hr : Z < r^2) (k : ℕ) (hk : k ≤ 1)
    (m : ℝ → ℝ → ℂ) (hm : ∀ z L, 0 < L →
      Airy.HasTwoTailIntegral (fun t => E z L t * (t:ℂ)^k) (m z L))
    (n : ℕ) : Bound Z n (fun z L => osc (mon χ k) z L - m z L) := by
  obtain ⟨C,hC,hc⟩ := cubicTails χ R r Z h.pos h.lt hr h.sm h.supp h.one k hk (n+1)
  refine ⟨C,hC,?_⟩
  intro z L hz hl
  have hl' : 0 < L := by linarith
  obtain ⟨a,b,ha,hb,hab⟩ := hc z L hz hl
  let f := fun t => E z L t * (t:ℂ)^k
  let g := fun t : ℝ => E z L t * ((1-χ t)*(t:ℂ)^k)
  have hf : Continuous f := (contE z L).mul (Complex.continuous_ofReal.pow _)
  have hg : Continuous g := (contE z L).mul
    ((continuous_const.sub h.sm.continuous).mul (Complex.continuous_ofReal.pow _))
  have he : (fun t => f t - g t) = fun t => E z L t * slice (mon χ k) z t := by
    funext t
    unfold f g slice mon
    ring
  have hi := (h.monSm (r^2) k).int (hz.trans_lt hr) (contE z L)
  rw [← he] at hi
  have eq := limit_sub hf hg (hm z L hl') ha hb hi
  unfold osc
  rw [he] at eq
  simp only [eq,norm_neg]
  apply ((norm_add_le a b).trans hab).trans
  have heq : C / L^(n+1) = C / L^n * L^(-1:ℝ) := by
    rw [pow_succ,Real.rpow_neg_one]; ring
  rw [heq]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hl (by norm_num))
    (by positivity)

def amp (χ : ℝ → ℂ) (a : ℂ × ℂ → ℂ) : A := fun p => χ p.2 * a (p.2,p.1)

variable {a H b : ℂ × ℂ → ℂ} {α β : ℂ → ℂ}

lemma memD (ht : |(t : ℝ)| < R) (hz : |z| < d) :
    ((t:ℂ),(z:ℂ)) ∈ domain R d := by
  simpa [domain,Metric.mem_ball] using And.intro ht hz

lemma ampSm (hc : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ Ioo (-R) R)
    (ha : AnalyticOnNhd ℂ a (domain R d)) : Smooth R d (amp χ a) where
  sm z t hz := by
    by_cases ht : t ∈ tsupport χ
    · have hh := (ha _ (memD (abs_lt.mpr (hs ht)) hz)).contDiffAt (n := ∞)
      have hp : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => ((p.2:ℂ),(p.1:ℂ))) (z,t) :=
        (Complex.ofRealCLM.contDiff.contDiffAt.comp _ contDiffAt_snd).prodMk
          (Complex.ofRealCLM.contDiff.contDiffAt.comp _ contDiffAt_fst)
      exact (hc.contDiffAt.comp _ contDiffAt_snd).mul ((hh.restrict_scalars ℝ).comp (f := fun p : ℝ × ℝ => ((p.2:ℂ),(p.1:ℂ))) (z,t) hp)
    apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.eventually
      (notMem_tsupport_iff_eventuallyEq.mp ht)] with p hp
    simp [amp, show χ p.2 = 0 from hp]
  off z t ht := by simp [amp,outside hs ht.le]

lemma ampDer (h : Cut χ r R) (hh : AnalyticOnNhd ℂ H (domain R d))
    (hb : ∀ p : ℂ × ℂ, b p = deriv (fun t => H (t,p.2)) p.1)
    (hz : |z| < d) (t : ℝ) :
    slice (D (amp χ H)) z t =
    slice (amp χ b) z t + slice (amp (deriv χ) H) z t := by
  have hd := (ampSm h.sm h.supp hh).der hz t
  by_cases ht : t ∈ tsupport χ
  · have he : DifferentiableAt ℂ (fun u => H (u,z)) (t:ℂ) :=
      (hh _ (memD (abs_lt.mpr (h.supp ht)) hz)).differentiableAt.comp (t:ℂ)
        (differentiableAt_id.prodMk (differentiableAt_const _))
    have hf := ((h.sm.differentiable (by simp) t).hasDerivAt).mul he.hasDerivAt.comp_ofReal
    exact hd.unique (by simpa only [slice,amp,hb,add_comm] using! hf)
  have he : slice (amp χ H) z =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp ht] with x hx
    simp [slice,amp,show χ x = 0 from hx]
  have hv := hd.unique ((hasDerivAt_const t (0:ℂ)).congr_of_eventuallyEq he)
  simp [slice,amp,hv,image_eq_zero_of_notMem_tsupport ht,
    image_eq_zero_of_notMem_tsupport (show t ∉ tsupport (deriv χ) from fun hm => ht (tsupport_deriv_subset hm))]

lemma Bound.coeff {n : ℕ} {g : ℝ → ℝ → ℂ} (h : Bound Z n g)
    (ha : AnalyticOnNhd ℂ α (Metric.ball 0 d)) (hd : Z < d) :
    Bound Z n (fun z L => α z * g z L) := by
  have hs : ContinuousOn (fun z : ℝ => α z) (Icc (-Z) Z) := by
    intro z hz
    have hm : (z:ℂ) ∈ Metric.ball (0:ℂ) d := by
      simpa using (abs_le.mpr hz).trans_lt hd
    exact ((ha _ hm).continuousAt.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hs
  obtain ⟨C,hC,hc⟩ := h
  refine ⟨|B| *C,by positivity,?_⟩
  intro z L hz hl
  rw [norm_mul,mul_div_assoc,mul_assoc]
  exact mul_le_mul ((hB z (abs_le.mp hz)).trans (le_abs_self B)) (hc z L hz hl)
    (norm_nonneg _) (abs_nonneg _)

lemma Cut.derSm (h : Cut χ r R) (hh : AnalyticOnNhd ℂ H (domain R d)) :
    Smooth R d (amp (deriv χ) H) :=
  ampSm (contDiff_infty_iff_deriv.mp h.sm).2 (tsupport_deriv_subset.trans h.supp) hh

lemma recurse (h : Cut χ r R) (ha : divides R d a α β H)
    (hb : ∀ p : ℂ × ℂ, b p = deriv (fun t => H (t,p.2)) p.1)
    (hs : AnalyticOnNhd ℂ b (domain R d)) (hz : |z| < d) (hl : 0 < L) :
    osc (amp χ a) z L =
      α z * osc (mon χ 0) z L + β z * osc (mon χ 1) z L +
      Complex.I / L * (osc (amp χ b) z L + osc (amp (deriv χ) H) z L) := by
  have hh := ampSm h.sm h.supp ha.2.2.1
  have hd : osc (D (amp χ H)) z L =
      osc (amp χ b) z L + osc (amp (deriv χ) H) z L := by
    unfold osc
    rw [← integral_add ((ampSm h.sm h.supp hs).int hz (contE z L))
      ((h.derSm ha.2.2.1).int hz (contE z L))]
    congr 1
    funext t
    rw [ampDer h ha.2.2.1 hb hz,mul_add]
  rw [← hd,← hh.parts hz hl]
  have hi (k : ℕ) := (h.monSm d k).int hz (contE z L)
  have hp : Continuous (P z) := by unfold P; fun_prop
  have hj : Integrable (fun t => E z L t * (P z t * slice (amp χ H) z t)) := by
    simp_rw [← mul_assoc]
    exact hh.int hz ((contE z L).mul hp)
  unfold osc
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_add ((hi 0).const_mul (α z)) ((hi 1).const_mul (β z)),
    ← integral_add (f := fun t => α z * (E z L t * slice (mon χ 0) z t) + β z * (E z L t * slice (mon χ 1) z t)) (((hi 0).const_mul (α z)).add ((hi 1).const_mul (β z))) hj]
  congr 1
  funext t
  by_cases ht : |t| < R
  · have he := ha.2.2.2 t z (by simpa using ht) (by simpa using hz)
    simp only [slice,amp,mon,he,P,Complex.ofReal_sub,Complex.ofReal_pow,pow_zero,pow_one]
    ring
  simp [slice,mon,amp,outside h.supp (le_of_not_gt ht)]

def mZero (z L : ℝ) : ℂ :=
  2 * Real.pi * (L ^ (-(1/3 : ℝ)) : ℝ) * Airy.Ai (-(L ^ (2/3 : ℝ) * z : ℝ))
def mOne (z L : ℝ) : ℂ :=
  -2 * Real.pi * Complex.I * (L ^ (-(2/3 : ℝ)) : ℝ) *
    deriv Airy.Ai (-(L ^ (2/3 : ℝ) * z : ℝ))

lemma stepBound (h : Cut χ r R) (hd : Z < d) (hr : d < r^2)
    (ha : divides R d a α β H)
    (hb : ∀ p : ℂ × ℂ, b p = deriv (fun t => H (t,p.2)) p.1)
    (hs : AnalyticOnNhd ℂ b (domain R d)) (n : ℕ) :
    Bound Z (n+1) (fun z L => osc (amp χ a) z L - airyPair (α z) (β z) z L -
      Complex.I / L * osc (amp χ b) z L) := by
  have h₀ := moment h (hd.trans hr) 0 (by decide) mZero (by
    intro z L hl
    simp only [pow_zero,mul_one]
    exact (Airy.realCubicMoments z L hl).1) (n+1)
  have h₁ := moment h (hd.trans hr) 1 (by decide) mOne (by
    intro z L hl
    simp only [pow_one, mul_comm (E z L _) _]
    exact (Airy.realCubicMoments z L hl).2) (n+1)
  have ho : away r (amp (deriv χ) H) := by
    intro z t ht
    have he : χ =ᶠ[𝓝 t] fun _ => 1 := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds ht] with u hu
      exact h.one u hu.le
    simp [amp, he.deriv_eq]
  have h₂ := rapid (h.derSm ha.2.2.1) hd (h.pos.trans h.lt) h.pos hr ho n
  apply (((h₀.coeff ha.1 hd).add (h₁.coeff ha.2.1 hd)).add h₂.shift).congr
  intro z L hz hl
  rw [recurse h ha hb hs (hz.trans_lt hd) (by linarith : 0 < L)]
  change _ - (α z * mZero z L + β z * mOne z L) - _ = _
  ring

lemma expansion (h : Cut χ r R) (hd : Z < d) (hr : d < r^2)
    (f : ℕ → ℂ × ℂ → ℂ) (U V : ℕ → ℂ → ℂ) (G : ℕ → ℂ × ℂ → ℂ)
    (hf : ∀ j : ℕ, AnalyticOnNhd ℂ (f j) (domain R d) ∧
      Specs.JointExpansions.AN15.Division.step R d (f j) (U j) (V j) (G j) ∧
      ∀ p : ℂ × ℂ, f (j+1) p = deriv (fun t => G j (t,p.2)) p.1)
    (N i : ℕ) :
    Bound Z N (fun z L => osc (amp χ (f i)) z L -
      ∑ j ∈ Finset.range N, (Complex.I / L)^j * airyPair (U (i+j) z) (V (i+j) z) z L) := by
  induction N generalizing i with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty,sub_zero]
    exact (ampSm h.sm h.supp (hf i).1).baseBound hd (h.pos.trans h.lt)
  | succ n ih =>
    have hstep := stepBound h hd hr (hf i).2.1.1 (hf i).2.2 (hf (i+1)).1 n
    apply (hstep.add (ih (i+1)).shift).congr
    intro z L _ _
    rw [Finset.sum_range_succ']
    have he : (∑ j ∈ Finset.range n, (Complex.I / L)^(j+1) *
        airyPair (U (i+(j+1)) z) (V (i+(j+1)) z) z L) =
        Complex.I / L * ∑ j ∈ Finset.range n, (Complex.I / L)^j *
          airyPair (U (i+1+j) z) (V (i+1+j) z) z L := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [show i+(j+1) = i+1+j by omega, pow_succ', mul_assoc]
    rw [he, pow_zero, one_mul, Nat.add_zero]
    exact (show ∀ a b c q s : ℂ, a - (q*s + b) = a - b - q*c + q*(c-s) from
      fun a b c q s => by ring) _ _ (osc (amp χ (f (i+1))) z L) _ _

end Expansion
open Expansion

theorem cubicExpansion : Specs.JointExpansions.AN15.cubicExpansion := by
  intro R η r Z a χ hr hR hZ hη hzr ha hc hs hone
  obtain ⟨d,hd,hd'⟩ := exists_between (lt_min hη hzr)
  obtain ⟨hdη,hdr⟩ := lt_min_iff.mp hd'
  have hdR : d < R^2 := hdr.trans (by nlinarith)
  have ha' : AnalyticOnNhd ℂ a (domain R d) := by
    intro p hp
    exact ha p ⟨hp.1,Metric.ball_subset_ball hdη.le hp.2⟩
  obtain ⟨f,U,V,G,h0,hf⟩ := cubicDivision R d (hr.trans hR) (hZ.trans_lt hd) hdR a ha'
  refine ⟨d,hd,hdη,hdR,f,U,V,G,h0,hf,?_⟩
  intro N _
  have he := expansion ⟨hr,hR,hc,hs,hone⟩ hd hdr f U V G hf N 0
  simp only [Nat.zero_add,h0] at he
  exact he

end JointExpansions.AN15
