import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.CubicTails
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.CubicData
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter Topology Set MeasureTheory
open scoped ContDiff
noncomputable section
namespace JointExpansions.AN15
namespace CubicTail

/- In the reciprocal coordinate x = 1/t we store the quotient by P' as
F(z,x). It vanishes at x = 0 and outside |x| ≤ 1/r. The latter condition
makes any zero of 1 - z x² harmless, even for differentiation in z. -/
abbrev A := ℝ × ℝ → ℂ
def D (F : A) (p : ℝ × ℝ) := fderiv ℝ F p (0,1)
def den (p : ℝ × ℝ) : ℂ := Complex.ofReal (1 - p.1 * p.2^2)
def quotF (F : A) (p : ℝ × ℝ) := F p / den p

structure Good (r : ℝ) (F : A) : Prop where
  sm : ∀ z x : ℝ, z < r^2 → ContDiffAt ℝ ∞ F (z,x)
  off : ∀ z x : ℝ, 1 < r * |x| → F (z,x) = 0

variable {F : A} {r z : ℝ}

lemma Good.diff (h : Good r F) : Good r (D F) where
  sm z x hz := ((h.sm z x hz).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  off z x hx := by
    have he : F =ᶠ[𝓝 (z,x)] fun _ => 0 := by
      filter_upwards [(isOpen_lt (continuous_const (y := (1:ℝ)))
        (continuous_const.mul continuous_snd.abs)).mem_nhds hx] with p hp
      exact h.off _ _ hp
    simp [D, he.fderiv_eq]

lemma nz (hz : z < r^2) {x : ℝ} (hx : r * |x| ≤ 1) (hr : 0 < r) :
    den (z,x) ≠ 0 := by
  simp only [den, ne_eq, Complex.ofReal_eq_zero]
  by_cases h : x = 0
  · simp [h]
  have hh := sq_le_sq₀ (show 0 ≤ r * |x| by positivity) zero_le_one |>.mpr hx
  rw [mul_pow, sq_abs] at hh
  nlinarith [mul_lt_mul_of_pos_right hz (sq_pos_of_ne_zero h)]

lemma Good.div (h : Good r F) (hr : 0 < r) : Good r (quotF F) where
  sm z x hz := by
    by_cases hx : r * |x| ≤ 1
    · have hd : ContDiffAt ℝ ∞ den (z,x) := by
        unfold den
        exact Complex.ofRealCLM.contDiff.contDiffAt.comp _ (by fun_prop :
          ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => 1 - p.1 * p.2^2) (z,x))
      unfold quotF
      simp only [div_eq_mul_inv]
      exact (h.sm z x hz).mul (hd.inv (nz hz hx hr))
    · apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
      filter_upwards [(isOpen_lt (continuous_const (y := (1:ℝ)))
        (continuous_const.mul continuous_snd.abs)).mem_nhds (lt_of_not_ge hx)] with p hp
      simp [quotF, show F p = 0 from h.off _ _ hp]
  off z x hx := by simp [quotF, h.off z x hx]

/-- Differentiation in t acts by -x² ∂ₓ, and the next division contributes
x²/(1-z x²). Thus a zero of order n ≥ 1 gains at least three orders. -/
def nextF (F : A) := quotF fun p => -(p.2 : ℂ)^4 * D F p

lemma Good.numerator (h : Good r F) :
    Good r (fun p => -(p.2 : ℂ)^4 * D F p) := by
  constructor
  · intro z x hz
    exact (ContDiffAt.neg ((Complex.ofRealCLM.contDiff.contDiffAt.comp _
      (contDiffAt_snd : ContDiffAt ℝ ∞ Prod.snd (z,x))).pow 4)).mul (h.diff.sm z x hz)
  · intro z x hx
    simp [h.diff.off z x hx]

lemma Good.next (h : Good r F) (hr : 0 < r) : Good r (nextF F) :=
  h.numerator.div hr

def Q (F : A) (z t : ℝ) := F (z,t⁻¹)
def B (F : A) (z t : ℝ) := -((t⁻¹ : ℝ) : ℂ)^2 * D F (z,t⁻¹)
def P (z t : ℝ) : ℂ := ↑(t^2 - z)

lemma cancel (h : Good r F) (hr : 0 < r) (hz : z < r^2) (t : ℝ) (ht : t ≠ 0) :
    P z t * Q (quotF F) z t = (t:ℂ)^2 * F (z,t⁻¹) := by
  by_cases hx : r * |t⁻¹| ≤ 1
  · have hd := nz hz hx hr
    unfold Q quotF
    rw [← mul_div_assoc, div_eq_iff hd]
    unfold P den
    push_cast
    have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast ht
    field_simp
  · simp [Q, quotF, h.off _ _ (lt_of_not_ge hx)]

lemma small {t : ℝ} (ht : t ≠ 0) (ht' : |t| < r) : 1 < r * |t⁻¹| := by
  rw [abs_inv, ← div_eq_mul_inv, one_lt_div (abs_pos.mpr ht)]
  exact ht'

lemma Good.der (h : Good r F) (hr : 0 < r) (hz : z < r^2) (h0 : F (z,0) = 0)
    (t : ℝ) : HasDerivAt (Q F z) (B F z t) t := by
  by_cases ht : t = 0
  · subst t
    simp only [B, inv_zero, Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, neg_zero, zero_mul]
    apply (hasDerivAt_const (0:ℝ) (0:ℂ)).congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) hr] with u hu
    by_cases hu' : u = 0
    · simp [hu', Q, h0]
    exact h.off z _ (small hu' (by simpa [Metric.mem_ball, Real.dist_eq] using hu))
  have hv : HasDerivAt (fun u : ℝ => (z,u⁻¹)) (0, -1/t^2) t :=
    (hasDerivAt_const t z).prodMk ((hasDerivAt_id' t).inv ht)
  have ha := ((h.sm z _ hz).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (f := fun u : ℝ => (z,u⁻¹)) t hv
  have he : ((0, -1/t^2) : ℝ × ℝ) = (-1/t^2) • ((0,1) : ℝ × ℝ) := by ext <;> simp
  rw [he, map_smul, Complex.real_smul] at ha
  simpa only [Q, B, D, Function.comp_def, Complex.ofReal_div, Complex.ofReal_neg,
    Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_inv, inv_pow, neg_div, one_div] using! ha

lemma next_eq (h : Good r F) (hr : 0 < r) (hz : z < r^2) (t : ℝ) :
    P z t * Q (nextF F) z t = B F z t := by
  by_cases ht : t = 0
  · simp [ht, Q, nextF, quotF, B]
  unfold nextF
  rw [cancel h.numerator hr hz t ht]
  unfold B
  push_cast
  have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast ht
  field_simp

lemma contB (h : Good r F) (hr : 0 < r) (hz : z < r^2) :
    Continuous (B F z) := by
  rw [show B F z = fun t => P z t * Q (nextF F) z t from funext fun t =>
    (next_eq h hr hz t).symm]
  exact (show Continuous (P z) by unfold P; fun_prop).mul
    (continuous_iff_continuousAt.mpr fun t =>
      ((h.next hr).der hr hz (by simp [nextF, quotF]) t).continuousAt)

def E (z L t : ℝ) := Complex.exp (Complex.I * L * realCubicPhase z t)

lemma unitE (z L t : ℝ) : ‖E z L t‖ = 1 := by
  simp [E, Complex.norm_exp]

lemma derE (z L t : ℝ) : HasDerivAt (E z L)
    (Complex.I * L * E z L t * P z t) t := by
  have hp : HasDerivAt (realCubicPhase z) (t^2 - z) t := by
    convert (((hasDerivAt_id' t).pow 3).div_const 3).sub
      ((hasDerivAt_id' t).const_mul z) using 1
    · rfl
    norm_num
  convert (hp.ofReal_comp.const_mul (Complex.I * L)).cexp using 1
  · rfl
  unfold E P
  ring

variable {Z : ℝ}

/-- Bound (1+t²) times the differentiated quotient on the compact rectangle
in (z,x). This gives a common integrable majorant on the original line. -/
lemma major (h : Good r F) (hr : 0 < r) (hZ : Z < r^2) :
    ∃ g : ℝ → ℝ, Integrable g ∧ ∀ z L : ℝ, |z| ≤ Z →
      ∀ t, ‖E z L t * B F z t‖ ≤ g t := by
  let H := fun p : ℝ × ℝ => (1 + p.2^2) * ‖D F p‖
  have hc : ContinuousOn H (Icc (-Z) Z ×ˢ Icc (-r⁻¹) r⁻¹) := by
    intro p hp
    exact ((continuousAt_const.add (continuousAt_snd.pow 2)).mul
      (h.diff.sm p.1 p.2 (hp.1.2.trans_lt hZ)).continuousAt.norm).continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  refine ⟨_, integrable_inv_one_add_sq.const_mul |C|, ?_⟩
  intro z L hz t
  rw [norm_mul, unitE, one_mul, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  by_cases ht : t = 0
  · simp [B, ht]
  by_cases hx : r * |t⁻¹| ≤ 1
  · have hb : |t⁻¹| ≤ r⁻¹ := by rwa [← one_div r, le_div_iff₀ hr, mul_comm]
    have hh := (le_abs_self (H (z,t⁻¹))).trans
      ((hC (z,t⁻¹) ⟨abs_le.mp hz, abs_le.mp hb⟩).trans (le_abs_self C))
    apply le_trans (le_of_eq _) hh
    simp only [H, B, norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    field_simp
    ring
  · simp [B, h.diff.off z _ (lt_of_not_ge hx)]

def Estimate (Z : ℝ) (M : ℕ) (f : ℝ → ℝ → ℝ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ z L : ℝ, |z| ≤ Z → 1 ≤ L →
    ∃ a b : ℂ,
      Tendsto (fun u => ∫ t in u..(0 : ℝ), f z L t) atBot (𝓝 a) ∧
      Tendsto (fun u => ∫ t in (0 : ℝ)..u, f z L t) atTop (𝓝 b) ∧
      ‖a‖ + ‖b‖ ≤ C / L^M

lemma base (h : Good r F) (hr : 0 < r) (hZ : Z < r^2) :
    Estimate Z 0 (fun z L t => E z L t * B F z t) := by
  obtain ⟨g, hg, hb⟩ := major h hr hZ
  refine ⟨|∫ t in Iic (0:ℝ), g t| + |∫ t in Ioi (0:ℝ), g t|, by positivity, ?_⟩
  intro z L hz _
  have he : Continuous (E z L) :=
    continuous_iff_continuousAt.mpr fun t => (derE z L t).continuousAt
  have hi : Integrable (fun t => E z L t * B F z t) :=
    hg.mono' (he.mul (contB h hr ((le_abs_self z).trans hz |>.trans_lt hZ))).aestronglyMeasurable
      (Eventually.of_forall (hb z L hz))
  refine ⟨_, _, intervalIntegral_tendsto_integral_Iic 0 hi.integrableOn tendsto_id,
    intervalIntegral_tendsto_integral_Ioi 0 hi.integrableOn tendsto_id, ?_⟩
  rw [pow_zero, div_one]
  exact add_le_add
    ((norm_integral_le_of_norm_le hg.integrableOn (Eventually.of_forall (hb z L hz))).trans
      (le_abs_self _))
    ((norm_integral_le_of_norm_le hg.integrableOn (Eventually.of_forall (hb z L hz))).trans
      (le_abs_self _))

lemma parts (h : Good r F) (hr : 0 < r) (hz : z < r^2) (h0 : F (z,0) = 0)
    (L : ℝ) (hL : 1 ≤ L) (u v : ℝ) :
    (∫ t in u..v, E z L t * (P z t * Q F z t)) =
    (E z L v * Q F z v - E z L u * Q F z u -
      ∫ t in u..v, E z L t * B F z t) / (Complex.I * L) := by
  have he : Continuous (E z L) :=
    continuous_iff_continuousAt.mpr fun t => (derE z L t).continuousAt
  have hd : Continuous (fun t => Complex.I * L * E z L t * P z t) :=
    (continuous_const.mul he).mul (by unfold P; fun_prop)
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := u) (b := v)
    (fun t _ => derE z L t) (fun t _ => h.der hr hz h0 t)
    (hd.intervalIntegrable _ _) ((contB h hr hz).intervalIntegrable _ _)
  have hn : (L:ℂ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by linarith)
  rw [eq_div_iff (mul_ne_zero Complex.I_ne_zero hn), hi, sub_sub_cancel,
    ← intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_congr
  intro t _
  ring

lemma step (h : Good r F) (hr : 0 < r) (hZ : Z < r^2) (h0 : ∀ z, F (z,0) = 0)
    {M : ℕ} (hb : Estimate Z M (fun z L t => E z L t * B F z t)) :
    Estimate Z (M+1) (fun z L t => E z L t * (P z t * Q F z t)) := by
  obtain ⟨C, hC, hc⟩ := hb
  refine ⟨C,hC,?_⟩
  intro z L hz hL
  have hz' := ((le_abs_self z).trans hz).trans_lt hZ
  obtain ⟨a,b,ha,hb,hab⟩ := hc z L hz hL
  have endpt (l : Filter ℝ) (hl : Tendsto (fun t : ℝ => t⁻¹) l (𝓝 0)) :
      Tendsto (fun t => E z L t * Q F z t) l (𝓝 0) := by
    have hq : Tendsto (Q F z) l (𝓝 (F (z,0))) :=
      (h.sm z 0 hz').continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds hl)
    rw [h0] at hq
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [norm_mul, unitE, one_mul, norm_zero] using! hq.norm
  have eq0 : E z L 0 * Q F z 0 = 0 := by simp [Q, h0]
  refine ⟨-a / (Complex.I * L), -b / (Complex.I * L), ?_, ?_, ?_⟩
  · simp_rw [parts h hr hz' (h0 z) L hL, eq0]
    simpa only [sub_zero, zero_sub] using!
      (((endpt atBot tendsto_inv_atBot_zero).const_sub (0:ℂ)).sub ha).div_const (Complex.I * L)
  · simp_rw [parts h hr hz' (h0 z) L hL, eq0]
    simpa only [sub_zero, zero_sub] using!
      (((endpt atTop tendsto_inv_atTop_zero).sub_const (0:ℂ)).sub hb).div_const (Complex.I * L)
  · have hp : 0 < L := by linarith
    simp only [norm_div, norm_neg, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hp, div_one, ← add_div, pow_succ, div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right hab hp.le

lemma repeated (hr : 0 < r) (hZ : Z < r^2) (M : ℕ) (h : Good r F) :
    Estimate Z M (fun z L t => E z L t * B F z t) := by
  induction M generalizing F with
  | zero => exact base h hr hZ
  | succ m ih =>
    have hs := step (h.next hr) hr hZ (by simp [nextF, quotF]) (ih (h.next hr))
    obtain ⟨C,hC,hc⟩ := hs
    refine ⟨C,hC,?_⟩
    intro z L hz hL
    have H := hc z L hz hL
    simp_rw [next_eq h hr (((le_abs_self z).trans hz).trans_lt hZ)] at H
    exact H

variable {χ : ℝ → ℂ} {R : ℝ}

/-- The complementary cutoff extends by one at reciprocal coordinate zero. -/
def W (χ : ℝ → ℂ) (x : ℝ) := if x = 0 then (1:ℂ) else 1 - χ x⁻¹

lemma smoothW (hR : 0 < R) (hc : ContDiff ℝ ∞ χ)
    (hs : tsupport χ ⊆ Ioo (-R) R) (x : ℝ) : ContDiffAt ℝ ∞ (W χ) x := by
  by_cases hx : x = 0
  · subst x
    apply (contDiffAt_const (c := (1:ℂ))).congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) (inv_pos.mpr hR)] with u hu
    by_cases h : u = 0
    · simp [W, h]
    have hu' : |u| < R⁻¹ := by simpa [Metric.mem_ball, Real.dist_eq] using hu
    have hn : u⁻¹ ∉ tsupport χ := by
      intro hm
      have ha := abs_lt.mpr (hs hm)
      rw [abs_inv, ← one_div, div_lt_iff₀ (abs_pos.mpr h)] at ha
      rw [← one_div, lt_div_iff₀ hR, mul_comm] at hu'
      exact lt_asymm ha hu'
    simp [W, h, image_eq_zero_of_notMem_tsupport hn]
  · apply (contDiffAt_const (c := (1:ℂ)) |>.sub
      (hc.contDiffAt.comp x (contDiffAt_inv ℝ hx))).congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds hx] with u hu
    simp [W, hu]

def start (χ : ℝ → ℂ) (k : ℕ) (p : ℝ × ℝ) := W χ p.2 * (p.2 : ℂ)^(2-k)

lemma initial (hr : 0 < r) (hR : r < R) (hc : ContDiff ℝ ∞ χ)
    (hs : tsupport χ ⊆ Ioo (-R) R) (hone : ∀ t, |t| ≤ r → χ t = 1)
    (k : ℕ) : Good r (start χ k) where
  sm z x _ := ((smoothW (hr.trans hR) hc hs x).comp (z,x) contDiffAt_snd).mul
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp _ contDiffAt_snd).pow _)
  off z x hx := by
    have hn : x ≠ 0 := by intro he; norm_num [he] at hx
    have ha : |x⁻¹| ≤ r := by
      rw [abs_inv, ← one_div, div_le_iff₀ (abs_pos.mpr hn)]
      exact hx.le
    simp [start, W, hn, hone _ ha]

lemma start_zero {k : ℕ} (hk : k ≤ 1) (χ : ℝ → ℂ) (z : ℝ) :
    quotF (start χ k) (z,0) = 0 := by
  simp [quotF, start, show 2-k ≠ 0 by omega]

lemma recover {k : ℕ} (hk : k ≤ 1) (h : Good r (start χ k))
    (hr : 0 < r) (hz : z < r^2) (hone : ∀ t, |t| ≤ r → χ t = 1) (t : ℝ) :
    P z t * Q (quotF (start χ k)) z t = (1 - χ t) * (t:ℂ)^k := by
  by_cases ht : t = 0
  · simp [ht, Q, start_zero hk, hone 0 (by simpa using hr.le)]
  rw [cancel h hr hz t ht]
  simp only [start, W, inv_ne_zero ht, ↓reduceIte, inv_inv, Complex.ofReal_inv]
  have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast ht
  interval_cases k <;> norm_num <;> field_simp

end CubicTail

open CubicTail

theorem cubicTails : Specs.JointExpansions.AN15.cubicTails := by
  intro χ R r Z hr hR hZ hc hs hone k hk M
  have h := initial hr hR hc hs hone k
  obtain ⟨C,hC,hbound⟩ := step (h.div hr) hr hZ (start_zero hk χ)
    (repeated hr hZ M (h.div hr))
  refine ⟨C,hC,?_⟩
  intro z L hz hL
  have ha := hbound z L hz hL
  simp_rw [recover hk h hr (((le_abs_self z).trans hz).trans_lt hZ) hone] at ha
  obtain ⟨a,b,hl,hu,hab⟩ := ha
  refine ⟨a,b,hl,hu,hab.trans ?_⟩
  exact div_le_div_of_nonneg_left hC (pow_pos (by linarith : 0 < L) _)
    (pow_le_pow_right₀ hL (Nat.le_succ M))

end JointExpansions.AN15
