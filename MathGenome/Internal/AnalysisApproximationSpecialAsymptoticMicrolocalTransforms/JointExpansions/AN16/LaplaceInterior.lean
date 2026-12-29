import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.LaplaceInterior
import Mathlib.Analysis.Calculus.ParametricIntegral

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace JointExpansions.AN16

def Transforms.laplaceAbscissa := JointExpansions.AN16.laplaceAbscissa

private lemma positive_ae : ∀ᵐ t ∂halfLine, 0 < t :=
  ae_restrict_mem measurableSet_Ioi

theorem laplaceRight : Expected.laplaceRight := by
  intro f hm a b hab ha
  refine ha.mono ((show Measurable (fun t : ℝ => Real.exp (-b*t)) by
    fun_prop).aestronglyMeasurable.smul hm) ?_
  filter_upwards [positive_ae] with t ht
  simp only [laplaceWeight, norm_smul, Real.norm_eq_abs, Real.abs_exp]
  gcongr

lemma exists_laplace_weight {f : ℝ → ℂ} {c : ℝ} (h : laplaceAbscissa f < c) :
    ∃ a : ℝ, Integrable (laplaceWeight a f) halfLine ∧ a < c := by
  obtain ⟨_, ⟨a, ha, rfl⟩, hac⟩ := sInf_lt_iff.mp h
  exact ⟨a, ha, EReal.coe_lt_coe_iff.mp hac⟩

private def K (f : ℝ → ℂ) (k : ℕ) (s : ℂ) (t : ℝ) :=
  (-(t : ℂ))^k * Complex.exp (-s*t) * f t

variable {f : ℝ → ℂ}

private lemma measK (hm : AEStronglyMeasurable f halfLine) (k : ℕ) (s : ℂ) :
    AEStronglyMeasurable (K f k s) halfLine :=
  (show Measurable (fun t : ℝ => (-(t : ℂ))^k * Complex.exp (-s*t)) by
    fun_prop).aestronglyMeasurable.mul hm

private lemma boundK {a b : ℝ} (hab : a < b) (k : ℕ) :
    ∀ᵐ t ∂halfLine, ∀ s : ℂ, b < s.re →
    ‖K f k s t‖ ≤ ((k.factorial : ℝ) / (b-a)^k) * ‖laplaceWeight a f t‖ := by
  filter_upwards [positive_ae] with t ht
  intro s hs
  simp [K, laplaceWeight, Complex.norm_exp, abs_of_pos ht]
  have hd := sub_pos.mpr hab
  have hp : t^k ≤ ((k.factorial : ℝ) / (b-a)^k) * Real.exp ((b-a)*t) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm, ← mul_pow, mul_comm (k.factorial : ℝ)]
    exact (div_le_iff₀ (by positivity : 0 < (k.factorial : ℝ))).mp
      (Real.pow_div_factorial_le_exp ((b-a)*t) (by positivity) k)
  calc
    _ ≤ ((k.factorial : ℝ) / (b-a)^k * Real.exp ((b-a)*t)) *
        Real.exp (-s.re*t) * ‖f t‖ := by gcongr; rw [neg_mul]
    _ = ((k.factorial : ℝ) / (b-a)^k) *
        (Real.exp ((b-a)*t + -s.re*t) * ‖f t‖) := by rw [Real.exp_add]; ring
    _ ≤ _ := by gcongr; nlinarith

private lemma derivK (k : ℕ) (s : ℂ) (t : ℝ) :
    HasDerivAt (fun z => K f k z t) (K f (k+1) s t) s := by
  have h := (((((hasDerivAt_id' s).neg.mul_const (t : ℂ)).cexp).const_mul
    ((-(t : ℂ))^k)).mul_const (f t))
  unfold K
  convert h using 1
  simp only [Pi.neg_apply, pow_succ]
  ring

private lemma moment (hm : AEStronglyMeasurable f halfLine)
    {a : ℝ} (ha : Integrable (laplaceWeight a f) halfLine) (k : ℕ)
    (s : ℂ) (hs : a < s.re) :
    Integrable (K f k s) halfLine ∧
    HasDerivAt (fun z => ∫ t, K f k z t ∂halfLine)
      (∫ t, K f (k+1) s t ∂halfLine) s := by
  obtain ⟨b, hab, hb⟩ := exists_between hs
  have hi : Integrable (K f k s) halfLine :=
    (ha.norm.const_mul ((k.factorial : ℝ) / (b-a)^k)).mono' (measK hm k s)
      ((boundK hab k).mono fun _ h => h s hb)
  have hn : {z : ℂ | b < z.re} ∈ 𝓝 s :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hb
  refine ⟨hi, (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := K f k) (F' := K f (k+1)) hn (Eventually.of_forall (measK hm k)) hi
    (measK hm _ s) (boundK hab (k+1))
    (ha.norm.const_mul _) ?_).2⟩
  exact Eventually.of_forall fun t z _ => derivK k z t

private lemma iterMoment (hm : AEStronglyMeasurable f halfLine)
    {a : ℝ} (ha : Integrable (laplaceWeight a f) halfLine) (k : ℕ)
    (s : ℂ) (hs : a < s.re) :
    iteratedDeriv k (laplace f) s = ∫ t, K f k s t ∂halfLine := by
  induction k generalizing s with
  | zero => simp [K, laplace]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have he : iteratedDeriv k (laplace f) =ᶠ[𝓝 s] fun z => ∫ t, K f k z t ∂halfLine :=
      (Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hs)).mono
        fun z hz => ih z hz
    exact he.deriv_eq.trans (moment hm ha k s hs).2.deriv

theorem laplaceInterior : Expected.laplaceInterior := by
  intro f hm _hlocal
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨a, ha, hac⟩ := exists_laplace_weight hc
    exact laplaceRight f hm a c hac.le ha
  · intro c hc hi
    exact hc.not_ge (sInf_le (show (c : EReal) ∈
      (fun x : ℝ => (x : EReal)) '' {x | Integrable (laplaceWeight x f) halfLine} from
        ⟨c, hi, rfl⟩))
  · intro s hs
    obtain ⟨a, ha, has⟩ := exists_laplace_weight (f := f) (c := s.re) hs
    have hd := (moment hm ha 0 s has).2.differentiableAt
    apply DifferentiableAt.differentiableWithinAt
    simp only [K, pow_zero, one_mul] at hd
    exact hd
  · intro k s hs
    obtain ⟨a, ha, has⟩ := exists_laplace_weight hs
    constructor
    · refine (moment hm ha k s has).1.mono
        ((show Measurable (fun t : ℝ => (t : ℂ)^k * Complex.exp (-s*t)) by
          fun_prop).aestronglyMeasurable.mul hm) ?_
      filter_upwards with t
      simp [K]
    · rw [iterMoment hm ha k s has, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with t
      unfold K
      rw [neg_pow]
      ring

end JointExpansions.AN16
