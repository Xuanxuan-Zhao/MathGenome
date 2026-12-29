import Mathlib.Analysis.InnerProductSpace.Calculus
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.C04_PLURIHARMONIC
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C04_LEVI
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C04_REGULARIZATION
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Batteries.Tactic.OpenPrivate

noncomputable section
open Complex MeasureTheory Set Filter Metric Topology InnerProductSpace
open scoped ContDiff
namespace FourVolumes.AN05
open private traceCriterion traceH Hess Q Qsum from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C04_LEVI
namespace Pluri
open Regularization
variable {n : ℕ} {D : Set (Cn n)} {u : Cn n → ℝ}

lemma kernel (n : ℕ) : ∃ ρ : Cn n → ℝ, IsRadialMollifier ρ := by
  let b : Cn n → ℝ := fun x => expNegInvGlue (1 - Q x)
  have hq : ContDiff ℝ ∞ (Q (n := n)) := by
    simp_rw [show Q (n := n) = fun x => ∑ j, ‖x j‖ ^ 2 from funext Qsum]
    exact ContDiff.sum fun j _ => ContDiff.norm_sq ℂ (contDiff_apply ℝ (fun _ => ℂ) j)
  have hb : ContDiff ℝ ∞ b := expNegInvGlue.contDiff.comp (contDiff_const.sub hq)
  have hs : Function.support b ⊆ euclideanBall 0 1 := by
    intro x hx
    change expNegInvGlue (1 - euclideanLength x ^ 2) ≠ 0 at hx
    change euclideanLength (x - 0) < 1
    rw [sub_zero]
    by_contra! h
    exact hx (expNegInvGlue.zero_of_nonpos (by nlinarith))
  have hc : HasCompactSupport b := by
    apply (Radial.compact (0 : Cn n) zero_le_one).of_isClosed_subset (isClosed_tsupport _)
    exact closure_minimal (fun x hx => (show euclideanDist x 0 < 1 from hs hx).le) (Radial.compact _ zero_le_one).isClosed
  have hp : 0 < ∫ x, b x := hb.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    hc (fun _ => expNegInvGlue.nonneg _) (x := 0)
      (expNegInvGlue.pos_of_pos (by simp [Qsum])).ne'
  refine ⟨fun x => b x / (∫ y, b y), hb.div_const _, fun x =>
    div_nonneg (expNegInvGlue.nonneg _) hp.le, ?_, ?_, ?_⟩
  · intro x y h
    simp only [b, Q, h]
  · intro x hx
    apply hs
    intro h
    exact hx (by simp [show b x = 0 from h])
  · rw [lebesgueVolume, integral_div, div_self hp.ne']

def Both (D : Set (Cn n)) (u : Cn n → ℝ) :=
  IsPlurisubharmonicOn D (fun z => (u z : EReal)) ∧
  IsPlurisubharmonicOn D (fun z => ((-u z : ℝ) : EReal))

lemma smoothBoth (h : Both D u) : ContDiffOn ℝ 2 u D := by
  obtain ⟨ρ,hr⟩ := kernel n
  have hn (f : Cn n → ℝ) : ∀ x ∈ D, ∃ a ∈ connectedComponentIn D x,
      (f a : EReal) ≠ ⊥ := fun x hx => ⟨x, mem_connectedComponentIn hx, EReal.coe_ne_bot _⟩
  intro x hx
  obtain ⟨e,he,hs⟩ := (Filter.Eventually.and (show ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e from self_mem_nhdsWithin)
    (small h.1.1 isCompact_singleton (singleton_subset_iff.mpr hx))).exists
  have ho := region_open h.1.1 he
  have hc := ((regularization h.1 (hn u)).2 hr).1 e he
  apply ContDiffAt.contDiffWithinAt
  refine ((hc.1.contDiffAt (ho.mem_nhds (hs (mem_singleton x)))).of_le
    (show (2 : ℕ∞ω) ≤ ∞ by simp)).congr_of_eventuallyEq ?_
  filter_upwards [ho.mem_nhds (hs (mem_singleton x))] with z hz
  have a := (Regularization.compare h.1 (hn u) hr he (region_ball hz)).1
  have b := (Regularization.compare h.2 (hn (-u)) hr he (region_ball hz)).1
  simp only [conv, EReal.coe_le_coe_iff, EReal.toReal_coe, mul_neg, integral_neg, neg_le_neg_iff] at a b
  simpa only [EReal.toReal_coe] using a.antisymm b

lemma vanishes (h : Both D u) (z : Cn n) (hz : z ∈ D) (v : Cn n) :
    traceH u z v = 0 := by
  by_cases hv : v = 0
  · simp [traceH, hv]
  have hc := smoothBoth h
  have a := (traceCriterion h.1.1 hc).mp h.1 z hz v hv
  have b := (traceCriterion h.1.1 hc.neg).mp h.2 z hz v hv
  apply le_antisymm _ a
  have eq : fderiv ℝ (-u) = -fderiv ℝ u := funext fun _ => fderiv_neg
  change 0 ≤ traceH (-u) z v at b
  unfold traceH Hess at b ⊢
  rw [eq, fderiv_neg] at b
  simp only [neg_apply] at b
  linarith

/-- Polarizing the zero Levi trace at x + i y gives symmetry of the rotated Hessian. -/
lemma closed (h : Both D u) (z : Cn n) (hz : z ∈ D) (x y : Cn n) :
    Hess u z x (I • y) = Hess u z y (I • x) := by
  have hs := ((smoothBoth h).contDiffAt (h.1.1.mem_nhds hz)).isSymmSndFDerivAt (by simp)
  have a := vanishes h z hz (x + I • y)
  have b := vanishes h z hz x
  have c := vanishes h z hz (I • y)
  simp only [traceH, Hess, smul_add, smul_smul, I_mul_I, neg_one_smul,
    map_add, add_apply, map_neg, neg_apply] at a b c
  unfold Hess
  linarith [hs x (I • y), hs y (I • x)]

def J : Cn n →L[ℝ] Cn n := I • ContinuousLinearMap.id ℝ (Cn n)

def form (u : Cn n → ℝ) (z : Cn n) := (fderiv ℝ u z).comp J

/-- A convex thickening of each radial segment suffices to differentiate the same
segment integral at every endpoint. -/
lemma primitive (ho : IsOpen D) (hu : ContDiffOn ℝ 2 u D)
    (hs : ∀ z ∈ D, ∀ x y, Hess u z x (I • y) = Hess u z y (I • x))
    (p : Cn n) (hp : StarConvex ℝ p D) :
    ∃ g, ∀ z ∈ D, HasFDerivAt g (form u z) z := by
  let T := (ContinuousLinearMap.compL ℝ (Cn n) (Cn n) ℝ).flip J
  have hd (z) (hz : z ∈ D) : HasFDerivAt (form u) (T.comp (Hess u z)) z := by
    have hu' := (hu.contDiffAt (ho.mem_nhds hz)).fderiv_right (m := 1) (by norm_num)
    exact T.hasFDerivAt.comp z (hu'.differentiableAt (by decide)).hasFDerivAt
  refine ⟨fun z => curveIntegral (form u) (Path.segment p z), fun z hz => ?_⟩
  have hk : IsCompact (segment ℝ p z) := by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨δ,hδ,hsub⟩ := hk.exists_thickening_subset_open ho
    (hp.segment_subset hz)
  have ha : p ∈ thickening δ (segment ℝ p z) :=
    mem_thickening_iff.mpr ⟨p, left_mem_segment .., by simpa using hδ⟩
  have hb : z ∈ thickening δ (segment ℝ p z) :=
    mem_thickening_iff.mpr ⟨z, right_mem_segment .., by simpa using hδ⟩
  exact (((convex_segment p z).thickening δ).hasFDerivWithinAt_curveIntegral_segment_of_hasFDerivWithinAt_symmetric
    (fun w hw => (hd w (hsub hw)).hasFDerivWithinAt)
    (fun w hw x _ y _ => hs w (hsub hw) x y) ha hb).hasFDerivAt (isOpen_thickening.mem_nhds hb)

lemma potential (ho : IsOpen D) (hu : ContDiffOn ℝ 2 u D)
    (hs : ∀ z ∈ D, ∀ x y, Hess u z x (I • y) = Hess u z y (I • x))
    (p : Cn n) (hp : StarConvex ℝ p D) :
    ∃ f, HolomorphicOn f D ∧ ∀ w ∈ D, u w = (f w).re := by
  obtain ⟨g,hg⟩ := primitive ho hu hs p hp
  refine ⟨fun z => ↑(u z) - I * ↑(g z), (holomorphicIff ho).mpr ?_, fun w _ => by simp⟩
  intro z hz
  have du := ((hu.contDiffAt (ho.mem_nhds hz)).differentiableAt (by decide)).hasFDerivAt
  have hd := (ofRealCLM.hasFDerivAt.comp z du).sub
    ((ofRealCLM.hasFDerivAt.comp z (hg z hz)).const_mul I)
  have hh := hasFDerivAt_of_restrictScalars ℝ
    (f' := StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ u z)) hd
    (by apply ContinuousLinearMap.ext; intro v; rfl)
  exact hh.differentiableAt.differentiableWithinAt

lemma ofLines (ho : IsOpen D) (hc : ContinuousOn u D)
    (hh : ∀ a v : Cn n, ∀ t : ℂ, a + t • v ∈ D →
      HarmonicAt (fun s : ℂ => u (a + s • v)) t) :
    IsPlurisubharmonicOn D (fun z => (u z : EReal)) := by
  refine ⟨ho, ⟨(continuous_coe_real_ereal.comp_continuousOn hc).upperSemicontinuousOn,
    fun _ _ => EReal.coe_ne_top _⟩, ?_⟩
  intro a v _ L t _
  have hl : Continuous L := by unfold L; fun_prop
  have harm : HarmonicOnNhd (u ∘ L) (connectedComponentIn (L ⁻¹' D) t) :=
    fun s hs => hh a v s (connectedComponentIn_subset (L ⁻¹' D) t hs)
  exact (subharmonic_iff_laplacian_nonneg (ho.preimage hl).connectedComponentIn
    harm.contDiffOn).mpr fun s hs => (harm s hs).2.eq_of_nhds.ge

lemma converse (ho : IsOpen D)
    (h : ∀ z ∈ D, ∃ U : Set (Cn n), z ∈ U ∧ IsOpen U ∧ U ⊆ D ∧
      ∃ f, HolomorphicOn f U ∧ ∀ w ∈ U, u w = (f w).re) : Both D u := by
  have hc : ContinuousOn u D := by
    intro z hz
    obtain ⟨U,hzU,hU,_,f,hf,he⟩ := h z hz
    have c := ((holomorphicIff hU).mp hf).continuousOn.continuousAt (hU.mem_nhds hzU)
    apply ContinuousAt.continuousWithinAt
    exact (continuous_re.continuousAt.comp c).congr
      (Filter.eventuallyEq_of_mem (hU.mem_nhds hzU) fun w hw => (he w hw).symm)
  have hh (a v : Cn n) (t : ℂ) (ht : a + t • v ∈ D) :
      HarmonicAt (fun s : ℂ => u (a + s • v)) t := by
    obtain ⟨U,htU,hU,_,f,hf,he⟩ := h _ ht
    let L := fun s : ℂ => a + s • v
    have hl : Differentiable ℂ L := by unfold L; fun_prop
    have ha : AnalyticOnNhd ℂ (f ∘ L) (L ⁻¹' U) :=
      (((holomorphicIff hU).mp hf).comp hl.differentiableOn
        (mapsTo_preimage _ _)).analyticOnNhd (hU.preimage hl.continuous)
    refine (harmonicAt_congr_nhds (f₂ := fun s => (f (L s)).re) ?_).mpr
      (ha t htU).harmonicAt_re
    filter_upwards [(hU.preimage hl.continuous).mem_nhds (show t ∈ L ⁻¹' U from htU)]
      with s hs using he (L s) hs
  exact ⟨ofLines ho hc hh, ofLines (u := -u) ho hc.neg fun a v t ht => (hh a v t ht).neg⟩

end Pluri
open Pluri

theorem pluriharmonic : Expected.pluriharmonic := by
  intro n D u ho both
  refine ⟨⟨?_, converse ho⟩, fun h => potential ho (smoothBoth h) (closed h)⟩
  intro h z hz
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp ho z hz
  refine ⟨ball z r, mem_ball_self hr, isOpen_ball, hs,
    potential isOpen_ball ((smoothBoth h).mono hs)
      (fun w hw => closed h w (hs hw)) z ?_⟩
  exact (convex_ball z r).starConvex (mem_ball_self hr)

end FourVolumes.AN05
