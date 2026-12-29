import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.InverseContour
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.ContourData
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.GevreyData
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.LinearCombination

noncomputable section
open MeasureTheory Set Filter Complex
open scoped Real Topology Interval
namespace JointExpansions.AN15.Watson

def reciprocal := InverseSpec.reciprocal
def kernel := InverseSpec.kernel
def transform := InverseSpec.transform

variable {F : ℂ → ℂ} {R L M C α β θ η r₀ : ℝ} {s : ℂ}

private lemma dirNorm (θ : ℝ) : ‖direction θ‖ = 1 := by
  rw [direction, mul_comm, norm_exp_ofReal_mul_I]

private lemma ptNorm {t : ℝ} (ht : 0 < t) (θ : ℝ) : ‖point t θ‖ = t := by
  rw [point, norm_mul, dirNorm, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos ht]

private def Good (F : ℂ → ℂ) (R α C : ℝ) : Prop :=
  1 ≤ R ∧ 0 ≤ C ∧ ∀ t ≥ R, ∀ θ : ℝ, |θ| ≤ α →
    DifferentiableAt ℂ (reciprocal F) (point t θ) ∧ ‖reciprocal F (point t θ)‖ * t ≤ C

private lemma good_of_gevrey {a : ℕ → ℂ} (hr : 0 < r₀) (ha : α < angle η)
    (hf : ∀ z ∈ SectorSpec.openSector (Iio r₀) 0 (angle η), DifferentiableAt ℂ F z)
    (hg : GevreySpec.UniformGevreyOne (SectorSpec.closedSector (Iio r₀) 0 α) F a) :
    ∃ R C, 1 / r₀ < R ∧ Good F R α C := by
  obtain ⟨A,D,r,hA,hD,hp,hg⟩ := hg
  obtain ⟨R,hR⟩ := exists_gt (max 1 (max (1/r₀) (1/r)))
  simp only [max_lt_iff] at hR
  refine ⟨R, A*D + ‖a 0‖, hR.2.1, hR.1.le, by positivity, ?_⟩
  intro t ht θ hθ
  have ht1 := hR.1.trans_le ht
  have ht0 : 0 < t := by linarith
  have h₀ : 1/t < r₀ := (div_lt_iff₀ ht0).2 (by
    rw [mul_comm]; exact (div_lt_iff₀ hr).1 (hR.2.1.trans_le ht))
  have h₁ : 1/t < r := (div_lt_iff₀ ht0).2 (by
    rw [mul_comm]; exact (div_lt_iff₀ hp).1 (hR.2.2.trans_le ht))
  have he : 1 / point t θ = SectorSpec.polarPoint (1/t) (-θ) := by
    simp [point, direction, SectorSpec.polarPoint, Complex.exp_neg, mul_comm]
  have hn : ‖1 / point t θ‖ = 1/t := by rw [norm_div, norm_one, ptNorm ht0]
  have hnz : point t θ ≠ 0 := norm_pos_iff.mp ((ptNorm ht0 θ).symm ▸ ht0 : 0 < ‖point t θ‖)
  have hpos : 0 < 1/t := by positivity
  constructor
  · have hd := hf (1 / point t θ) ⟨1/t, h₀, hpos, -θ, by
      change |-θ - 0| < _
      simpa using hθ.trans_lt ha, he⟩
    exact (hd.comp (point t θ) (differentiableAt_const (1 : ℂ) |>.div differentiableAt_id hnz)).div
      differentiableAt_id hnz
  · have hb := hg 1 le_rfl (1 / point t θ) ⟨1/t, h₀, hpos, -θ, by
      change |-θ - 0| ≤ _
      simpa using hθ, he⟩ (hn.symm ▸ hpos) (hn.symm ▸ h₁)
    simp [ptNorm ht0] at hb
    rw [reciprocal, InverseSpec.reciprocal, norm_div, ptNorm ht0, div_mul_cancel₀ _ ht0.ne']
    apply (norm_le_norm_sub_add (F (1 / point t θ)) (a 0)).trans
    refine add_le_add ?_ le_rfl
    rw [one_div]
    exact hb.trans (mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ ht1.le))

private lemma decay (hb : β < π / 2) (hs : s ∈ SectorSpec.openSector univ 0 β) :
    (s * direction (-(angle β))).re < 0 ∧ (s * direction (angle β)).re < 0 := by
  obtain ⟨r,_,hr,u,hu,rfl⟩ := hs
  change |u - 0| < β at hu
  rw [sub_zero, abs_lt] at hu
  have eq (v : ℝ) : (SectorSpec.polarPoint r u * direction v).re = r * Real.cos (u+v) := by
    rw [SectorSpec.polarPoint, direction, mul_assoc, ← Complex.exp_add, ← mul_add,
      ← ofReal_add, mul_comm I, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
  rw [eq, eq, ← Real.cos_neg (u + -angle β)]
  unfold angle
  constructor <;> apply mul_neg_of_pos_of_neg hr <;>
    apply Real.cos_neg_of_pi_div_two_lt_of_lt <;> linarith

private lemma param {S : Set ℝ} {U : Set ℂ} {p q : ℝ → ℂ} {b : ℝ → ℝ}
    (hS : MeasurableSet S) (hU : U ∈ 𝓝 s)
    (hp : ContinuousOn p S) (hq : ContinuousOn q S)
    (hg : ∀ t ∈ S, DifferentiableAt ℂ (reciprocal F) (p t))
    (hn : ∀ t ∈ S, 1 ≤ ‖p t‖)
    (hb : IntegrableOn b S volume)
    (h : ∀ t ∈ S, ∀ x ∈ U,
      Real.exp (x * p t).re * (‖reciprocal F (p t)‖ * ‖p t‖) * ‖q t‖ ≤ b t) :
    IntegrableOn (fun t => kernel F s (p t) * q t) S volume ∧
    DifferentiableAt ℂ (fun x => ∫ t in S, kernel F x (p t) * q t) s := by
  let K := fun (x : ℂ) t => kernel F x (p t) * q t
  have hc (x : ℂ) : ContinuousOn (K x) S := by
    exact (((continuousOn_const.mul hp).cexp).mul
      (fun t ht => (hg t ht).continuousAt.comp_continuousWithinAt (hp t ht))).mul hq
  have hd (t : ℝ) (x : ℂ) : HasDerivAt (fun y => K y t) (K x t * p t) x := by
    dsimp [K, kernel, InverseSpec.kernel]
    convert ((((hasDerivAt_id' x).mul_const (p t)).cexp).mul_const
      (InverseSpec.reciprocal F (p t))).mul_const (q t) using 1
    ring
  have bd (t) (ht : t ∈ S) (x) (hx : x ∈ U) : ‖K x t * p t‖ ≤ b t := by
    dsimp [K, kernel, InverseSpec.kernel, reciprocal] at *
    simp only [norm_mul, Complex.norm_exp]
    convert h t ht x hx using 1
    ring
  have hi : IntegrableOn (K s) S volume := by
    refine Integrable.mono' hb ((hc s).aestronglyMeasurable hS) ?_
    filter_upwards [ae_restrict_mem (μ := volume) hS] with t ht
    apply le_trans _ (bd t ht s (mem_of_mem_nhds hU))
    rw [norm_mul (K s t) (p t)]
    exact le_mul_of_one_le_right (norm_nonneg (K s t)) (hn t ht)
  refine ⟨hi, (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := K) (F' := fun x t => K x t * p t) hU
    (.of_forall fun x => (hc x).aestronglyMeasurable hS) hi
    (((hc s).mul hp).aestronglyMeasurable hS) ?_ hb ?_).2.differentiableAt⟩
  · filter_upwards [ae_restrict_mem (μ := volume) hS] with t ht using bd t ht
  · exact .of_forall fun t x _ => hd t x

private lemma ray (g : Good F R α C) (hl : R ≤ L) (ha : |θ| ≤ α)
    (hs : (s * direction θ).re < 0) :
    IntegrableOn (rayForm θ (kernel F s)) (Ioi L) volume ∧
    DifferentiableAt ℂ (fun x => ∫ t in Ioi L, rayForm θ (kernel F x) t) s := by
  obtain ⟨c, hc, hc'⟩ := exists_between hs
  have hu : {x : ℂ | (x * direction θ).re < c} ∈ 𝓝 s :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds hc
  have hr (t) (ht : t ∈ Ioi L) : R ≤ t := hl.trans (le_of_lt ht)
  have hp (t) (ht : t ∈ Ioi L) : 0 < t := lt_of_lt_of_le zero_lt_one (g.1.trans (hr t ht))
  refine param (F := F) (p := fun t => point t θ) (q := fun _ => direction θ)
    measurableSet_Ioi hu (by unfold point; fun_prop) continuousOn_const
    (fun t ht => (g.2.2 t (hr t ht) θ ha).1)
    (fun t ht => by rw [ptNorm (hp t ht)]; exact g.1.trans (hr t ht))
    ((integrableOn_exp_mul_Ioi hc' L).mul_const C) ?_
  intro t ht x hx
  change (x * direction θ).re < c at hx
  rw [ptNorm (hp t ht), dirNorm, mul_one, point, mul_left_comm x, mul_re, ofReal_re,
    ofReal_im, zero_mul, sub_zero, mul_comm t]
  exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hx.le (hp t ht).le))
    (g.2.2 t (hr t ht) θ ha).2 (by have := hp t ht; positivity) (by positivity)

private lemma arc (g : Good F R α C) (hl : R ≤ L) (ha : 0 ≤ α) (s : ℂ) :
    IntervalIntegrable (arcForm L (kernel F s)) volume (-α) α ∧
    DifferentiableAt ℂ (fun x => ∫ t in (-α)..α, arcForm L (kernel F x) t) s := by
  have hL := g.1.trans hl
  have hp := zero_lt_one.trans_le hL
  have hu : {x : ℂ | ‖x‖ < ‖s‖ + 1} ∈ 𝓝 s :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds (by simp)
  have hi : IntegrableOn (fun _ : ℝ => Real.exp ((‖s‖ + 1)*L) * C * L)
      (Ioc (-α) α) volume := continuousOn_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have ht (t) (h : t ∈ Ioc (-α) α) := abs_le.mpr ⟨h.1.le,h.2⟩
  simp only [intervalIntegrable_iff_integrableOn_Ioc_of_le (neg_le_self ha),
    intervalIntegral.integral_of_le (neg_le_self ha)]
  refine param (F := F) (p := point L) (q := fun t => I * point L t)
    measurableSet_Ioc hu (by unfold point direction; fun_prop)
    (by unfold point direction; fun_prop)
    (fun t h => (g.2.2 L hl t (ht t h)).1)
    (fun t h => by rw [ptNorm hp]; exact hL) hi ?_
  intro t h x hx
  rw [norm_mul I, norm_I, one_mul, ptNorm hp]
  refine mul_le_mul_of_nonneg_right (mul_le_mul (Real.exp_le_exp.mpr ?_)
    (g.2.2 L hl t (ht t h)).2 (by positivity) (by positivity)) hp.le
  apply (re_le_norm _).trans
  rw [norm_mul, ptNorm hp]
  exact mul_le_mul_of_nonneg_right (le_of_lt hx) hp.le

private def total (F : ℂ → ℂ) (α L : ℝ) (s : ℂ) :=
  -(∫ t in Ioi L, rayForm (-α) (kernel F s) t) +
    (∫ t in (-α)..α, arcForm L (kernel F s) t) +
    (∫ t in Ioi L, rayForm α (kernel F s) t)

private lemma eval_total (g : Good F R (angle β) C) (hl : R ≤ L)
    (hb : 0 < β) (hb' : β < π/2) (hd : (s * direction (-angle β)).re < 0) (hu : (s * direction (angle β)).re < 0) :
    HasWatsonIntegral β L (kernel F s) (total F (angle β) L s) ∧
    DifferentiableAt ℂ (total F (angle β) L) s := by
  have ha : 0 ≤ angle β := by unfold angle; positivity
  obtain ⟨il,dl⟩ := ray g hl (by rw [abs_neg, abs_of_nonneg ha]) hd
  obtain ⟨iu,du⟩ := ray g hl (by rw [abs_of_nonneg ha]) hu
  obtain ⟨ia,da⟩ := arc g hl ha s
  refine ⟨⟨hb,hb',zero_lt_one.trans_le (g.1.trans hl),?_,ia,?_,_,_,?_,
    intervalIntegral_tendsto_integral_Ioi L iu tendsto_id, rfl⟩,(dl.neg.add da).add du⟩
  · intro M hM
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hM).2
      (il.mono_set Ioc_subset_Ioi_self)).symm
  · intro M hM
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hM).2
      (iu.mono_set Ioc_subset_Ioi_self)
  · simpa only [intervalIntegral.integral_symm L, neg_neg, id_eq] using
      (intervalIntegral_tendsto_integral_Ioi L il tendsto_id).neg

private lemma expPoint (x y : ℝ) : Complex.exp (x + y * I) = point (Real.exp x) y := by
  rw [Complex.exp_add, point, ofReal_exp, direction, mul_comm I]

private lemma deform {f : ℂ → ℂ} (hL : 0 < L) (hm : L ≤ M) (ha : 0 ≤ α)
    (hf : ∀ t ≥ L, ∀ θ : ℝ, |θ| ≤ α → DifferentiableAt ℂ f (point t θ)) :
    (∫ t in L..M, rayForm (-α) f t) - (∫ t in L..M, rayForm α f t) +
    (∫ θ in (-α)..α, arcForm M f θ) - (∫ θ in (-α)..α, arcForm L f θ) = 0 := by
  let a := Real.log L
  let b := Real.log M
  have hab : a ≤ b := Real.log_le_log hL hm
  have ea : Real.exp a = L := Real.exp_log hL
  have eb : Real.exp b = M := Real.exp_log (hL.trans_le hm)
  let k := fun z : ℂ => f (Complex.exp z) * Complex.exp z
  have hx {x : ℝ} (h : x ∈ [[a,b]]) : L ≤ Real.exp x := by
    rw [uIcc_of_le hab] at h
    exact ea ▸ Real.exp_le_exp.mpr h.1
  have rect := integral_boundary_rect_eq_zero_of_differentiableOn k ⟨a,-α⟩ ⟨b,α⟩ (by
    intro z hz
    have hy : z.im ∈ [[-α,α]] := hz.2
    rw [uIcc_of_le (neg_le_self ha)] at hy
    have hd : DifferentiableAt ℂ f (Complex.exp z) := by
      have e := hf _ (hx (x := z.re) hz.1) z.im (abs_le.mpr hy)
      rwa [← expPoint, re_add_im] at e
    exact ((hd.comp z (Complex.differentiable_exp z)).mul
      (Complex.differentiable_exp z)).differentiableWithinAt)
  have hor (y : ℝ) (hy : |y| ≤ α) :
      (∫ x : ℝ in a..b, k (x + y * I)) = ∫ t in L..M, rayForm y f t := by
    have hc : ContinuousOn (rayForm y f) (Real.exp '' [[a,b]]) := by
      rintro _ ⟨x,hx',rfl⟩
      exact ((hf _ (hx hx') y hy).continuousAt.comp_continuousWithinAt
        (f := fun t => point t y) (by unfold point; fun_prop)).mul continuousWithinAt_const
    have he := intervalIntegral.integral_deriv_smul_comp' (a := a) (b := b)
      (fun x _ => Real.hasDerivAt_exp x) Real.continuous_exp.continuousOn hc
    rw [ea, eb] at he
    rw [← he]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [k, expPoint, Function.comp_apply, rayForm, Complex.real_smul, point]
    ring
  have ver (x : ℝ) :
      I • (∫ y : ℝ in (-α)..α, k (x + y * I)) =
      ∫ y in (-α)..α, arcForm (Real.exp x) f y := by
    rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y _
    simp only [k, expPoint, arcForm]
    ring
  change (∫ x : ℝ in a..b, k (x + (↑(-α) : ℂ) * I)) -
    (∫ x : ℝ in a..b, k (x + α * I)) + I • (∫ y : ℝ in (-α)..α, k (b + y * I)) -
    I • (∫ y : ℝ in (-α)..α, k (a + y * I)) = 0 at rect
  rwa [hor (-α) (by simp [abs_of_nonneg ha]), hor α (abs_of_nonneg ha).le,
    ver, ver, ea, eb] at rect

private lemma split_ray {f : ℝ → ℂ} (hi : IntegrableOn f (Ioi L) volume) (h : L ≤ M) :
    (∫ t in Ioi L, f t) = (∫ t in L..M, f t) + ∫ t in Ioi M, f t := by
  rw [intervalIntegral.integral_of_le h, ← Ioc_union_Ioi_eq_Ioi h]
  exact setIntegral_union (s := Ioc L M) (t := Ioi M) (disjoint_left.2 fun _ hx hy => (not_lt_of_ge hx.2) hy)
    measurableSet_Ioi (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi h))

private lemma total_eq (g : Good F R α C) (hl : R ≤ L) (ha : 0 ≤ α)
    (hd : (s * direction (-α)).re < 0) (hu : (s * direction α).re < 0) :
    total F α R s = total F α L s := by
  have il := (ray g le_rfl (by rw [abs_neg, abs_of_nonneg ha]) hd).1
  have iu := (ray g le_rfl (by rw [abs_of_nonneg ha]) hu).1
  have he := deform (f := kernel F s) (zero_lt_one.trans_le g.1) hl ha (by
    intro t ht θ hθ
    exact ((differentiableAt_const s |>.mul differentiableAt_id).cexp).mul
      (g.2.2 t ht θ hθ).1)
  unfold total
  rw [split_ray il hl, split_ray iu hl]
  linear_combination -he

theorem inverseContour : InverseSpec.inverseContourType := by
  intro η r₀ β F a _ hη hr hf hg hb hβ
  have hβ' := hβ.trans hη
  have ha : 0 < angle β := by unfold angle; positivity
  have ha' : angle β < angle η := by unfold angle; linarith
  obtain ⟨R,C,hR,g⟩ := good_of_gevrey hr ha' hf (hg _ ha ha')
  refine ⟨R,hR,?_⟩
  intro L hl s hs
  obtain ⟨hd,hu⟩ := decay hβ' hs
  obtain ⟨hi,ht⟩ := eval_total g hl hb hβ' hd hu
  have eq (M : ℝ) (hm : R ≤ M) (x : ℂ)
      (h₁ : (x * direction (-angle β)).re < 0) (h₂ : (x * direction (angle β)).re < 0) :
      InverseSpec.transform F β M x = (2 * π * I : ℂ)⁻¹ * total F (angle β) M x :=
    congrArg ((2 * π * I : ℂ)⁻¹ * ·) (eval_total g hm hb hβ' h₁ h₂).1.integral_eq
  refine ⟨?_,?_,?_⟩
  · change HasWatsonIntegral β L (kernel F s) (watsonIntegral β L (kernel F s))
    rwa [hi.integral_eq]
  · have ev (θ : ℝ) (h : (s * direction θ).re < 0) :
        ∀ᶠ x : ℂ in 𝓝 s, (x * direction θ).re < 0 :=
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds h
    refine (ht.const_mul (2 * π * I : ℂ)⁻¹).congr_of_eventuallyEq ?_
    filter_upwards [ev _ hd, ev _ hu] with x hx hy using eq L hl x hx hy
  · intro M hm
    rw [eq L hl s hd hu, eq M hm s hd hu, ← total_eq g hl ha.le hd hu,
      ← total_eq g hm ha.le hd hu]

end JointExpansions.AN15.Watson
