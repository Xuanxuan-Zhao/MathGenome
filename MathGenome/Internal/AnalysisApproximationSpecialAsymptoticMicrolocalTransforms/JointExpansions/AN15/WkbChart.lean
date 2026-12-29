import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.WkbChart
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

noncomputable section
open Set
namespace JointExpansions.AN15.WKB

variable {a b : ℝ} {q : ℝ → ℝ}

private lemma sign_fixed (hab : a < b) (hq : ContinuousOn q (Icc a b))
    (hn : ∀ x ∈ Icc a b, 0 < |q x|) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ (∀ x ∈ Icc a b, q x = σ * |q x|) ∧
      EqOn (fun x => |q x|) (fun x => σ * q x) (Icc a b) := by
  have ha := left_mem_Icc.mpr hab.le
  have nozero : (0 : ℝ) ∉ q '' Icc a b := by
    rintro ⟨x,hx,e⟩
    exact (abs_pos.mp (hn x hx)) e
  rcases lt_or_gt_of_ne (abs_pos.mp (hn a ha)) with h|h
  · have neg : ∀ x ∈ Icc a b, q x < 0 := fun x hx => lt_of_not_ge fun he =>
      nozero (isPreconnected_Icc.intermediate_value ha hx hq ⟨h.le,he⟩)
    refine ⟨-1, Or.inr rfl, ?_, ?_⟩ <;> intro x hx <;> simp [abs_of_neg (neg x hx)]
  · have pos : ∀ x ∈ Icc a b, 0 < q x := fun x hx => lt_of_not_ge fun he =>
      nozero (isPreconnected_Icc.intermediate_value hx ha hq ⟨he,h.le⟩)
    refine ⟨1, Or.inl rfl, ?_, ?_⟩ <;> intro x hx <;> simp [abs_of_pos (pos x hx)]

private lemma phase_deriv (hab : a < b) (hc : ContinuousOn (speed q) (Icc a b))
    (x : ℝ) (hx : x ∈ Icc a b) :
    HasDerivWithinAt (phase a q) (speed q x) (Icc a b) x := by
  let f := fun t => speed q (projIcc a b hab.le t)
  have cf : Continuous f := hc.comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) (fun t => (projIcc a b hab.le t).property)
  have eq : EqOn (speed q) f (Icc a b) := by
    intro t ht
    simp [f, projIcc_of_mem hab.le ht]
  have ep : EqOn (phase a q) (fun y => ∫ t in a..y, f t) (Icc a b) := by
    intro y hy
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hy.1]
    exact eq.mono (Icc_subset_Icc le_rfl hy.2)
  rw [eq hx]
  exact (intervalIntegral.integral_hasDerivAt_right (cf.intervalIntegrable a x)
    (cf.stronglyMeasurableAtFilter _ _) cf.continuousAt).hasDerivWithinAt.congr
      (fun _ ht => ep ht) (ep hx)

private lemma transport {s F : ℝ → ℝ} {d : ℝ}
    (hm : StrictMonoOn s (Icc a b)) (hb : BijOn s (Icc a b) (Icc 0 d))
    (hf : ContinuousOn F (Icc a b)) :
    ∃ R : ℝ → ℝ, ContinuousOn R (Icc 0 d) ∧ ∀ x ∈ Icc a b, R (s x) = F x := by
  let e : Icc a b ≃o Icc 0 d :=
    { Equiv.ofBijective _ hb.bijective with
      map_rel_iff' := by
        intro x y
        exact hm.le_iff_le x.property y.property }
  let R := fun t => if ht : t ∈ Icc 0 d then F (e.symm ⟨t, ht⟩) else 0
  refine ⟨R, continuousOn_iff_continuous_domRestrict.mpr ?_, ?_⟩
  · apply ((continuousOn_iff_continuous_domRestrict.mp hf).comp e.symm.continuous).congr
    intro t
    change F (e.symm t) = R t
    dsimp [R]
    rw [dite_eq_left t.property]
  · intro x hx
    dsimp [R]
    rw [dite_eq_left (hb.mapsTo hx)]
    change F (e.symm (e ⟨x,hx⟩)) = _
    rw [e.symm_apply_apply]

private lemma cancel_term {I : Set ℝ} {x : ℝ} (hx : x ∈ I)
    (hu : UniqueDiffWithinAt ℝ I x)
    {m d : ℝ} (hm : HasDerivWithinAt (amplitude q) m I x)
    (hd : HasDerivWithinAt (speed q) d I x)
    (hp : ∀ y ∈ I, 0 < speed q y) :
    2 * m * speed q x + amplitude q x * d = 0 := by
  have e : EqOn (fun _ => (1 : ℝ))
      (fun y => amplitude q y * amplitude q y * speed q y) I := by
    intro y hy
    dsimp [amplitude]
    rw [← mul_inv, ← sq, Real.sq_sqrt (hp y hy).le, inv_mul_cancel₀ (hp y hy).ne']
  have h := (((hm.fun_mul hm).fun_mul hd).congr (fun _ hy => e hy) (e hx)).derivWithin hu
  rw [(hasDerivWithinAt_const x I (1 : ℝ)).derivWithin hu] at h
  apply mul_left_cancel₀ (show amplitude q x ≠ 0 from inv_ne_zero (Real.sqrt_pos.2 (hp x hx)).ne')
  linear_combination -h

private lemma algebra_step (m m' m'' d d' p σ h : ℂ) (W V A : ℂ)
    (hm : m ≠ 0) (hp : p ≠ 0) (hh : h ≠ 0)
    (hc : 2 * m' * d + m * d' = 0) (hd : d^2 = p) :
    (h^2 * (m'' * W + m' * (d * V) +
      ((m' * d + m * d') * V + m * d * (d * A))) = σ * p * (m * W) ↔
    A = (σ / h^2 + -m'' / (m * p)) * W) := by
  have e : m'' * W + m' * (d * V) +
      ((m' * d + m * d') * V + m * d * (d * A)) = m'' * W + m * p * A := by
    linear_combination V * hc + m * A * hd
  rw [e]
  field_simp
  constructor <;> intro he <;> linear_combination he

theorem chart : chartSpec := by
  intro a b c q hab hc hq hl
  let I := Icc a b
  let s := phase a q
  let J := Icc 0 (s b)
  let μ := amplitude q
  let D := speed q
  have hn : ∀ x ∈ I, 0 < |q x| := fun x hx => hc.trans_le (hl x hx)
  obtain ⟨σ,hsig,hsg,he⟩ := sign_fixed hab hq.continuousOn hn
  have hAbs : ContDiffOn ℝ 2 (fun x => |q x|) I :=
    (contDiffOn_const (c := σ) |>.mul hq).congr he
  have hD : ContDiffOn ℝ 2 D I := hAbs.sqrt fun x hx => (hn x hx).ne'
  have pD : ∀ x ∈ I, 0 < D x := fun x hx => Real.sqrt_pos.mpr (hn x hx)
  have hμ : ContDiffOn ℝ 2 μ I :=
    (hD.sqrt fun x hx => (pD x hx).ne').inv fun x hx => (Real.sqrt_pos.mpr (pD x hx)).ne'
  have pμ : ∀ x ∈ I, 0 < μ x := fun x hx => inv_pos.mpr (Real.sqrt_pos.mpr (pD x hx))
  have hs : ∀ x ∈ I, HasDerivWithinAt s (D x) I x := phase_deriv hab hD.continuousOn
  have cs : ContinuousOn s I := fun x hx => (hs x hx).continuousWithinAt
  have sa : s a = 0 := by simp [s, phase]
  have mono : StrictMonoOn s I := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a b) cs
    intro x hx
    have hi := interior_subset hx
    rw [((hs x hi).hasDerivAt (mem_interior_iff_mem_nhds.mp hx)).deriv]
    exact pD x hi
  have sb : 0 < s b := sa ▸ mono (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
  have im : s '' I = J := by
    rw [cs.image_Icc_of_monotoneOn hab.le mono.monotoneOn, sa]
  have bij : BijOn s I J := ⟨mapsTo_iff_image_subset.mpr im.le, mono.injOn, im.ge⟩
  have hu : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hab
  let m := derivWithin μ I
  let n := derivWithin m I
  let d := derivWithin D I
  have cm : ContDiffOn ℝ 1 m I := hμ.derivWithin hu (by norm_num)
  have cn : ContDiffOn ℝ 0 n I := cm.derivWithin hu (by norm_num)
  have pn : ∀ x ∈ I, μ x * |q x| ≠ 0 := fun x hx => (mul_pos (pμ x hx) (hn x hx)).ne'
  obtain ⟨R,cR,hR⟩ := transport mono bij
    (cn.continuousOn.neg.div (hμ.continuousOn.mul hAbs.continuousOn) pn)
  refine ⟨σ,R,hsig,hsg,sa,sb,mono,bij,hs,hμ,pμ,cR,?_,hR,?_⟩
  · simpa only [Real.norm_eq_abs] using isCompact_Icc.exists_bound_of_continuousOn cR
  intro h hh W V A hW hV u
  have hm : ∀ x ∈ I, HasDerivWithinAt μ (m x) I x :=
    fun x hx => (hμ.differentiableOn (by norm_num) x hx).hasDerivWithinAt
  have hd : ∀ x ∈ I, HasDerivWithinAt D (d x) I x :=
    fun x hx => (hD.differentiableOn (by norm_num) x hx).hasDerivWithinAt
  have hm' : ∀ x ∈ I, HasDerivWithinAt m (n x) I x :=
    fun x hx => (cm.differentiableOn one_ne_zero x hx).hasDerivWithinAt
  have hw : ∀ x ∈ I, HasDerivWithinAt (W ∘ s) ((D x : ℂ) * V (s x)) I x := by
    intro x hx
    rw [← Complex.real_smul]
    exact (hW _ (bij.mapsTo hx)).scomp x (hs x hx) bij.mapsTo
  have hv : ∀ x ∈ I, HasDerivWithinAt (V ∘ s) ((D x : ℂ) * A (s x)) I x := by
    intro x hx
    rw [← Complex.real_smul]
    exact (hV _ (bij.mapsTo hx)).scomp x (hs x hx) bij.mapsTo
  let v := fun x => (m x : ℂ) * W (s x) + μ x * (D x : ℂ) * V (s x)
  have du : ∀ x ∈ I, HasDerivWithinAt u (v x) I x := by
    intro x hx
    dsimp [v]
    rw [mul_assoc (μ x : ℂ)]
    exact (hm x hx).ofReal_comp.fun_mul (hw x hx)
  have eu : EqOn (derivWithin u I) v I := fun x hx => (du x hx).derivWithin (hu x hx)
  have dv := fun x (hx : x ∈ I) =>
    (((hm' x hx).ofReal_comp.fun_mul (hw x hx)).add
      (((hm x hx).ofReal_comp.fun_mul (hd x hx).ofReal_comp).fun_mul (hv x hx))).congr
        (f₁ := derivWithin u I) (fun _ hy => eu hy) (eu hx)
  refine ⟨fun x hx => (du x hx).differentiableWithinAt,
    fun x hx => (dv x hx).differentiableWithinAt, ?_⟩
  intro x hx
  rw [(dv x hx).derivWithin (hu x hx), hR x hx]
  have eq : (q x : ℂ) = σ * ((|q x| : ℝ) : ℂ) := by exact_mod_cast hsg x hx
  conv_lhs => rhs; lhs; rw [eq]
  simp only [Pi.div_apply, Pi.neg_apply, Pi.mul_apply, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_mul, Function.comp_apply]
  apply algebra_step
  · exact_mod_cast (pμ x hx).ne'
  · exact_mod_cast (hn x hx).ne'
  · exact_mod_cast hh.ne'
  · exact_mod_cast cancel_term hx (hu x hx) (hm x hx) (hd x hx) pD
  · exact_mod_cast Real.sq_sqrt (abs_nonneg (q x))

end JointExpansions.AN15.WKB
