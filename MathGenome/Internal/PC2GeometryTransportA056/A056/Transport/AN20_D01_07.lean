import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_D01_07
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
open scoped RealInnerProductSpace Topology
open Filter
namespace A056.DualModulus
open OTPotential
variable {n : ℕ} {K : Set (E n)} {v : E n → EReal} {q c : ℝ}
variable {x y z w : E n}

private lemma finEq (h : y ∈ finiteDomain v) : v y = (realPart v y : EReal) :=
  (EReal.coe_toReal h.2 h.1).symm

private lemma attain (D : Data K v q c) (x : E n) : ∃ y, Minimizes v x y := by
  have mem : ∀ a ∈ finiteDomain v, a ∈ K := fun a ha =>
    by_contra fun h => ha.2 (D.outside a h)
  obtain ⟨a, ha⟩ := D.proper
  have hcont : Continuous (fun z : E n => ((-⟪x,z⟫ : ℝ) : EReal)) :=
    continuous_coe_real_ereal.comp (continuous_const.inner continuous_id).neg
  have hl := D.lsc.add' hcont.continuousOn.lowerSemicontinuousOn
    (fun z _ => EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _)))
  obtain ⟨y, hy, hm⟩ := hl.exists_isMinOn ⟨a, mem a ha⟩ D.compact
  have cmp (z) (hz : z ∈ finiteDomain v) :
      v y + ((-⟪x,y⟫ : ℝ) : EReal) ≤ ((realPart v z - ⟪x,z⟫ : ℝ) : EReal) := by
    rw [sub_eq_add_neg, EReal.coe_add, ← finEq hz]
    exact hm (mem z hz)
  have hf : y ∈ finiteDomain v := by
    refine ⟨D.noBot _, fun ht => ?_⟩
    have h := cmp a ha
    rw [ht, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at h
    exact EReal.coe_ne_top _ (top_le_iff.mp h)
  refine ⟨y, hf, fun z hz => EReal.coe_le_coe_iff.mp ?_⟩
  rw [sub_eq_add_neg, EReal.coe_add, ← finEq hf]
  exact cmp z hz

private lemma value (D : Data K v q c) (h : Minimizes v x y) :
    conjugate v x = ((⟪x,y⟫ - realPart v y : ℝ) : EReal) := by
  unfold conjugate
  apply le_antisymm
  · refine iSup_le fun z => ?_
    by_cases ht : v z = ⊤
    · rw [ht, EReal.sub_top]
      exact bot_le
    have hz : z ∈ finiteDomain v := ⟨D.noBot _, ht⟩
    rw [finEq hz, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    linarith [h.2 z hz]
  · rw [EReal.coe_sub, ← finEq h.1]
    exact le_iSup (fun z => (⟪x,z⟫ : EReal) - v z) y

private lemma support (D : Data K v q c) (h : Minimizes v x y)
    (z) (hz : z ∈ finiteDomain v) :
    realPart v y + ⟪x,z-y⟫ + c*‖z-y‖^q ≤ realPart v z := by
  rw [norm_sub_rev z y, inner_sub_right]
  have lim : Continuous (fun t : ℝ =>
      realPart v y + (⟪x,z⟫ - ⟪x,y⟫) + c*(1-t)*‖y-z‖^q) := by fun_prop
  suffices hh : realPart v y + (⟪x,z⟫ - ⟪x,y⟫) + c*(1-(0:ℝ))*‖y-z‖^q ≤ realPart v z by
    simpa using hh
  apply le_of_tendsto (lim.continuousAt.continuousWithinAt (s := Set.Ioi 0))
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with t ht
  have hc := D.chord y h.1 z hz t ht.1 ht.2
  have hf : (1-t) • y + t • z ∈ finiteDomain v :=
    ⟨D.noBot _, (hc.trans_lt (EReal.coe_lt_top _)).ne⟩
  rw [finEq hf, EReal.coe_le_coe_iff] at hc
  have hm := h.2 _ hf
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right] at hm
  apply le_of_mul_le_mul_left _ ht.1
  linarith only [hc, hm]

private lemma modulus (D : Data K v q c) (h : Minimizes v x y) (g : Minimizes v w z) :
    ‖y-z‖ ≤ (2*c)^(-(1/(q-1))) * ‖x-w‖^(1/(q-1)) := by
  have hc := D.pos
  have he : 0 < q-1 := by linarith [D.degree]
  by_cases hy : y = z
  · rw [hy, sub_self, norm_zero]
    positivity
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
  have a := support D h z g.1
  have b := support D g y h.1
  rw [norm_sub_rev z y, inner_sub_right] at a
  rw [inner_sub_right] at b
  have cs := real_inner_le_norm (x-w) (y-z)
  rw [inner_sub_left, inner_sub_right, inner_sub_right] at cs
  have cmp : ‖y-z‖^(q-1) ≤ ‖x-w‖/(2*c) := by
    rw [Real.rpow_sub_one hp.ne', div_le_div_iff₀ hp (by positivity : 0 < 2*c)]
    linarith only [a,b,cs]
  have hr := Real.rpow_le_rpow (by positivity) cmp (inv_nonneg.mpr he.le)
  rw [Real.rpow_rpow_inv hp.le he.ne', Real.div_rpow (norm_nonneg _) (by positivity)] at hr
  rw [one_div, Real.rpow_neg (by positivity), mul_comm (_⁻¹ : ℝ), ← div_eq_mul_inv]
  exact hr

private lemma grad (D : Data K v q c) (h : Minimizes v x y) :
    OTPotential.HasGradientAt (conjugate v) y x := by
  have full : finiteDomain (conjugate v) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro w
    obtain ⟨z,g⟩ := attain D w
    change conjugate v w ≠ ⊥ ∧ conjugate v w ≠ ⊤
    rw [value D g]
    exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
  refine ⟨by rw [full, interior_univ]; exact Set.mem_univ _, ?_⟩
  rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have he : 0 < 1/(q-1) := by have := D.degree; exact one_div_pos.mpr (by linarith)
  have lim : ContinuousAt (fun w : E n =>
      (2*c)^(-(1/(q-1))) * ‖w-x‖^(1/(q-1))) x :=
    continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).norm.rpow_const (.inr he.le))
  have small := lim.eventually (gt_mem_nhds (show
      (2*c)^(-(1/(q-1))) * ‖x-x‖^(1/(q-1)) < ε by
        rw [sub_self, norm_zero, Real.zero_rpow he.ne', mul_zero]; exact hε))
  filter_upwards [small] with w hw
  obtain ⟨z,g⟩ := attain D w
  have near : ‖z-y‖ ≤ ε := (modulus D g h).trans (le_of_lt hw)
  have cs := (real_inner_le_norm (z-y) (w-x)).trans
    (mul_le_mul_of_nonneg_right near (norm_nonneg _))
  rw [inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_comm w z, real_inner_comm x z, real_inner_comm w y, real_inner_comm x y] at cs
  rw [Real.norm_eq_abs, inner_sub_right, real_inner_comm w y, real_inner_comm x y]
  simp only [OTPotential.realPart, value D g, value D h, EReal.toReal_coe]
  change |⟪w,z⟫ - realPart v z - (⟪x,y⟫ - realPart v y) - (⟪w,y⟫ - ⟪x,y⟫)| ≤ _
  rw [abs_of_nonneg (by linarith only [g.2 y h.1] :
    0 ≤ ⟪w,z⟫ - realPart v z - (⟪x,y⟫ - realPart v y) - (⟪w,y⟫ - ⟪x,y⟫))]
  linarith only [cs, h.2 z g.1]

theorem dualCriterion :
  ∀ {n : ℕ} {K : Set (E n)} {v : E n → EReal} {q c : ℝ}, Data K v q c →
    (∀ x, ∃! y, Minimizes v x y) ∧
    (∀ x y, Minimizes v x y →
      conjugate v x = ((⟪x,y⟫ - realPart v y : ℝ) : EReal) ∧
      (∀ z ∈ finiteDomain v, realPart v y + ⟪x,z-y⟫ + c*‖z-y‖^q ≤ realPart v z) ∧
      OTPotential.HasGradientAt (conjugate v) y x ∧ OTPotential.gradient (conjugate v) x = y) ∧
    (∀ x, OTPotential.DifferentiableAt (conjugate v) x) ∧
    (∀ x w, Bound (conjugate v) q c x w) ∧
    (∀ Ω : Set (E n), ∀ x ∈ closure Ω, ∀ w ∈ closure Ω, Bound (conjugate v) q c x w) := by
  intro n K v q c D
  have eq (x y : E n) (h : Minimizes v x y) : OTPotential.gradient (conjugate v) x = y :=
    (grad D h).2.gradient
  have bound (x w : E n) : Bound (conjugate v) q c x w := by
    obtain ⟨y,h⟩ := attain D x
    obtain ⟨z,g⟩ := attain D w
    rw [Bound, eq x y h, eq w z g]
    exact modulus D h g
  refine ⟨?_, fun x y h => ⟨value D h, support D h, grad D h, eq x y h⟩, ?_,
    bound, fun _ x _ w _ => bound x w⟩
  · intro x
    obtain ⟨y,h⟩ := attain D x
    exact ⟨y,h,fun z g => (eq x z g).symm.trans (eq x y h)⟩
  · intro x
    obtain ⟨y,h⟩ := attain D x
    exact ⟨(grad D h).1, (grad D h).2.differentiableAt⟩

end A056.DualModulus
