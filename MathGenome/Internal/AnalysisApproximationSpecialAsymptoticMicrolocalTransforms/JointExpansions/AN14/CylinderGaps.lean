import Mathlib.Analysis.Complex.RealDeriv
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.CylinderGaps
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.FarHankel
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C03_BESSEL_SECOND
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Order.OrderIsoNat
import Mathlib.Data.Set.Card
import Mathlib.Analysis.Analytic.IsolatedZeros
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.FarHankel
open Complex Set Filter
open scoped Real Topology ComplexConjugate
namespace JointExpansions.AN14
open private realFirst from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.CylinderRemoval

private lemma W (ν x : ℝ) (hx : 0 < x) :
    wronskian (besselJ ν) (besselY ν) x ≠ 0 := by
  rw [(bessel_second.2.2.2.2.2.1 ν x (ofReal_mem_slitPlane.mpr hx)).1]
  exact div_ne_zero (by norm_num) (mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
    (ofReal_ne_zero.mpr hx.ne'))

theorem cylinder_simple_conditional : Specs.cylinder_simple := by
  intro ν x hx
  constructor <;> intro h d <;> apply W ν x hx <;> simp [wronskian,h,d]

private lemma dj (ν x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => (besselJ ν t).re) (deriv (besselJ ν) x).re x := by
  have d : DifferentiableAt ℂ (besselJ ν) x :=
    (first_joint (ν,x) (ofReal_mem_slitPlane.mpr hx)).1.comp (x : ℂ)
      (f := fun w => ((ν : ℂ),w)) (by fun_prop)
  exact d.hasDerivAt.real_of_complex

private lemma dy (ν x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => (besselY ν t).re) (deriv (besselY ν) x).re x := by
  have d : DifferentiableAt ℂ (besselY ν) x :=
    (second_joint (ν,x) (ofReal_mem_slitPlane.mpr hx)).1.comp (x : ℂ)
      (f := fun w => ((ν : ℂ),w)) (by fun_prop)
  exact d.hasDerivAt.real_of_complex

private lemma jr (ν x : ℝ) (hx : 0 < x) : (besselJ ν x).re = 0 ↔ besselJ ν x = 0 := by
  rw [← ofReal_eq_zero, conj_eq_iff_re.mp (realFirst ν x hx).1]

private lemma yr (ν x : ℝ) (hx : 0 < x) : (besselY ν x).re = 0 ↔ besselY ν x = 0 := by
  rw [← ofReal_eq_zero, conj_eq_iff_re.mp (second_real ν x hx).1]

private lemma wr (ν x : ℝ) (hx : 0 < x) :
    (deriv (besselJ ν) x).re * (besselY ν x).re ≠
      (besselJ ν x).re * (deriv (besselY ν) x).re := by
  have h := congrArg Complex.re (bessel_second.2.2.2.2.2.1 ν x (ofReal_mem_slitPlane.mpr hx)).1
  rw [← ofReal_mul, ← ofReal_ofNat, ← ofReal_div, ofReal_re] at h
  simp only [wronskian, sub_re, mul_re, conj_eq_iff_im.mp (realFirst ν x hx).1,
    conj_eq_iff_im.mp (second_real ν x hx).1, zero_mul, mul_zero, sub_zero] at h
  have hp : 0 < 2 / (π*x) := by positivity
  linarith

private lemma sep {a b : ℝ} {f g f' g' : ℝ → ℝ} (ha : 0 < a) (hab : a < b)
    (df : ∀ x, 0 < x → HasDerivAt f (f' x) x)
    (dg : ∀ x, 0 < x → HasDerivAt g (g' x) x)
    (w : ∀ x, 0 < x → f' x * g x ≠ f x * g' x)
    (fa : f a = 0) (fb : f b = 0) : ∃ x ∈ Ioo a b, g x = 0 := by
  by_contra! hn
  have ng : ∀ x ∈ Icc a b, g x ≠ 0 := by
    intro x hx
    rcases hx.1.eq_or_lt with e|l
    · subst x
      intro h
      exact w a ha (by simp [fa,h])
    rcases hx.2.eq_or_lt with e|r
    · subst x
      intro h
      exact w b (ha.trans hab) (by simp [fb,h])
    exact hn x ⟨l,r⟩
  have d : ∀ x ∈ Icc a b, HasDerivAt (fun t => f t / g t)
      ((f' x * g x - f x * g' x) / g x ^ 2) x := fun x hx =>
    (df x (ha.trans_le hx.1)).div (dg x (ha.trans_le hx.1)) (ng x hx)
  obtain ⟨x,hx,h⟩ := exists_hasDerivAt_eq_zero hab
    (fun x hx => (d x hx).continuousAt.continuousWithinAt)
    (by simp [fa,fb]) (fun x hx => d x (Ioo_subset_Icc_self hx))
  exact div_ne_zero (sub_ne_zero.mpr (w x (ha.trans hx.1)))
    (pow_ne_zero _ (ng x (Ioo_subset_Icc_self hx))) h

private lemma betweenJ (ν a b : ℝ) (ha : 0 < a) (hab : a < b)
    (fa : besselJ ν a = 0) (fb : besselJ ν b = 0) :
    ∃ x ∈ Ioo a b, besselY ν x = 0 := by
  obtain ⟨x,hx,h⟩ := sep ha hab (dj ν) (dy ν) (wr ν)
    ((jr ν a ha).mpr fa) ((jr ν b (ha.trans hab)).mpr fb)
  exact ⟨x,hx,(yr ν x (ha.trans hx.1)).mp h⟩

theorem cylinder_gap_conditional : Specs.cylinder_gap := by
  intro ν a b ha hab fa fb hn
  obtain ⟨x,hx,h⟩ := betweenJ ν a b ha hab fa fb
  have u : ∀ y ∈ Ioo a b, ∀ z ∈ Ioo a b, besselY ν y = 0 → besselY ν z = 0 → y < z → False := by
    intro y hy z hz gy gz lt
    obtain ⟨t,ht,e⟩ := sep (ha.trans hy.1) lt (dy ν) (dj ν)
      (fun s hs => by rw [mul_comm, mul_comm _ (deriv (besselJ ν) s).re]; exact (wr ν s hs).symm)
      ((yr ν y (ha.trans hy.1)).mpr gy) ((yr ν z (ha.trans hz.1)).mpr gz)
    exact hn t ⟨hy.1.trans ht.1,ht.2.trans hz.2⟩ ((jr ν t (ha.trans (hy.1.trans ht.1))).mp e)
  refine ⟨x,⟨hx,h⟩,fun y hy => le_antisymm ?_ ?_⟩
  · exact le_of_not_gt (u x hx y hy.1 h hy.2)
  · exact le_of_not_gt (u y hy.1 x hx hy.2 h)

private lemma farJ (far : Specs.hankelH1_far) (ν B : ℝ) :
    ∃ x : ℝ, B < x ∧ 0 < x ∧ besselJ ν x = 0 := by
  obtain ⟨C,R,hC,hR,H⟩ := far ν ν 1 le_rfl
  let d := π * ν / 2 + π / 4
  have pp := Real.pi_pos
  obtain ⟨n,hn⟩ := exists_nat_gt ((max B (max R C) - d) / (2 * π))
  let a := (n : ℝ) * (2 * π) + d
  have ha : max B (max R C) < a := by
    exact sub_lt_iff_lt_add.mp ((div_lt_iff₀ (by positivity : 0 < 2 * π)).mp hn)
  obtain ⟨hB,hRC⟩ := max_lt_iff.mp ha
  obtain ⟨hr,hc⟩ := max_lt_iff.mp hRC
  have hp := hR.trans hr
  have sign : ∀ x : ℝ, a ≤ x → ∀ s : ℝ,
      exp (I * ((x - π * ν / 2 - π / 4 : ℝ) : ℂ)) = (s : ℂ) →
      ∃ t : ℝ, 0 < t ∧ (besselJ ν x).re = s * t := by
    intro x hx s he
    obtain ⟨r,er,hw⟩ := H ν ⟨le_rfl,le_rfl⟩ x (hr.le.trans hx)
    dsimp only at hw
    have hj := hw.2.1
    have xp := hp.trans_le hx
    rw [pow_one] at er
    have ht := (abs_re_le_norm r).trans_lt (er.trans_lt
      ((div_lt_one xp).mpr (hc.trans_le hx)))
    have h1 : 0 < 1 + r.re := by linarith [(abs_lt.mp ht).1]
    refine ⟨Real.sqrt (2 / (π*x)) * (1 + r.re), by positivity, ?_⟩
    rw [hj,ofReal_re,he]
    simp [farA, mul_re, mul_im]
    ring
  have ea : exp (I * ((a - π * ν / 2 - π / 4 : ℝ) : ℂ)) = ((1 : ℝ) : ℂ) := by
    rw [show a - π * ν / 2 - π / 4 = n * (2 * π) by unfold a d; ring]
    push_cast
    rw [show I * ((n : ℂ) * (2 * π)) = n * (2 * π * I) by ring, exp_nat_mul_two_pi_mul_I]
  obtain ⟨u,hu,eu⟩ := sign a le_rfl 1 ea
  obtain ⟨v,hv,ev⟩ := sign (a+π) (by linarith) (-1) (by
    rw [show a + π - π * ν / 2 - π / 4 = a - π * ν / 2 - π / 4 + π by ring,
      ofReal_add,mul_add,exp_add,ea,mul_comm I,exp_pi_mul_I]
    simp)
  obtain ⟨x,hx,e⟩ := intermediate_value_Icc' (show a ≤ a + π by linarith)
    (f := fun t : ℝ => (besselJ ν t).re)
    (fun t ht => (dj ν t (hp.trans_le ht.1)).continuousAt.continuousWithinAt)
    (show (0 : ℝ) ∈ Icc (besselJ ν (↑(a+π : ℝ))).re (besselJ ν a).re from
      ⟨by linarith,by linarith⟩)
  exact ⟨x,hB.trans_le hx.1,hp.trans_le hx.1,(jr ν x (hp.trans_le hx.1)).mp e⟩

theorem cylinder_unbounded_conditional (far : Specs.hankelH1_far) :
    Specs.cylinder_unbounded := by
  intro ν B
  obtain ⟨a,hB,ha,fa⟩ := farJ far ν B
  obtain ⟨b,hab,_,fb⟩ := farJ far ν a
  obtain ⟨x,hx,h⟩ := betweenJ ν a b ha hab fa fb
  exact ⟨⟨a,hB,ha,fa⟩,x,hB.trans hx.1,ha.trans hx.1,h⟩

private lemma finiteJ (ν : ℝ) (hν : -1 < ν) (B : ℝ) :
    {x : ℝ | (0 < x ∧ besselJ ν x = 0) ∧ x ≤ B}.Finite := by
  obtain ⟨an,h0,_⟩ := cylinder_core (-1) ν
  have nz : cylinderCore (-1) ν 0 ≠ 0 := by
    rw [h0]
    exact one_div_ne_zero (Gamma_ne_zero_of_re_pos (by simp; linarith))
  have he := (an.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ).resolve_left
    (fun h => nz (h (mem_univ 0)))
  have hc := (isCompact_Icc (a := (0 : ℝ)) (b := B)).image continuous_ofReal
  have hf := hc.finite_sdiff_of_mem_codiscreteWithin
    (s := {z | cylinderCore (-1) ν z ≠ 0}) (codiscreteWithin_mono (subset_univ _) he)
  refine (hf.preimage ofReal_injective.injOn).subset ?_
  rintro x ⟨⟨hx,hj⟩,hb⟩
  refine ⟨⟨x,⟨hx.le,hb⟩,rfl⟩,fun hn => ?_⟩
  rw [(cylinder_expansion ν x (ofReal_mem_slitPlane.mpr hx)).1] at hj
  exact mul_ne_zero (cpow_ne_zero_iff.mpr (.inl
    (div_ne_zero (ofReal_ne_zero.mpr hx.ne') (by norm_num)))) hn hj

theorem jZero_enum_conditional (far : Specs.hankelH1_far) : Specs.jZero_enum := by
  intro ν hν
  let S := {x : ℝ | 0 < x ∧ besselJ ν x = 0}
  have : Infinite S := infinite_coe_iff.mpr (by
    intro hf
    obtain ⟨b,hb⟩ := hf.bddAbove
    obtain ⟨x,hx,h⟩ := farJ far ν b
    exact hx.not_ge (hb h))
  let seg := fun x : S => {y : ℝ | y ∈ S ∧ y ≤ x.val}
  let rank := fun x : S => (seg x).ncard
  have hm : StrictMono rank := by
    intro x y lt
    apply ncard_lt_ncard _ (finiteJ ν hν y)
    exact ⟨fun z hz => ⟨hz.1,hz.2.trans lt.le⟩,fun sub =>
      lt.not_ge (sub (show y.val ∈ seg y from ⟨y.property,le_rfl⟩)).2⟩
  have : Infinite (range rank) := infinite_coe_iff.mpr (infinite_range_of_injective hm.injective)
  let e : ℕ ≃o S := (Nat.Subtype.orderIsoOfNat (range rank)).trans
    (StrictMono.orderIso rank hm).symm
  apply Classical.epsilon_spec (p := EnumeratesJ ν)
  refine ⟨fun k => (e (k-1)).val, ?_, ?_⟩
  · intro k hk l hl hkl
    change 1 ≤ k at hk
    exact e.strictMono (show k - 1 < l - 1 by omega)
  · intro x
    constructor
    · intro h
      obtain ⟨k,hk⟩ := e.surjective ⟨x,h⟩
      exact ⟨k+1,Nat.succ_pos _,by simp [hk]⟩
    · rintro ⟨k,_,rfl⟩
      exact (e (k-1)).property

end JointExpansions.AN14

theorem _root_.«JointExpansions».«AN14».«cylinder_gap» : _root_.«JointExpansions».«AN14».«Specs».«cylinder_gap» :=
  @_root_.«JointExpansions».«AN14».«cylinder_gap_conditional»
theorem _root_.«JointExpansions».«AN14».«cylinder_simple» : _root_.«JointExpansions».«AN14».«Specs».«cylinder_simple» :=
  @_root_.«JointExpansions».«AN14».«cylinder_simple_conditional»
theorem _root_.«JointExpansions».«AN14».«cylinder_unbounded» : _root_.«JointExpansions».«AN14».«Specs».«cylinder_unbounded» :=
  @_root_.«JointExpansions».«AN14».«cylinder_unbounded_conditional» (@_root_.«JointExpansions».«AN14».«hankelH1_far»)
theorem _root_.«JointExpansions».«AN14».«jZero_enum» : _root_.«JointExpansions».«AN14».«Specs».«jZero_enum» :=
  @_root_.«JointExpansions».«AN14».«jZero_enum_conditional» (@_root_.«JointExpansions».«AN14».«hankelH1_far»)
