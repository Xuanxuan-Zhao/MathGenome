import Mathlib.Analysis.Complex.RealDeriv
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.D01_05
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
noncomputable section
open Filter Set MeasureTheory Complex
open scoped Topology
namespace JointExpansions.AN19.Boundary

private lemma dExp (l : ℂ) (t : ℝ) :
    HasDerivAt (fun x : ℝ => exp (l * x)) (exp (l * t) * l) t := by
  simpa using (((hasDerivAt_id' t).ofReal_comp.const_mul l).cexp)

private lemma vanishes {l : ℂ} (hl : l.re < 0) :
    Tendsto (fun t : ℝ => exp (l * t)) atTop (𝓝 0) := by
  apply Complex.tendsto_exp_nhds_zero_iff.mpr
  simpa [mul_re] using (tendsto_id (α := ℝ)).const_mul_atTop_of_neg hl

private lemma decay {l : ℂ} (hl : 0 < l.re) (z : ℂ) :
    Tendsto (mode l z) atTop (𝓝 0) ∧
    IntegrableOn (fun t => ‖mode l z t‖ ^ 2) (Ioi (0 : ℝ)) := by
  constructor
  · unfold mode; simpa using (vanishes (l := -l) (by simpa)).const_mul z
  · have h := (integrableOn_exp_mul_complex_Ioi (a := -l + -l)
        (by simp; linarith) 0).norm.const_mul (‖z‖ ^ 2)
    simpa [IntegrableOn, mode, mul_pow, add_mul, mul_add, exp_add, norm_mul, sq, mul_comm, mul_left_comm, mul_assoc] using h

private lemma conserved {a b c : ℝ} {l m : ℂ} (ha : (a : ℂ) ≠ 0)
    (hs : (a : ℂ) * (l + m) = 2 * I * b) (hp : (a : ℂ) * (l * m) = -↑c)
    {u v : ℝ → ℂ} (h : Solves a b c u v) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    v t + l * u t = (v 0 + l * u 0) * exp (-m * t) := by
  let f := fun x : ℝ => (v x + l * u x) * exp (m * x)
  have d : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt f 0 (Ici 0) x := by
    intro x hx
    obtain ⟨du,w,dv,hw⟩ := h x hx
    unfold normal at hw
    have e : w + l * v x + (v x + l * u x) * m = 0 := by
      apply mul_left_cancel₀ ha
      linear_combination -hw + v x * hs + u x * hp
    convert (dv.add (du.const_mul l)).mul (dExp m x).hasDerivWithinAt using 1
    simp only [Pi.add_apply]
    linear_combination -exp (m * x) * e
  have e := (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero
    (𝕜 := ℝ) (f := f) (fun x hx => (d x hx).differentiableWithinAt)
    (fun x hx => by
      rw [((d x hx).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici 0 x hx))]
      simp) ht (show (0 : ℝ) ∈ Ici 0 by simp)
  simp [f] at e
  rw [neg_mul, exp_neg, ← e, mul_assoc, mul_inv_cancel₀ (exp_ne_zero _), mul_one]

private lemma oftenSmall {u : ℝ → ℂ}
    (h : Tendsto u atTop (𝓝 0) ∨ IntegrableOn (fun t => ‖u t‖ ^ 2) (Ioi (0 : ℝ))) :
    ∃ᶠ t in atTop, ‖u t‖ ≤ 1 := by
  rcases h with h|h
  · exact (h.norm.eventually (ge_mem_nhds (by simp : ‖(0 : ℂ)‖ < 1))).frequently
  by_contra hn
  obtain ⟨r,hr⟩ := eventually_atTop.1 (not_frequently.1 hn)
  have hi : IntegrableOn (fun _ => (1 : ℝ)) (Ioi (max r 0)) := by
    apply (h.mono_set (Ioi_subset_Ioi (le_max_right r 0))).mono' aestronglyMeasurable_const
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have e := lt_of_not_ge (hr t ((le_max_left r 0).trans ht.le))
    rw [norm_one]
    nlinarith
  simp [integrableOn_const_iff, Real.volume_Ioi] at hi

private lemma classify {a b c : ℝ} {l m : ℂ} (ha : (a : ℂ) ≠ 0)
    (hs : (a : ℂ) * (l + m) = 2 * I * b) (hp : (a : ℂ) * (l * m) = -↑c)
    (hl : 0 < l.re) (hm : m.re < 0)
    {u v : ℝ → ℂ} (h : Solves a b c u v)
    (hb : ∃ᶠ t in atTop, ‖u t‖ ≤ 1) :
    ∃ z, EqOn u (mode l z) (Ici 0) ∧ EqOn v (fun t => -l * mode l z t) (Ici 0) := by
  have h₁ := @conserved a b c l m ha hs hp u v h
  have h₂ := @conserved a b c m l ha (by rw [add_comm]; exact hs)
    (by rw [mul_comm m]; exact hp) u v h
  let L := atTop ⊓ 𝓟 {t | ‖u t‖ ≤ 1}
  have : L.NeBot := frequently_iff_neBot.mp hb
  have em := (vanishes hm).mono_left (show L ≤ atTop from inf_le_left)
  have eu := em.zero_mul_isBoundedUnder_le (g := u)
    (isBoundedUnder_of_eventually_le (a := 1) (show ∀ᶠ t in L, ‖u t‖ ≤ 1 from
      mem_of_superset (inter_mem_inf univ_mem (mem_principal_self _)) inter_subset_right))
  have el := (vanishes (l := -l) (by simpa)).mono_left (show L ≤ atTop from inf_le_left)
  have lim := (eu.const_mul (l-m)).add ((em.mul el).const_mul (v 0 + m * u 0))
  have hz : v 0 + l * u 0 = 0 := by
    simp only [mul_zero, add_zero] at lim
    refine tendsto_nhds_unique (tendsto_const_nhds (f := L)) ?_
    apply lim.congr'
    filter_upwards [(eventually_ge_atTop (0 : ℝ)).filter_mono (show L ≤ atTop from inf_le_left)]
      with t ht
    have e := h₁ ht
    rw [neg_mul, exp_neg, ← div_eq_mul_inv, eq_div_iff (exp_ne_zero _)] at e
    linear_combination e - exp (m * t) * h₂ ht
  have ne : l - m ≠ 0 := sub_ne_zero.mpr (fun e => by rw [e] at hl; linarith)
  have hv : ∀ t ∈ Ici (0 : ℝ), v t + l * u t = 0 := by
    intro t ht
    rw [h₁ ht,hz,zero_mul]
  have hu : EqOn u (mode l (u 0)) (Ici 0) := by
    intro t ht
    apply mul_left_cancel₀ ne
    unfold mode
    linear_combination hv t ht - h₂ ht - exp (-l * t) * hz
  refine ⟨u 0,hu,?_⟩
  intro t ht
  dsimp
  rw [← hu ht]
  linear_combination hv t ht

private lemma generates {a b c : ℝ} {l m : ℂ}
    (hs : (a : ℂ) * (l + m) = 2 * I * b) (hp : (a : ℂ) * (l * m) = -↑c)
    {u v : ℝ → ℂ} {z : ℂ} (hu : EqOn u (mode l z) (Ici 0))
    (hv : EqOn v (fun t => -l * mode l z t) (Ici 0)) : Solves a b c u v := by
  intro t ht
  have d : HasDerivWithinAt (mode l z) (-l * mode l z t) (Ici 0) t := by
    unfold mode
    simpa [ mul_comm, mul_left_comm, mul_assoc] using
      (((dExp (-l) t).const_mul z).hasDerivWithinAt (s := Ici 0))
  rw [hv ht, hu ht]
  refine ⟨d.congr (fun _ hx => hu hx) (hu ht), _,
    (d.const_mul (-l)).congr (fun _ hx => hv hx) (hv ht), ?_⟩
  unfold normal
  linear_combination -l * mode l z t * hs + mode l z t * hp

variable {n : ℕ}
private lemma zeroQ (A : Principal n) : Q A 0 1 = a A := by
  simp [Q,b,c]

private lemma test (A : Principal n) (η : E n) (ha : a A ≠ 0) :
    a A * Q A η (-b A η / a A) = a A * c A η - b A η ^ 2 := by
  unfold Q
  field_simp
  ring

private lemma lower (A : Principal n) (η : E n) (k : ℝ) (hk : 0 < k)
    (h : ∀ ξ t, k * (‖ξ‖^2 + t^2) ≤ Q A ξ t) (he : ‖η‖ = 1) : k ≤ sigma A η := by
  have ha : k ≤ a A := by simpa [zeroQ] using h 0 1
  have e := h η (-b A η / a A)
  rw [he] at e
  have hq : k ≤ Q A η (-b A η / a A) := by
    nlinarith [mul_nonneg hk.le (sq_nonneg (-b A η / a A))]
  unfold sigma
  rw [← test A η (hk.trans_le ha).ne']
  exact Real.le_sqrt_of_sq_le (by rw [sq]; exact mul_le_mul ha hq hk.le (hk.le.trans ha))

private lemma robin (A : Principal n) (η : E n) (z v r : ℂ) :
    Tendsto (fun s : ℝ => (conormal (a A) (b A (s • η)) z (s * v) + r * z) / s)
      atTop (𝓝 (conormal (a A) (b A η) z v)) := by
  have h := (Complex.continuous_ofReal.tendsto 0).comp
    (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have e := (h.const_mul (r*z)).const_add (conormal (a A) (b A η) z v)
  simp only [ofReal_zero, mul_zero, add_zero] at e
  apply e.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  have bs : b A (s • η) = s * b A η := by
    unfold b
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp [mul_left_comm]
  have ns : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs.ne'
  simp only [Function.comp_apply, conormal, bs, ofReal_mul, ofReal_inv]
  field_simp

private lemma identityCase (η : E n) : root 1 η = (‖η‖ : ℂ) ∧
    ∀ u v w, conormal (a (1 : Principal n)) (b 1 η) u v = -v ∧
      normal (a (1 : Principal n)) (b 1 η) (c 1 η) u v w = -w + (‖η‖ : ℂ)^2 * u := by
  have hb : b 1 η = 0 := by simp [b, Ne.symm (Fin.castSucc_ne_last _)]
  have hc : c 1 η = ‖η‖^2 := by
    simp [c,Matrix.one_apply,ite_mul,EuclideanSpace.norm_sq_eq, sq_abs, ← sq]
  simp [root, sigma, conormal, normal,hb,hc,a]

theorem complementing : Expected := by
  refine ⟨?_,fun _ => robin,fun _ => identityCase⟩
  intro n A η h hη
  have ha : 0 < a A := by
    rw [← zeroQ]
    exact h.2 _ _ (.inr one_ne_zero)
  have hd : 0 < a A * c A η - b A η ^ 2 := by
    rw [← test A η ha.ne']
    exact mul_pos ha (h.2 _ _ (.inl hη))
  have hs : 0 < sigma A η := Real.sqrt_pos.2 hd
  have hn : (a A : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  let m : ℂ := (I * b A η - sigma A η) / a A
  have hl : 0 < (root A η).re := by simpa [root] using div_pos hs ha
  have hm : m.re < 0 := by simpa [m] using div_neg_of_neg_of_pos (neg_lt_zero.mpr hs) ha
  have sum : (a A : ℂ) * (root A η + m) = 2 * I * b A η := by
    unfold root m
    field_simp
    ring
  have prod : (a A : ℂ) * (root A η * m) = -↑(c A η) := by
    have e : (sigma A η : ℂ)^2 = ↑(a A) * ↑(c A η) - (b A η : ℂ)^2 := by
      exact_mod_cast (show sigma A η ^ 2 = _ from Real.sq_sqrt hd.le)
    unfold root m
    field_simp
    linear_combination (b A η : ℂ)^2 * Complex.I_sq - e
  refine ⟨hs,hl,?_,decay hl,?_, lower A η⟩
  · intro u v
    constructor
    · rintro ⟨hu,hb⟩
      exact classify hn sum prod hl hm hu (oftenSmall hb)
    · rintro ⟨z,hu,hv⟩
      refine ⟨generates sum prod hu hv, .inl ((decay hl z).1.congr' ?_)⟩
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using (hu ht).symm
  · refine ⟨LinearEquiv.refl ℂ ℂ, LinearEquiv.smulOfNeZero ℂ ℂ (sigma A η)
      (ofReal_ne_zero.mpr hs.ne'), fun z => ?_⟩
    refine ⟨by simp [mode],rfl,?_,rfl⟩
    change (sigma A η : ℂ) * z = _
    simp [mode,conormal,root]
    field_simp
    ring

end JointExpansions.AN19.Boundary
