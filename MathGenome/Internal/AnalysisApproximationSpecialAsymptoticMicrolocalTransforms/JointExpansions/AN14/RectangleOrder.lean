import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.RectangleOrder
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C04_WEIERSTRASS
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch22.LatticeGeometry
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

noncomputable section
open Set Filter Complex D12Complex.Ch22
open scoped Topology ComplexConjugate
open Specs.D12Complex.Ch22.WeierstrassSeries (weierstrassP lattice)
open Specs.D12Complex.Ch22.HalfPeriodValues (halfPeriod branchValue)
namespace JointExpansions.AN14

private lemma descending {f : ℝ → ℝ} {a c : ℝ} (ha : 0 < a)
    (hc : ContinuousOn f (Ioc 0 a)) (ht : Tendsto f (𝓝[>] 0) atTop)
    (hd : ∀ x ∈ Ioo 0 a, deriv f x ≠ 0 ∧ f x ≠ c) (hne : f a ≠ c) :
    StrictAntiOn f (Ioc 0 a) ∧ c < f a := by
  have before : ∀ x ∈ Ioc 0 a, ∀ r, f x < r → ∃ t ∈ Ioo 0 x, f t = r := by
    intro x hx r hr
    obtain ⟨u, hu, hux, hur⟩ := (show ∀ᶠ u in 𝓝[>] (0 : ℝ),
        0 < u ∧ u < x ∧ r < f u from
      Eventually.and self_mem_nhdsWithin ((eventually_lt_nhds hx.1 |>.filter_mono nhdsWithin_le_nhds).and
        (ht.eventually (eventually_gt_atTop r)))).exists
    obtain ⟨t, h, e⟩ := intermediate_value_Ioo' hux.le
      (hc.mono (show Icc u x ⊆ Ioc 0 a from fun _ h => ⟨hu.trans_le h.1, h.2.trans hx.2⟩))
      (show r ∈ Ioo _ _ from ⟨hr, hur⟩)
    exact ⟨t, ⟨hu.trans h.1, h.2⟩, e⟩
  constructor
  · intro x hx y hy hxy
    by_contra! h
    have : ∃ t ∈ Ioo 0 y, f t = f y := by
      rcases h.eq_or_lt with he|hl
      · exact ⟨x, ⟨hx.1, hxy⟩, he⟩
      obtain ⟨t, ht, e⟩ := before x hx _ hl
      exact ⟨t, ⟨ht.1, ht.2.trans hxy⟩, e⟩
    obtain ⟨t, ht, e⟩ := this
    obtain ⟨s, hs, es⟩ := exists_deriv_eq_zero ht.2
      (hc.mono fun _ h => ⟨ht.1.trans_le h.1, h.2.trans hy.2⟩) e
    exact (hd s ⟨ht.1.trans hs.1, hs.2.trans_le hy.2⟩).1 es
  · by_contra! h
    obtain ⟨t, ht, e⟩ := before a ⟨ha, le_rfl⟩ c (lt_of_le_of_ne h hne)
    exact (hd t ht).2 e

private lemma conjP (a b : ℝ) (z : ℂ) :
    conj (weierstrassP (2 * a) (2 * I * b) z) =
    weierstrassP (2 * a) (2 * I * b) (conj z) := by
  let L := lattice (2 * a) (2 * I * b)
  have h : ∀ l : L, conj (l : ℂ) ∈ L := by
    rintro ⟨l,hl⟩
    obtain ⟨m,n,rfl⟩ := (LatticeGeometry.mem_lattice _ _ _).mp hl
    apply (LatticeGeometry.mem_lattice _ _ _).mpr
    exact ⟨m,-n, by simp; rw [show conj (2 : ℂ) = 2 by rw [← one_add_one_eq_two, map_add, map_one]]⟩
  let c : L → L := fun l => ⟨_, h l⟩
  have hi : Function.Involutive c := fun l => Subtype.ext (conj_conj _)
  unfold weierstrassP
  rw [conj_tsum, ← (hi.toPerm).tsum_eq (fun l : L => 1 / (conj z - (l : ℂ))^2 - 1 / (l : ℂ)^2)]
  apply tsum_congr
  intro l
  simp [Function.Involutive.toPerm, c]

private lemma spacing {m : ℤ} {a : ℝ} (ha : 0 < a)
    (h : 0 < (m : ℝ) * (2*a)) (k : (m : ℝ) * (2*a) < 2*a) : False := by
  have hm : (0 : ℝ) < m := pos_of_mul_pos_left h (by positivity)
  have hm' : 0 < m := by exact_mod_cast hm
  have hm'' : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  nlinarith

private lemma axis {u v d : ℂ} (hu : u ≠ 0) (hv : 0 < (v / u).im) (hd : d ≠ 0)
    {a : ℝ} (hr : ∀ x : ℝ, ((weierstrassP u v (d*x)).re : ℂ) = weierstrassP u v (d*x))
    (hm : ∀ x ∈ Ioo (0 : ℝ) (2*a), d*x ∉ lattice u v)
    (i : Fin 3) (hi : ((branchValue u v i).re : ℂ) = branchValue u v i) :
    let f := fun x : ℝ => (weierstrassP u v (d*x)).re
    ContinuousOn f (Ioc 0 a) ∧
      ∀ x ∈ Ioo 0 a, deriv f x ≠ 0 ∧ f x ≠ (branchValue u v i).re := by
  let L := WeierstrassSeries.periodPair hu hv
  let P := weierstrassP u v
  let F := fun z : ℂ => P (d*z)
  have diff (x : ℝ) (hx : x ∈ Ioc 0 a) :
      HasDerivAt F (deriv P (d*x) * d) (x : ℂ) := by
    have h := L.analyticAt_weierstrassPExcept (d*x)
    rw [L.weierstrassPExcept_of_notMem _ (hm x ⟨hx.1, by linarith [hx.1,hx.2]⟩)] at h
    exact h.differentiableAt.hasDerivAt.comp _ (hasDerivAt_id' _ |>.const_mul d |>.congr_deriv (mul_one d))
  constructor
  · exact fun x hx => (diff x hx).real_of_complex.continuousAt.continuousWithinAt
  intro x hx
  have hz := hm x ⟨hx.1, by linarith [hx.1,hx.2]⟩
  have hn : deriv P (d*x) ≠ 0 := by
    intro he
    have hq := ((HalfPeriodValues.classes u v hu hv).2.2 _).mpr
      ((HalfPeriodValues.zeros u v hu hv _ hz).mp he)
    apply hm (2*x) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [ofReal_mul, ofReal_ofNat, mul_left_comm]
    apply (HalfPeriodValues.projection_zero_iff _).mp
    simpa only [two_mul, map_add, two_nsmul] using hq.2
  constructor
  · have H := diff x ⟨hx.1,hx.2.le⟩
    have H' := H.real_of_complex.ofReal_comp
    rw [show (fun t : ℝ => ((F t).re : ℂ)) = (fun t : ℝ => F t) from funext hr] at H'
    intro he
    have e : ((deriv P (d*x) * d).re : ℂ) = deriv P (d*x) * d := H'.unique H.comp_ofReal
    rw [← H.real_of_complex.deriv, he, ofReal_zero] at e
    exact mul_ne_zero hn hd e.symm
  · intro he
    have he' : weierstrassP u v (d*x) = branchValue u v i :=
      (hr x).symm.trans ((congrArg Complex.ofReal he).trans hi)
    have h := WeierstrassEquations.first_equation u v hu hv _ hz
    rw [he', HalfPeriodValues.branch_roots hu hv i] at h
    exact pow_ne_zero 2 hn h

private lemma limits {u v : ℂ} (hu : u ≠ 0) (hv : 0 < (v / u).im) :
    Tendsto (fun x : ℝ => (weierstrassP u v x).re) (𝓝[>] 0) atTop ∧
    Tendsto (fun x : ℝ => (weierstrassP u v (I*x)).re) (𝓝[>] 0) atBot := by
  let L := WeierstrassSeries.periodPair hu hv
  let g := L.weierstrassPExcept 0
  have hg : ContinuousAt g 0 := (L.analyticAt_weierstrassPExcept 0).continuousAt
  have hp (z : ℂ) : weierstrassP u v z = 1 / z^2 + g z := by
    change L.weierstrassP z = _
    rw [← L.weierstrassPExcept_add 0]
    simp [g, add_comm]
  have ht : Tendsto (fun x : ℝ => 1 / x^2) (𝓝[>] 0) atTop := by
    simpa [Function.comp_def, one_div] using
      (tendsto_pow_atTop (α := ℝ) (n := 2) (by decide)).comp tendsto_inv_nhdsGT_zero
  have hx : Tendsto Complex.ofReal (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (continuous_ofReal.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hy : Tendsto (fun x : ℝ => I*x) (𝓝[>] 0) (𝓝 0) := by
    simpa using hx.const_mul I
  have e (x : ℝ) : (1 / (x : ℂ)^2).re = 1 / x^2 := by
    rw [← ofReal_pow, ← ofReal_one, ← ofReal_div, ofReal_re]
  constructor
  · simpa only [hp, add_re, e, Function.comp_def] using
      ht.atTop_add ((continuous_re.tendsto _).comp (hg.tendsto.comp hx))
  · have ei (x : ℝ) : (1 / (I*x)^2).re = -(1 / x^2) := by
      rw [mul_pow, I_sq, neg_one_mul, div_neg, neg_re, e]
    simpa only [hp, add_re, ei, Function.comp_def] using
      (tendsto_neg_atTop_atBot.comp ht).atBot_add ((continuous_re.tendsto _).comp (hg.tendsto.comp hy))

theorem rectangleOrder : Specs.JointExpansions.AN14.rectangleOrder := by
  intro a b ha hb
  let u : ℂ := 2*a
  let v : ℂ := 2*I*b
  let P := weierstrassP u v
  let E := branchValue u v
  let X := fun x : ℝ => (P x).re
  let Y := fun x : ℝ => (P (I*x)).re
  have hu : u ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr ha.ne')
  have hv : 0 < (v/u).im := by
    rw [show u = ((2*a : ℝ) : ℂ) by simp [u], div_ofReal_im]
    simp [v]
    positivity
  let L := WeierstrassSeries.periodPair hu hv
  have rx (x : ℝ) : (X x : ℂ) = P x := by
    apply conj_eq_iff_re.mp
    change conj (weierstrassP (2*a) (2*I*b) x) = _
    rw [conjP, conj_ofReal]
  have ry (x : ℝ) : (Y x : ℂ) = P (I*x) := by
    apply conj_eq_iff_re.mp
    change conj (weierstrassP (2*a) (2*I*b) (I*x)) = _
    rw [conjP, map_mul, conj_I, conj_ofReal, neg_mul]
    exact L.weierstrassP_neg _
  have e0 : E 0 = P a := by
    change P (u/2) = _
    congr 1
    unfold u
    ring
  have e1 : E 1 = P (I*b) := by
    change P (v/2) = _
    congr 1
    unfold v
    ring
  have e2 : E 2 = P (a + I*b) := by
    change P ((u+v)/2) = _
    congr 1
    unfold u v
    ring
  have er : ∀ i, ((E i).re : ℂ) = E i := by
    have r0 : ((E 0).re : ℂ) = E 0 := e0.symm ▸ rx a
    have r1 : ((E 1).re : ℂ) = E 1 := e1.symm ▸ ry b
    intro i
    fin_cases i
    · exact r0
    · exact r1
    · have h : E 0 + E 1 + E 2 = 0 := (HalfPeriodValues.branch_coefficients hu hv).1
      change ((E 2).re : ℂ) = E 2
      rw [show E 2 = -(E 0 + E 1) by linear_combination h, neg_re, add_re,
        ofReal_neg, ofReal_add, r0, r1]
  have ne (i : Fin 3) (hi : i ≠ 2) : (E i).re ≠ (E 2).re := by
    intro he
    exact hi (HalfPeriodValues.distinct_values u v hu hv
      ((er i).symm.trans ((congrArg Complex.ofReal he).trans (er 2))))
  have mx : ∀ x ∈ Ioo (0 : ℝ) (2*a), (1 : ℂ)*x ∉ lattice u v := by
    intro x hx h
    obtain ⟨m,n,he⟩ := (LatticeGeometry.mem_lattice _ _ _).mp h
    have eq := congrArg Complex.re he
    simp [u,v] at eq
    exact spacing (m := m) ha (by rw [eq]; exact hx.1) (by rw [eq]; exact hx.2)
  have my : ∀ x ∈ Ioo (0 : ℝ) (2*b), I*x ∉ lattice u v := by
    intro x hx h
    obtain ⟨m,n,he⟩ := (LatticeGeometry.mem_lattice _ _ _).mp h
    have eq := congrArg Complex.im he
    simp [u,v] at eq
    exact spacing (m := n) hb (by rw [eq]; exact hx.1) (by rw [eq]; exact hx.2)
  obtain ⟨tx,ty⟩ := limits hu hv
  have ax := axis hu hv one_ne_zero (by simpa only [one_mul] using rx) mx 2 (er 2)
  simp only [one_mul] at ax
  have ay := axis hu hv I_ne_zero ry my 2 (er 2)
  have nx : X a ≠ (E 2).re := by
    have := ne 0 (by decide)
    rw [e0] at this
    exact this
  have ny : Y b ≠ (E 2).re := by
    have := ne 1 (by decide)
    rw [e1] at this
    exact this
  obtain ⟨sx,ox⟩ := descending ha ax.1 tx ax.2 nx
  obtain ⟨sy,oy⟩ := descending (f := -Y) (c := -(E 2).re) hb ay.1.neg
    (tendsto_neg_atBot_atTop.comp ty) (fun x hx => by
      rw [deriv.neg, Pi.neg_apply]
      exact ⟨neg_ne_zero.mpr (ay.2 x hx).1, fun h => (ay.2 x hx).2 (neg_injective h)⟩)
    (fun h => ny (neg_injective h))
  refine ⟨e0,e2,e1,er,?_,?_,rx,ry,sx,?_,tx,ty⟩
  · change (E 2).re < (E 0).re
    rw [e0]
    exact ox
  · change (E 1).re < (E 2).re
    rw [e1]
    exact neg_lt_neg_iff.mp oy
  · intro x hx y hy hxy
    exact neg_lt_neg_iff.mp (sy hx hy hxy)

end JointExpansions.AN14
