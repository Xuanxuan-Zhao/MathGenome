import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Slope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Ring

open Set Filter
open scoped Topology
noncomputable section
namespace FourVolumes.EQ02.Slope

theorem localSlope : SlopeSpec.localSlope := by
  intro F D p v hzero hd h
  let c := D (p,v)
  let G := fun z => c * F z
  have pos : ∀ᶠ z in 𝓝 (p,v), 0 < c * D z :=
    continuousAt_const.eventually_lt (continuousAt_const.mul h.self_of_nhds.2.1)
      (show 0 < c * D (p,v) from mul_self_pos.mpr hd)
  obtain ⟨V,hV,W,hW,hbox⟩ := mem_nhds_prod_iff.mp (h.and pos)
  obtain ⟨a,b,hv,hn,hs⟩ := exists_Icc_mem_subset_of_mem_nhds hW
  have hv' : v ∈ Ioo a b := by rw [← interior_Icc]; exact mem_interior_iff_mem_nhds.mpr hn
  have hab := hv.1.trans hv.2
  have ha := left_mem_Icc.mpr hab
  have hb := right_mem_Icc.mpr hab
  have reg (q) (hq : q ∈ V) (w) (hw : w ∈ Icc a b) :
      ContinuousAt G (q,w) ∧ HasDerivAt (fun u => G (q,u)) (c * D (q,w)) w ∧
      0 < c * D (q,w) := by
    obtain ⟨⟨hc,_,hdw⟩,hp⟩ := hbox (show (q,w) ∈ V ×ˢ W from ⟨hq,hs hw⟩)
    exact ⟨continuousAt_const.mul hc, hdw.const_mul c, hp⟩
  have slice (q) (hq : q ∈ V) (w) (hw : w ∈ Icc a b) :
      ContinuousAt (fun r => G (r,w)) q :=
    (reg q hq w hw).1.comp (f := fun r => (r,w)) (continuousAt_id.prodMk continuousAt_const)
  have cont (q) (hq : q ∈ V) : ContinuousOn (fun w => G (q,w)) (Icc a b) :=
    fun w hw => (reg q hq w hw).2.1.continuousAt.continuousWithinAt
  have mono (q) (hq : q ∈ V) : StrictMonoOn (fun w => G (q,w)) (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a b) (cont q hq)
    intro w hw
    obtain ⟨_,d,e⟩ := reg q hq w (interior_subset hw)
    rw [d.deriv]
    exact e
  have hp := mem_of_mem_nhds hV
  have gz : G (p,v) = 0 := by simp [G,hzero]
  have low : G (p,a) < 0 := gz ▸ (show G (p,a) < G (p,v) from mono p hp ha hv hv'.1)
  have high : 0 < G (p,b) := gz ▸ (show G (p,v) < G (p,b) from mono p hp hv hb hv'.2)
  have near : ∀ᶠ q in 𝓝 p, q ∈ V ∧ G (q,a) < 0 ∧ 0 < G (q,b) :=
    (eventually_mem_set.mpr hV).and (((slice p hp a ha).eventually_lt continuousAt_const low).and
      (continuousAt_const.eventually_lt (slice p hp b hb) high))
  obtain ⟨U,hU,ho,hu⟩ := mem_nhds_iff.mp near
  have sub (q) (hq : q ∈ U) : q ∈ V := (hU hq).1
  have ex (q) (hq : q ∈ U) : ∃ w ∈ Icc a b, G (q,w) = 0 :=
    intermediate_value_Icc hab (cont q (sub q hq))
      (show (0 : ℝ) ∈ Icc (G (q,a)) (G (q,b)) from ⟨(hU hq).2.1.le,(hU hq).2.2.le⟩)
  choose! g hg root using ex
  have inside (q) (hq : q ∈ U) : g q ∈ Ioo a b := by
    have m := mono q (sub q hq)
    exact ⟨(m.lt_iff_lt ha (hg q hq)).mp (lt_of_lt_of_eq (hU hq).2.1 (root q hq).symm),
      (m.lt_iff_lt (hg q hq) hb).mp (lt_of_eq_of_lt (root q hq) (hU hq).2.2)⟩
  refine ⟨U,a,b,g,ho,hu,hv',(mono p hp).injOn (hg p hu) hv ((root p hu).trans gz.symm), ?_, ?_⟩
  · intro q hq
    apply tendsto_order.mpr
    constructor
    · intro l hl
      have hw : max a l ∈ Icc a b := ⟨le_max_left _ _, max_le hab (hl.le.trans (hg q hq).2)⟩
      have neg : G (q,max a l) < 0 := lt_of_lt_of_eq
        (mono q (sub q hq) hw (hg q hq) (max_lt (inside q hq).1 hl)) (root q hq)
      have ev := (slice q (sub q hq) _ hw).eventually_lt continuousAt_const neg
      filter_upwards [self_mem_nhdsWithin, ev.filter_mono nhdsWithin_le_nhds] with r hr he
      exact lt_of_le_of_lt (le_max_right _ _) (((mono r (sub r hr)).lt_iff_lt hw (hg r hr)).mp
        (lt_of_lt_of_eq he (root r hr).symm))
    · intro l hl
      have hw : min b l ∈ Icc a b := ⟨le_min hab ((hg q hq).1.trans hl.le), min_le_left _ _⟩
      have pos' : 0 < G (q,min b l) := lt_of_eq_of_lt (root q hq).symm
        (mono q (sub q hq) (hg q hq) hw (lt_min (inside q hq).2 hl))
      have ev := continuousAt_const.eventually_lt (slice q (sub q hq) _ hw) pos'
      filter_upwards [self_mem_nhdsWithin, ev.filter_mono nhdsWithin_le_nhds] with r hr he
      exact lt_of_lt_of_le (((mono r (sub r hr)).lt_iff_lt (hg r hr) hw).mp
        (lt_of_eq_of_lt (root r hr) he)) (min_le_right _ _)
  · intro q hq
    refine ⟨inside q hq, fun w hw => ?_⟩
    constructor
    · intro he
      apply (mono q (sub q hq)).injOn hw (hg q hq)
      change G (q,w) = G (q,g q)
      rw [root q hq]
      simp [G,he]
    · rintro rfl
      exact (mul_eq_zero.mp (root q hq)).resolve_left hd

private theorem branchDeriv (t : ℝ) :
    HasDerivAt (fun r : ℝ => (max r 0)^2 / 4) (Real.sqrt |(max t 0)^2 / 4|) t := by
  let x : ℝ → ℝ := fun r => (max r 0)^2 / 4
  have left (h : t ≤ 0) : HasDerivWithinAt x (Real.sqrt |x t|) (Iic 0) t := by
    have hz (r : ℝ) (hr : r ≤ 0) : x r = 0 := by simp [x, max_eq_right hr]
    rw [hz t h, abs_zero, Real.sqrt_zero]
    exact (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt.congr (fun r hr => hz r hr) (hz t h)
  have right (h : 0 ≤ t) : HasDerivWithinAt x (Real.sqrt |x t|) (Ici 0) t := by
    have he (r : ℝ) (hr : 0 ≤ r) : x r = r^2 / 4 := by simp [x, max_eq_left hr]
    have hs : Real.sqrt |x t| = (↑(2 : ℕ) * t ^ (2 - 1 : ℕ) * 1) / 4 := by
      rw [he t h, abs_of_nonneg (by positivity), Real.sqrt_div (sq_nonneg t), Real.sqrt_sq h,
        show Real.sqrt 4 = 2 by exact (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).mpr (by norm_num)]
      norm_num
      ring
    rw [hs]
    exact (((hasDerivAt_id' t).pow 2).div_const 4).hasDerivWithinAt.congr
      (fun r hr => he r hr) (he t h)
  rcases lt_trichotomy t 0 with h | h | h
  · exact (left h.le).hasDerivAt (Iic_mem_nhds h)
  · exact ((left h.le).union (right h.ge)).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
  · exact (right h.le).hasDerivAt (Ici_mem_nhds h)

theorem branching : SlopeSpec.branching := by
  have sol (x : ℝ → ℝ) (h : x 0 = 0)
      (d : ∀ t, HasDerivAt x (Real.sqrt |x t|) t) :
      ClassicalIVP univ (fun _ y => Real.sqrt |y|) univ x 0 0 := by
    have hc : Continuous x := continuous_iff_continuousAt.mpr fun t => (d t).continuousAt
    exact ⟨⟨⟨ordConnected_univ, nontrivial_univ⟩, fun _ _ => trivial, hc.continuousOn,
      hc.abs.sqrt.continuousOn, fun t _ => (d t).hasDerivWithinAt⟩, trivial,h⟩
  refine ⟨continuous_snd.sub (continuous_fst.snd.abs.sqrt), fun q w =>
    (hasDerivAt_id' w).sub_const (Real.sqrt |q.2|), continuous_snd.abs.sqrt, fun _ _ => sub_eq_zero,
    sol _ rfl ?_, sol _ (by simp) branchDeriv, ?_⟩
  · intro t
    simpa using hasDerivAt_const t (0 : ℝ)
  · intro t ht
    dsimp
    rw [max_eq_left ht.le]
    positivity

end FourVolumes.EQ02.Slope
