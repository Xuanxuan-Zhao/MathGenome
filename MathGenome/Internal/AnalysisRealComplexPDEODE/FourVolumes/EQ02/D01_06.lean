import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.OsgoodScalar
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C01_03
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.D01_06
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace
namespace FourVolumes.EQ02.Radial

theorem forward : Types.forward := by
  intro E _ _ _ T U f H I J x y s t hx hy hs e ht st
  have ix := hx.1.1.out hs.1 ht.1
  have iy := hy.1.1.out hs.2 ht.2
  have cx := (hx.2.2.1 s t (by rwa [uIcc_of_le st])).continuousOn
  have cy := (hy.2.2.1 s t (by rwa [uIcc_of_le st])).continuousOn
  rw [uIcc_of_le st] at cx cy
  let S := {r | x r = y r}
  have cl : IsClosed (S ∩ Icc s t) := by
    rw [inter_comm]
    exact isClosed_Icc.isClosed_eq cx cy
  suffices Icc s t ⊆ S from this (right_mem_Icc.mpr st)
  apply cl.Icc_subset_of_forall_mem_nhdsWithin e
  rintro a ⟨(ea : x a = y a), sa, at'⟩
  have ma : a ∈ Icc s t := ⟨sa, at'.le⟩
  obtain ⟨_, A, na, B, nb, k, ω, hk, hw, hb⟩ := H _ (hx.2.1 a (ix ma))
  change B ∈ 𝓝 (x a) at nb
  have subT : Icc s t ⊆ T := fun r hr => (H _ (hx.2.1 r (ix hr))).1
  have mem : ∀ᶠ r in 𝓝[Icc s t] a, r ∈ A ∧ x r ∈ B ∧ y r ∈ B :=
    (show ∀ᶠ r in 𝓝[Icc s t] a, r ∈ A from nhdsWithin_mono a subT na).and
      (inter_mem ((cx a ma) nb) ((cy a ma) (ea ▸ nb)))
  obtain ⟨ε, hp, he⟩ := Metric.mem_nhdsWithin_iff.mp mem
  filter_upwards [Ioo_mem_nhdsGT at', mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds a hp)] with b mb bb
  have ab := mb.1.le
  have sub := Icc_subset_Icc sa mb.2.le
  have allr (r) (hr : r ∈ Icc a b) : r ∈ A ∧ x r ∈ B ∧ y r ∈ B := by
    apply he
    refine ⟨?_, sub hr⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr.1)]
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ab)] at bb
    exact lt_of_le_of_lt (sub_le_sub_right hr.2 a) bb
  have subA : Icc a b ⊆ A := fun r hr => (allr r hr).1
  have sx := sub.trans ix
  have sy := sub.trans iy
  have ac := ACRules.normAC ((hx.2.2.1 a b (by rwa [uIcc_of_le ab])).sub
    (hy.2.2.1 a b (by rwa [uIcc_of_le ab])))
  obtain ⟨v, dv, _⟩ := ACVector.ac_recovery ac
  rw [uIcc_of_le ab] at dv
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  refine OsgoodScalar.forward ab hw (hk.1.integrableOn_compact_subset subA isCompact_Icc)
    (ae_restrict_of_ae_restrict_of_subset subA hk.2) ac (fun _ _ => norm_nonneg _)
    (by simp [ea]) ?_ b (right_mem_Icc.mpr ab)
  unfold AEForAllStates at hb
  filter_upwards [dv, ae_restrict_of_ae_restrict_of_subset sx hx.2.2.2,
    ae_restrict_of_ae_restrict_of_subset sy hy.2.2.2,
    ae_restrict_of_ae_restrict_of_subset subA hb, ae_restrict_mem measurableSet_Icc]
    with r dr dx dy bound mr
  rw [dr.deriv]
  by_cases hz : x r - y r = 0
  · rw [ACRules.zeroAtMin (Eventually.of_forall fun _ => norm_nonneg _) (by simp [hz]) dr]
    simp [hz, hw.2.2.1]
  have rule := ACRules.normRule (s := univ) (dx.sub dy).hasDerivWithinAt hz
  rw [dr.unique (rule.hasDerivAt univ_mem)]
  apply (div_le_iff₀ (norm_pos_iff.mpr hz)).mpr
  rw [mul_right_comm]
  exact bound (x r, y r) (allr r mr).2

open Real

private lemma constantOnSegment {F : ℝ → ℝ} {a b : ℝ}
    (d : ∀ r ∈ uIcc a b, HasDerivWithinAt F 0 (uIcc a b) r) : F a = F b := by
  have aux (p q : ℝ) (h : p < q) (e : uIcc a b = Icc p q) : F p = F q := by
    rw [e] at d
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope F (fun _ => 0) h
      (fun r hr => (d r hr).continuousWithinAt)
      (fun r hr => (d r (Ioo_subset_Icc_self hr)).hasDerivAt
        (Icc_mem_nhds hr.1 hr.2))
    exact (sub_eq_zero.mp ((div_eq_zero_iff.mp hc.symm).resolve_right
      (sub_ne_zero.mpr h.ne'))).symm
  rcases lt_trichotomy a b with h|h|h
  · exact aux a b h (uIcc_of_le h.le)
  · rw [h]
  · exact (aux b a h (uIcc_of_ge h.le)).symm

private lemma formula {I : Set ℝ} {x : ℝ → ℝ} {s t : ℝ}
    (hx : ACSolution univ (fun _ u => -u * log |u|) I x)
    (hs : s ∈ I) (ht : t ∈ I) (hn : x s ≠ 0) :
    x t = x s * exp (exp s * log (x s) / exp t - log (x s)) := by
  let K := uIcc s t
  have sub : K ⊆ I := hx.1.1.uIcc_subset hs ht
  have cx : ContinuousOn x K := (hx.2.2.1 s t sub).continuousOn
  have vel : ContinuousOn (fun r => -x r * log |x r|) K := by
    simpa only [log_abs, neg_mul, Function.comp_def] using!
      (continuous_mul_log.comp_continuousOn cx).neg
  have dx := (ACVector.classical_of_ac (I := K) (x := x)
    (v := fun r => -x r * log |x r|) ordConnected_uIcc
    (fun a b h => hx.2.2.1 a b (h.trans sub))
    (ae_restrict_of_ae_restrict_of_subset sub hx.2.2.2) vel).2
  let C := exp s * log (x s)
  let y := fun r => x s * exp (C / exp r - log (x s))
  have cy : Continuous y := by unfold y; fun_prop (disch := exact exp_ne_zero)
  have ny (r) : y r ≠ 0 := mul_ne_zero hn (exp_ne_zero _)
  have ly (r) : exp r * log (y r) = C := by
    unfold y
    rw [log_mul hn (exp_ne_zero _), log_exp]
    field_simp
    <;> ring
  let S := {r : K | x r = y r}
  have closed : IsClosed S := isClosed_eq (continuousOn_iff_continuous_domRestrict.mp cx)
    (cy.comp continuous_subtype_val)
  have opened : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro r hr
    change x r = y r at hr
    have nz : x r ≠ 0 := hr ▸ ny r
    obtain ⟨ε, hp, he⟩ := Metric.mem_nhdsWithin_iff.mp
      ((cx r r.property) (isOpen_ne.mem_nhds nz))
    have cn : Continuous (fun q : K => x q + y q) :=
      (continuousOn_iff_continuous_domRestrict.mp cx).add (cy.comp continuous_subtype_val)
    have nr : x r + y r ≠ 0 := by rw [hr]; exact by rw [← two_mul]; exact mul_ne_zero two_ne_zero (ny r)
    filter_upwards [continuous_subtype_val.continuousAt (Metric.ball_mem_nhds r.val hp),
      cn.continuousAt (isOpen_ne.mem_nhds nr)] with q hq hne
    have incl : uIcc r.val q.val ⊆ Metric.ball r.val ε ∩ K :=
      ((convex_ball r.val ε).inter (ordConnected_uIcc.convex (𝕜 := ℝ))).ordConnected.uIcc_subset
        ⟨Metric.mem_ball_self hp, r.property⟩ ⟨hq, q.property⟩
    have inv := constantOnSegment (a := r.val) (b := q.val)
      (F := fun u => exp u * log (x u)) (by
        intro u hu
        have n : x u ≠ 0 := he (incl hu)
        have d := (hasDerivAt_exp u).hasDerivWithinAt.mul
          (((dx u (incl hu).2).mono (incl.trans inter_subset_right)).log n)
        rw [log_abs] at d
        convert d using 1
        field_simp
        <;> ring)
    change exp r * log (x r) = exp q * log (x q) at inv
    rw [hr, ly] at inv
    have eq := mul_left_cancel₀ (exp_ne_zero q) (inv.symm.trans (ly q).symm)
    have nq : x q ≠ 0 := he ⟨hq,q.property⟩
    have ae := congrArg exp eq
    rw [exp_log_eq_abs nq, exp_log_eq_abs (ny q)] at ae
    exact (abs_eq_abs.mp ae).resolve_right (fun h => hne (by
      change x q + y q = 0
      rw [h, neg_add_cancel]))
  have : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.mp isPreconnected_uIcc
  have start : (⟨s,left_mem_uIcc⟩ : K) ∈ S := by
    change x s = y s
    simp [y, C, mul_div_cancel_left₀ _ (exp_ne_zero s)]
  have full := (show IsClopen S from ⟨closed,opened⟩).eq_univ ⟨_,start⟩
  exact show (⟨t,right_mem_uIcc⟩ : K) ∈ S from full.symm ▸ mem_univ _

theorem logarithmic : Types.logarithmic := by
  dsimp [Types.logarithmic]
  refine ⟨?_, by simp, ?_, ?_⟩
  · simpa only [log_abs, neg_mul] using! continuous_mul_log.neg
  · intro I J x y s t hx hy hs e ht
    have zero {K : Set ℝ} {z : ℝ → ℝ}
        (h : ACSolution univ (fun _ u => -u * log |u|) K z)
        (a : s ∈ K) (b : t ∈ K) (hz : z s = 0) : z t = 0 := by
      by_contra hn
      exact mul_ne_zero hn (exp_ne_zero _) ((formula h b a hn).symm.trans hz)
    by_cases hn : x s = 0
    · exact (zero hx hs.1 ht.1 hn).trans (zero hy hs.2 ht.2 (e.symm.trans hn)).symm
    rw [formula hx hs.1 ht.1 hn, formula hy hs.2 ht.2 (e ▸ hn), e]
  · intro δ hd L
    have h : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x ∧ x < δ ∧ x < 1/2 ∧ log x < -L := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hd),
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ) < 1/2 by norm_num)),
        tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot (-L))]
        with x a b c d using ⟨a,b,c,d⟩
    obtain ⟨x,a,b,c,d⟩ := h.exists
    refine ⟨x,a,b,c,?_⟩
    simp only [log_abs, neg_zero, zero_mul, sub_zero, neg_mul, neg_div,
      mul_div_cancel_left₀ _ a.ne']
    linarith

end FourVolumes.EQ02.Radial
