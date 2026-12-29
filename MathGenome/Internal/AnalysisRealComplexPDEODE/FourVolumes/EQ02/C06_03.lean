import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C06_03
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.WeakOrder
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.RelativeTime
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.DiagonalCurves
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C01_01
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.UniformConvergence

open Set Filter MeasureTheory
open scoped Topology NNReal
namespace FourVolumes.EQ02.C06_03

theorem comparison : C06_03Spec.comparison := WeakOrder.comparison

variable {s a : ℝ} {U : Set (ℝ × ℝ)} {f : ℝ → ℝ → ℝ} {v w : ℝ → ℝ}

private def strip (s a : ℝ) (v w : ℝ → ℝ) :=
  {p : ℝ × ℝ | p.1 ∈ Icc s a ∧ p.2 ∈ Icc (v p.1) (w p.1)}

private lemma compactStrip (ha : s ≤ a) (cv : ContinuousOn v (Ici s))
    (cw : ContinuousOn w (Ici s)) : IsCompact (strip s a v w) := by
  obtain ⟨l,_,hl⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ha)
    (cv.mono Icc_subset_Ici_self)
  obtain ⟨r,_,hr⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ha)
    (cw.mono Icc_subset_Ici_self)
  let S := {p : ℝ × ℝ | p.1 ∈ Icc s a}
  have cs : IsClosed S := isClosed_Icc.preimage continuous_fst
  have maps : MapsTo Prod.fst S (Ici s) := fun _ h => h.1
  have c := (cs.isClosed_le (cv.comp continuous_fst.continuousOn maps)
    continuous_snd.continuousOn).inter (cs.isClosed_le continuous_snd.continuousOn
      (cw.comp continuous_fst.continuousOn maps))
  have closed : IsClosed (strip s a v w) := by
    convert c using 1
    ext p
    exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.1,h.2.2⟩, fun h => ⟨h.1.1,h.1.2,h.2.2⟩⟩
  exact (isCompact_Icc.prod (isCompact_Icc (a := v l) (b := w r))).of_isClosed_subset
    closed (fun p h => ⟨h.1, (hl h.1).trans h.2.1, h.2.2.trans (hr h.1)⟩)

private lemma finiteStrip (hf : BarrierField (Ici s) U f)
    (hl : LocalStateLipschitzOnTime (Ici s) U f)
    (dv : DifferentiableOn ℝ v (Ici s)) (dw : DifferentiableOn ℝ w (Ici s))
    (vw : ∀ t ∈ Ici s, v t ≤ w t)
    (sub : ∀ t ∈ Ici s, ∀ y ∈ Icc (v t) (w t), (t,y) ∈ U)
    (pw : ∀ t ∈ Ici s, barrierResidual f (Ici s) w t ≤ 0)
    (pv : ∀ t ∈ Ici s, 0 ≤ barrierResidual f (Ici s) v t)
    (ha : s < a) :
    ∃ x, ClassicalSolution U f (Icc s a) x ∧ ∀ t ∈ Icc s a, x t ∈ Icc (v t) (w t) := by
  have bv : BarrierCurve U (Ici s) v :=
    ⟨hf.1, fun t h => sub t h _ (left_mem_Icc.mpr (vw t h)), dv⟩
  have bw : BarrierCurve U (Ici s) w :=
    ⟨hf.1, fun t h => sub t h _ (right_mem_Icc.mpr (vw t h)), dw⟩
  obtain ⟨D,_,y,hy,ad,ey⟩ := RelativeTime.localExistence hf.1 hf.2.1 hf.2.2 (bw.2.1 a ha.le)
  obtain ⟨I,x,hm,he,op⟩ := RelativeTime.maximalExtension hf.1 hf.2.1 hf.2.2 hy
  have ai := he.1 ad
  have ex : x a = w a := (he.2 ad).trans ey
  have hx := hm.1
  have times : I ⊆ Ici s := fun t h => (hf.2.1.1 (hx.2.1 t h)).1
  have bx : BarrierCurve U I x :=
    ⟨hx.1,hx.2.1,fun t h => (hx.2.2.2.2 t h).differentiableWithinAt⟩
  have cv : Convex ℝ I := hx.1.1.convex
  have ud := uniqueDiffOn_convex cv (cv.nontrivial_iff_nonempty_interior.mp hx.1.2)
  have px : ∀ t ∈ I, barrierResidual f I x t = 0 := fun t h =>
    sub_eq_zero.mpr ((hx.2.2.2.2 t h).derivWithin (ud t h))
  have inside : ∀ t ∈ I, t ≤ a → x t ∈ Icc (v t) (w t) := by
    intro t ht ta
    have inc := hx.1.1.out ht ai
    have inc' := inc.trans times
    have lt := left_mem_Icc.mpr ta
    have rt := right_mem_Icc.mpr ta
    constructor
    · by_contra! bad
      have c := WeakOrder.comparison hf hl bx bv ta (subset_inter inc inc')
        (fun z hz => (px z (inc (Ioo_subset_Icc_self hz))).le.trans
          (pv z (inc' (Ioo_subset_Icc_self hz)))) bad.le
      exact (c.2 t lt bad a rt).not_ge ((vw a ha.le).trans ex.ge)
    · by_contra! bad
      have c := WeakOrder.comparison hf hl bw bx ta (subset_inter inc' inc)
        (fun z hz => (pw z (inc' (Ioo_subset_Icc_self hz))).trans
          (px z (inc (Ioo_subset_Icc_self hz))).ge) bad.le
      exact (c.2 t lt bad a rt).ne ex.symm
  let b := sInf I
  have hb : IsGLB I b := isGLB_csInf ⟨a,ai⟩ ⟨s,times⟩
  have sb : s ≤ b := hb.2 times
  have bi : b ∈ I := by
    by_contra hn
    have ba : b < a := (hb.1 ai).lt_of_ne (fun e => hn (e.symm ▸ ai))
    have hr : ∀ᶠ t in 𝓝[>] b, (t,x t) ∈ strip s a v w := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ba)]
        with t bt ta
      obtain ⟨z,hz,_,zt⟩ := hb.exists_between (show b < t from bt)
      have ti := hx.1.1.out hz ai (show t ∈ Icc z a from ⟨zt.le,le_of_lt ta⟩)
      exact ⟨⟨times ti,le_of_lt ta⟩,inside t ti (le_of_lt ta)⟩
    obtain ⟨J,z,hj,ext,bj,_⟩ := RelativeTime.continueLeft hf.1 hf.2.1 hf.2.2 hx hb sb
      (compactStrip ha.le dv.continuousOn dw.continuousOn)
      (fun p h => sub _ h.1.1 _ h.2) hr.frequently
    exact hn (hm.2 J z hj ext bj)
  have bs : b ≤ s := by
    by_contra! lt
    have h := op b bi
    rw [nhdsWithin_eq_nhds.mpr (Ici_mem_nhds lt)] at h
    obtain ⟨t,ti,tb⟩ := ((eventually_mem_set.mpr
      (mem_nhdsWithin_of_mem_nhds (t := Iio b) h)).and
      (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
    exact (hb.1 ti).not_gt tb
  have inc := hx.1.1.out (show s ∈ I from (le_antisymm bs sb) ▸ bi) ai
  exact ⟨x,hx.restrict ⟨ordConnected_Icc,⟨s,left_mem_Icc.mpr ha.le,a,
    right_mem_Icc.mpr ha.le,ha.ne⟩⟩ inc,fun t ht => inside t (inc ht) ht.2⟩

theorem backwards : C06_03Spec.backwards := by
  intro s U f v w hf hl dv dw vw sub pw pv
  let a (n : ℕ) := s + (n : ℝ) + 1
  let K (n : ℕ) := Icc s (a n)
  have ha (n : ℕ) : s < a n := by unfold a; linarith [Nat.cast_nonneg (α := ℝ) n]
  have ks (n : ℕ) : s ∈ K n := left_mem_Icc.mpr (ha n).le
  have km : Monotone K := by
    intro m n h
    exact Icc_subset_Icc_right (add_le_add_left (add_le_add_right (Nat.cast_le.mpr h) s) 1)
  have cover (t : ℝ) : ∃ m, t < a m := by
    obtain ⟨m,hm⟩ := exists_nat_gt (t-s)
    exact ⟨m,by unfold a; linarith⟩
  choose u sol trap using fun n => finiteStrip hf hl dv dw vw sub pw pv (ha n)
  have comp (m : ℕ) := compactStrip (ha m).le dv.continuousOn dw.continuousOn
  have bound (m : ℕ) := (comp m).exists_bound_of_continuousOn
    (hf.2.2.mono (show strip s (a m) v w ⊆ U from fun p h => sub _ h.1.1 _ h.2))
  have mem (m n : ℕ) (h : m ≤ n) (t : ℝ) (ht : t ∈ K m) :
      (t,u n t) ∈ strip s (a m) v w := ⟨ht,trap n t (km h ht)⟩
  obtain ⟨φ,x,hφ,lim⟩ := diagonalCurves K km (fun _ => isCompact_Icc) u (by
    intro m
    obtain ⟨R,hR⟩ := (comp m).exists_bound_of_continuousOn continuous_snd.continuousOn
    obtain ⟨B,hB⟩ := bound m
    refine ⟨m,R,fun n h t ht => hR _ (mem m n h t ht), ?_⟩
    refine (LipschitzWith.uniformEquicontinuous _ (Real.toNNReal B) ?_).equicontinuous
    intro n
    have lip : LipschitzOnWith B.toNNReal (u n) (K m) := by
      apply (convex_Icc s (a m)).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
        (f' := fun t => f t (u n t))
      · exact fun t ht => ((sol n).2.2.2.2 t (km n.property ht)).mono (km n.property)
      · intro t ht
        exact NNReal.coe_le_coe.mp ((hB _ (mem m n n.property t ht)).trans
          (Real.le_coe_toNNReal B))
    exact lip.to_restrict)
  have pt (t : ℝ) (ht : t ∈ Ici s) : Tendsto (fun n => u (φ n) t) atTop (𝓝 (x t)) := by
    obtain ⟨m,hm⟩ := cover t
    exact (lim m).2.tendsto_at ⟨ht,hm.le⟩
  have inside (t : ℝ) (ht : t ∈ Ici s) : x t ∈ Icc (v t) (w t) := by
    obtain ⟨m,hm⟩ := cover t
    apply isClosed_Icc.mem_of_tendsto (pt t ht)
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop m)] with n hn
    exact trap _ t (km hn ⟨ht,hm.le⟩)
  have graph : GraphIn U (Ici s) x := fun t h => sub t h _ (inside t h)
  have cx : ContinuousOn x (Ici s) := by
    intro t ht
    obtain ⟨m,hm⟩ := cover t
    apply ((lim m).1 t ⟨ht,hm.le⟩).mono_of_mem_nhdsWithin
    exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hm))
  refine ⟨x, ?_, inside⟩
  suffices ClassicalIVP U f (Ici s) x s (x s) from this.1
  apply (ivp_iff_integral hf.1 (mem_Ici.mpr (le_refl s)) graph cx hf.2.2).mpr
  intro t ht
  obtain ⟨m,hm⟩ := cover t
  obtain ⟨B,hB⟩ := bound m
  have ev : ∀ᶠ n in atTop, m ≤ φ n := hφ.tendsto_atTop.eventually (eventually_ge_atTop m)
  have inc : Set.uIoc s t ⊆ K m := by
    rw [uIoc_of_le ht]
    exact Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hm.le)
  have hi : Tendsto (fun n => ∫ r in s..t, f r (u (φ n) r)) atTop
      (𝓝 (∫ r in s..t, f r (x r))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (F := fun n r => f r (u (φ n) r)) (fun _ => B) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [ev] with n hn
      exact ((sol (φ n)).2.2.2.1.mono (inc.trans (km hn))).aestronglyMeasurable
        measurableSet_uIoc
    · filter_upwards [ev] with n hn
      exact Eventually.of_forall fun r hr => hB _ (mem m _ hn r (inc hr))
    · refine Eventually.of_forall fun r hr => ?_
      have rs : r ∈ Ici s := (inc hr).1
      apply (hf.2.2 _ (graph r rs)).tendsto.comp
        (show Tendsto (fun n => (r,u (φ n) r)) atTop (𝓝[U] (r,x r)) from ?_)
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨tendsto_const_nhds.prodMk_nhds (pt r rs), ?_⟩
      filter_upwards [ev] with n hn
      exact (sol _).2.1 r (km hn (inc hr))
  apply tendsto_nhds_unique (pt t ht)
  apply ((pt s (mem_Ici.mpr (le_refl s))).add hi).congr'
  filter_upwards [ev] with n hn
  exact ((sol (φ n)).rebase (ks _)).2.2.2.2.2 t (km hn ⟨ht,hm.le⟩) |>.symm

theorem unitStrip : C06_03Spec.unitStrip := by
  intro s ξ
  constructor
  · rintro ⟨x,⟨hx,hs,ex⟩,h⟩
    let g := fun t => Real.exp (-t) * x t
    have dg : ∀ t ∈ Ici s, HasDerivWithinAt g 0 (Ici s) t := by
      intro t ht
      have dx : HasDerivWithinAt x (x t) (Ici s) t := hx.2.2.2.2 t ht
      simpa [g] using! ((hasDerivAt_id' t).neg.exp.hasDerivWithinAt.mul dx)
    have cg : ContinuousOn g (Ici s) := fun t ht => (dg t ht).continuousWithinAt
    have eq : ∀ t ≥ s, g t = g s := by
      intro t ht
      exact constant_of_has_deriv_right_zero (cg.mono Icc_subset_Ici_self)
        (fun r hr => (dg r hr.1).mono (Ici_subset_Ici.mpr hr.1)) t (right_mem_Icc.mpr ht)
    have hz : |g s| ≤ 0 := by
      apply ge_of_tendsto Real.tendsto_exp_neg_atTop_nhds_zero
      filter_upwards [eventually_ge_atTop s] with t ht
      rw [← eq t ht]
      unfold g
      rw [abs_mul,abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (abs_le.mpr (h t ht))
    have hz' : Real.exp (-s) * x s = 0 := abs_nonpos_iff.mp hz
    exact ex.symm.trans ((mul_eq_zero.mp hz').resolve_left (Real.exp_pos _).ne')
  · rintro rfl
    have si : SolutionInterval (Ici s) :=
      ⟨ordConnected_Ici,⟨s,mem_Ici.mpr (le_refl s),s+1,(lt_add_one s).le,(lt_add_one s).ne⟩⟩
    exact ⟨fun _ => 0, ⟨⟨si,fun _ _ => mem_univ _,continuousOn_const,continuousOn_const,
      fun t _ => (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt⟩,
      mem_Ici.mpr (le_refl s),rfl⟩,fun _ _ => ⟨by norm_num,by norm_num⟩⟩

end FourVolumes.EQ02.C06_03
