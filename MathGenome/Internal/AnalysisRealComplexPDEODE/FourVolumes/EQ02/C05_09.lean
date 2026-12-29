import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C05_09
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C05_07
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.Stability
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Set Metric Filter Topology D13Unified
namespace FourVolumes.EQ02
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
private lemma autonomousSol (F : AutonomousODE E) {I : Set ℝ} {x : ℝ → E}
    (h : ClassicalSolution F.toODE.domain F.toODE.eval I x) :
    ClassicalSolution (univ ×ˢ F.domain) (fun _ => F.toODE.eval 0) I x := by
  have e : ∀ t ∈ I, F.toODE.eval t (x t) = F.toODE.eval 0 (x t) := by
    intro t ht
    rw [F.toODE.eval_of_mem (h.2.1 t ht),
      F.toODE.eval_of_mem (show (0,x t) ∈ F.toODE.domain from h.2.1 t ht)]
    rfl
  exact ⟨h.1, fun t ht => ⟨trivial,h.2.1 t ht⟩,
    h.2.2.1, h.2.2.2.1.congr (fun t ht => (e t ht).symm),
    fun t ht => by simpa only [e t ht] using h.2.2.2.2 t ht⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma omegaConstant {x : ℝ → E} {V : E → ℝ} {K : Set E}
    (hk : IsClosed K) (hc : ContinuousOn V K) (hx : MapsTo x (Ici 0) K)
    (hm : MonotoneOn (V ∘ x) (Ici 0)) :
    ∀ p ∈ orbitOmega x, ∀ q ∈ orbitOmega x, V p ≤ V q := by
  intro p hp q hq
  have upper : ∀ t ∈ Ici (0 : ℝ), V (x t) ≤ V q := by
    intro t ht
    have sub : x '' Ici t ⊆ K ∩ V ⁻¹' Ici (V (x t)) := by
      rintro _ ⟨s,hs,rfl⟩
      have hs' := Ici_subset_Ici.mpr ht hs
      exact ⟨hx hs',hm ht hs' hs⟩
    exact (closure_minimal sub (hc.preimage_isClosed_of_isClosed hk isClosed_Ici)
      (mem_iInter₂.mp hq t ht)).2
  have sub : x '' Ici 0 ⊆ K ∩ V ⁻¹' Iic (V q) := by
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨hx ht,upper t ht⟩
  exact (closure_minimal sub (hc.preimage_isClosed_of_isClosed hk isClosed_Iic)
    (mem_iInter₂.mp hp 0 self_mem_Ici)).2

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma stay {K G : Set E} {x : ℝ → E}
    (hk : IsClosed K) (hg : IsOpen G) (hkg : K ⊆ G)
    (hc : ContinuousOn x (Ici 0)) (h0 : x 0 ∈ K)
    (step : ∀ t s : ℝ, 0 ≤ t → t ≤ s → x t ∈ K → MapsTo x (Icc t s) G → x s ∈ K) :
    MapsTo x (Ici 0) K := by
  intro b hb
  have cl : IsClosed (x ⁻¹' K ∩ Icc 0 b) := by
    rw [inter_comm]
    exact (hc.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc hk
  apply cl.mem_of_ge_of_forall_exists_gt h0 hb
  rintro t ⟨ht,ht0,htb⟩
  have ev : x ⁻¹' G ∈ 𝓝[Ici 0] t := hc t ht0 (hg.mem_nhds (hkg ht))
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhdsWithin_iff.mp ev
  let s := min b (t + ε / 2)
  have ts : t < s := lt_min htb (by linarith)
  refine ⟨s, step t s ht0 ts.le ht ?_, ts, min_le_left _ _⟩
  intro a ha
  apply hsub
  refine ⟨?_,ht0.trans ha.1⟩
  rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ha.1)]
  linarith [ha.2.trans (min_le_right b (t + ε / 2))]

theorem chetaev : chetaevSpec.{u} := by
  intro E _ _ _ F hu _hlip hdom _heq G V r hg hz hr hd hc hp hb f test stable
  have hn : ∀ a ∈ G ∩ ball 0 r, 0 ≤ LyapunovDerivative V f a := by
    rcases test with h|h
    · exact h.1
    · exact fun a ha => (h a ha).le
  have diff : ∀ a ∈ G ∩ ball 0 r, DifferentiableAt ℝ V a := fun a ha =>
    (hd.differentiableOn one_ne_zero).differentiableAt ((hg.inter isOpen_ball).mem_nhds ha)
  obtain ⟨ε,hε,he⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (F.isOpen_domain.mem_nhds hdom) (ball_mem_nhds (0 : E) hr))
  obtain ⟨δ,hδ,hstab⟩ := stable.2 ε hε
  obtain ⟨a,ha,had⟩ := Metric.mem_closure_iff.mp hz.1 (min δ ε) (lt_min hδ hε)
  rw [dist_comm,dist_zero_right,lt_min_iff] at had
  have hae : a ∈ closedBall (0 : E) ε := by simpa using had.2.le
  let x := F.toODE.solutionCurve 0 a
  let I := (F.toODE.maximalInterval 0 a).carrier
  have c := Canonical.canonical F.toODE 0 a hu (he hae).1
  have h0 : x 0 = a := c.2.1.2
  obtain ⟨all,bnd⟩ := hstab I x c.1 c.2.1.1 (by rw [h0]; exact had.1)
  have small : MapsTo x (Ici 0) (closedBall 0 ε) := fun t ht => by
    simpa using (bnd t ht).le
  have sol := autonomousSol F c.1.1
  have cx : ContinuousOn x (Ici 0) := sol.2.2.1.mono all
  have mono : ∀ D : Set ℝ, Convex ℝ D → D ⊆ Ici 0 → MapsTo x D G →
      MonotoneOn (V ∘ x) D := by
    intro D cv d g
    have m : MapsTo x D (G ∩ ball 0 r) := fun _ ht => ⟨g ht,(he (small (d ht))).2⟩
    apply monotoneOn_of_hasDerivWithinAt_nonneg cv (hd.continuousOn.comp (cx.mono d) m)
      (f' := fun t => LyapunovDerivative V f (x t))
    · intro t ht
      exact (diff _ (m (interior_subset ht))).hasFDerivAt.comp_hasDerivWithinAt t
        ((sol.2.2.2.2 t (all (d (interior_subset ht)))).mono
          (interior_subset.trans (d.trans all)))
    · exact fun _ ht => hn _ (m (interior_subset ht))
  let A := closure G ∩ closedBall (0 : E) ε
  let K := A ∩ V ⁻¹' Ici (V a)
  have va := hp a ⟨ha,(he hae).2⟩
  have ca : ContinuousOn V A := hc.mono fun _ h => ⟨h.1,(he h.2).2⟩
  have ck : IsClosed K := ca.preimage_isClosed_of_isClosed
    (isClosed_closure.inter isClosed_closedBall) isClosed_Ici
  have kg : K ⊆ G := by
    intro z hz'
    by_contra h
    have fr : z ∈ frontier G := ⟨hz'.1.1, fun hz => h (interior_subset hz)⟩
    exact (va.trans_le (show V a ≤ V z from hz'.2)).ne' (hb z ⟨fr,(he hz'.1.2).2⟩)
  have keep : MapsTo x (Ici 0) K := by
    apply stay ck hg kg cx
    · rw [h0]
      exact ⟨⟨subset_closure ha,hae⟩,show V a ≤ V a from le_rfl⟩
    intro t s ht ts kt m
    refine ⟨⟨subset_closure (m (right_mem_Icc.mpr ts)),small (ht.trans ts)⟩,?_⟩
    exact (show V a ≤ V (x t) from kt.2).trans
      (mono _ (convex_Icc t s) (fun _ h => ht.trans h.1) m
        (left_mem_Icc.mpr ts) (right_mem_Icc.mpr ts) ts)
  have trapped : closure (x '' (I ∩ Ici 0)) ⊆ closedBall 0 ε :=
    closure_minimal (image_subset_iff.mpr fun _ h => small h.2) isClosed_closedBall
  have lim := precompactOrbit F hu I x c.1.1 c.2.1.1
    (fun J y h e _ ht => c.1.2 J y h e ht.1)
    ((isCompact_closedBall _ _).of_isClosed_subset isClosed_closure trapped)
    (fun _ ht => (he (trapped ht)).1)
  obtain ⟨p,hp'⟩ := lim.2.1
  obtain ⟨y,hy,yr⟩ := lim.2.2.2.2.2.1 p hp'
  have ym : ∀ t, y t ∈ orbitOmega x := fun t => yr (mem_range_self t)
  have bound : ∀ t, y t ∈ G ∩ ball 0 r := by
    intro t
    have k : y t ∈ K := closure_minimal (image_subset_iff.mpr keep) ck
      (mem_iInter₂.mp (ym t) 0 self_mem_Ici)
    exact ⟨kg k,(he k.1.2).2⟩
  have cmp := omegaConstant ck (ca.mono inter_subset_left) keep
    (mono _ (convex_Ici 0) (Subset.refl _) (fun _ ht => kg (keep ht)))
  have eq : V ∘ y = fun _ => V p := funext fun t =>
    le_antisymm (cmp _ (ym t) _ hp') (cmp _ hp' _ (ym t))
  have sy := autonomousSol F hy.1
  have zero : ∀ t, LyapunovDerivative V f (y t) = 0 := by
    intro t
    have dy : HasDerivAt (V ∘ y) (LyapunovDerivative V f (y t)) t :=
      (diff _ (bound t)).hasFDerivAt.comp_hasDerivAt t
        (hasDerivWithinAt_univ.mp (sy.2.2.2.2 t (mem_univ t)))
    rw [eq] at dy
    exact dy.unique (hasDerivAt_const t (V p))
  rcases test with h|h
  · exact h.2 ⟨y,sy,fun t => ⟨bound t,zero t⟩⟩
  · exact (h _ (bound 0)).ne' (zero 0)

end FourVolumes.EQ02
