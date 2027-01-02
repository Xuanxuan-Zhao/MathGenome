import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD04_09
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultD04_08
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.YamabeValues
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.YamabeBootstrap
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
namespace IndexGeometry.GEO12.Yamabe
open Geometry SliceData Parabolic Parabolic.Systems Parabolic.C06_05 Sobolev
open private rate_eq from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultD04_08
set_option maxHeartbeats 1200000
variable {M : Manifold} {P : ChartPartition M} {g₀ : RiemannianMetric M}
  {G : Background (line M)} {v : ℝ → M → ℝ} {I : Set ℝ}

private lemma exhaust (sys : QuasilinearSystem G (data g₀))
    (cond : SliceCondition G (data g₀) (forcing P g₀))
    (start : ∃ b : ℝ, 0 < b ∧ ∃ w : Path (line M), w 0 = (fun _ => 1) ∧
      SmoothSolution G (data g₀) (forcing P g₀) (Icc 0 b) w)
    (extend : ∀ T : ℝ, 0 < T → ∀ w : Path (line M), w 0 = (fun _ => 1) →
      SmoothSolution G (data g₀) (forcing P g₀) (Ico 0 T) w →
      ∃ b : ℝ, T < b ∧ ∃ u : Path (line M), u 0 = (fun _ => 1) ∧
        SmoothSolution G (data g₀) (forcing P g₀) (Icc 0 b) u) :
    ∃ w : Path (line M), w 0 = (fun _ => 1) ∧
      SmoothSolution G (data g₀) (forcing P g₀) (Ici 0) w := by
  classical
  let D := {b : ℝ | 0 < b ∧ ∃ w : Path (line M), w 0 = (fun _ => 1) ∧
    SmoothSolution G (data g₀) (forcing P g₀) (Icc 0 b) w}
  have ne : D.Nonempty := start
  choose u hu using (fun b : D => b.property.2)
  have pick (t : ℝ) : ∃ b : D, (∃ c ∈ D, t ≤ c) → t ≤ b.val := by
    by_cases h : ∃ c ∈ D, t ≤ c
    · obtain ⟨c,hc,e⟩ := h
      exact ⟨⟨c,hc⟩,fun _ => e⟩
    exact ⟨ne.to_subtype.some,fun e => (h e).elim⟩
  choose b hb using pick
  let w : Path (line M) := fun t => u (b t) t
  have init : w 0 = (fun _ => 1) := (hu _).1
  have each (c : D) : SmoothSolution G (data g₀) (forcing P g₀) (Icc 0 c.val) w := by
    apply congr_sol (hu c).2
    intro t ht
    have h := lt_min (b t).property.1 c.property.1
    exact smooth_uniqueness G _ _ sys cond (Icc 0 (min (b t).val c.val)) 0
      ordConnected_Icc ⟨left_mem_Icc.mpr h.le, fun _ e => e.1⟩ _ _
      (restrict_sol h (Icc_subset_Icc_right (min_le_left _ _)) (hu (b t)).2)
      (restrict_sol h (Icc_subset_Icc_right (min_le_right _ _)) (hu c).2)
      ((hu _).1.trans (hu c).1.symm)
      (show t ∈ Icc 0 (min (b t).val c.val) from
        ⟨ht.1,le_min (hb t ⟨c,c.property,ht.2⟩) ht.2⟩)
  have glue (J : Set ℝ) (sub : J ⊆ Ici 0) (hd : UniqueDiffOn ℝ J)
      (cover : ∀ t ∈ J, ∃ c ∈ D, t < c) :
      SmoothSolution G (data g₀) (forcing P g₀) J w := by
    constructor
    · intro a p hp
      obtain ⟨c,hc,e⟩ := cover p.2 hp.2
      apply ((each ⟨c,hc⟩).1 a p ⟨hp.1,sub hp.2,e.le⟩).mono_of_mem_nhdsWithin
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (continuous_snd.continuousAt (gt_mem_nhds e))] with q hq he
      exact ⟨hq.1,sub hq.2,le_of_lt he⟩
    intro t ht
    obtain ⟨c,hc,e⟩ := cover t ht
    have H := each ⟨c,hc⟩
    have ht' : t ∈ Icc 0 c := ⟨sub ht,e.le⟩
    refine ⟨(H.2 t ht').1,?_⟩
    rw [← (H.2 t ht').2]
    have hn : Icc 0 c ∈ 𝓝[J] t := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds e)]
        with r hr er using ⟨sub hr,le_of_lt er⟩
    funext x
    unfold timeDerivative
    congr 1
    exact derivWithin_of_mem_nhdsWithin hn (hd t ht) (sol_deriv H x t ht').differentiableWithinAt
  refine ⟨w,init,glue _ Subset.rfl (uniqueDiffOn_Ici _) ?_⟩
  intro t _
  by_contra! h
  have bd : BddAbove D := ⟨t,h⟩
  obtain ⟨c,hc⟩ := ne
  have hp := hc.1.trans_le (le_csSup bd hc)
  obtain ⟨d,ed,hD⟩ := extend _ hp w init (glue _ Ico_subset_Ici_self (uniqueDiffOn_Ico _ _)
    fun _ hr => exists_lt_of_lt_csSup (show D.Nonempty from ⟨c,hc⟩) hr.2)
  exact ed.not_ge (le_csSup bd (show d ∈ D from ⟨hp.trans ed,hD⟩))

private def ChartBounds (J : Set ℝ) (u : ℝ → M → ℝ) : Prop :=
  ∀ (z : M) (K : Set (X M)), IsCompact K → K ⊆ (chart z).target →
    ∀ k : ℕ, ∃ C : ℝ, ∀ t ∈ J, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ k (u t ∘ (chart z).symm) x‖ ≤ C

private lemma tailBounds [ConnectedSpace M] {g : ℝ → RiemannianMetric M}
    (hf : flow P I g₀ g) (hu : factor I g₀ g v) {T : ℝ} (ht : 0 < T) :
    ∃ l h : ℝ, 0 < l ∧ l ≤ h ∧ (∀ t ∈ I, t ≤ T → ∀ x, v t x ∈ Icc l h) ∧
      ChartBounds (I ∩ Icc (T/2) T) v := by
  let m := min 0 (sInf (range (scalar g₀)))
  let U := Real.exp (c M.dim * (r P g₀ - m) * T)
  obtain ⟨C,k,_,_,_,hp,val⟩ := positiveBound M P I g₀ g v hf hu T ht.le
  let l := k * C * U ^ (1 - q M.dim) * volume P g₀
  have hval (t) (h : t ∈ I) (e : t ≤ T) (x : M) : v t x ∈ Icc l U := by
    obtain ⟨h₁,h₂,h₃⟩ := val t h e x
    exact ⟨h₂.trans h₃,h₁⟩
  have hle := (hval 0 hf.2.2.1 ht.le (Classical.arbitrary M))
  have hl : l ≤ U := hle.1.trans hle.2
  refine ⟨l,U,hp,hl,hval,?_⟩
  intro z K hK sub n
  let B := |m| + |r P g₀|
  obtain ⟨_,_,_,_,A,hA⟩ := bootstrap M g₀ z K hK sub l U B T (T/2) hp hl
    (by unfold B; positivity) (by linarith) (by linarith)
  refine ⟨A n,?_⟩
  rintro t ⟨hi,lo,up⟩ x hx
  have hs := hf.2.2.2.1.out hf.2.2.1 hi
  refine (hA P I g v 0 t hf hu hs (by linarith) (by linarith) ?_).2 n t
    ⟨by linarith,le_rfl⟩ x hx
  intro s h
  obtain ⟨h₁,h₂,_⟩ := curvatureBounds M P I g₀ g v hf hu s (hs h)
  refine ⟨?_,hval s (hs h) (h.2.trans up)⟩
  change m ≤ _ at h₁
  unfold B
  rw [abs_le]
  constructor <;> linarith [neg_le_abs m,le_abs_self (r P g₀),abs_nonneg m,abs_nonneg (r P g₀)]

private lemma closedBounds (hc : Closed M) (hv : SmoothPath (E := line M) (Ici 0) v)
    (S : ℝ) : ChartBounds (Icc 0 S) v := by
  intro z K hK sub k
  have hs : ContDiffOn ℝ ∞ (fun p : X M × ℝ => v p.2 ((chart z).symm p.1))
      ((chart z).target ×ˢ Ici 0) := by
    apply ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).contDiff.comp_contDiffOn (hv z)).mono
    intro p hp
    exact ⟨⟨_,⟨⟨(chart z).map_target hp.1,mem_univ _⟩,mem_univ _⟩,(chart z).right_inv hp.1⟩,hp.2⟩
  have h := Extension.continuous_spatial (Coordinates.targetOpen z hc) (uniqueDiffOn_Ici _) k hs
  obtain ⟨C,H⟩ := (hK.prod (isCompact_Icc (a := (0:ℝ)) (b := S))).exists_bound_of_continuousOn
    (h.mono (prod_mono sub Icc_subset_Ici_self))
  exact ⟨C,fun t ht x hx => H (x,t) ⟨hx,ht⟩⟩

private lemma continuationBounds {T l h : ℝ} (hc : Closed M)
    (sec : ∀ u : M → ℝ, (line M).SectionOn univ u ↔ ScalarOn M univ u)
    (conn : ∀ (u : M → ℝ) x w, covD G.conn u x w = d u x w)
    (smooth : ∀ t ∈ I, ScalarOn M univ (v t))
    (time : I ⊆ Icc 0 T) (hl : 0 < l) (val : ∀ t ∈ I, ∀ x, v t x ∈ Icc l h)
    (bounds : ChartBounds I v) :
    CompactJets G (data g₀) I v ∧ SpatialBounds (E := line M) I v := by
  let L : ℝ →L[ℝ] Vec (line M) := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℝ
  have chartSet (a : M) (S : Set M) (hs : IsCompact S) (sub : S ⊆ patch (line M) a) :
      IsCompact (chart a '' S) ∧ chart a '' S ⊆ (chart a).target :=
    ⟨hs.image_of_continuousOn ((continuousOn_extChartAt (I := M.model) a).mono (fun _ hx => (sub hx).1)),
      image_subset_iff.mpr fun _ hx => (chart a).map_source (sub hx).1⟩
  constructor
  · intro a S hs sub
    obtain ⟨hk,ht⟩ := chartSet a S hs sub
    obtain ⟨C,H⟩ := bounds a _ hk ht 1
    let B := Metric.closedBall (0 : Ix M → Vec (line M)) |C|
    refine ⟨(chart a '' S) ×ˢ Icc 0 T ×ˢ (L '' Icc l h) ×ˢ B,
      hk.prod (isCompact_Icc.prod ((isCompact_Icc.image L.continuous).prod
        (isCompact_closedBall _ _))),?_,?_⟩
    · rintro ⟨y,t,u,w⟩ ⟨⟨x,hx,rfl⟩,_,⟨b,hb,rfl⟩,_⟩
      exact ⟨⟨x,⟨sub hx,mem_univ _⟩,rfl⟩,hl.trans_le hb.1⟩
    intro t ht' x hx
    refine ⟨mem_image_of_mem _ hx,time ht',⟨v t x,val t ht' x,rfl⟩,?_⟩
    unfold B
    rw [Metric.mem_closedBall,dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg (abs_nonneg C)).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg (abs_nonneg C)).mpr
    intro j
    change ‖(first G.conn (v t) x (axis a x i) : ℝ)‖ ≤ |C|
    rw [Reference.first_cov G isOpen_univ (mem_univ x) ((sec _).mpr (smooth t ht')),conn]
    change ‖Coordinates.partialCoord a (v t) i x‖ ≤ |C|
    rw [Coordinates.partial_eq a hc ((smooth t ht').mono (subset_univ _)) (sub hx).1]
    have e := H t ht' _ (mem_image_of_mem (chart a) hx)
    rw [norm_iteratedFDeriv_one] at e
    apply (ContinuousLinearMap.le_opNorm _ _).trans
    rw [Pi.norm_single,norm_one,mul_one]
    exact e.trans (le_abs_self _)
  · intro k a S hs sub
    obtain ⟨hk,ht⟩ := chartSet a S hs sub
    obtain ⟨C,H⟩ := bounds a _ hk ht k
    refine ⟨‖L‖ * C,fun t ht' x hx => ?_⟩
    have hm := mem_image_of_mem (chart a) hx
    have hd := (Coordinates.inChart a ((smooth t ht').mono (subset_univ _))).contDiffAt
      ((Coordinates.targetOpen a hc).mem_nhds (ht hm))
    exact (L.norm_iteratedFDeriv_comp_left hd (n := k) (by simp)).trans
      (mul_le_mul_of_nonneg_left (H t ht' _ hm) (norm_nonneg _))

theorem global_flow : Specs.IndexGeometry.GEO12.D04_09.result := by
  intro M inst hc hn P g₀
  obtain ⟨sec,path,_,_,avg,G,_,conn,sys,adm,ev,scales⟩ := realize hc hn P g₀
  have cond : SliceCondition G (data g₀) (forcing P g₀) :=
    Or.inr ⟨1/2,(scales _ (by norm_num) (by norm_num)).1⟩
  have recover (J : Set ℝ) (zero : 0 ∈ J) (ord : J.OrdConnected) (sub : J ⊆ Ici 0)
      (pos : ∃ t ∈ J, 0 < t) (u : Path (line M)) (init : u 0 = (fun _ => 1))
      (sol : SmoothSolution G (data g₀) (forcing P g₀) J u) :
      ∃ g, flow P J g₀ g ∧ factor J g₀ g u := by
    have sm := (path J u).mp sol.1
    have existsMetric (t : ℝ) : ∃ g, t ∈ J → conformal g₀ g (u t) := by
      by_cases ht : t ∈ J
      · have hs : ScalarOn M univ (u t) :=
          sm.comp (f := fun x : M => (t,x)) (contMDiffOn_const.prodMk contMDiffOn_id)
            (fun x hx => ⟨ht,hx⟩)
        have hp := (adm _ _).mp (sol.2 t ht).1
        exact ⟨Conformal.rescale g₀ _ hs hp,fun _ x => ⟨hp x,fun _ _ => rfl⟩⟩
      exact ⟨g₀,fun e => (ht e).elim⟩
    choose g hg using existsMetric
    have fac : factor J g₀ g u := ⟨sm,fun x => congrFun init x,hg⟩
    refine ⟨g,recovery M P J g₀ g u hc hn zero ord sub pos fac (Or.inl ?_),fac⟩
    intro t ht x
    have hs := slice fac ht
    have eq := (ev u t hs x).trans (rate_eq hn hs (hg t ht)
      ((avg _ hs (fun y => (hg t ht y).1)).1 _ (hg t ht)) x)
    rw [← eq]
    exact hasDerivWithinAt_pi.mp (sol_deriv sol x t ht) 0
  have start := smooth_short_time G _ _ sys cond 0 (fun _ => 1)
    ((sec _).mpr contMDiffOn_const) ((adm _ _).mpr fun _ => one_pos)
  have globalSol : ∃ u : Path (line M), u 0 = (fun _ => 1) ∧
      SmoothSolution G (data g₀) (forcing P g₀) (Ici 0) u := by
    apply exhaust sys cond start
    intro T ht u init sol
    have h0 := left_mem_Ico.mpr ht
    have ha : T/2 ∈ Ico 0 T := ⟨by linarith,by linarith⟩
    obtain ⟨g,hf,hu⟩ := recover _ h0 ordConnected_Ico Ico_subset_Ici_self
      ⟨T/2,ha,half_pos ht⟩ u init sol
    obtain ⟨l,h,hl,_,val,bds⟩ := tailBounds hf hu ht
    have sub : Ico (T/2) T ⊆ Ico 0 T := Ico_subset_Ico_left ha.1
    have ctrl := continuationBounds (g₀ := g₀) (v := u) (I := Ico (T/2) T) hc sec conn
      (fun _ e => slice hu (sub e)) (T := T) (fun _ e => ⟨(sub e).1,e.2.le⟩)
      hl (h := h) (fun _ e => val _ (sub e) e.2.le) (by
        intro z K hk hk' n
        obtain ⟨C,H⟩ := bds z K hk hk' n
        exact ⟨C,fun t e => H t ⟨sub e,e.1,e.2.le⟩⟩)
    obtain ⟨b,hb,w,hw,eq,_⟩ := smooth_continuation G _ _ sys cond 0 T ht u sol ⟨_,ha,ctrl⟩
    exact ⟨b,hb,w,(eq h0).trans init,hw⟩
  obtain ⟨u,init,sol⟩ := globalSol
  obtain ⟨g,hf,hu⟩ := recover (Ici 0) self_mem_Ici ordConnected_Ici Subset.rfl
    ⟨1,by norm_num,by norm_num⟩ u init sol
  refine ⟨g,u,hf,hu,fun S hs => ⟨?_,closedBounds hc sol.1 S⟩⟩
  obtain ⟨l,h,hl,le,val,_⟩ := tailBounds hf hu (show 0 < S+1 by linarith)
  exact ⟨l,h,hl,le,fun t e => val t e.1 (e.2.trans (by linarith))⟩

end IndexGeometry.GEO12.Yamabe
