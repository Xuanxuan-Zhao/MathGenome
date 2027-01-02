import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.QuasiChartTransfer
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC06_04

noncomputable section
open Set Filter Topology
open scoped ENNReal ContDiff
namespace IndexGeometry.GEO12.Parabolic.QuasiChartTransfer
open Sobolev hiding Holder holderNorm
open Systems IndexGeometry.GEO12.Localization Flat QuasilinearLocal
open Charts hiding zero_mul
open Bundle C06_04 C06_04.Continuation
variable {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}
  {G : Background E} {Q : QuasilinearData E} {a x : M} {u v : Path E} {α T l L : ℝ}

set_option maxHeartbeats 1200000

/-- Uniform comparison from local raw estimates to the cutoff forcing norm.
The constant is independent of the time set. -/
def RawBound (P : SchauderCover G) (I : Set ℝ) (α B : ℝ) (w : Path E) :=
  ∀ j i, HB M (outer P j) I α B (rawComponents P w j i)

lemma raw_overlap (P : SchauderCover G) (ha : 0 < α) (ha' : α < 1)
    (u : Fin G.atlas.count) (i : Fin E.rank) (j : Fin P.count) {z : X M} {r : ℝ}
    (hr : 0 < r) (hs : Metric.closedBall z r ⊆ overlap P u j) :
    ∃ C : ℝ, 0 < C ∧ ∀ I B w, 0 ≤ B → RawBound P I α B w →
      HB M (Metric.ball z r) I α (C*B) (entry G w u i) := by
  have ch : Change M (outer P j) z r (changeChart P u j) :=
    ⟨hr,Metric.isOpen_ball,fun _ hy => Metric.ball_subset_ball (P.margin j).le (hs hy).2.2,
      ((transition_smooth P u j).1.mono hs)⟩
  obtain ⟨D,hD,_,hd⟩ := ch.bound
  have hD0 := zero_lt_one.trans_le hD
  obtain ⟨W,hW,hw⟩ := uniform_smooth ha ha' (Charts.factor P u j i)
    (fun k => ((transition_smooth P u j).2 i k).mono hs)
  let C := (Fintype.card (Fin E.rank) : ℝ) * (2*W*D^α)
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C+1,by positivity,?_⟩
  intro I B w hB hb
  let φ := changeChart P u j
  have pullRaw (k : Fin E.rank) : HB M (Metric.ball z r) I α (D^α*B)
      (fun p => rawComponents P w j k (φ p.1,p.2)) := by
    have hm (p : X M × ℝ) (hp : p ∈ Metric.ball z r ×ˢ I) :
        (φ p.1,p.2) ∈ outer P j ×ˢ I := ⟨ch.mem hp.1,hp.2⟩
    refine ⟨by positivity,fun p hp => ((hb j k).size _ (hm p hp)).trans
      (le_mul_of_one_le_left hB (Real.one_le_rpow hD ha.le)),fun p hp q hq => ?_⟩
    have he : distance (M := M) (φ p.1,p.2) (φ q.1,q.2) ≤ D * distance (M := M) p q := by
      unfold distance
      rw [mul_add]
      exact add_le_add (hd _ hp.1 _ hq.1) (le_mul_of_one_le_left (Real.sqrt_nonneg _) hD)
    refine (((hb j k).diff _ (hm p hp) _ (hm q hq)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (distance_nonneg _ _) he ha.le) hB)).trans_eq ?_
    rw [Real.mul_rpow hD0.le (distance_nonneg _ _)]
    ring
  have h := hb_sum (show 0 ≤ 2*W*(D^α*B) by positivity) fun k =>
    hb_mul (hw k I) (pullRaw k)
  apply (h.mono (show (Fintype.card (Fin E.rank) : ℝ) * (2*W*(D^α*B)) ≤ (C+1)*B by
    unfold C; rw [add_mul,one_mul]; simp only [mul_assoc]; exact le_add_of_nonneg_right hB)
    ).restrict_eq (Subset.refl _)
  intro p hp
  exact transition_formula P u j (hs (Metric.ball_subset_closedBall hp.1)) _ p.2 i

lemma raw_entry (P : SchauderCover G) (ha : 0 < α) (ha' : α < 1)
    (u : Fin G.atlas.count) (i : Fin E.rank) :
    ∃ C : ℝ, 0 < C ∧ ∀ I B w, 0 ≤ B → RawBound P I α B w →
      HB M (C06_04.Continuation.chartDomain G u) I α (C*B) (entry G w u i) := by
  have hs : core G.atlas u ⊆ ⋃ j, overlap P u j := by
    obtain ⟨δ,hd,hc⟩ := overlap_number P u
    intro y hy
    obtain ⟨j,hj⟩ := hc y hy
    exact mem_iUnion.mpr ⟨j,hj (Metric.mem_ball_self hd)⟩
  obtain ⟨n,j,z,r,hr,hsub,δ,hd,hc⟩ := finite_balls (M := M)
    (core_compact G u) (overlap P u) (overlap_open P u) hs
  obtain ⟨C,hC,h⟩ := uniform_finite fun k => raw_overlap P ha ha' u i (j k) (hr k) (hsub k)
  refine ⟨(1+2/δ^α)*C,by positivity,?_⟩
  intro I B w hB hw
  have near (y) (hy : y ∈ core G.atlas u) :
      HB M (Metric.ball y δ) I α (C*B) (entry G w u i) := by
    obtain ⟨k,hk⟩ := hc y hy
    obtain ⟨b,hb,hk'⟩ := h k
    exact ((hk' I B w hB hw).mono (mul_le_mul_of_nonneg_right hb hB)).restrict_eq hk
      (fun _ _ => rfl)
  have off (p) (hp : p ∈ C06_04.Continuation.chartDomain G u ×ˢ I) (hn : p.1 ∉ core G.atlas u) :
      entry G w u i p = 0 := component_off_core G u hp.1 hn _ i
  have size (p) (hp : p ∈ C06_04.Continuation.chartDomain G u ×ˢ I) : ‖entry G w u i p‖ ≤ C*B := by
    by_cases h : p.1 ∈ core G.atlas u
    · exact (near p.1 h).size p ⟨Metric.mem_ball_self hd,hp.2⟩
    rw [off p hp h,norm_zero]
    positivity
  rw [mul_assoc]
  refine ⟨by positivity,fun p hp => (size p hp).trans
    (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity))),?_⟩
  apply glue_diff hd ha (mul_nonneg hC.le hB) off size
  exact fun p hp h q hq he => (near p.1 h).diff p ⟨Metric.mem_ball_self hd,hp.2⟩ q ⟨he,hq.2⟩

lemma raw_forcing (P : SchauderCover G) (ha : 0 < α) (ha' : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ I B w, 0 ≤ B → RawBound P I α B w → ForcingBound G I α (C*B) w := by
  obtain ⟨C,hC,h⟩ := uniform_finite fun p : Fin G.atlas.count × Fin E.rank =>
    raw_entry P ha ha' p.1 p.2
  refine ⟨C,hC,?_⟩
  intro I B w hB hw j i
  obtain ⟨b,hb,hj⟩ := h (j,i)
  exact (hj I B w hB hw).mono (mul_le_mul_of_nonneg_right hb hB)

lemma quasi_contact {s r : Field E} (hx : x ∈ patch E a)
    {W : Correction E} (hf : ChartFormula G a W)
    (h : ∀ i, Contact (chart a x) (localField a s i) (localField a r i))
    (Q : QuasilinearData E) (t : ℝ) :
    jet G.conn a t s x = jet G.conn a t r x ∧ quasiAt G Q a t s x = quasiAt G Q a t r x := by
  have hy : chart a x ∈ domain E a univ := ⟨x,⟨hx,trivial⟩,rfl⟩
  have hs := hf.2 _ hy s (fun i => (h i).left)
  have hr := hf.2 _ hy r (fun i => (h i).right)
  dsimp only [Expansion] at hs hr
  rw [(chart a).left_inv hx.1] at hs hr
  have val (i) := (h i).jet.1
  have dv (i) := (h i).jet.2.1
  have sec (i j) : second G.metric G.conn a s x i j = second G.metric G.conn a r x i j := by
    apply (E.coord a x).injective
    funext k
    rw [hs.2,hr.2]
    simp only [spatialPartial,val,dv,(h k).d2_eq (M := M)]
  have ej : jet G.conn a t s x = jet G.conn a t r x := by
    have e : E.coord a x (s x) = E.coord a x (r x) := by
      funext k
      have h0 := val k
      unfold localField at h0
      rwa [(chart a).left_inv hx.1] at h0
    simp only [jet,e]
    congr 3
    funext i k
    rw [hs.1,hr.1]
    simp only [spatialPartial,val,dv]
  exact ⟨ej,by simp only [quasiAt,ej,Systems.principal,sec]⟩

lemma quasi_descent {s : Field E} (hq : QuasilinearSystem G Q)
    (hx : x ∈ patch E a) (hs : ∀ i, ContDiffAt ℝ 2 (localField a s i) (chart a x))
    {t : ℝ} (ha : jet G.conn a t s x ∈ Q.allowed a) :
    quasiAt G Q x t s x = quasiAt G Q a t s x := by
  have hn : (chart a).target ∈ 𝓝 (chart a x) :=
    mem_of_superset (chart_domain_nhds G.closed hx) fun _ h => (domain_target h).1
  obtain ⟨r,hr,he⟩ := match_section hn s hs
  have h (i) : Contact (chart a x) (localField a r i) (localField a s i) :=
    ⟨(Reference.local_smooth G hx (patch_open E a) hx hr i).of_le (by simp),hs i,he i⟩
  have xx : x ∈ patch E x := ⟨mem_extChartAt_source x,E.covers x⟩
  obtain ⟨W,hW⟩ := Reference.formulas G
  have ea := quasi_contact hx (hW a) h Q t
  have ex := quasi_contact xx (hW x) (contact_change G.closed hx xx h) Q t
  rw [← ex.2,← ea.2]
  exact ((hq.2 a x hx t r _ (patch_open E a) hx hr).2 (ea.1.symm ▸ ha)).symm

lemma frozen_at (G : Background E) (Q : QuasilinearData E) (p : Path E)
    (hx : x ∈ patch E a) (t : ℝ) (v : Field E) :
    linearAt G (frozen G Q p) a t v x =
    Systems.principal G.metric G.conn a (Q.A a (jet G.conn a t (p t) x)) v x := by
  have he (v : Vec E) : Systems.act (E := E) 0 v = 0 := by funext i; simp [Systems.act]
  simp only [linearAt,frozen,Function.comp_apply,chartJet,(chart a).left_inv hx.1,he,
    Pi.zero_apply,Finset.sum_const_zero,add_zero,map_zero]

lemma raw_regular (P : SchauderCover G) (ht : 0 < T) (ha : 0 < α) (ha' : α < 1)
    (hr : u ∈ Holder G.atlas (Icc 0 T) 2 α) (j : Fin P.count)
    (y : X M × ℝ) (hy : y ∈ outer P j ×ˢ Icc 0 T) (i : Fin E.rank) :
    ContDiffAt ℝ 2 (localField (frame P j) (u y.2) i) y.1 := by
  obtain ⟨U,hU,hu⟩ := chart_control P α T ha ha' ht
  have reg (k) := (hu 0 T ht (by simp) 2 (.inr rfl) u hr _ ENNReal.toReal_nonneg
    (ENNReal.ofReal_toReal hr.2.2.2.1.ne).ge j k).1
  exact (raw_space P j reg y.2 hy.2 i).contDiffAt (Metric.isOpen_ball.mem_nhds hy.1)

lemma error_formula (P : SchauderCover G) (j : Fin P.count)
    (hq : QuasilinearSystem G Q) {p : Path E}
    (ha : LinearSystem G (Icc 0 T) α l L (frozen G Q p)) (ht : 0 < T)
    (hu : u ∈ Holder G.atlas (Icc 0 T) 2 α) (hv : v ∈ Holder G.atlas (Icc 0 T) 2 α)
    (y : X M × ℝ) (hy : y ∈ outer P j ×ˢ Icc 0 T)
    (hu' : chartJet G (frame P j) u y ∈ Q.allowed (frame P j))
    (hv' : chartJet G (frame P j) v y ∈ Q.allowed (frame P j)) (i : Fin E.rank) :
    let a := frame P j
    let A := fun r => Q.A a (chartJet G a r y)
    let B := fun r => Q.B a (chartJet G a r y)
    let H := fun r k m => chartSecond G a r k m i y
    rawComponents P (localError G Q p (Icc 0 T) u v) j i y =
      (∑ k, ∑ m, (((A u k m - A p k m : ℝ) : K) * (H u k m - H v k m) +
        ((A u k m - A v k m : ℝ) : K) * H v k m)) + (B u i - B v i) := by
  intro a A B H
  let x := (chart a).symm y.1
  have hd := domain_target (P.inside j (Metric.ball_subset_closedBall hy.1))
  have hx : x ∈ patch E a := hd.2
  have he : chart a x = y.1 := (chart a).right_inv hd.1
  obtain ⟨W,hW⟩ := Reference.formulas G
  have eval (r) (hr : r ∈ Holder G.atlas (Icc 0 T) 2 α)
      (hr' : chartJet G a r y ∈ Q.allowed a) :
      E.coord a x (quasiAt G Q x y.2 (r y.2) x -
        linearOperator G (frozen G Q p) r y.2 x) i =
        (∑ k, ∑ m, ((A r k m - A p k m : ℝ) : K) * H r k m) + B r i := by
    have reg : ∀ i, ContDiffAt ℝ 2 (localField a (r y.2) i) (chart a x) := by
      rw [he]
      exact raw_regular P ht ha.1 ha.2.1 hr j y hy
    unfold linearOperator
    rw [quasi_descent hq hx reg hr',Bundle.descent (fun b => ⟨_,hW b⟩) hx ha hy.2 _ reg,
      frozen_at G Q p hx]
    change E.coord a x ((∑ k, ∑ m, (A r k m : K) • second G.metric G.conn a (r y.2) x k m)
      + (E.coord a x).symm (B r) -
      ∑ k, ∑ m, (A p k m : K) • second G.metric G.conn a (r y.2) x k m) i = _
    simp only [map_sub,map_add,map_sum,map_smul,LinearEquiv.apply_symm_apply,Pi.sub_apply,
      Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sub_mul,
      Finset.sum_sub_distrib]
    exact add_sub_right_comm _ _ _
  obtain ⟨e1,e2⟩ := operators_sub ht ha hu hv _ hy.2 x
  change E.coord a x (localError G Q p (Icc 0 T) u v y.2 x) i = _
  have eq : localError G Q p (Icc 0 T) u v y.2 x =
      (quasiAt G Q x y.2 (u y.2) x - linearOperator G (frozen G Q p) u y.2 x) -
      (quasiAt G Q x y.2 (v y.2) x - linearOperator G (frozen G Q p) v y.2 x) := by
    simp only [localError,lin,QuasilinearLocal.residual,evolution,Pi.sub_apply,Pi.zero_apply,add_zero,e1,e2]
    abel
  rw [eq,map_sub,Pi.sub_apply,eval u hu hu',eval v hv hv',add_sub_add_comm]
  congr 1
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
  simp only [RCLike.ofReal_sub]
  ring

theorem coordinate_identity : coordinateIdentity := by
  intro M K inst E G Q α l L T p u v P j hq _ _ ht _ _ _ ha hu hv y hy a hu' hv' i
  exact error_formula P j hq ha ht hu hv y hy hu' hv' i

theorem uniform_comparison : comparison := by
  intro M K inst E G P α ha ha'
  obtain ⟨C,hC,h⟩ := raw_forcing P ha ha'
  refine ⟨C,hC,?_⟩
  intro I B w hB hw j i
  have hb := h I B w hB (fun k m =>
    ⟨(hw k m).1,(hw k m).2.1,(hw k m).2.2⟩) j i
  exact ⟨hb.pos,hb.size,hb.diff⟩

end IndexGeometry.GEO12.Parabolic.QuasiChartTransfer
