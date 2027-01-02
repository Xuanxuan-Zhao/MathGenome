import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Geometry.Manifold.PartitionOfUnity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SliceRegularity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Parabolic
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.HigherHolder

noncomputable section
open Set Filter Topology
open scoped ENNReal ContDiff Manifold
namespace IndexGeometry.GEO12.Support.SliceRegularity
open IndexGeometry.GEO12.Parabolic.Systems Sobolev IndexGeometry.GEO12.Localization Localization.Higher
  Localization.Charts Localization.Bundle
open Specs.IndexGeometry.GEO12.Parabolic.SliceRegularity

abbrev LowerOrderOnScales := @_root_.IndexGeometry.GEO12.Parabolic.Systems.LowerOrderOnScales
abbrev FullSliceHypotheses := @_root_.IndexGeometry.GEO12.Parabolic.Systems.FullSliceHypotheses

theorem full_of_preserves : ofPreserves := by
  intro M K _ E G Q α F h hp
  refine ⟨h, ?_⟩
  intro k a b hab I v hv hv'
  obtain ⟨_,_,inc⟩ := inclusion G (k+2) (k+1) (by omega) α (b-a) h.1 h.2.1 (sub_pos.mpr hab)
  exact (inc a b hab le_rfl _ (hp k a b hab v hv hv')).1

variable {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}
  {G : Background E} {Q : QuasilinearData E} {α a b B : ℝ} {m : ℕ}
  {I : Set ℝ} {v : Path E}

def chartJets (P : SchauderCover G) (I : Set ℝ) (m : ℕ) (α B : ℝ) (v : Path E) :=
  ∀ j i, Jets M (Metric.ball (P.center j) (P.R j)) I m α B (rawComponents P v j i)

lemma chart_bound (P : SchauderCover G) (m : ℕ) {T : ℝ} (ha : 0 < α) (ha' : α < 1)
    (ht : 0 < T) : ∃ C : ℝ, 0 < C ∧ ∀ c d : ℝ, c < d → d-c ≤ T →
    ∀ u ∈ Holder G.atlas (Icc c d) m α,
      chartJets P (Icc c d) m α (C * scaleNorm G.atlas (Icc c d) m α u) u := by
  obtain ⟨A,hA,out⟩ := outer P m α T ha ha' ht
  obtain ⟨F,hF,toJ⟩ := controlled_to_jets M K m α T ha ha' ht
  refine ⟨F*A,by positivity,?_⟩
  intro c d hcd hd u hu j i
  rw [mul_assoc]
  exact toJ _ _ c d _ hcd hd (mul_nonneg hA.le ENNReal.toReal_nonneg) _
    (out c d hcd hd u hu _ ENNReal.toReal_nonneg
      (ENNReal.ofReal_toReal hu.2.2.2.1.ne).ge j i)

lemma from_charts (P : SchauderCover G) (hab : a < b) (ha : 0 < α) (ha' : α < 1)
    (hB : 0 ≤ B) (h : chartJets P (Icc a b) m α B v) :
    v ∈ Holder G.atlas (Icc a b) m α := by
  obtain ⟨C,_,inn⟩ := inner P m α (b-a) ha ha' (sub_pos.mpr hab)
  obtain ⟨L,hL,ofJ⟩ := jets_to_controlled M K m α (b-a) ha ha' (sub_pos.mpr hab)
  refine (inn a b hab le_rfl v (L*B) (by positivity) ?_).1
  exact fun j i => ofJ _ _ a b _ hab le_rfl hB _
    ((h j i).restrict Metric.isOpen_ball (uniqueDiffOn_Icc hab)
      (Metric.ball_subset_ball (P.margin j).le) Subset.rfl (fun _ _ => rfl))

lemma chart_sub {P : SchauderCover G} {J : Set ℝ} {C : ℝ} {u : Path E}
    (hu : chartJets P J m α C u) (hv : chartJets P I m α B v)
    (hj : J ⊆ I) (hd : UniqueDiffOn ℝ J) :
    chartJets P J m α (C + ‖(-1 : K)‖*B) (u-v) := by
  intro j i
  have hw := ((hv j i).restrict Metric.isOpen_ball hd Subset.rfl hj
    (show EqOn (rawComponents P v j i) _ _ from fun _ _ => rfl)).smul_field (-1) Metric.isOpen_ball hd
  apply ((hu j i).add hw Metric.isOpen_ball hd).restrict Metric.isOpen_ball hd Subset.rfl Subset.rfl
  intro p _
  simp [rawComponents,sub_eq_add_neg]

lemma jet_contact {c x : M} (hx : x ∈ patch E c) {w z : Field E}
    (h : ∀ i, Contact (chart c x) (localField c w i) (localField c z i))
    (G : Background E) (t : ℝ) : jet G.conn c t w x = jet G.conn c t z x := by
  have hv : E.coord c x (w x) = E.coord c x (z x) := by
    funext i
    have e := (h i).jet.1
    exact (congrArg (fun p => E.coord c p (w p) i) ((chart c).left_inv hx.1)).symm.trans
      (e.trans (congrArg (fun p => E.coord c p (z p) i) ((chart c).left_inv hx.1)))
  have hd (i : Ix M) : first G.conn w x (axis c x i) = first G.conn z x (axis c x i) := by
    rw [first_in_frame G hx w (fun j => (h j).left.differentiableAt (by decide)),
        first_in_frame G hx z (fun j => (h j).right.differentiableAt (by decide))]
    simp only [spatialPartial, fun j => (h j).jet.1, fun j => (h j).jet.2.1]
  simp only [jet,hv,hd]

lemma jet_descent (hQ : QuasilinearSystem G Q) {c x : M} (hx : x ∈ patch E c)
    (t : ℝ) (z : Field E) (hz : ∀ i, ContDiffAt ℝ 2 (localField c z i) (chart c x)) :
    jet G.conn c t z x ∈ Q.allowed c ↔ jet G.conn x t z x ∈ Q.allowed x := by
  obtain ⟨w,hw,hj⟩ := match_section (a := c)
    (mem_of_superset (chart_domain_nhds G.closed hx) fun _ h => (domain_target h).1) z hz
  have h (i) : Contact (chart c x) (localField c w i) (localField c z i) := by
    have hs := ((hw c i).comp (contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) c |>.mono
      (fun y (hy : y ∈ domain E c univ) => (domain_target hy).1))
      (fun y hy => ⟨(domain_target hy).2,(domain_target hy).2.2⟩)).contDiffOn
    exact ⟨(hs.contDiffAt (chart_domain_nhds G.closed hx)).of_le (by simp),hz i,hj i⟩
  have xx : x ∈ patch E x := ⟨mem_extChartAt_source x,E.covers x⟩
  rw [← jet_contact hx h G t, ← jet_contact xx (contact_change G.closed hx xx h) G t]
  exact (hQ.2 c x hx t w _ (patch_open E c) hx hw).1

def rawJet (P : SchauderCover G) (j : Fin P.count) (u : Path E) (p : X M × ℝ) : Jet E :=
  (p.1,p.2,fun i => rawComponents P u j i p,
    fun r i => dx M (Pi.single r 1) (rawComponents P u j i) p)

def correct (G : Background E) (c : M) (z : Jet E) : Jet E :=
  (z.1,z.2.1,z.2.2.1,fun r i => z.2.2.2 r i +
    ∑ w, connMatrix G c r i w z.1 * z.2.2.1 w)

lemma correct_cont (G : Background E) (c : M) {z : Jet E} (hz : z.1 ∈ domain E c univ) :
    ContinuousAt (correct G c) z := by
  have hc (r i w) : ContinuousAt (fun u : Jet E => connMatrix G c r i w u.1) z :=
    ((conn_smooth G c r i w).continuousOn.continuousAt
      ((domain_open G.closed c).mem_nhds hz)).comp continuousAt_fst
  unfold correct
  fun_prop

lemma raw_cont {P : SchauderCover G} (ha : 0 < α) (hm : 2 ≤ m)
    (h : chartJets P I m α B v) (j : Fin P.count) :
    ContinuousOn (rawJet P j v) (Bundle.outer P j ×ˢ I) := by
  refine continuousOn_fst.prodMk (continuousOn_snd.prodMk
    ((continuousOn_pi.mpr fun i => Comparison.continuous_bound ha (h j i).val).prodMk ?_))
  exact continuousOn_pi.mpr fun r => continuousOn_pi.mpr fun i =>
    Comparison.continuous_bound ha (((h j i).space (by omega)).2.2
      (Pi.single r 1) (by simp [Pi.norm_single])).val

lemma raw_allowed {P : SchauderCover G} (ha : 0 < α) (hm : 2 ≤ m)
    (hQ : QuasilinearSystem G Q) (h : chartJets P I m α B v) (j : Fin P.count)
    {x : M} (hx : x ∈ patch E (frame P j)) (hy : chart (frame P j) x ∈ Bundle.outer P j)
    {t : ℝ} (ht : t ∈ I) :
    correct G (frame P j) (rawJet P j v (chart (frame P j) x,t)) ∈ Q.allowed (frame P j) ↔
    jet G.conn x t (v t) x ∈ Q.allowed x := by
  let c := frame P j
  have hv (i) : ContDiffAt ℝ 2 (localField c (v t) i) (chart c x) := by
    apply ((Comparison.jets_space Metric.isOpen_ball ha (h j i) t ht).contDiffAt
      (Metric.isOpen_ball.mem_nhds hy)).of_le
    exact_mod_cast hm
  rw [← jet_descent hQ hx t (v t) hv]
  have he : correct G c (rawJet P j v (chart c x,t)) = jet G.conn c t (v t) x := by
    have hh (s : Field E) (z) : localField c s z (chart c x) = E.coord c x (s x) z :=
      congrArg (fun p => E.coord c p (s p) z) ((chart c).left_inv hx.1)
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext (funext (hh (v t))) ?_))
    funext r i
    exact (((frame_law G c).2 _ ⟨x,⟨hx,trivial⟩,rfl⟩ (v t)
      (fun w => (hv w).differentiableAt (by decide)) r i).symm.trans
        (hh (fun z => first G.conn (v t) z (axis c z r)) i))
  rw [he]

lemma allowed_margin (P : SchauderCover G) (ha : 0 < α) (hm : 2 ≤ m)
    (hQ : QuasilinearSystem G Q) (h : chartJets P (Icc a b) m α B v)
    (had : ∀ t ∈ Icc a b, admissible G Q t (v t)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ j, ∀ p ∈ Metric.closedBall (P.center j) (P.r j) ×ˢ Icc a b,
      ∀ z : Jet E, dist z (rawJet P j v p) < ε →
        correct G (frame P j) z ∈ Q.allowed (frame P j) := by
  let R (j : Fin P.count) (ε : ℝ) := ∀ p ∈ Metric.closedBall (P.center j) (P.r j) ×ˢ Icc a b,
    ∀ z : Jet E, dist z (rawJet P j v p) < ε →
      correct G (frame P j) z ∈ Q.allowed (frame P j)
  have step (j) : ∃ ε, 0 < ε ∧ R j ε := by
    let c := frame P j
    have sub := Metric.closedBall_subset_ball (x := P.center j) (P.margin j)
    have hc := ((isCompact_closedBall (P.center j) (P.r j)).prod
      (isCompact_Icc (a := a) (b := b))).image_of_continuousOn
        ((raw_cont ha hm h j).mono (prod_mono sub Subset.rfl))
    let U := correct G c ⁻¹' Q.allowed c
    have hs : rawJet P j v '' (Metric.closedBall (P.center j) (P.r j) ×ˢ Icc a b) ⊆
        interior U := by
      rintro _ ⟨⟨y,t⟩,⟨hy,ht⟩,rfl⟩
      have hy' := sub hy
      have hd := P.inside j (Metric.ball_subset_closedBall hy')
      apply mem_interior_iff_mem_nhds.mpr
      apply correct_cont G c (z := rawJet P j v (y,t)) hd
      apply (hQ.1 c).1.mem_nhds
      obtain ⟨x,⟨hx,_⟩,rfl⟩ := hd
      exact (raw_allowed ha hm hQ h j hx hy' ht).mpr (had t ht x)
    obtain ⟨ε,hε,he⟩ := hc.exists_thickening_subset_open isOpen_interior hs
    exact ⟨ε,hε,fun p hp z hz => (interior_subset (s := U)) (he
      (Metric.mem_thickening_iff.mpr ⟨_,mem_image_of_mem _ hp,hz⟩))⟩
  choose ε he hr using step
  obtain ⟨C,hC,hc⟩ := uniform_finite (Q := fun j d => (ε j)⁻¹ = d)
    (fun j => ⟨_,inv_pos.mpr (he j),rfl⟩)
  refine ⟨C⁻¹,inv_pos.mpr hC,fun j p hp z hz => hr j p hp z (hz.trans_le ?_)⟩
  obtain ⟨_,hd,rfl⟩ := hc j
  simpa using one_div_le_one_div_of_le (inv_pos.mpr (he j)) hd

lemma raw_dist {P : SchauderCover G} {u : Path E} {J : Set ℝ} {C ε H : ℝ}
    (hm : 2 ≤ m) (hu : chartJets P J m α C u) (hv : chartJets P I m α B v)
    (hw : chartJets P J m α H (u-v)) (hj : J ⊆ I) (he : 0 < ε) (hh : H < ε)
    (j : Fin P.count) (p : X M × ℝ) (hp : p ∈ Bundle.outer P j ×ˢ J) :
    dist (rawJet P j u p) (rawJet P j v p) < ε := by
  simp only [rawJet,Prod.dist_eq,dist_self,max_lt_iff,he,true_and,dist_pi_lt_iff he]
  simp only [dist_eq_norm]
  constructor
  · intro i
    simpa only [rawComponents,Pi.sub_apply,map_sub] using ((hw j i).val.norm p hp).trans_lt hh
  intro r i
  have h1 := ((hu j i).space (by omega)).2.1 p hp
  have h2 := ((hv j i).space (by omega)).2.1 p ⟨hp.1,hj hp.2⟩
  have h3 := ((((hw j i).space (by omega)).2.2 (Pi.single r 1)
    (by simp [Pi.norm_single])).val.norm p hp).trans_lt hh
  have e : rawComponents P (u-v) j i = fun q =>
      rawComponents P u j i q - rawComponents P v j i q := by
    funext q
    simp only [rawComponents,Pi.sub_apply,map_sub]
  rw [e] at h3
  unfold Higher.dx at h3
  rw [fderiv_fun_sub h1 h2] at h3
  exact h3

lemma uniform_admissible (hQ : QuasilinearSystem G Q) (hab : a < b) (hm : 2 ≤ m)
    (hv : v ∈ Holder G.atlas (Icc a b) m α)
    (had : ∀ t ∈ Icc a b, admissible G Q t (v t)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c d : ℝ, a ≤ c → c < d → d ≤ b →
      ∀ u ∈ Holder G.atlas (Icc c d) m α, scaleNorm G.atlas (Icc c d) m α (u-v) < δ →
        ∀ t ∈ Icc c d, admissible G Q t (u t) := by
  obtain ⟨P⟩ := exists_schauderCover G
  have ha := hv.2.1
  have ha' := hv.2.2.1
  obtain ⟨A,hA,h⟩ := chart_bound P m ha ha' (sub_pos.mpr hab)
  have hV := h a b hab le_rfl v hv
  obtain ⟨ε,he,hr⟩ := allowed_margin P ha hm hQ hV had
  refine ⟨ε/A, by positivity, ?_⟩
  intro c d hc hcd hd u hu hn t ht x
  have sub := Icc_subset_Icc hc hd
  have hl : d-c ≤ b-a := sub_le_sub hd hc
  have hU := h c d hcd hl u hu
  have hw := from_charts P hcd ha ha'
    (add_nonneg (mul_nonneg hA.le ENNReal.toReal_nonneg)
      (mul_nonneg (norm_nonneg _) (mul_nonneg hA.le ENNReal.toReal_nonneg)))
    (chart_sub hU hV sub (uniqueDiffOn_Icc hcd))
  obtain ⟨j,hx,hy⟩ := P.covers x
  have hy' := Metric.ball_subset_ball (P.margin j).le hy
  apply (raw_allowed ha hm hQ hU j hx hy' ht).mp
  exact hr j _ ⟨Metric.ball_subset_closedBall hy,sub ht⟩ _
    (raw_dist hm hU hV (h c d hcd hl _ hw) sub he
      ((lt_div_iff₀' hA).mp hn) j _ ⟨hy',ht⟩)

lemma zero_smooth (I : Set ℝ) : SmoothPath (E := E) I 0 := by
  intro c
  simp only [Pi.zero_apply,map_zero]
  exact contDiffOn_const

lemma zero_norm (G : Background E) (I : Set ℝ) (m : ℕ) (α : ℝ) :
    scaleNorm G.atlas I m α 0 = 0 := by
  simp [scaleNorm,IndexGeometry.GEO12.Parabolic.Systems.holderNorm,component,localNorm,mixed,Charts.deriv_zero,seminorm,supCost]

lemma zero_mem (G : Background E) (hab : a < b) (ha : 0 < α) (ha' : α < 1) (m : ℕ) :
    (0 : Path E) ∈ Holder G.atlas (Icc a b) m α :=
  (smooth_iff G α a b ha ha' hab 0).mp (zero_smooth _) m

@[simp] lemma lift_zero (m : ℕ) (v : Path E) (h : List (Path E)) :
    liftTower 0 m v h = 0 := rfl

lemma zero_time (G : Background E) (Q : QuasilinearData E) : TimeCompatible G Q 0 := by
  intro a b _ I v _ _ m h _
  refine ⟨zero_smooth I, ?_⟩
  intro t ht
  simp only [lift_zero,Pi.zero_apply,Finset.sum_const_zero,add_zero]
  funext x
  simp [timeDerivative]

lemma zero_scale (hQ : QuasilinearSystem G Q) (ha : 0 < α) (ha' : α < 1) :
    ScaleSmooth G Q 0 α := by
  intro k n a b hab v hv h
  obtain ⟨δ,hδ,had⟩ := uniform_admissible hQ hab (by omega) hv h
  refine ⟨δ,1,hδ,one_pos,?_⟩
  intro c d hc hcd hd I H N Y R u hu hu'
  have h0 : (0 : Path E) ∈ Y := zero_mem G hcd ha ha' k
  have hz : R 0 = 0 := zero_norm G I k α
  refine ⟨had c d hc hcd hd u hu hu',fun w _ => ⟨h0,?_⟩,?_⟩
  · rw [lift_zero,hz,one_mul]
    exact ENNReal.toReal_nonneg
  intro h _ _ B
  have hB : 0 ≤ B := by
    unfold B
    rw [one_mul]
    apply List.prod_nonneg
    intro r hr
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hr
    exact ENNReal.toReal_nonneg
  refine ⟨h0,by rw [lift_zero,hz]; exact hB,?_⟩
  intro w _ _
  simp only [lift_zero,sub_zero,hz]
  exact mul_nonneg hB (sq_nonneg _)

theorem full_zero : zeroSlice := by
  intro M K _ E G Q α hQ ha ha'
  refine ⟨⟨ha,ha',0,fun _ _ => rfl,?_,zero_scale hQ ha ha',zero_time G Q⟩,?_⟩
  · intro m t v _ l r u w c
    simp
  intro k a b hab I v _ _
  exact zero_mem G hab ha ha' (k+1)

/-- Uniformize a two-point estimate on a compact interval. -/
lemma uniform_pairs (S : Set ℝ) (hs : IsCompact S) (R : ℝ → ℝ → ℝ → Prop)
    (mono : ∀ {x y C D}, C ≤ D → R x y C → R x y D)
    (localR : ∀ z ∈ S, ∃ U : Set ℝ, IsOpen U ∧ z ∈ U ∧ ∃ C : ℝ, 0 < C ∧
      ∀ x ∈ S, x ∈ U → ∀ y ∈ S, y ∈ U → R x y C) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ x ∈ S, ∀ y ∈ S, dist x y < δ → R x y C := by
  classical
  choose U ho hu C hc hr using fun z : S => localR z z.property
  have cov : S ⊆ ⋃ z, U z := fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,hu _⟩
  obtain ⟨s,h⟩ := hs.elim_finite_subcover U ho cov
  have hf : S ⊆ ⋃ z : s, U z := by
    intro x hx
    obtain ⟨z,hz⟩ := mem_iUnion.mp (h hx)
    obtain ⟨hz,hx⟩ := mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨⟨z,hz⟩,hx⟩
  obtain ⟨δ,hd,hl⟩ := lebesgue_number_lemma_of_metric hs (fun z : s => ho z) hf
  obtain ⟨D,hD,hc'⟩ := uniform_finite (Q := fun z : s => fun d => C z = d)
    (fun z => ⟨_,hc _,rfl⟩)
  refine ⟨D,δ,hD,hd,?_⟩
  intro x hx y hy hxy
  obtain ⟨z,hz⟩ := hl x hx
  obtain ⟨_,he,rfl⟩ := hc' z
  exact mono he (hr z x hx (hz (Metric.mem_ball_self hd)) y hy
    (hz (Metric.mem_ball.mpr (by rwa [dist_comm]))))

open Flat in
def Increment (M : Manifold) (D : Set (X M)) (I : Set ℝ) (m : ℕ) (α : ℝ)
    (f : ℝ → Fn M K) (s t C : ℝ) :=
  ∃ w : Fn M K, Jets M D I m α (C*(t-s)) w ∧
    ∀ p ∈ D ×ˢ I, ‖f t p - f s p - w p‖ ≤ C*(t-s)^2

open Flat in
lemma increment_limit {z : X M} {r C δ : ℝ} (hab : a < b) (ha : 0 < α)
    (hC : 0 < C) (hd : 0 < δ) (f : ℝ → Fn M K)
    (h : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, dist s t < δ → s ≤ t →
      Increment M (Metric.ball z r) (Icc a b) m α f s t C) :
    Jets M (Metric.ball z r) (Icc a b) m α C (fun p => f 1 p - f 0 p) := by
  let D := Metric.ball z r
  let I := Icc a b
  have approx (ε : ℝ) (he : 0 < ε) :
      ∃ w : Fn M K, Jets M D I m α C w ∧
        ∀ p ∈ D ×ˢ I, ‖f 1 p - f 0 p - w p‖ ≤ ε := by
    obtain ⟨n,hn⟩ := exists_nat_gt (1 / min δ (ε/C))
    have hp : 0 < min δ (ε/C) := by positivity
    have hn' : 0 < (n : ℝ) := lt_trans (by positivity) hn
    let d := 1 / (n : ℝ)
    have hd' : 0 < d := by unfold d; positivity
    have hl : d < min δ (ε/C) := by
      unfold d
      rw [div_lt_iff₀ hn',mul_comm]
      exact (div_lt_iff₀ hp).mp hn
    have h1 : (n : ℝ)*d = 1 := by unfold d; field_simp
    have ht (k : ℕ) (hk : k ≤ n) : (k : ℝ)*d ∈ Icc (0:ℝ) 1 :=
      ⟨by positivity,(mul_le_mul_of_nonneg_right (by exact_mod_cast hk : (k:ℝ) ≤ n) hd'.le).trans h1.le⟩
    have aux (k : ℕ) (hk : k ≤ n) :
        ∃ w : Fn M K, Jets M D I m α (C*(k*d)) w ∧
          ∀ p ∈ D ×ˢ I, ‖f (k*d) p - f 0 p - w p‖ ≤ ε*(k*d) := by
      induction k with
      | zero =>
        simpa [Increment,D,I] using h 0 (left_mem_Icc.mpr zero_le_one) 0 (left_mem_Icc.mpr zero_le_one)
          (by simpa using hd) le_rfl
      | succ k ih =>
        obtain ⟨w,hw,ew⟩ := ih (by omega)
        have eq : (↑(k+1 : ℕ) : ℝ)*d - k*d = d := by push_cast; ring
        obtain ⟨u,hu,eu⟩ := h _ (ht k (by omega)) _ (ht _ hk)
          (by rw [dist_comm,Real.dist_eq,eq,abs_of_pos hd']; exact hl.trans_le (min_le_left _ _))
          (sub_nonneg.mp (hd'.le.trans eq.ge))
        rw [eq] at hu eu
        refine ⟨_,(hw.add hu Metric.isOpen_ball (uniqueDiffOn_Icc hab)).lower le_rfl (by push_cast; exact le_of_eq (by ring)),?_⟩
        intro p hpt
        have hle : C*d ≤ ε := ((lt_div_iff₀' hC).mp (hl.trans_le (min_le_right _ _))).le
        calc
          _ = ‖(f (k*d) p - f 0 p - w p) +
              (f (↑(k+1 : ℕ)*d) p - f (k*d) p - u p)‖ := by congr 1; abel
          _ ≤ ε*(k*d) + C*d^2 := (norm_add_le _ _).trans (add_le_add (ew p hpt) (eu p hpt))
          _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hle hd'.le,congrArg (ε * ·) eq]
    simpa only [h1,mul_one] using aux n le_rfl
  obtain ⟨ε,_,he,ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose w hw ew using fun n => approx (ε n) (he n)
  apply Jets.limit_ball (L := atTop) (u := w) hab ha (Eventually.of_forall hw)
  intro p hp
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => by
    rw [dist_comm,dist_eq_norm]; exact ew n p hp) ht

lemma chart_add {P : SchauderCover G} {C : ℝ} {u : Path E}
    (hu : chartJets P I m α C u) (hv : chartJets P I m α B v)
    (hd : UniqueDiffOn ℝ I) : chartJets P I m α (C+B) (u+v) := by
  intro j i
  apply ((hu j i).add (hv j i) Metric.isOpen_ball hd).restrict
    Metric.isOpen_ball hd Subset.rfl Subset.rfl
  intro p _
  simp [rawComponents]

lemma chart_smul {P : SchauderCover G} (hv : chartJets P I m α B v)
    (hd : UniqueDiffOn ℝ I) (t : ℝ) : chartJets P I m α (|t| *B) ((t:K) • v) := by
  intro j i
  rw [← RCLike.norm_ofReal (K := K)]
  apply ((hv j i).smul_field (t:K) Metric.isOpen_ball hd).restrict
    Metric.isOpen_ball hd Subset.rfl Subset.rfl
  intro p _
  simp [rawComponents]

lemma smul_control (G : Background E) (hab : a < b)
    (hv : v ∈ Holder G.atlas (Icc a b) m α) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, (t:K) • v ∈ Holder G.atlas (Icc a b) m α ∧
      scaleNorm G.atlas (Icc a b) m α ((t:K) • v) ≤ C * |t| := by
  obtain ⟨P⟩ := exists_schauderCover G
  have ha := hv.2.1
  have ha' := hv.2.2.1
  have ht := sub_pos.mpr hab
  obtain ⟨A,hA,out⟩ := chart_bound P m ha ha' ht
  obtain ⟨D,hD,inn⟩ := inner P m α (b-a) ha ha' ht
  obtain ⟨L,hL,ofJ⟩ := jets_to_controlled M K m α (b-a) ha ha' ht
  let B := A * scaleNorm G.atlas (Icc a b) m α v
  have hB : 0 ≤ B := mul_nonneg hA.le ENNReal.toReal_nonneg
  refine ⟨D*(L*B)+1,by positivity,?_⟩
  intro t
  have h := chart_smul (out a b hab le_rfl v hv) (uniqueDiffOn_Icc hab) t
  have h' := inn a b hab le_rfl ((t:K) • v) (L*(|t| *B)) (by positivity)
    (fun j i => ofJ _ _ a b _ hab le_rfl (by positivity) _
      ((h j i).restrict Metric.isOpen_ball (uniqueDiffOn_Icc hab)
        (Metric.ball_subset_ball (P.margin j).le) Subset.rfl (fun _ _ => rfl)))
  refine ⟨h'.1,(ENNReal.toReal_mono ENNReal.ofReal_ne_top h'.2).trans ?_⟩
  rw [ENNReal.toReal_ofReal (by positivity)]
  nlinarith [abs_nonneg t]

lemma holder_add (G : Background E) {u : Path E} (hab : a < b)
    (hu : u ∈ Holder G.atlas (Icc a b) m α) (hv : v ∈ Holder G.atlas (Icc a b) m α) :
    u+v ∈ Holder G.atlas (Icc a b) m α := by
  obtain ⟨P⟩ := exists_schauderCover G
  obtain ⟨_,hA,h⟩ := chart_bound P m hv.2.1 hv.2.2.1 (sub_pos.mpr hab)
  exact from_charts P hab hv.2.1 hv.2.2.1 (add_nonneg (mul_nonneg hA.le ENNReal.toReal_nonneg)
    (mul_nonneg hA.le ENNReal.toReal_nonneg))
    (chart_add (h a b hab le_rfl _ hu) (h a b hab le_rfl _ hv) (uniqueDiffOn_Icc hab))

lemma holder_sub (G : Background E) {u : Path E} (hab : a < b)
    (hu : u ∈ Holder G.atlas (Icc a b) m α) (hv : v ∈ Holder G.atlas (Icc a b) m α) :
    u-v ∈ Holder G.atlas (Icc a b) m α := by
  obtain ⟨_,_,h⟩ := smul_control G hab hv
  simpa [sub_eq_add_neg] using holder_add G hab hu (h (-1)).1

def SameLevel (G : Background E) (Q : QuasilinearData E) (α : ℝ) (J : Tower E) : Prop :=
  ∀ (k : ℕ) (a b : ℝ), a < b →
    let I := Icc a b
    let H := Holder G.atlas I (k+2) α
    let N := scaleNorm G.atlas I (k+2) α
    ∀ v ∈ H, (∀ t ∈ I, admissible G Q t (v t)) →
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ u ∈ H, N (u-v) < δ → (∀ t ∈ I, admissible G Q t (u t)) →
      ∀ h ∈ H, liftTower J 0 u [h] ∈ H ∧ N (liftTower J 0 u [h]) ≤ C * N h

def linePath (u h : Path E) (s : ℝ) : Path E := u + (s:K) • h

lemma line_sub (u h : Path E) (s t : ℝ) :
    linePath u h t - linePath u h s = ((t-s : ℝ) : K) • h := by
  unfold linePath
  rw [RCLike.ofReal_sub,sub_smul]
  abel

set_option maxHeartbeats 1000000 in
theorem along_segment {J : Tower E} (hs : ScaleSmooth G Q J α)
    (ho : SameLevel G Q α J) (hab : a < b) {k : ℕ} {u h : Path E}
    (hu : u ∈ Holder G.atlas (Icc a b) (k+2) α)
    (hh : h ∈ Holder G.atlas (Icc a b) (k+2) α)
    (had : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc a b, admissible G Q t (linePath u h s t)) :
    liftTower J 0 (linePath u h 1) [] - liftTower J 0 (linePath u h 0) [] ∈
      Holder G.atlas (Icc a b) (k+2) α := by
  obtain ⟨P⟩ := exists_schauderCover G
  let I := Icc a b
  let S := Icc (0:ℝ) 1
  let V := linePath u h
  let Y := fun s => liftTower J 0 (V s) []
  let H := Holder G.atlas I (k+2) α
  let N := scaleNorm G.atlas I (k+2) α
  have ha := hh.2.1
  have ha' := hh.2.2.1
  obtain ⟨A,hA,hout⟩ := chart_bound P (k+2) ha ha' (sub_pos.mpr hab)
  obtain ⟨D,hD,hout'⟩ := chart_bound P k ha ha' (sub_pos.mpr hab)
  obtain ⟨L,hL,hl⟩ := smul_control G hab hh
  have hv (s) : V s ∈ H := holder_add G hab hu (hl s).1
  have hn (s t) : N (V t - V s) ≤ L * |t-s| := by
    unfold V
    rw [line_sub]
    exact (hl _).2
  have hY (s) (hs' : s ∈ S) : Y s ∈ Holder G.atlas I k α := by
    obtain ⟨δ,C,hδ,_,h⟩ := hs k 0 a b hab _ (hv s) (had s hs')
    exact ((h a b le_rfl hab le_rfl _ (hv s)
      (by rw [sub_self,zero_norm]; exact hδ)).2.2 [] rfl (by simp)).1
  let R := fun s t C => s ≤ t → ∀ j i,
    Increment M (Bundle.outer P j) I (k+2) α (fun r => rawComponents P (Y r) j i) s t C
  have mono : ∀ {x y C D}, C ≤ D → R x y C → R x y D := by
    intro x y C D hCD hr hxy j i
    obtain ⟨w,hw,he⟩ := hr hxy j i
    exact ⟨w,hw.lower le_rfl (mul_le_mul_of_nonneg_right hCD (sub_nonneg.mpr hxy)),
      fun p hp => (he p hp).trans (mul_le_mul_of_nonneg_right hCD (sq_nonneg _))⟩
  suffices ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ x ∈ S, ∀ y ∈ S, dist x y < δ → R x y C by
    obtain ⟨C,δ,hC,hd,he⟩ := this
    apply from_charts P hab ha ha' hC.le
    intro j i
    have h := increment_limit (z := P.center j) (r := P.R j) (m := k+2) hab ha hC hd
      (fun r => rawComponents P (Y r) j i)
      (fun x hx y hy hd hxy => he x hx y hy hd hxy j i)
    apply h.restrict Metric.isOpen_ball (uniqueDiffOn_Icc hab) Subset.rfl Subset.rfl
    intro p _
    simp only [rawComponents,Pi.sub_apply,map_sub,Y,V]
  apply uniform_pairs S isCompact_Icc R mono
  intro z hz
  obtain ⟨δ,C,hδ,hC,ht⟩ := hs k 0 a b hab _ (hv z) (had z hz)
  obtain ⟨η,B,hη,hB,hb⟩ := ho k a b hab _ (hv z) (had z hz)
  let U := Metric.ball z (min δ η / L)
  have hz' (r) (hr : r ∈ U) : N (V r - V z) < min δ η :=
    (hn z r).trans_lt ((lt_div_iff₀' hL).mp (by simpa only [Metric.mem_ball,Real.dist_eq,U] using hr))
  refine ⟨U,Metric.isOpen_ball,Metric.mem_ball_self (by positivity),
    max (A*(B*L)) (D*(C*L^2)),by positivity,?_⟩
  intro s hS su t hT tu hst j i
  let w := V t - V s
  have hw : w ∈ H := holder_sub G hab (hv t) (hv s)
  let g := liftTower J 0 (V s) [w]
  obtain ⟨hg,hg'⟩ := hb _ (hv s) ((hz' s su).trans_le (min_le_right _ _)) (had s hS) w hw
  have he := ((ht a b le_rfl hab le_rfl _ (hv s)
    ((hz' s su).trans_le (min_le_left _ _))).2.2 [] rfl (by simp)).2.2 w hw
    (by rw [show V s + w = V t by unfold w; abel]; exact (hz' t tu).trans_le (min_le_left _ _))
  rw [show V s + w = V t by unfold w; abel] at he
  have hw' : N w ≤ L*(t-s) := by simpa only [abs_of_nonneg (sub_nonneg.mpr hst)] using hn s t
  refine ⟨rawComponents P g j i,(hout a b hab le_rfl _ hg j i).lower le_rfl ?_,?_⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr hst))
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hg'.trans (mul_le_mul_of_nonneg_left hw' hB.le)) hA.le
  intro p hp
  obtain ⟨_,_,inc⟩ := inclusion G (k+2) k (by omega) α (b-a) ha ha' (sub_pos.mpr hab)
  have hr := holder_sub G hab (holder_sub G hab (hY t hT) (hY s hS))
    (inc a b hab le_rfl _ hg).1
  have hraw := (hout' a b hab le_rfl _ hr j i).val.norm p hp
  simp only [rawComponents,Pi.sub_apply,map_sub] at hraw
  apply hraw.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  rw [mul_assoc,mul_assoc,← mul_pow]
  apply mul_le_mul_of_nonneg_left _ hD.le
  simp only [List.map_nil,List.prod_nil,mul_one] at he
  exact he.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg hw' 2) hC.le)

open Flat

def pairJets (M : Manifold) (D : Set (X M)) (I : Set ℝ) (m : ℕ) (α B : ℝ)
    (v : Fn M K) (s t : ℝ) :=
  ∃ J : Set ℝ, J ⊆ I ∧ UniqueDiffOn ℝ J ∧ J ∈ 𝓝[I] s ∧ s ∈ J ∧ t ∈ J ∧ Jets M D J m α B v

lemma glue_time {D : Set (X M)} {δ : ℝ} {f : Fn M K} (hD : IsOpen D)
    (ha : 0 < α) (hd : 0 < δ) (hb : 0 ≤ B)
    (h : ∀ s ∈ I, ∀ t ∈ I, dist s t < δ → pairJets M D I m α B f s t)
    (hl : ∀ s ∈ I, ∃ J : Set ℝ, J ∈ 𝓝[I] s ∧ J ⊆ I ∧ UniqueDiffOn ℝ J ∧ Jets M D J m α B f) :
    ∃ C : ℝ, 0 < C ∧ Jets M D I m α C f := by
  let C := B + 2*B/(Real.sqrt δ)^α + 2*B/δ^((1+α)/2) + 1
  have hc : B ≤ C := by
    unfold C
    linarith [show 0 ≤ 2*B/δ^((1+α)/2) by positivity, show 0 ≤ 2*B/(Real.sqrt δ)^α by positivity]
  refine ⟨C,by unfold C; positivity,?_⟩
  induction m using Nat.strong_induction_on generalizing f with
  | h m ih =>
    have self (s) (hs : s ∈ I) := h s hs s hs (by simpa using hd)
    have bound (p) (hp : p ∈ D ×ˢ I) : ‖f p‖ ≤ B := by
      obtain ⟨_,_,_,_,hs,_,hj⟩ := self _ hp.2
      exact hj.val.norm p ⟨hp.1,hs⟩
    have far (p) (hp : p ∈ D ×ˢ I) (q) (hq : q ∈ D ×ˢ I) :
        ‖f p - f q‖ ≤ 2*B := (norm_sub_le _ _).trans
      ((add_le_add (bound _ hp) (bound _ hq)).trans_eq (two_mul B).symm)
    rw [Jets]
    refine ⟨⟨hb.trans hc,fun p hp => (bound p hp).trans hc,?_⟩,fun hm => ⟨?_,?_,?_⟩,
      fun hm => ⟨?_,?_⟩⟩
    · intro p hp q hq
      by_cases he : dist p.2 q.2 < δ
      · obtain ⟨_,_,_,_,hs,ht,hj⟩ := h _ hp.2 _ hq.2 he
        exact (hj.val.diff p ⟨hp.1,hs⟩ q ⟨hq.1,ht⟩).trans
          (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg (by unfold distance; positivity) _))
      have he' : Real.sqrt δ ≤ distance (M := M) p q :=
        (Real.sqrt_le_sqrt (by rw [← Real.dist_eq]; exact le_of_not_gt he)).trans
          (le_add_of_nonneg_left dist_nonneg)
      apply (far p hp q hq).trans
      apply le_trans _ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        (Real.sqrt_nonneg _) he' ha.le) (hb.trans hc))
      rw [← div_le_iff₀ (by positivity)]
      unfold C
      linarith [show 0 ≤ 2*B/δ^((1+α)/2) by positivity]
    · intro x hx s hs t ht
      by_cases he : dist s t < δ
      · obtain ⟨_,_,_,_,hs',ht',hj⟩ := h _ hs _ ht he
        exact ((hj.space hm).1 x hx _ hs' _ ht').trans
          (mul_le_mul_of_nonneg_right hc (by positivity))
      rw [Real.dist_eq] at he
      apply (far (x,s) ⟨hx,hs⟩ (x,t) ⟨hx,ht⟩).trans
      apply le_trans _ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd.le
        (le_of_not_gt he) (by positivity : 0 ≤ (1+α)/2)) (hb.trans hc))
      rw [← div_le_iff₀ (by positivity)]
      unfold C
      linarith [show 0 ≤ 2*B/(Real.sqrt δ)^α by positivity]
    · intro p hp
      obtain ⟨_,_,_,_,hs,_,hj⟩ := self _ hp.2
      exact (hj.space hm).2.1 p ⟨hp.1,hs⟩
    · intro e he
      apply ih (m-1) (by omega)
      · intro s hs t ht he'
        obtain ⟨J,hsub,hu,hn,hs',ht',hj⟩ := h s hs t ht he'
        exact ⟨J,hsub,hu,hn,hs',ht',(hj.space hm).2.2 e he⟩
      intro s hs
      obtain ⟨J,hn,hsub,hu,hj⟩ := hl s hs
      exact ⟨J,hn,hsub,hu,(hj.space hm).2.2 e he⟩
    · intro p hp
      obtain ⟨J,hn,_,_,hj⟩ := hl _ hp.2
      exact ((hj.time hm).1 p ⟨hp.1,mem_of_mem_nhdsWithin hp.2 hn⟩).mono_of_mem_nhdsWithin hn
    have temporal : Temporal M D I f := by
      intro p hp
      obtain ⟨J,hn,_,_,hj⟩ := hl _ hp.2
      exact ((hj.time hm).1 p ⟨hp.1,mem_of_mem_nhdsWithin hp.2 hn⟩).mono_of_mem_nhdsWithin hn
    have step (J : Set ℝ) (hsub : J ⊆ I) (hu : UniqueDiffOn ℝ J)
        (hj : Jets M D J m α B f) : Jets M D J (m-2) α B (Higher.dt M I f) := by
      apply (hj.time hm).2.restrict hD hu Subset.rfl Subset.rfl
      intro p hp
      exact ((temporal p ⟨hp.1,hsub hp.2⟩).hasDerivWithinAt.mono hsub).derivWithin (hu _ hp.2) |>.symm
    apply ih (m-2) (by omega)
    · intro s hs t ht he
      obtain ⟨J,hsub,hu,hn,hs',ht',hj⟩ := h s hs t ht he
      exact ⟨J,hsub,hu,hn,hs',ht',step J hsub hu hj⟩
    intro s hs
    obtain ⟨J,hn,hsub,hu,hj⟩ := hl s hs
    exact ⟨J,hn,hsub,hu,step J hsub hu hj⟩

lemma holder_local (G : Background E) (hab : a < b) (ha : 0 < α) (ha' : α < 1)
    (hl : ∀ s ∈ Icc a b, ∃ c d : ℝ, c < d ∧ Icc c d ∈ 𝓝[Icc a b] s ∧
      Icc c d ⊆ Icc a b ∧ v ∈ Holder G.atlas (Icc c d) m α) :
    v ∈ Holder G.atlas (Icc a b) m α := by
  obtain ⟨P⟩ := exists_schauderCover G
  let I := Icc a b
  let R := fun s t C => ∀ j i, pairJets M (Bundle.outer P j) I m α C (rawComponents P v j i) s t
  have mono : ∀ {x y C D}, C ≤ D → R x y C → R x y D := by
    intro x y C D h hr j i
    obtain ⟨J,hj,hu,hn,hx,hy,hw⟩ := hr j i
    exact ⟨J,hj,hu,hn,hx,hy,hw.lower le_rfl h⟩
  have loc (z) (hz : z ∈ I) : ∃ U : Set ℝ, IsOpen U ∧ z ∈ U ∧ ∃ C : ℝ, 0 < C ∧
      ∀ x ∈ I, x ∈ U → ∀ y ∈ I, y ∈ U → R x y C := by
    obtain ⟨c,d,hcd,hn,hsub,hv⟩ := hl z hz
    obtain ⟨U,hU,hz',hu⟩ := mem_nhdsWithin.mp hn
    obtain ⟨A,hA,h⟩ := chart_bound P m ha ha' (sub_pos.mpr hcd)
    have he := h c d hcd le_rfl _ hv
    let C := A*scaleNorm G.atlas (Icc c d) m α v
    have hc : 0 ≤ C := mul_nonneg hA.le ENNReal.toReal_nonneg
    refine ⟨U,hU,hz',C+1,by positivity,?_⟩
    intro x hx hx' y hy hy' j i
    exact ⟨_,hsub,uniqueDiffOn_Icc hcd,mem_nhdsWithin.mpr ⟨U,hU,hx',hu⟩,
      hu ⟨hx',hx⟩,hu ⟨hy',hy⟩,(he j i).lower le_rfl (le_add_of_nonneg_right zero_le_one)⟩
  obtain ⟨B,δ,hB,hd,h⟩ := uniform_pairs I isCompact_Icc R mono loc
  obtain ⟨C,hC,hc⟩ := uniform_finite (Q := fun ji : Fin P.count × Fin E.rank =>
    fun C => Jets M (Bundle.outer P ji.1) I m α C (rawComponents P v ji.1 ji.2))
    (fun ji => glue_time Metric.isOpen_ball ha hd hB.le
      (fun s hs t ht hst => h s hs t ht hst ji.1 ji.2) (by
        intro s hs
        obtain ⟨J,hsub,hu,hn,_,_,hj⟩ := h s hs s hs (by simpa using hd) ji.1 ji.2
        exact ⟨J,hn,hsub,hu,hj⟩))
  apply from_charts P hab ha ha' hC.le
  intro j i
  obtain ⟨_,hle,hj⟩ := hc (j,i)
  exact hj.lower le_rfl hle

section Approximation
open MeasureTheory
open scoped Convolution

structure ApproxAt (M : Manifold) (x : X M) (g : ℕ → X M → K) (f : X M → K) : Prop where
  smooth : ∀ n, ContDiffAt ℝ ∞ (g n) x
  diff : DifferentiableAt ℝ f x
  nearby : ∀ᶠ y in 𝓝 x, ∀ n, DifferentiableAt ℝ (g n) y
  conv : ∀ {φ : ℕ → ℕ}, Tendsto φ atTop atTop → ∀ {y : ℕ → X M}, Tendsto y atTop (𝓝 x) →
    Tendsto (fun n => g (φ n) (y n)) atTop (𝓝 (f x)) ∧
    Tendsto (fun n => fderiv ℝ (g (φ n)) (y n)) atTop (𝓝 (fderiv ℝ f x))

lemma mollify {f : X M → K} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    ∃ g : ℕ → X M → K, ∀ x, ApproxAt M x g f := by
  obtain ⟨ε,_,he,ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let ψ : ℕ → ContDiffBump (0 : X M) := fun n => ⟨ε n / 2,ε n,half_pos (he n),half_lt_self (he n)⟩
  let L : ℝ →L[ℝ] K →L[ℝ] K := ContinuousLinearMap.lsmul ℝ ℝ
  let μ : Measure (X M) := volume
  let g := fun n => (ψ n).normed μ ⋆[L,μ] f
  have hg (n) : ContDiff ℝ ∞ (g n) :=
    (ψ n).hasCompactSupport_normed.contDiff_convolution_left L (ψ n).contDiff_normed
      hf.continuous.locallyIntegrable
  have hd (n) : fderiv ℝ (g n) =
      (ψ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ,μ] (fderiv ℝ f) := by
    funext x
    exact (hc.hasFDerivAt_convolution_right L
      (ψ n).continuous_normed.locallyIntegrable hf x).fderiv
  refine ⟨g,fun x => ⟨fun n => (hg n).contDiffAt,hf.differentiable (by simp) x,
    Eventually.of_forall fun y n => (hg n).differentiable (by simp) y,?_⟩⟩
  intro φ hφ y hy
  have aux {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      {w : X M → V} (hw : Continuous w) :
      Tendsto (fun n => ((ψ (φ n)).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ,μ] w) (y n))
        atTop (𝓝 (w x)) :=
    ContDiffBump.convolution_tendsto_right (φ := ψ ∘ φ) (g := fun _ => w)
      (ht.comp hφ) (Eventually.of_forall fun _ => hw.aestronglyMeasurable)
      ((hw.tendsto x).comp tendsto_snd) hy
  exact ⟨aux hf.continuous,by simp_rw [hd]; exact aux (hf.continuous_fderiv one_ne_zero)⟩

variable {x : X M} {g : ℕ → X M → K} {f : X M → K}

lemma ApproxAt.congr {g' : ℕ → X M → K} {f' : X M → K} (h : ApproxAt M x g f)
    (hg : ∀ᶠ y in 𝓝 x, ∀ n, g' n y = g n y) (hf : f' =ᶠ[𝓝 x] f) :
    ApproxAt M x g' f' := by
  have he : ∀ᶠ y in 𝓝 x, ∀ n, g' n =ᶠ[𝓝 y] g n :=
    (eventually_eventually_nhds.mpr hg).mono fun y hy n => hy.mono fun z hz => hz n
  refine ⟨fun n => (h.smooth n).congr_of_eventuallyEq (he.self_of_nhds n),
    h.diff.congr_of_eventuallyEq hf,?_,?_⟩
  · filter_upwards [he,h.nearby] with y hy hd n
    exact (hd n).congr_of_eventuallyEq (hy n)
  intro φ hφ y hy
  rw [hf.self_of_nhds,hf.fderiv_eq]
  obtain ⟨hv,hd⟩ := h.conv hφ hy
  exact ⟨hv.congr' ((hy.eventually hg).mono fun n hn => (hn _).symm),
    hd.congr' ((hy.eventually he).mono fun n hn => (hn _).fderiv_eq.symm)⟩

lemma approx_sum {ι : Type} [Fintype ι] {g : ι → ℕ → X M → K} {f : ι → X M → K}
    (h : ∀ i, ApproxAt M x (g i) (f i)) :
    ApproxAt M x (fun n y => ∑ i, g i n y) (fun y => ∑ i, f i y) := by
  have hn := eventually_all.mpr fun i => (h i).nearby
  refine ⟨fun n => ContDiffAt.sum fun i _ => (h i).smooth n,
    DifferentiableAt.fun_sum fun i _ => (h i).diff,?_,?_⟩
  · filter_upwards [hn] with y hy n
    exact DifferentiableAt.fun_sum fun i _ => hy i n
  intro φ hφ y hy
  refine ⟨tendsto_finsetSum _ fun i _ => ((h i).conv hφ hy).1,?_⟩
  rw [fderiv_fun_sum fun i _ => (h i).diff]
  refine (tendsto_finsetSum _ fun i _ => ((h i).conv hφ hy).2).congr' ?_
  filter_upwards [hy.eventually hn] with n hn
  exact (fderiv_fun_sum (A := fun i => g i (φ n)) (u := Finset.univ)
    fun i _ => hn i _).symm

lemma ApproxAt.transfer {w : X M → K} {φ : X M → X M}
    (h : ApproxAt M (φ x) g f) (hw : ContDiffAt ℝ ∞ w x) (hp : ContDiffAt ℝ ∞ φ x) :
    ApproxAt M x (fun n y => w y * (g n ∘ φ) y) (fun y => w y * (f ∘ φ) y) := by
  have dw := hw.differentiableAt (by simp)
  have dp := hp.differentiableAt (by simp)
  have hn := (Bundle.nearby (hw.of_le (by simp))).and ((((hp.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).eventually (by simp)).mono fun _ hy => hy.differentiableAt (by simp)).and
    (hp.continuousAt.eventually h.nearby))
  refine ⟨fun n => hw.mul ((h.smooth n).comp x hp),dw.mul (h.diff.comp x dp),?_,?_⟩
  · filter_upwards [hn] with y hy n
    exact hy.1.mul ((hy.2.2 n).comp y hy.2.1)
  intro σ hσ y hy
  obtain ⟨h1,h2⟩ := h.conv hσ (hp.continuousAt.tendsto.comp hy)
  refine ⟨(hw.continuousAt.tendsto.comp hy).mul h1,?_⟩
  rw [fderiv_fun_mul dw (h.diff.comp x dp),fderiv_comp x h.diff dp]
  have hc : Continuous (fun p : (X M →L[ℝ] K) × (X M →L[ℝ] X M) => p.1.comp p.2) :=
    continuous_fst.clm_comp continuous_snd
  have hc' := (hc.tendsto _).comp (h2.prodMk_nhds
    ((hp.continuousAt_fderiv (by simp)).tendsto.comp hy))
  apply (((hw.continuousAt.tendsto.comp hy).smul hc').add
    (h1.smul ((hw.continuousAt_fderiv (by simp)).tendsto.comp hy))).congr'
  filter_upwards [hy.eventually hn] with n hn
  rw [fderiv_fun_mul hn.1 ((hn.2.2 _).comp _ hn.2.1),fderiv_comp _ (hn.2.2 _) hn.2.1]
  rfl

lemma approx_component (G : Background E) (hm : 2 ≤ m) (hv : v ∈ Holder G.atlas I m α)
    {t : ℝ} (ht : t ∈ I) (j : Fin G.atlas.count) (i : Fin E.rank) :
    ∃ g : ℕ → X M → K, ∀ y ∈ domain E (G.atlas.center j) univ,
      ApproxAt M y g (component G.atlas (v t) j i) := by
  classical
  let D := domain E (G.atlas.center j) univ
  let f := component G.atlas (v t) j i
  let F := D.indicator f
  have eq (y) (hy : y ∈ D) : F =ᶠ[𝓝 y] f := by
    filter_upwards [(domain_open G.closed _).mem_nhds hy] with z hz
    exact indicator_of_mem hz f
  have off (y) (hy : y ∉ core G.atlas j) : F y = 0 := by
    by_cases h : y ∈ D
    · exact (eq y h).self_of_nhds.trans (component_off_core G j h hy _ _)
    exact indicator_of_notMem h f
  have hc := core_compact G j
  have hs : HasCompactSupport F := exists_compact_iff_hasCompactSupport.mp ⟨_,hc,off⟩
  have hd : ContDiffOn ℝ m f D := by
    let e := continuousMultilinearCurryFin0 ℝ ℝ K
    have h := (hv.2.2.2.2 j i 0 (by omega)).2.1 t ht
    simp only [iteratedFDerivWithin_zero_eq_comp,Function.comp_apply,Nat.mul_zero,Nat.sub_zero] at h
    simpa [e,Function.comp_def,f,D] using e.contDiff.comp_contDiffOn h
  have hF : ContDiff ℝ 1 F := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ D
    · exact ((hd.contDiffAt ((domain_open G.closed _).mem_nhds hy)).of_le
        (by exact_mod_cast (show 1 ≤ m by omega))).congr_of_eventuallyEq (eq _ hy)
    have hn : y ∉ core G.atlas j := by
      rintro ⟨z,hz,rfl⟩
      exact hy ⟨z,⟨G.atlas.subordinate j hz,trivial⟩,rfl⟩
    apply (contDiffAt_const (c := (0:K))).congr_of_eventuallyEq
    filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hn] with z hz
    exact off z hz
  obtain ⟨g,hg⟩ := mollify (M := M) hF hs
  exact ⟨g,fun y hy => (hg y).congr (Eventually.of_forall fun _ _ => rfl) (eq y hy).symm⟩

def piece (E : SmoothBundle M K) (c : M) (χ : M → ℝ)
    (g : Fin E.rank → X M → K) : Field E :=
  fun z => (χ z : K) • (E.coord c z).symm (fun i => g i (chart c z))

lemma approx_piece (G : Background E) (c : M) (χ : M → ℝ)
    (hs : ContMDiff M.model 𝓘(ℝ) ∞ χ) (hz : ∀ᶠ z in 𝓝ˢ (patch E c)ᶜ, χ z = 0)
    {g : Fin E.rank → ℕ → X M → K} {f : Fin E.rank → X M → K}
    (h : ∀ i, ∀ y ∈ domain E c univ, ApproxAt M y (g i) (f i))
    (b : M) (i : Fin E.rank) (hy : x ∈ domain E b univ) :
    ApproxAt M x (fun n => localField b (piece E c χ (fun k => g k n)) i)
      (localField b (piece E c χ f) i) := by
  let Z := (chart b).symm
  have hd := (domain_open G.closed b).mem_nhds hy
  have hi : ContinuousAt Z x := ((continuousOn_extChartAt_symm (I := M.model) b).mono
    (fun y (hy : y ∈ domain E b univ) => (domain_target hy).1)).continuousAt hd
  by_cases hx : Z x ∈ patch E c
  · let U := domain E b univ ∩ Z ⁻¹' patch E c
    have hn : U ∈ 𝓝 x := inter_mem hd (hi.preimage_mem_nhds ((patch_open E c).mem_nhds hx))
    let φ := fun y => chart c (Z y)
    let T := fun k y => (χ (Z y) : K) * E.coord b (Z y) ((E.coord c (Z y)).symm (Pi.single k 1)) i
    have hu := (contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) b).mono
      (fun y (hy : y ∈ U) => (domain_target hy.1).1)
    have he : ContMDiffOn M.model 𝓘(ℝ, X M) ∞ (chart c) (chart c).source := by
      rw [show (chart c).source = _ from extChartAt_source (I := M.model) c]
      exact contMDiffOn_extChartAt
    have hp : ContDiffAt ℝ ∞ φ x := (he.comp hu (fun _ hy => hy.2.1)).contDiffOn.contDiffAt hn
    have ht (k) : ContDiffAt ℝ ∞ (T k) x := by
      have hw := (hs.comp_contMDiffOn hu).contDiffOn
      have hk := ((E.transition b c (Pi.single k 1) i).comp hu
        (fun _ hy => ⟨(domain_target hy.1).2.2,hy.2.2⟩)).contDiffOn
      exact (((RCLike.ofRealCLM (K := K)).contDiff.comp_contDiffOn hw).mul hk).contDiffAt hn
    have eq (p : Fin E.rank → X M → K) (y) : localField b (piece E c χ p) i y =
        ∑ k, T k y * (p k ∘ φ) y := by
      unfold localField piece
      rw [map_smul,Pi.smul_apply,smul_eq_mul,frame_expansion b c,Finset.mul_sum]
      simp only [T,φ,Z,Function.comp_apply,LinearEquiv.apply_symm_apply,mul_assoc]
    apply (approx_sum (fun k => (h k (φ x) ⟨_,⟨hx,trivial⟩,rfl⟩).transfer (ht k) hp)).congr
    · exact Eventually.of_forall fun y n => eq _ y
    exact Eventually.of_forall fun y => eq _ y
  have he : ∀ᶠ y in 𝓝 x, ∀ p, localField b (piece E c χ p) i y = 0 := by
    filter_upwards [hi.eventually (hz.filter_mono (nhds_le_nhdsSet hx))] with y hy p
    change χ ((chart b).symm y) = 0 at hy
    unfold localField piece
    rw [hy,RCLike.ofReal_zero,zero_smul,map_zero,Pi.zero_apply]
  have h0 : ApproxAt M x (fun _ _ => (0:K)) (fun _ => 0) := by
    refine ⟨fun _ => contDiffAt_const,differentiableAt_const _,Eventually.of_forall
      (fun _ _ => differentiableAt_const _),?_⟩
    intro σ _ y _
    simp only [fderiv_fun_const,Pi.zero_apply]
    exact ⟨tendsto_const_nhds,tendsto_const_nhds⟩
  exact h0.congr (he.mono fun _ hy _ => hy _) (he.mono fun _ hy => hy _)

lemma approximate_slice (G : Background E) (hm : 2 ≤ m) (hv : v ∈ Holder G.atlas I m α)
    {t : ℝ} (ht : t ∈ I) :
    ∃ z : ℕ → Field E, ∀ c i, ∀ y ∈ domain E c univ,
      ApproxAt M y (fun n => localField c (z n) i) (localField c (v t) i) := by
  letI : CompactSpace M := G.closed.1
  let P := G.atlas
  choose g hg using approx_component G hm hv ht
  have ex (j : Fin P.count) : ∃ χ : M → ℝ, ContMDiff M.model 𝓘(ℝ) ∞ χ ∧
      (∀ᶠ x in 𝓝ˢ (patch E (P.center j))ᶜ, χ x = 0) ∧ ∀ x ∈ tsupport (P.cut j), χ x = 1 := by
    obtain ⟨χ,h0,h1,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed M.model (n := ⊤)
      (patch_open E (P.center j)).isClosed_compl (isClosed_tsupport (P.cut j))
      (disjoint_compl_left.mono_right (P.subordinate j))
    exact ⟨χ,χ.contMDiff,h0,h1.self_of_nhdsSet⟩
  choose χ hs hz ho using ex
  let w := fun j n => piece E (P.center j) (χ j) (fun k => g j k n)
  let u := fun j => piece E (P.center j) (χ j) (component P (v t) j)
  have eq (x : M) : ∑ j, u j x = v t x := by
    calc
      _ = ∑ j, (P.cut j x : K) • v t x := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hx : x ∈ tsupport (P.cut j)
        · have he : (fun i => component P (v t) j i (chart (P.center j) x)) =
              E.coord (P.center j) x ((P.cut j x : K) • v t x) := by
            funext i
            unfold component
            dsimp only
            rw [(chart (P.center j)).left_inv (P.subordinate j hx).1,map_smul,Pi.smul_apply,
              smul_eq_mul]
          unfold u piece
          rw [he,LinearEquiv.symm_apply_apply,ho j x hx,RCLike.ofReal_one,one_smul]
        have h0 := image_eq_zero_of_notMem_tsupport hx
        by_cases hy : x ∈ patch E (P.center j)
        · unfold u piece component
          dsimp only
          rw [(chart (P.center j)).left_inv hy.1]
          simp [h0]
          exact Or.inr rfl
        have hχ := (hz j).self_of_nhdsSet x hy
        simp [u,piece,hχ,h0]
      _ = _ := by rw [← Finset.sum_smul,← RCLike.ofReal_sum,P.unity x trivial,
        RCLike.ofReal_one,one_smul]
  refine ⟨fun n x => ∑ j, w j n x,?_⟩
  intro c i y hy
  apply (approx_sum (fun j => approx_piece G (P.center j) (χ j) (hs j) (hz j)
    (hg j) c i hy)).congr
  · exact Eventually.of_forall fun y n => by simp only [localField,map_sum,Finset.sum_apply,w]
  exact Eventually.of_forall fun y => by
    unfold localField
    rw [← eq ((chart c).symm y),map_sum,Finset.sum_apply]

end Approximation

lemma compact_uniform {Y Z : Type} [MetricSpace Y] [MetricSpace Z] {S : Set Y}
    (hs : IsCompact S) {t : ℝ} (ht : t ∈ I) {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) (f : ℕ → Y → ℝ → Z) (g : Y → ℝ → Z)
    (h : ∀ {φ : ℕ → ℕ}, Tendsto φ atTop atTop →
      ∀ {y : ℕ → Y} {x : Y}, x ∈ S → (∀ n, y n ∈ S) → Tendsto y atTop (𝓝 x) →
      ∀ {u : ℕ → ℝ}, (∀ n, u n ∈ I) → Tendsto u atTop (𝓝 t) →
        Tendsto (fun n => f (φ n) (y n) (u n)) atTop (𝓝 (g x t)) ∧
        Tendsto (fun n => g (y n) (u n)) atTop (𝓝 (g x t))) :
    ∀ᶠ n in atTop, ∀ y ∈ S, ∀ u ∈ I, dist u t ≤ d n → dist (f n y u) (g y u) < ε := by
  by_contra! hn
  choose φ hφ' hbad using frequently_atTop.mp hn
  have hφ : Tendsto φ atTop atTop := tendsto_atTop_mono hφ' tendsto_id
  choose y hy u hu hud hfg using hbad
  obtain ⟨x,hx,σ,hσ,hy'⟩ := hs.tendsto_subseq hy
  have hu' : Tendsto u atTop (𝓝 t) := tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) hud (hd.comp hφ))
  obtain ⟨h1,h2⟩ := h (hφ.comp hσ.tendsto_atTop) hx
    (fun n => hy (σ n)) hy' (fun n => hu (σ n)) (hu'.comp hσ.tendsto_atTop)
  have e := h1.dist h2
  rw [dist_self] at e
  obtain ⟨n,hn⟩ := (e.eventually (gt_mem_nhds he)).exists
  exact (hfg (σ n)).not_gt hn

lemma raw_approx (P : SchauderCover G) (hm : 2 ≤ m) (ha : 0 < α)
    (h : chartJets P I m α B v) {t : ℝ} (ht : t ∈ I)
    {z : ℕ → Field E} (hz : ∀ c i, ∀ y ∈ domain E c univ,
      ApproxAt M y (fun n => localField c (z n) i) (localField c (v t) i))
    {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ j, ∀ y ∈ Metric.closedBall (P.center j) (P.r j),
      ∀ u ∈ I, dist u t ≤ d n →
        dist (rawJet P j (fun _ => z n) (y,u)) (rawJet P j v (y,u)) < ε := by
  apply eventually_all.mpr
  intro j
  apply compact_uniform (isCompact_closedBall _ _) ht hd he
    (fun n y u => rawJet P j (fun _ => z n) (y,u)) (fun y u => rawJet P j v (y,u))
  intro φ hφ y x hx hy hxy u hu htu
  have sub := Metric.closedBall_subset_ball (x := P.center j) (P.margin j)
  have ha' (i) := (hz (frame P j) i x (P.inside j (Metric.ball_subset_closedBall
    (sub hx)))).conv hφ hxy
  constructor
  · refine hxy.prodMk_nhds (htu.prodMk_nhds ((tendsto_pi_nhds.mpr
      (fun i => (ha' i).1)).prodMk_nhds ?_))
    apply tendsto_pi_nhds.mpr
    intro r
    apply tendsto_pi_nhds.mpr
    intro i
    exact ((ContinuousLinearMap.apply ℝ K (Pi.single r (1:ℝ) : X M)).continuous.tendsto _).comp
      (ha' i).2
  exact (raw_cont ha hm h j (x,t) ⟨sub hx,ht⟩).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hxy.prodMk_nhds htu,Eventually.of_forall fun n =>
      ⟨sub (hy n),hu n⟩⟩)

lemma line_close (P : SchauderCover G) {u : Path E} {s ε : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (he : 0 < ε) (j : Fin P.count) (p : X M × ℝ)
    (hu : ∀ i, DifferentiableAt ℝ (fun y => rawComponents P u j i (y,p.2)) p.1)
    (hv : ∀ i, DifferentiableAt ℝ (fun y => rawComponents P v j i (y,p.2)) p.1)
    (hc : dist (rawJet P j u p) (rawJet P j v p) < ε) :
    dist (rawJet P j (linePath u (v-u) s) p) (rawJet P j v p) < ε := by
  have aux (x y : K) (hx : dist x y < ε) : dist (x + (s:K) • (y-x)) y < ε := by
    rw [dist_eq_norm,show x + (s:K) • (y-x) - y = ((1-s:ℝ):K) • (x-y) by
      rw [RCLike.ofReal_sub,RCLike.ofReal_one,sub_smul,one_smul,smul_sub,smul_sub]; abel,
      norm_smul,RCLike.norm_ofReal,abs_of_nonneg (sub_nonneg.mpr hs.2)]
    rw [dist_eq_norm] at hx
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ hs.1)) hx
  have eq (i) : rawComponents P (linePath u (v-u) s) j i =
      fun q => rawComponents P u j i q + (s:K) • (rawComponents P v j i q - rawComponents P u j i q) := by
    funext q
    simp only [linePath,rawComponents,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
      map_add,map_sub,map_smul]
  simp only [rawJet,Prod.dist_eq,dist_self,max_lt_iff,he,true_and,dist_pi_lt_iff he] at hc ⊢
  constructor
  · intro i
    rw [eq]
    exact aux _ _ (hc.1 i)
  intro r i
  rw [eq]
  have hd := ((hu i).hasFDerivAt.add (((hv i).hasFDerivAt.sub
    (hu i).hasFDerivAt).const_smul (s:K))).fderiv
  unfold Higher.dx
  erw [hd]
  exact aux _ _ (hc.2 r i)

lemma short_interval (hab : a < b) {t r : ℝ} (ht : t ∈ Icc a b) (hr : 0 < r) :
    ∃ c d : ℝ, c < d ∧ Icc c d ∈ 𝓝[Icc a b] t ∧ Icc c d ⊆ Icc a b ∧
      ∀ u ∈ Icc c d, dist u t ≤ r := by
  refine ⟨max a (t-r),min b (t+r),max_lt (lt_min hab (by linarith [ht.1]))
    (lt_min (by linarith [ht.2]) (by linarith)),?_,Icc_subset_Icc
      (le_max_left _ _) (min_le_left _ _),?_⟩
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds t hr)] with u hu hu'
    rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hu'
    exact ⟨max_le hu.1 (by linarith),le_min hu.2 (by linarith)⟩
  intro u hu
  rw [Real.dist_eq,abs_le]
  exact ⟨by linarith [(le_max_right _ _).trans hu.1],
    by linarith [hu.2.trans (min_le_right _ _)]⟩

lemma restrict_holder (G : Background E) (hab : a < b)
    (hv : v ∈ Holder G.atlas (Icc a b) m α) {c d : ℝ} (hcd : c < d)
    (hj : Icc c d ⊆ Icc a b) : v ∈ Holder G.atlas (Icc c d) m α := by
  obtain ⟨P⟩ := exists_schauderCover G
  obtain ⟨A,hA,h⟩ := chart_bound P m hv.2.1 hv.2.2.1 (sub_pos.mpr hab)
  apply from_charts P hcd hv.2.1 hv.2.2.1 (mul_nonneg hA.le ENNReal.toReal_nonneg)
  intro j i
  exact (h a b hab le_rfl _ hv j i).restrict Metric.isOpen_ball (uniqueDiffOn_Icc hcd)
    Subset.rfl hj (fun _ _ => rfl)

theorem smooth_reference (hQ : QuasilinearSystem G Q) (hm : 2 ≤ m) (hab : a < b)
    (hv : v ∈ Holder G.atlas (Icc a b) m α) (had : ∀ t ∈ Icc a b, admissible G Q t (v t))
    {t : ℝ} (ht : t ∈ Icc a b) :
    ∃ c d : ℝ, c < d ∧ Icc c d ∈ 𝓝[Icc a b] t ∧ Icc c d ⊆ Icc a b ∧
      ∃ u : Path E, SmoothPath (Icc c d) u ∧
        ∀ s ∈ Icc (0:ℝ) 1, ∀ r ∈ Icc c d, admissible G Q r (linePath u (v-u) s r) := by
  have ha := hv.2.1
  have ha' := hv.2.2.1
  obtain ⟨P⟩ := exists_schauderCover G
  obtain ⟨A,hA,h⟩ := chart_bound P m ha ha' (sub_pos.mpr hab)
  have hV := h a b hab le_rfl _ hv
  obtain ⟨ε,he,hr⟩ := allowed_margin P ha hm hQ hV had
  obtain ⟨z,hz⟩ := approximate_slice G hm hv ht
  obtain ⟨ρ,_,hp,hρ⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  obtain ⟨n,hn⟩ := (raw_approx P hm ha hV ht hz hρ he).exists
  obtain ⟨c,d,hcd,hn',hj,hclose⟩ := short_interval hab ht (hp n)
  let u : Path E := fun _ => z n
  have hu : SmoothPath (Icc a b) u := by
    intro l
    apply contDiffOn_pi.mpr
    intro i p hpt
    exact (((hz l i p.1 hpt.1).smooth n).comp p contDiffAt_fst).contDiffWithinAt
  refine ⟨c,d,hcd,hn',hj,u,fun l => (hu l).mono (prod_mono Subset.rfl hj),?_⟩
  intro s hs r hrt x
  have hu' := (smooth_iff G α a b ha ha' hab u).mp hu m
  have hU := h a b hab le_rfl _ hu'
  obtain ⟨_,_,hsm⟩ := smul_control G hab (holder_sub G hab hv hu')
  have hline := h a b hab le_rfl _ (holder_add G hab hu' (hsm s).1)
  obtain ⟨j,hx,hy⟩ := P.covers x
  have hy' := Metric.ball_subset_ball (P.margin j).le hy
  have hrt' := hj hrt
  apply (raw_allowed ha hm hQ hline j hx hy' hrt').mp
  apply hr j (chart (frame P j) x,r) ⟨Metric.ball_subset_closedBall hy,hrt'⟩
  exact line_close (u := u) (v := v) P hs he j (chart (frame P j) x,r)
    (fun i => ((hU j i).space (by omega)).2.1 (chart (frame P j) x,r) ⟨hy',hrt'⟩)
    (fun i => ((hV j i).space (by omega)).2.1 (chart (frame P j) x,r) ⟨hy',hrt'⟩)
    (hn j _ (Metric.ball_subset_closedBall hy) r hrt' (hclose r hrt))

set_option maxHeartbeats 1000000 in
theorem full_of_order_zero : ofOrderZero := by
  intro M K _ E G Q α F J hQ ha ha' hF hm hs ht ho
  apply full_of_preserves G Q α F ⟨ha,ha',J,hF,hm,hs,ht⟩
  intro k a b hab I v hv had
  apply holder_local G hab ha ha'
  intro t hrt
  obtain ⟨c,d,hcd,hn,hj,u,hu,had'⟩ := smooth_reference (m := k+2) hQ (by omega) hab hv had hrt
  refine ⟨c,d,hcd,hn,hj,?_⟩
  have hu' := (smooth_iff G α c d ha ha' hcd u).mp hu (k+2)
  have hv' := restrict_holder G hab hv hcd hj
  have hu0 : ∀ t ∈ Icc c d, admissible G Q t (u t) := by
    simpa only [linePath,RCLike.ofReal_zero,zero_smul,add_zero] using
      had' 0 (left_mem_Icc.mpr zero_le_one)
  have hy := (ht c d hcd u hu hu0 0 [] (by simp)).1
  have he := along_segment hs ho hcd hu' (holder_sub G hcd hv' hu') had'
  have h := holder_add G hcd he ((smooth_iff G α c d ha ha' hcd _).mp hy (k+2))
  rw [show linePath u (v-u) 0 = u by simp [linePath],
      show linePath u (v-u) 1 = v by unfold linePath; rw [RCLike.ofReal_one,one_smul]; abel,sub_add_cancel] at h
  rw [show liftTower J 0 v [] = fun r => F r (v r) from funext fun r => hF r (v r)] at h
  exact h

end IndexGeometry.GEO12.Support.SliceRegularity
