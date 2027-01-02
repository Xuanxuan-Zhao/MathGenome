import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.QuasiDirectional
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC06_04
set_option linter.unusedSimpArgs false

noncomputable section
open Set Filter Topology
open scoped ENNReal ContDiff
namespace IndexGeometry.GEO12.Parabolic.QuasiDirectional
open Sobolev hiding Holder holderNorm
open Systems IndexGeometry.GEO12.Localization Flat Bundle C06_04
open Charts hiding zero_mul
variable {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}
  {G : Background E} {α T t : ℝ} {u v w p : Path E} {Q : QuasilinearData E}

private lemma reg (hT : 0 < T) (hw : w ∈ Holder G.atlas (Icc 0 T) 2 α)
    (ht : t ∈ Icc 0 T) (x : M) (i : Fin E.rank) :
    ContDiffAt ℝ 2 (localField x (w t) i) (chart x x) := by
  obtain ⟨P⟩ := exists_schauderCover G
  obtain ⟨j,hx,hy⟩ := P.covers x
  have hy' : chart (frame P j) x ∈ outer P j := Metric.ball_subset_ball (P.margin j).le hy
  obtain ⟨_,_,h⟩ := chart_control P α T hw.2.1 hw.2.2.1 hT
  have hr k := (h 0 T hT (by simp) 2 (.inr rfl) w hw _ ENNReal.toReal_nonneg
    (ENNReal.ofReal_toReal hw.2.2.2.1.ne).ge j k).1
  have hc k := (raw_space P j hr t ht k).contDiffAt (Metric.isOpen_ball.mem_nhds hy')
  have hx' : x ∈ patch E x := ⟨mem_extChartAt_source x,E.covers x⟩
  exact (contact_change G.closed hx hx' (v := w t) (w := w t)
    (fun k => ⟨hc k,hc k,rfl,rfl,rfl⟩) i).left

private abbrev Z (E : SmoothBundle M K) := Jet E × (Ix M → Ix M → Vec E)

private def dataAt (G : Background E) (x : M) (t : ℝ) (w : Path E) : Z E :=
  (jet G.conn x t (w t) x, fun i j => E.coord x x (second G.metric G.conn x (w t) x i j))

private def dir (G : Background E) (x : M) (t : ℝ) (w : Path E) : Z E :=
  let z := dataAt G x t w
  ((0,0,z.1.2.2),z.2)

private lemma expand (hT : 0 < T) (hw : w ∈ Holder G.atlas (Icc 0 T) 2 α)
    (ht : t ∈ Icc 0 T) (x : M) {W : Correction E} (hW : ChartFormula G x W) :
    (∀ i u, (dir G x t w).1.2.2.2 i u =
      spatialPartial x (w t) (chart x x) i u +
      ∑ k, W.firstOrder i u k (chart x x) * localField x (w t) k (chart x x)) ∧
    (∀ i j u, (dir G x t w).2 i j u =
      d2 (M := M) (localField x (w t) u) (chart x x) i j +
      (∑ k, ∑ l, W.gradient i j k u l (chart x x) * spatialPartial x (w t) (chart x x) k l) +
      ∑ k, W.value i j u k (chart x x) * localField x (w t) k (chart x x)) := by
  have hx : x ∈ patch E x := ⟨mem_extChartAt_source x,E.covers x⟩
  have h := hW.2 _ ⟨x,⟨hx,trivial⟩,rfl⟩ (w t) (reg hT hw ht x)
  unfold Expansion at h
  dsimp only at h
  rw [(chart x).left_inv hx.1] at h
  exact h

set_option maxHeartbeats 800000 in
private lemma dir_sub (hT : 0 < T) (hu : u ∈ Holder G.atlas (Icc 0 T) 2 α)
    (hv : v ∈ Holder G.atlas (Icc 0 T) 2 α) (ht : t ∈ Icc 0 T) (x : M) :
    dir G x t (u-v) = dir G x t u - dir G x t v := by
  obtain ⟨Γ,hΓ⟩ := MetricFormula.metric_law G x
  have hW := formula_of_laws (frame_law G x) hΓ
  have a := expand hT hu ht x hW
  have b := expand hT hv ht x hW
  have c := expand hT (holder_sub (uniqueDiffOn_Icc hT) hu hv) ht x hW
  have eq i : localField x (u t-v t) i = localField x (u t) i - localField x (v t) i := by
    funext y
    simp only [localField,Pi.sub_apply,map_sub]
  have h1 i := fderiv_sub ((reg hT hu ht x i).differentiableAt (by simp))
    ((reg hT hv ht x i).differentiableAt (by simp))
  have h2 i := d2_sub (reg hT hu ht x i) (reg hT hv ht x i)
  refine Prod.ext (Prod.ext (by simp [dir]) (Prod.ext (by simp [dir]) (Prod.ext ?_ ?_))) ?_
  · simp [dir,dataAt,jet]
  · funext i k
    simp only [Prod.fst_sub,Prod.snd_sub,Pi.sub_apply,c.1,a.1,b.1,spatialPartial,eq,h1,
      _root_.sub_apply,mul_sub,Finset.sum_sub_distrib]
    abel
  · funext i j k
    simp only [Prod.snd_sub,Pi.sub_apply,c.2,a.2,b.2,spatialPartial,eq,h1,h2,
      _root_.sub_apply,mul_sub,Finset.sum_sub_distrib]
    abel

private lemma d2_scale (g : X M → K) (y : X M) (c : K) (i j : Ix M) :
    d2 (M := M) (c • g) y i j = c * d2 (M := M) g y i j := by
  have he : (fun z => fderiv ℝ (c • g) z (Pi.single j 1)) =
      c • (fun z => fderiv ℝ g z (Pi.single j 1)) := by
    funext z
    rw [fderiv_const_smul_field]
    rfl
  unfold d2
  rw [he,fderiv_const_smul_field]
  rfl

set_option maxHeartbeats 800000 in
private lemma dir_scale (hT : 0 < T) (hu : u ∈ Holder G.atlas (Icc 0 T) 2 α)
    (s : ℝ) (hs : (s : K) • u ∈ Holder G.atlas (Icc 0 T) 2 α)
    (ht : t ∈ Icc 0 T) (x : M) :
    dir G x t ((s : K) • u) = s • dir G x t u := by
  obtain ⟨Γ,hΓ⟩ := MetricFormula.metric_law G x
  have hW := formula_of_laws (frame_law G x) hΓ
  have a := expand hT hu ht x hW
  have c := expand hT hs ht x hW
  have eq i : localField x ((s : K) • u t) i = (s : K) • localField x (u t) i := by
    funext y
    simp only [localField,Pi.smul_apply,map_smul]
  refine Prod.ext (Prod.ext (by simp [dir]) (Prod.ext (by simp [dir]) (Prod.ext ?_ ?_))) ?_
  · funext k
    simp [dir,dataAt,jet,RCLike.real_smul_eq_coe_mul]
  · funext i k
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,c.1,a.1,spatialPartial,eq,
      fderiv_const_smul_field,_root_.smul_apply,smul_eq_mul,
      RCLike.real_smul_eq_coe_mul,mul_add,Finset.mul_sum,mul_left_comm (s : K)]
  · funext i j k
    simp only [Prod.smul_snd,Pi.smul_apply,c.2,a.2,spatialPartial,eq,d2_scale,
      fderiv_const_smul_field,_root_.smul_apply,smul_eq_mul,
      RCLike.real_smul_eq_coe_mul,mul_add,Finset.mul_sum,mul_left_comm (s : K)]

private def rhs (Q : QuasilinearData E) (x : M) (z : Z E) : Vec E :=
  (∑ i, ∑ j, Q.A x z.1 i j • z.2 i j) + Q.B x z.1

private lemma rhs_diff (hq : QuasilinearSystem G Q) (x : M) (z : Z E)
    (hz : z.1 ∈ Q.allowed x) : DifferentiableAt ℝ (rhs Q x) z := by
  have h := hq.1 x
  have ha := (h.2.2.1.differentiableOn (by simp) _ hz).differentiableAt (h.1.mem_nhds hz)
  have hb := (h.2.2.2.differentiableOn (by simp) _ hz).differentiableAt (h.1.mem_nhds hz)
  unfold rhs
  apply DifferentiableAt.add _ (hb.comp z differentiableAt_fst)
  apply DifferentiableAt.fun_sum
  intro i _
  apply DifferentiableAt.fun_sum
  intro j _
  exact (differentiableAt_pi.mp (differentiableAt_pi.mp (ha.comp z differentiableAt_fst) i) j).smul
    (differentiableAt_pi.mp (differentiableAt_pi.mp differentiableAt_snd i) j)

private lemma rhs_eq (G : Background E) (Q : QuasilinearData E) (x : M) (w : Path E) (t : ℝ) :
    E.coord x x (evolution G Q 0 w t x) = rhs Q x (dataAt G x t w) := by
  funext k
  simp only [evolution,Pi.zero_apply,add_zero,quasiAt,Systems.principal,map_add,map_sum,
    map_smul,LinearEquiv.apply_symm_apply,rhs,dataAt,Pi.add_apply,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,RCLike.real_smul_eq_coe_mul]

private def variation (G : Background E) (Q : QuasilinearData E) (p w : Path E) : Path E :=
  fun t x => (E.coord x x).symm (fderiv ℝ (rhs Q x) (dataAt G x t p) (dir G x t w))

private def frozen (G : Background E) (Q : QuasilinearData E) (p : Path E) : LinearData E :=
  ⟨fun a z => Q.A a (jet G.conn a z.2 (p z.2) ((chart a).symm z.1)), 0, 0⟩

private def lin (G : Background E) (Q : QuasilinearData E) (p : Path E) (I : Set ℝ)
    (w : Path E) := timeDerivative I w - linearOperator G (frozen G Q p) w

private lemma lin_scale (hT : 0 < T) (hw : w ∈ Holder G.atlas (Icc 0 T) 2 α)
    (s : ℝ) (hs : (s : K) • w ∈ Holder G.atlas (Icc 0 T) 2 α)
    (ht : t ∈ Icc 0 T) (x : M) (Q : QuasilinearData E) (p : Path E) :
    lin G Q p (Icc 0 T) ((s : K) • w) t x = (s : K) • lin G Q p (Icc 0 T) w t x := by
  have hd (i j : Ix M) : second G.metric G.conn x ((s : K) • w t) x i j =
      (s : K) • second G.metric G.conn x (w t) x i j := by
    apply (E.coord x x).injective
    rw [map_smul]
    funext k
    have h := congrArg (fun z : Z E => z.2 i j k) (dir_scale hT hw s hs ht x)
    simpa only [Prod.smul_snd,Pi.smul_apply,RCLike.real_smul_eq_coe_mul,smul_eq_mul] using! h
  have he (v : Vec E) : Systems.act (E := E) 0 v = 0 := by funext i; simp [Systems.act]
  have dt : timeDerivative (Icc 0 T) ((s : K) • w) t x =
      (s : K) • timeDerivative (Icc 0 T) w t x := by
    have eq : (fun r => E.coord x x (((s : K) • w) r x)) =
        (s : K) • (fun r => E.coord x x (w r x)) := by funext r; simp
    unfold timeDerivative
    rw [eq,derivWithin_const_smul_field,map_smul]
  simp only [lin,Pi.sub_apply,dt,smul_sub,linearOperator,linearAt,frozen,Pi.zero_apply,he,
    Finset.sum_const_zero,add_zero,map_zero,Systems.principal,Pi.smul_apply,hd,Finset.smul_sum,
    smul_comm (s : K)]

private def defect (G : Background E) (Q : QuasilinearData E) (p w : Path E) :=
  variation G Q p w - linearOperator G (frozen G Q p) w

private lemma line_deriv {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (a b : V) :
    HasDerivAt (fun s : ℝ => a + s • b) b 0 := by
  apply (hasDerivAt_const_add_iff a).2
  simpa using (hasDerivAt_id' (0 : ℝ)).smul_const b

set_option maxHeartbeats 1000000 in
private lemma residual_deriv {l L : ℝ} (hq : QuasilinearSystem G Q)
    (hT : 0 < T) (hp : p ∈ Holder G.atlas (Icc 0 T) 2 α)
    (ha : LinearSystem G (Icc 0 T) α l L (frozen G Q p))
    (hw : w ∈ Holder G.atlas (Icc 0 T) 2 α)
    (hs : ∀ s : ℝ, (s : K) • w ∈ Holder G.atlas (Icc 0 T) 2 α)
    (hu : ∀ s : ℝ, p + (s : K) • w ∈ Holder G.atlas (Icc 0 T) 2 α)
    (ht : t ∈ Icc 0 T) (had : admissible G Q t (p t)) (x : M) :
    HasDerivAt (fun s : ℝ => E.coord x x
      (QuasilinearLocal.residual G Q 0 (Icc 0 T) (p + (s : K) • w) t x))
      (E.coord x x ((lin G Q p (Icc 0 T) w - defect G Q p w) t x)) 0 := by
  let I := Icc 0 T
  let u := fun s : ℝ => p + (s : K) • w
  have hz (s : ℝ) : dataAt G x t (u s) = dataAt G x t p + s • dir G x t w := by
    have e := dir_sub hT (hu s) hp ht x
    rw [add_sub_cancel_left,dir_scale hT hw s (hs s) ht x] at e
    have e' : dir G x t (u s) = dir G x t p + s • dir G x t w :=
      (sub_eq_iff_eq_add'.mp e.symm)
    rw [← show dir G x t (u s) - dir G x t p = s • dir G x t w by rw [e',add_sub_cancel_left]]
    apply sub_eq_iff_eq_add'.mp
    simp [dataAt,dir,jet,Prod.mk_sub_mk]
  have dt (s : ℝ) : E.coord x x (timeDerivative I (u s) t x) =
      E.coord x x (timeDerivative I p t x) + s • E.coord x x (timeDerivative I w t x) := by
    have e := (operators_sub hT ha (hu s) hp t ht x).2
    rw [add_sub_cancel_left] at e
    have eq : (fun r => E.coord x x (((s : K) • w) r x)) =
        (s : K) • (fun r => E.coord x x (w r x)) := by funext r; simp
    unfold u I
    rw [sub_eq_iff_eq_add'.mp e.symm,map_add]
    simp only [timeDerivative,LinearEquiv.apply_symm_apply,eq,derivWithin_const_smul_field]
    congr 1
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,RCLike.real_smul_eq_coe_mul]
  have h := (rhs_diff hq x (dataAt G x t p) (had x)).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) (line_deriv (dataAt G x t p) (dir G x t w)) (by simp)
  have hd := (line_deriv (E.coord x x (timeDerivative I p t x))
    (E.coord x x (timeDerivative I w t x))).sub h
  have eq : lin G Q p I w - defect G Q p w = timeDerivative I w - variation G Q p w := by
    unfold lin defect
    abel
  change HasDerivAt (fun s => E.coord x x (QuasilinearLocal.residual G Q 0 I (u s) t x))
    (E.coord x x ((lin G Q p I w - defect G Q p w) t x)) 0
  rw [eq]
  simp only [QuasilinearLocal.residual,Pi.sub_apply,map_sub,dt,rhs_eq,hz,variation,
    LinearEquiv.apply_symm_apply]
  exact hd

open C06_04.Continuation

private lemma entry_deriv {f : ℝ → Path E} {d : Path E}
    (h : ∀ t ∈ Icc 0 T, ∀ x, HasDerivAt (fun s => E.coord x x (f s t x))
      (E.coord x x (d t x)) 0)
    (G : Background E) (j : Fin G.atlas.count) (i : Fin E.rank)
    (z : X M × ℝ) (hz : z.2 ∈ Icc 0 T) :
    HasDerivAt (fun s => entry G (f s) j i z) (entry G d j i z) 0 := by
  let a := G.atlas.center j
  let x := (chart a).symm z.1
  let e := ((E.coord x x).symm.trans (E.coord a x)).toContinuousLinearEquiv
  let L := e.toContinuousLinearMap.restrictScalars ℝ
  have eq (b : E.fiber x) : L (E.coord x x b) = E.coord a x b :=
    congrArg (E.coord a x) ((E.coord x x).symm_apply_apply _)
  have hd := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h z.2 hz x)
  simp only [Function.comp_def,eq] at hd
  exact (hasDerivAt_pi.mp hd i).const_mul (G.atlas.cut j x : K)

private lemma deriv_bound {f : ℝ → K} {a : K} {B : ℝ} (h : HasDerivAt f a 0)
    (hf : f 0 = 0) (hb : ∀ᶠ s : ℝ in 𝓝 0, ‖f s‖ ≤ ‖s‖ * B) : ‖a‖ ≤ B := by
  apply le_of_tendsto h.tendsto_slope.norm
  filter_upwards [hb.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hs hn
  have hn' : s ≠ 0 := hn
  rw [slope_def_module,hf,sub_zero,sub_zero,norm_smul,norm_inv]
  exact (inv_mul_le_iff₀ (norm_pos_iff.mpr hn')).mpr hs

set_option maxHeartbeats 1800000 in
theorem directional : directionalType := by
  intro M K inst E G Q α T l L ε r p hq _ _ hT hε hr I H N A L₀ R ball FB
    _ had hp ha hadd hscale herr
  refine ⟨defect G Q p,?_,?_⟩
  · intro u hu v hv t ht
    funext x
    have he : variation G Q p (u-v) t x = variation G Q p u t x - variation G Q p v t x := by
      simp only [variation,dir_sub hT hu hv ht x,map_sub]
    have hop := (operators_sub hT ha hu hv t ht x).1
    change linearOperator G (frozen G Q p) (u-v) t x = _ at hop
    simp only [defect,Pi.sub_apply,he,hop]
    change _ = _ - (linearOperator G (frozen G Q p) u t x - linearOperator G (frozen G Q p) v t x)
    abel
  intro w hw hw0
  let u := fun s : ℝ => p + (s : K) • w
  have hs (s : ℝ) := (hscale w hw s).1
  have hu (s : ℝ) : u s ∈ H := hadd p hp _ (hs s)
  have hd := fun t (ht : t ∈ I) x => residual_deriv hq hT hp ha hw hs hu ht (had t ht) x
  refine ⟨?_,hd⟩
  let f := fun s : ℝ => L₀ ((s : K) • w) - (R (u s) - R p)
  have hfd (t : ℝ) (ht : t ∈ I) (x : M) :
      HasDerivAt (fun s => E.coord x x (f s t x)) (E.coord x x (defect G Q p w t x)) 0 := by
    have e (s : ℝ) : E.coord x x (L₀ ((s : K) • w) t x) =
        s • E.coord x x (L₀ w t x) := by
      rw [show L₀ ((s : K) • w) t x = (s : K) • L₀ w t x from lin_scale hT hw s (hs s) ht x Q p,
        map_smul]
      funext k
      simp only [Pi.smul_apply,smul_eq_mul,RCLike.real_smul_eq_coe_mul]
    have h₁ : HasDerivAt (fun s : ℝ => E.coord x x (L₀ ((s : K) • w) t x))
        (E.coord x x (L₀ w t x)) 0 := by
      simp only [e]
      simpa using line_deriv (0 : Vec E) (E.coord x x (L₀ w t x))
    have h₂ : HasDerivAt (fun s : ℝ => E.coord x x (R (u s) t x))
        (E.coord x x ((L₀ w - defect G Q p w) t x)) 0 := hd t ht x
    have h := h₁.sub (h₂.sub_const (E.coord x x (R p t x)))
    simp only [Pi.sub_apply,map_sub,sub_sub_cancel] at h
    simp only [f,Pi.sub_apply,map_sub]
    exact h
  have hu0 : u 0 = p := by simp [u]
  have huBall : ∀ᶠ s : ℝ in 𝓝 0, u s ∈ ball := by
    have hc : ContinuousAt (fun s : ℝ => ‖s‖ * N w) 0 := by fun_prop
    filter_upwards [hc.eventually (gt_mem_nhds (show ‖(0:ℝ)‖ * N w < r by simpa))] with s hsr
    refine ⟨hu s,by simp [u,hw0],?_⟩
    unfold u
    rw [add_sub_cancel_left,← ENNReal.ofReal_toReal (hs s).2.2.2.1.ne]
    exact ENNReal.ofReal_le_ofReal ((hscale w hw s).2.trans (le_of_lt hsr))
  have hpBall : p ∈ ball := hu0 ▸ huBall.self_of_nhds
  have hb : ∀ᶠ s : ℝ in 𝓝 0, FB (ε * N ((s : K) • w)) (f s) := by
    filter_upwards [huBall] with s h
    have he := herr _ h _ hpBall
    rw [show u s - p = (s : K) • w from add_sub_cancel_left _ _] at he
    exact he
  have bound (s : ℝ) : ε * N ((s : K) • w) ≤ ‖s‖ * (ε * N w) :=
    (mul_le_mul_of_nonneg_left (hscale w hw s).2 hε.le).trans_eq (mul_left_comm _ _ _)
  intro j i
  let S := domain E (G.atlas.center j) univ ×ˢ I
  have hde (z : X M × ℝ) (hz : z ∈ S) := entry_deriv hfd G j i z hz.2
  have zero (z : X M × ℝ) (hz : z ∈ S) : entry G (f 0) j i z = 0 := by
    have he := (hb.self_of_nhds j i).2.1 z hz
    exact norm_le_zero_iff.mp (he.trans ((bound 0).trans (by simp)))
  refine ⟨mul_nonneg hε.le ENNReal.toReal_nonneg,?_,?_⟩
  · intro z hz
    apply deriv_bound (hde z hz) (zero z hz)
    filter_upwards [hb] with s h
    exact ((h j i).2.1 z hz).trans (bound s)
  · intro z hz y hy
    apply deriv_bound ((hde z hz).sub (hde y hy)) (by simp [zero z hz,zero y hy])
    filter_upwards [hb] with s h
    rw [← mul_assoc]
    exact ((h j i).2.2 z hz y hy).trans
      (mul_le_mul_of_nonneg_right (bound s) (Real.rpow_nonneg (add_nonneg dist_nonneg
        (Real.sqrt_nonneg _)) _))

end IndexGeometry.GEO12.Parabolic.QuasiDirectional
