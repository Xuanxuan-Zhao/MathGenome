import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.ParameterTube
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.VaryingLimit
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Batteries.Tactic.OpenPrivate

open Set Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace FourVolumes.EQ02.ParameterTube
open ACPrimitive StartControl VaryingLimit
open private coarse from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.VaryingLimit
universe u v
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Type v} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {U : Set ((ℝ × E) × P)} {F : ℝ → E → P → E} {I J : Set ℝ} {x : ℝ → E}
  {p : P} {a b s r : ℝ} {m : ℝ → ℝ}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ P] in
private lemma lip {t M : ℝ} {z y w : E × P}
    (H : Regular F t (closedBall z r) M) (hy : y ∈ closedBall z r)
    (hw : w ∈ closedBall z r) :
    ‖joint F t y - joint F t w‖ ≤ M * ‖y - w‖ :=
  (convex_closedBall z r).norm_image_sub_le_of_norm_fderiv_le
    (fun u hu => (H u hu).1.differentiableAt one_ne_zero) (fun u hu => (H u hu).2.2) hw hy

omit [FiniteDimensional ℝ P] in
private lemma slices (H : Conditions U F) (q : P) :
    LocalCaratheodoryLipschitz (DomainSlice U q) (FieldSlice F q) := by
  refine ⟨H.1.preimage (continuous_id.prodMk continuous_const), ?_⟩
  rintro ⟨t,y⟩ ht
  obtain ⟨c,d,R,hR,hsub,hn,hu,hm,l,il,hl⟩ := H.2 (t,y,q) ht
  have inc (z : E) (hz : z ∈ closedBall y R) : (z,q) ∈ closedBall (y,q) R :=
    mem_closedBall.mpr (by simp only [Prod.dist_eq,dist_self,max_le_iff]; exact ⟨hz,hR.le⟩)
  have nl := hl.mono fun t h => (norm_nonneg _).trans
    (h (y,q) (mem_closedBall_self hR.le)).2.1
  refine ⟨c,d,R,hR,hsub,hn,fun z hz => hu (show (z.1,z.2,q) ∈ _ from
    ⟨hz.1,inc _ hz.2⟩),⟨fun z hz => hm _ (inc z hz),?_,l,il,nl,?_⟩,l,il,nl,?_⟩
  · filter_upwards [hl] with u h z hz
    exact (((h _ (inc z hz)).1.continuousAt).comp (f := fun z : E => (z,q))
      (continuousAt_id.prodMk_nhds continuousAt_const)).continuousWithinAt
  · exact hl.mono fun u h z hz => (h _ (inc z hz)).2.1
  · filter_upwards [hl] with u h z hz
    simpa [joint,FieldSlice,Prod.norm_def] using lip h (inc _ hz.1) (inc _ hz.2)

omit [FiniteDimensional ℝ P] in
private lemma cara {q : P} (H : Conditions U F) :
    LocalCaratheodory (DomainSlice U q) (FieldSlice F q) := by
  refine ⟨(slices H q).1,?_⟩
  intro z hz
  obtain ⟨c,d,R,hR,hs,hn,hu,hf,_⟩ := (slices H q).2 z hz
  exact ⟨c,d,R,hR,hs,hn,hu,hf⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ P] in
private lemma cover (H : Conditions U F) (hj : IsCompact J) (hs : s ∈ J)
    (hx : ContinuousOn x J) (hg : GraphIn (DomainSlice U p) J x) :
    ∃ r m, Controls U F J x p r m ∧ ∀ q : ℕ → P, (∀ n, q n ∈ closedBall p r) →
      CommonSpeed (fun n => DomainSlice U (q n)) (fun n => FieldSlice F (q n)) J x := by
  classical
  choose c d R hR _ hn hu hc using fun t : J => H.2 (t,x t,p) (hg t t.property)
  choose l il hl using fun t => (hc t).2
  let A (t : J) := Icc (c t) (d t)
  let V (t : J) := interior (A t) ∩ x ⁻¹' ball (x t) (R t / 2)
  have hv (t : J) : V t ∈ 𝓝[J] (t : ℝ) := by
    have h : A t ∈ 𝓝 (t : ℝ) := by simpa [A] using hn t
    exact inter_mem (mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.mpr h))
      ((hx t t.property).preimage_mem_nhdsWithin (ball_mem_nhds _ (half_pos (hR t))))
  obtain ⟨S,hS⟩ := hj.elim_nhdsWithin_subcover' (fun t ht => V ⟨t,ht⟩) (fun t ht => hv ⟨t,ht⟩)
  obtain ⟨i,hi,_⟩ := mem_iUnion₂.mp (hS hs)
  obtain ⟨k,hk,hmin⟩ := S.exists_min_image R ⟨i,hi⟩
  let δ := R k / 2
  have hd : 0 < δ := half_pos (hR k)
  have small {t : ℝ} {j : J} (hj : j ∈ S) (ht : t ∈ V j) {y : E} {q : P}
      (hy : y ∈ closedBall (x t) δ) (hq : q ∈ closedBall p δ) :
      (y,q) ∈ closedBall (x j,p) (R j) := by
    rw [mem_closedBall, Prod.dist_eq,max_le_iff]
    have h1 := mem_closedBall.mp hy
    have h2 : dist (x t) (x j) < R j / 2 := mem_ball.mp ht.2
    have h3 := mem_closedBall.mp hq
    dsimp [δ] at *
    constructor <;> linarith [hmin j hj,dist_triangle y (x t) (x j)]
  let g (j : J) := (A j).indicator (l j)
  have ig (j : J) : Integrable (g j) volume :=
    (integrable_indicator_iff measurableSet_Icc).2 (il j)
  let m := fun t => ∑ j ∈ S, ‖g j t‖
  refine ⟨δ,m,⟨hd,(integrable_finsetSum S (f := fun j t => ‖g j t‖)
    (fun j _ => (ig j).norm)).integrableOn,fun t => Finset.sum_nonneg
      fun _ _ => norm_nonneg _,?_,?_⟩,?_⟩
  · rintro t ht ⟨y,q⟩ hz
    obtain ⟨j,hj,hv'⟩ := mem_iUnion₂.mp (hS ht)
    rw [mem_closedBall,Prod.dist_eq,max_le_iff] at hz
    exact hu j (show (t,y,q) ∈ _ from ⟨interior_subset hv'.1,small hj hv' hz.1 hz.2⟩)
  · have hall : ∀ᵐ t ∂volume, ∀ j ∈ S, t ∈ A j →
        Regular F t (closedBall (x j,p) (R j)) (l j t) :=
      (ae_ball_iff S.countable_toSet).mpr fun j _ =>
        (ae_restrict_iff' measurableSet_Icc).mp (hl j)
    filter_upwards [ae_restrict_of_ae hall,ae_restrict_mem hj.measurableSet] with t h ht
    obtain ⟨j,hj,hv'⟩ := mem_iUnion₂.mp (hS ht)
    have ha : t ∈ A j := interior_subset hv'.1
    have le : l j t ≤ m t := by
      refine le_trans ?_ (Finset.single_le_sum (f := fun i => ‖g i t‖)
        (fun _ _ => norm_nonneg _) hj)
      rw [show g j t = l j t from indicator_of_mem ha _]
      exact le_abs_self _
    rintro ⟨y,q⟩ hz
    rw [mem_closedBall,Prod.dist_eq,max_le_iff] at hz
    obtain ⟨h1,h2,h3⟩ := h j hj ha (y,q) (small hj hv' hz.1 hz.2)
    exact ⟨h1,h2.trans le,h3.trans le⟩
  · intro q hq t ht
    obtain ⟨j,hj,hv'⟩ := mem_iUnion₂.mp (hS ht)
    refine ⟨c j,d j,δ,hd,mem_interior_iff_mem_nhds.mp hv'.1,?_,l j,il j,?_⟩
    · intro n z hz
      exact hu j (show (z.1,z.2,q n) ∈ _ from ⟨hz.1,small hj hv' hz.2 (hq n)⟩)
    · exact fun n => (hl j).mono fun u h y hy => (h _ (small hj hv' hy (hq n))).2.1

private def Near (U : Set ((ℝ × E) × P)) (F : ℝ → E → P → E) (J : Set ℝ)
    (x : ℝ → E) (p : P) (s r : ℝ) (q : P) (y : ℝ → E) : Prop :=
  (∃ K, J ⊆ K ∧ ACIVP (DomainSlice U q) (FieldSlice F q) K y s (x s)) ∧
  ∀ t ∈ J, (y t,q) ∈ ball (x t,p) (r/2)

omit [FiniteDimensional ℝ P] in
private lemma nearby (H : Conditions U F)
    (hx : ACSolution (DomainSlice U p) (FieldSlice F p) I x)
    (hi : Icc a b ⊆ I) (hs : s ∈ Icc a b)
    (hc : Controls U F (Icc a b) x p r m)
    (speed : ∀ q : ℕ → P, (∀ n, q n ∈ closedBall p r) →
      CommonSpeed (fun n => DomainSlice U (q n)) (fun n => FieldSlice F (q n)) (Icc a b) x) :
    ∀ᶠ q in 𝓝 p, ∃ y, Near U F (Icc a b) x p s r q y := by
  obtain ⟨K,z,hz,⟨hik,he⟩,ho⟩ := ACMaximal.exists_extension (cara H) hx
  have eq : EqOn z x (Icc a b) := he.mono hi
  have hr := half_pos hc.1
  by_contra bad
  obtain ⟨q,tq,hq⟩ := exists_seq_forall_of_frequently
    ((not_eventually.mp bad).and_eventually (eventually_mem_set.mpr (ball_mem_nhds p hr)))
  have hq' (n) : q n ∈ closedBall p r :=
    mem_closedBall.mpr ((mem_ball.mp (hq n).2).le.trans (half_le_self hc.1.le))
  have sp : CommonSpeed (fun n => DomainSlice U (q n))
      (fun n => FieldSlice F (q n)) (Icc a b) z := by
    intro t ht
    rw [eq ht]
    exact speed q hq' t ht
  have reg : ∀ᵐ t ∂volume.restrict (Icc a b),
      Regular F t (closedBall (z t,p) r) (m t) := by
    filter_upwards [hc.2.2.2.2,ae_restrict_mem measurableSet_Icc] with t h ht
    rwa [eq ht]
  have inc {t : ℝ} {y : E} (hy : y ∈ closedBall (z t) r) (n : ℕ) :
      (y,q n) ∈ closedBall (z t,p) r :=
    mem_closedBall.mpr (by rw [Prod.dist_eq]; exact max_le hy (hq' n))
  have rates : Rates (fun n => FieldSlice F (q n)) (Icc a b) z (fun _ => m) := by
    refine ⟨fun _ => hc.2.1,⟨_,fun _ => le_rfl⟩,r,hc.1,?_⟩
    filter_upwards [reg] with t h n
    refine ⟨hc.2.2.1 t,?_⟩
    intro y hy w hw
    simpa [FieldSlice,joint,Prod.norm_def] using lip h (inc hy n) (inc hw n)
  have res : Residual (fun n => FieldSlice F (q n)) (FieldSlice F p) (Icc a b) z := by
    refine parameter (D := univ) hz.1 (hi.trans hik) (fun n => cara H) sp
      (by simpa using tq) ?_ hc.2.1 ?_
    · filter_upwards [reg] with t h
      exact ((h (z t,p) (mem_closedBall_self hc.1.le)).1.continuousAt.comp
        (f := fun w => (z t,w)) (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
    · exact reg.mono fun t h => ⟨(h _ (mem_closedBall_self hc.1.le)).2.1,
        fun n => (h _ (inc (mem_closedBall_self hc.1.le) n)).2.1⟩
  obtain ⟨n,⟨D,y,hy,hb⟩,all⟩ := (varying ho hz.1 (hi.trans hik) hs (fun n => cara H)
    sp rates res (fun _ => s) (fun _ => z s) tendsto_const_nhds tendsto_const_nhds _ hr).exists
  obtain ⟨hD,hclose⟩ := all D y hy hb
  apply (hq n).1
  refine ⟨y,⟨D,hD,hy.1,hb.1,hb.2.trans (eq hs)⟩,?_⟩
  intro t ht
  rw [← eq ht,mem_ball,Prod.dist_eq]
  exact max_lt (hclose t ht).1 (hq n).2

variable {X : P → ℝ → E} {W : Set P} {q w : P} {C : ℝ}

omit [FiniteDimensional ℝ P] in
private lemma inside (hc : Controls U F J x p r m)
    (hq : Near U F J x p s r q (X q)) {t : ℝ} (ht : t ∈ J) :
    path X q t ∈ closedBall (x t,p) r :=
  mem_closedBall.mpr ((mem_ball.mp (hq.2 t ht)).le.trans (half_le_self hc.1.le))

omit [FiniteDimensional ℝ P] in
private lemma pair (hc : Controls U F (Icc a b) x p r m) (hs : s ∈ Icc a b)
    (hq : Near U F (Icc a b) x p s r q (X q))
    (hw : Near U F (Icc a b) x p s r w (X w)) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖X w t - X q t‖ ≤ Real.exp (∫ u in Icc a b, m u) * (∫ u in Icc a b, m u) * ‖w - q‖ := by
  obtain ⟨K,hK,hx,_,ex⟩ := hq.1
  obtain ⟨D,hD,hy,_,ey⟩ := hw.1
  have sub := ordConnected_Icc.uIcc_subset hs ht
  have py := primitive_of_local_ac hy.1.1 hy.2.2.1 hy.2.2.2
  have px := primitive_of_local_ac hx.1.1 hx.2.2.1 hx.2.2.2
  have nl : ∀ᵐ u ∂volume.restrict (Icc a b), 0 ≤ m u := Eventually.of_forall hc.2.2.1
  have ic : IntegrableOn (fun u => m u * ‖w-q‖) (Icc a b) := hc.2.1.mul_const _
  have est : D02_05.Spec.estimate (X w) (X q) m (fun u => m u * ‖w-q‖) s t := by
    refine D02_05.paired (ACVector.primitive_local py (sub.trans hD)).1
      (ACVector.primitive_local px (sub.trans hK)).1 (hc.2.1.mono_set sub)
      (ae_restrict_of_ae_restrict_of_subset sub nl) (ic.mono_set sub) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset sub hc.2.2.2.2,
      ae_restrict_mem measurableSet_uIcc] with u h hu
    refine (lip h (inside hc hw (sub hu)) (inside hc hq (sub hu))).trans ?_
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hc.2.2.1 u)
    rw [Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  have h := coarse sub hc.2.1 ic nl (fun u => mul_nonneg (hc.2.2.1 u) (norm_nonneg _)) est
  rwa [ey,ex,dist_self,zero_add,integral_mul_const,← mul_assoc,dist_eq_norm] at h

omit [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
private lemma pathCont (hq : Near U F J x p s r q (X q)) : ContinuousOn (X q) J := by
  obtain ⟨K,hK,hx,_⟩ := hq.1
  exact (continuous_of_local_ac hx.1.1 hx.2.2.1).mono hK

omit [FiniteDimensional ℝ P] in
private lemma evalMeas (H : Conditions U F) (hj : IsCompact J)
    (hc : Controls U F J x p r m) (hq : Near U F J x p s r q (X q))
    {v : E × P} (hv : ‖v‖ ≤ r/2) :
    AEStronglyMeasurable (fun t => joint F t (path X q t + v)) (volume.restrict J) := by
  refine (D02_02.compactGraph hj (subset_univ _) (cara (q := q+v.2) H).2
    (fun t => X q t + v.1) ((pathCont hq).add continuousOn_const) ?_).1.aestronglyMeasurable
  intro t ht
  apply hc.2.2.2.1 t ht (path X q t + v)
  rw [mem_closedBall]
  have h := dist_triangle (path X q t + v) (path X q t) (x t,p)
  rw [dist_eq_norm _ (path X q t),add_sub_cancel_left] at h
  exact h.trans (by linarith [show dist (path X q t) (x t,p) < r/2 from hq.2 t ht])

private lemma coeffMeas (H : Conditions U F) (hj : IsCompact J)
    (hc : Controls U F J x p r m) (hq : Near U F J x p s r q (X q)) :
    AEStronglyMeasurable (coeff F X q) (volume.restrict J) := by
  have eval (v : E × P) :
      AEStronglyMeasurable (fun t => coeff F X q t v) (volume.restrict J) := by
    let c (n : ℕ) := (n : ℝ)
    have tc : Tendsto c atTop atTop := tendsto_natCast_atTop_atTop
    have tv : Tendsto (fun n => (c n)⁻¹ • v) atTop (𝓝 0) := by
      simpa using tc.inv_tendsto_atTop.smul (tendsto_const_nhds (x := v))
    obtain ⟨N,hN⟩ := eventually_atTop.1 (tv.norm.eventually
      (ge_mem_nhds (by simpa using half_pos hc.1 : ‖(0 : E × P)‖ < r/2)))
    let d (n : ℕ) := c (n+N)
    have td : Tendsto (fun n => ‖d n‖) atTop atTop := by
      simpa only [d,c,Function.comp_def,Real.norm_eq_abs,Nat.abs_cast] using (tc.comp (tendsto_add_atTop_nat N))
    have base : AEStronglyMeasurable (fun t => joint F t (path X q t)) (volume.restrict J) := by
      simpa using evalMeas H hj hc hq (v := 0) (by simpa using (half_pos hc.1).le)
    refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun n t =>
      d n • (joint F t (path X q t + (d n)⁻¹ • v) - joint F t (path X q t)))
      (fun n => ((evalMeas H hj hc hq (hN (n+N) (Nat.le_add_left _ _))).sub base).const_smul _) ?_
    filter_upwards [hc.2.2.2.2,ae_restrict_mem hj.measurableSet] with t h ht
    exact ((h _ (inside hc hq ht)).1.differentiableAt one_ne_zero).hasFDerivAt.lim v td
  borelize E
  let b := Module.finBasis ℝ (E × P)
  let e := ((b.constr (M' := E) ℝ).trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv
  have h : AEMeasurable (fun t i => coeff F X q t (b i)) (volume.restrict J) :=
    aemeasurable_pi_iff.mpr fun i => (eval (b i)).aemeasurable
  have hh := e.continuous.comp_aestronglyMeasurable h.aestronglyMeasurable
  exact hh.congr (Eventually.of_forall fun t => by
    change e (e.symm (coeff F X q t)) = _
    exact e.apply_symm_apply _)

private def Uniform (X : P → ℝ → E) (W : Set P) (J : Set ℝ) (C : ℝ) :=
  ∀ q ∈ W, ∀ w ∈ W, ∀ t ∈ J, ‖path X w t - path X q t‖ ≤ C * ‖w-q‖

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
private lemma pathLimit (hw : IsOpen W) (hq : q ∈ W) (hu : Uniform X W J C)
    {t : ℝ} (ht : t ∈ J) : Tendsto (fun w => path X w t) (𝓝 q) (𝓝 (path X q t)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ((hw.eventually_mem hq).mono fun w h => hu q hq w h t ht) ?_
  simpa using ((tendsto_id : Tendsto (fun w => w) (𝓝 q) (𝓝 q)).sub
    (tendsto_const_nhds (x := q))).norm.const_mul C

private lemma coeffInt (H : Conditions U F) (hj : IsCompact J)
    (hc : Controls U F J x p r m) (hq : Near U F J x p s r q (X q)) :
    IntegrableOn (coeff F X q) J := by
  refine Integrable.mono' hc.2.1 (coeffMeas H hj hc hq) ?_
  filter_upwards [hc.2.2.2.2,ae_restrict_mem hj.measurableSet] with t h ht
  exact (h _ (inside hc hq ht)).2.2

private lemma coeffLimit (H : Conditions U F) (hj : IsCompact J)
    (hc : Controls U F J x p r m) (hw : IsOpen W) (hq : q ∈ W)
    (hn : ∀ w ∈ W, Near U F J x p s r w (X w)) (hu : Uniform X W J C) :
    Tendsto (fun w => ∫ t in J, ‖coeff F X w t - coeff F X q t‖) (𝓝 q) (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict J) (l := 𝓝 q)
    (F := fun w t => ‖coeff F X w t - coeff F X q t‖) (f := fun _ => (0 : ℝ))
    (fun t => m t + m t)
    ((hw.eventually_mem hq).mono fun w h => ((coeffMeas H hj hc (hn w h)).sub
      (coeffMeas H hj hc (hn q hq))).norm)
    (by
      filter_upwards [hw.eventually_mem hq] with w h
      filter_upwards [hc.2.2.2.2,ae_restrict_mem hj.measurableSet] with t ht ht'
      rw [norm_norm]
      exact (norm_sub_le _ _).trans (add_le_add (ht _ (inside hc (hn w h) ht')).2.2
        (ht _ (inside hc (hn q hq) ht')).2.2))
    (hc.2.1.add hc.2.1)
    (by
      filter_upwards [hc.2.2.2.2,ae_restrict_mem hj.measurableSet] with t ht ht'
      have d := (ht _ (inside hc (hn q hq) ht')).1.continuousAt_fderiv one_ne_zero
      exact tendsto_iff_norm_sub_tendsto_zero.mp (d.tendsto.comp (pathLimit hw hq hu ht')))
  simpa using h

private lemma errorMeas (H : Conditions U F) (hj : IsCompact J)
    (hc : Controls U F J x p r m) (hq : Near U F J x p s r q (X q))
    {h : P} (hh : Near U F J x p s r (q+h) (X (q+h))) :
    AEStronglyMeasurable (error F X q h) (volume.restrict J) := by
  have ev (w) (hw : Near U F J x p s r w (X w)) :
      AEStronglyMeasurable (fun t => joint F t (path X w t)) (volume.restrict J) := by
    simpa using evalMeas H hj hc hw (v := 0) (by simpa using (half_pos hc.1).le)
  have cp (w) (hw : Near U F J x p s r w (X w)) : ContinuousOn (path X w) J :=
    (pathCont hw).prodMk continuousOn_const
  have app : Continuous (fun z : ((E × P) →L[ℝ] E) × (E × P) => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  exact ((ev _ hh).sub (ev _ hq)).sub (app.comp_aestronglyMeasurable
    ((coeffMeas H hj hc hq).prodMk (((cp _ hh).sub (cp _ hq)).aestronglyMeasurable
      hj.measurableSet)))

private lemma remainder (H : Conditions U F) (hj : IsCompact J)
    (hc : Controls U F J x p r m) (hw : IsOpen W) (hq : q ∈ W)
    (hn : ∀ w ∈ W, Near U F J x p s r w (X w)) (hu : Uniform X W J C) (hC : 0 < C) :
    (∀ᶠ h in 𝓝 (0 : P), IntegrableOn (error F X q h) J) ∧
    Tendsto (fun h => (∫ t in J, ‖error F X q h t‖) / ‖h‖) (𝓝 0) (𝓝 0) := by
  have ta : Tendsto (fun h => q+h) (𝓝 (0 : P)) (𝓝 q) := by
    simpa using (tendsto_const_nhds (x := q)).add
      (tendsto_id : Tendsto (fun h => h) (𝓝 (0 : P)) (𝓝 0))
  have near := ta.eventually (hw.eventually_mem hq)
  have diff {h : P} (hh : q+h ∈ W) {t : ℝ} (ht : t ∈ J) :
      ‖path X (q+h) t - path X q t‖ ≤ C * ‖h‖ := by
    simpa only [add_sub_cancel_left] using hu q hq _ hh t ht
  let B := fun t => (m t + m t) * C
  have ib : IntegrableOn B J := (hc.2.1.add hc.2.1).mul_const C
  have bound {h : P} (hh : q+h ∈ W) :
      ∀ᵐ t ∂volume.restrict J, ‖error F X q h t‖ ≤ B t * ‖h‖ := by
    filter_upwards [hc.2.2.2.2,ae_restrict_mem hj.measurableSet] with t reg ht
    have i := inside hc (hn q hq) ht
    have j := inside hc (hn _ hh) ht
    unfold error
    refine (norm_sub_le _ _).trans ((add_le_add (lip reg j i)
      (((coeff F X q t).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (reg _ i).2.2 (norm_nonneg _)))).trans ?_)
    unfold B
    rw [← add_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (diff hh ht) (add_nonneg (hc.2.2.1 t) (hc.2.2.1 t))
  constructor
  · filter_upwards [near] with h hh
    exact Integrable.mono' (ib.mul_const ‖h‖) (errorMeas H hj hc (hn _ hq) (hn _ hh)) (bound hh)
  have lim : ∀ᵐ t ∂volume.restrict J,
      Tendsto (fun h => ‖error F X q h t‖ / ‖h‖) (𝓝 0) (𝓝 0) := by
    filter_upwards [hc.2.2.2.2,ae_restrict_mem hj.measurableSet] with t reg ht
    have d := ((reg _ (inside hc (hn _ hq) ht)).1.differentiableAt one_ne_zero).hasFDerivAt
    have big : Asymptotics.IsBigO (𝓝 (0 : P))
        (fun h => path X (q+h) t - path X q t) (fun h => h) :=
      Asymptotics.IsBigO.of_bound C (near.mono fun _ hh => diff hh ht)
    exact ((d.isLittleO.comp_tendsto ((pathLimit hw hq hu ht).comp ta)).trans_isBigO
      big).norm_left.norm_right.tendsto_div_nhds_zero
  have integral := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict J) (l := 𝓝 (0 : P))
    (F := fun h t => ‖error F X q h t‖ / ‖h‖) (f := fun _ => (0 : ℝ)) B
    (by
      filter_upwards [near] with h hh
      simp_rw [div_eq_mul_inv]
      exact
        (errorMeas H hj hc (hn _ hq) (hn _ hh)).norm.mul
          (aestronglyMeasurable_const (b := ‖h‖⁻¹)))
    (by
      filter_upwards [near] with h hh
      filter_upwards [bound hh] with t ht
      rw [norm_div,norm_norm,norm_norm]
      rcases (norm_nonneg h).eq_or_lt with h0|h0
      · rw [← h0,div_zero]
        exact mul_nonneg (add_nonneg (hc.2.2.1 t) (hc.2.2.1 t)) hC.le
      exact (div_le_iff₀ h0).mpr ht) ib lim
  simpa only [integral_div,integral_zero] using integral

theorem tube : tubeType.{u,v} := by
  intro E _ _ _ P _ _ _ U F I x p a b s H hx hi hs
  refine ⟨slices H,?_⟩
  obtain ⟨r,m,hc,sp⟩ := cover H isCompact_Icc hs
    ((continuous_of_local_ac hx.1.1 hx.2.2.1).mono hi) (p := p) (fun t ht => hx.2.1 t (hi ht))
  obtain ⟨W,hW,hw,hp⟩ := _root_.mem_nhds_iff.mp (nearby H hx hi hs hc sp)
  have h : ∀ q ∈ W, ∃ y, Near U F (Icc a b) x p s r q y := fun _ h => hW h
  choose! X hn using h
  let M := ∫ t in Icc a b, m t
  let C := max (Real.exp M * M) 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have bp (q) (hq : q ∈ W) (w) (hw : w ∈ W) (t) (ht : t ∈ Icc a b) :
      ‖X w t - X q t‖ ≤ C * ‖w-q‖ :=
    (pair hc hs (hn q hq) (hn w hw) ht).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hu : Uniform X W (Icc a b) C := by
    intro q hq w hw t ht
    rw [Prod.norm_def]
    exact max_le (bp q hq w hw t ht) (le_mul_of_one_le_left (norm_nonneg _) (le_max_right _ _))
  refine ⟨r,m,W,X,C,hc,hw,hp,hC,?_,?_,bp⟩
  · obtain ⟨K,hK,hy,hsK,he⟩ := (hn p hp).1
    exact (D02_05.uniqueness (slices H p) hy hx ⟨hsK,hi hs⟩ he).mono (subset_inter hK hi)
  intro q hq
  refine ⟨(hn q hq).1,?_,coeffInt H isCompact_Icc hc (hn q hq),
    coeffLimit H isCompact_Icc hc hw hq hn hu,remainder H isCompact_Icc hc hw hq hn hu hC⟩
  exact fun t ht => ball_subset_ball (half_le_self hc.1.le) ((hn q hq).2 t ht)

end FourVolumes.EQ02.ParameterTube
