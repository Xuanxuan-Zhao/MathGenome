import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTBackwardTests
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTVelocityFlow
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set Function Filter Asymptotics
open scoped NNReal Topology ContDiff
namespace A056.OTBackwardTests
open private compare from MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTVelocityFlow
variable {d : ℕ} {a b s t : ℝ} {K C : ℝ≥0} {v : ℝ → E d → E d}
  {S : ℝ → ℝ → E d → E d}

private theorem forward {f g : ℝ → E d} {e k : ℝ} (hk : 0 < k) (he : 0 ≤ e)
    (hf : ∀ r ∈ Icc a b, HasDerivWithinAt f (g r) (Icc a b) r)
    (hg : ∀ r ∈ Icc a b, ‖g r‖ ≤ k * ‖f r‖ + e)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) (h : f s = 0) :
    ‖f t‖ ≤ e / k * Real.exp (k * (b-a)) := by
  have sub := Icc_subset_Icc hs.1 ht.2
  have H := norm_le_gronwallBound_of_norm_deriv_right_le (f := f) (f' := g)
    (a := s) (b := t) (K := k) (ε := e) (δ := 0)
    (fun r hr => ((hf r (sub hr)).mono sub).continuousWithinAt)
    (fun r hr => (hf r (sub (Ico_subset_Icc_self hr))).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE hr.2) (Icc_subset_Icc (hs.1.trans hr.1) ht.2)))
    (by simp [h]) (fun r hr => hg r (sub (Ico_subset_Icc_self hr))) t ⟨hst,le_rfl⟩
  simp only [gronwallBound_of_K_ne_0 hk.ne', zero_mul, zero_add] at H
  refine H.trans (mul_le_mul_of_nonneg_left ((sub_le_self _ zero_le_one).trans ?_) (by positivity))
  gcongr <;> first | exact ht.2 | exact hs.1

private theorem estimate {f g : ℝ → E d} {e k : ℝ} (hk : 0 < k) (he : 0 ≤ e)
    (hf : ∀ r ∈ Icc a b, HasDerivWithinAt f (g r) (Icc a b) r)
    (hg : ∀ r ∈ Icc a b, ‖g r‖ ≤ k * ‖f r‖ + e)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (h : f s = 0) :
    ‖f t‖ ≤ e / k * Real.exp (k * (b-a)) := by
  rcases le_total s t with hl|hl
  · exact forward hk he hf hg hs ht hl h
  have m : MapsTo Neg.neg (Icc (-b) (-a)) (Icc a b) :=
    fun _ hr => ⟨le_neg.mp hr.2,neg_le.mp hr.1⟩
  have hn (r) (hr : r ∈ Icc (-b) (-a)) :
      HasDerivWithinAt (f ∘ Neg.neg) (-g (-r)) (Icc (-b) (-a)) r := by
    convert HasFDerivWithinAt.comp_hasDerivWithinAt r (hf (-r) (m hr))
      (hasDerivAt_neg r).hasDerivWithinAt m using 1
    simp
  simpa only [comp_apply, neg_neg, neg_sub_neg] using forward hk he hn (fun r hr => by rw [norm_neg]; exact hg _ (m hr))
    (s := -s) (t := -t) ⟨neg_le_neg hs.2,neg_le_neg hs.1⟩
    ⟨neg_le_neg ht.2,neg_le_neg ht.1⟩ (neg_le_neg hl) (by simp [h])


private theorem linearFlow (A : ℝ → E d →L[ℝ] E d)
    (hc : ContinuousOn A (Icc a b)) (hb : ∀ r ∈ Icc a b, ‖A r‖ ≤ K)
    (hs : s ∈ Icc a b) :
    ∃ L : ℝ → E d →L[ℝ] E d, (∀ y, L s y = y) ∧
      ∀ y r, r ∈ Icc a b → HasDerivWithinAt (fun u => L u y) (A r (L r y)) (Icc a b) r := by
  let w := fun r y => A r y
  have hw : ContinuousOn (uncurry w) (Icc a b ×ˢ univ) :=
    (hc.comp continuousOn_fst (fun _ h => h.1)).clm_apply continuousOn_snd
  have hl : ∀ r ∈ Icc a b, LipschitzWith K (w r) :=
    fun r hr => ContinuousLinearMap.lipschitzWith_of_opNorm_le (hb r hr)
  obtain ⟨T,_,hi,hd,_⟩ := OTVelocityFlow.existsFlow w K hw hl
  have uniq (f : ℝ → E d) (y : E d) (h : f s = y)
      (hf : ∀ r ∈ Icc a b, HasDerivWithinAt f (A r (f r)) (Icc a b) r)
      (r) (hr : r ∈ Icc a b) : T s r y = f r := by
    have H := compare hl (hd s hs y) hf hs hr
    simpa [hi s hs,h,dist_le_zero] using H
  have lin (r) (hr : r ∈ Icc a b) : IsLinearMap ℝ (T s r) := by
    constructor
    · intro x y
      apply uniq (fun u => T s u x + T s u y) _ (by simp [hi s hs]) _ r hr
      intro u hu
      rw [map_add]
      exact (hd s hs x u hu).add (hd s hs y u hu)
    · intro c x
      apply uniq (fun u => c • T s u x) _ (by simp [hi s hs]) _ r hr
      intro u hu
      rw [map_smul]
      exact (hd s hs x u hu).const_smul c
  classical
  let L := fun r => if hr : r ∈ Icc a b then (lin r hr).mk' _ |>.toContinuousLinearMap
    else (0 : E d →L[ℝ] E d)
  have eq (r) (hr : r ∈ Icc a b) (y) : L r y = T s r y := by
    dsimp [L]; rw [dite_eq_left hr]; rfl
  refine ⟨L, fun y => (eq s hs y).trans (hi s hs y), fun y r hr => ?_⟩
  rw [eq r hr]
  exact (hd s hs y r hr).congr (fun u hu => eq u hu y) (eq r hr y)


private theorem spatialField (hab : a < b) (hv : ContDiffOn ℝ ∞ (uncurry v) (Icc a b ×ˢ univ)) :
    ∃ D : ℝ × E d → E d →L[ℝ] E d, ContinuousOn D (Icc a b ×ˢ univ) ∧
    ∀ r ∈ Icc a b, ∀ x, HasFDerivAt (v r) (D (r,x)) x := by
  obtain ⟨_,D,hc,hd⟩ := (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn
    ((uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ)).mp
    (hv.of_le (show (0 : WithTop ℕ∞) + 1 ≤ ∞ by simp))
  refine ⟨fun p => (D p).comp (ContinuousLinearMap.inr ℝ ℝ (E d)),
    (contDiffOn_zero.mp hc).clm_comp continuousOn_const, fun r hr x => ?_⟩
  exact (hd (r,x) ⟨hr,trivial⟩).comp_hasFDerivAt x
    ((hasFDerivAt_const r x).prodMk (hasFDerivAt_id _)) (Eventually.of_forall fun _ => ⟨hr,trivial⟩)

private theorem uniformApprox {D : ℝ × E d → E d →L[ℝ] E d}
    (hc : ContinuousOn D (Icc a b ×ˢ univ))
    (hd : ∀ r ∈ Icc a b, ∀ x, HasFDerivAt (v r) (D (r,x)) x)
    {z : ℝ → E d} (hz : ContinuousOn z (Icc a b)) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ r ∈ Icc a b, ∀ y ∈ Metric.ball (z r) δ, ∀ w ∈ Metric.ball (z r) δ,
      ‖v r y - v r w - D (r,z r) (y-w)‖ ≤ ε * ‖y-w‖ := by
  obtain ⟨R,hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hz
  obtain ⟨δ,hδ,H⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod (isCompact_closedBall (0 : E d) (R+1))).uniformContinuousOn_of_continuous
      (hc.mono (prod_mono_right (subset_univ _)))) ε he
  refine ⟨min δ 1, by positivity, fun r hr y hy w hw => ?_⟩
  refine (convex_ball (z r) _).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun u _ => (hd r hr u).hasFDerivWithinAt) ?_ hw hy
  intro u hu
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp (Metric.mem_ball.mp hu)
  rw [← dist_eq_norm]
  apply le_of_lt
  refine H (r,u) ⟨hr,?_⟩ (r,z r) ⟨hr,?_⟩ ?_
  · rw [Metric.mem_closedBall, dist_zero_right]
    rw [dist_eq_norm] at h₂
    linarith [norm_sub_norm_le u (z r),hR r hr]
  · rw [Metric.mem_closedBall, dist_zero_right]; linarith [hR r hr]
  · simpa [Prod.dist_eq, hδ] using h₁


private structure Flow (a b : ℝ) (v : ℝ → E d → E d) (K C : ℝ≥0)
    (S : ℝ → ℝ → E d → E d) : Prop where
  smooth : ContDiffOn ℝ ∞ (uncurry v) (Icc a b ×ˢ univ)
  lip : ∀ r ∈ Icc a b, LipschitzWith K (v r)
  init : ∀ r ∈ Icc a b, ∀ x, S r r x = x
  ode : ∀ s ∈ Icc a b, ∀ x r, r ∈ Icc a b →
      HasDerivWithinAt (fun u => S s u x) (v r (S s r x)) (Icc a b) r
  trans : ∀ s ∈ Icc a b, ∀ r ∈ Icc a b, ∀ u ∈ Icc a b, ∀ x,
      S r u (S s r x) = S s u x
  bound : ∀ s ∈ Icc a b, ∀ r ∈ Icc a b, LipschitzWith C (S s r)

variable (H : Flow a b v K C S)
include H

private theorem spatial (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (x : E d) :
    HasStrictFDerivAt (S s t) (fderiv ℝ (S s t) x) x := by
  suffices ∃ L : E d →L[ℝ] E d, HasStrictFDerivAt (S s t) L x by
    obtain ⟨L,hL⟩ := this
    rw [hL.hasFDerivAt.fderiv]; exact hL
  by_cases hab : a < b
  · obtain ⟨D,hc,hd⟩ := spatialField hab H.smooth
    let z := fun r => S s r x
    have hz : ContinuousOn z (Icc a b) := fun r hr => (H.ode s hs x r hr).continuousWithinAt
    let A := fun r => D (r,z r)
    have ha : ContinuousOn A (Icc a b) :=
      hc.comp (continuousOn_id.prodMk hz) (fun _ h => ⟨h,trivial⟩)
    have hb (r) (hr : r ∈ Icc a b) : ‖A r‖ ≤ K := (hd r hr _).le_of_lipschitz (H.lip r hr)
    obtain ⟨L,li,ld⟩ := linearFlow A ha hb hs
    refine ⟨L t, hasStrictFDerivAt_iff_isLittleO.mpr (isLittleO_iff.mpr ?_)⟩
    intro ε he
    let k : ℝ := K + 1
    have hk : 0 < k := by unfold k; positivity
    let B := Real.exp (k * (b-a))
    have hB : 0 < B := Real.exp_pos _
    let η := ε * k / (B * (C+1))
    have hη : 0 < η := by unfold η; positivity
    obtain ⟨δ,hδ,hD⟩ := uniformApprox hc hd hz hη
    have near : ∀ᶠ p : E d × E d in 𝓝 (x,x),
        C * dist p.1 x < δ ∧ C * dist p.2 x < δ :=
      by
        apply Eventually.and
        · exact (show Continuous (fun p : E d × E d => (C : ℝ) * dist p.1 x) by fun_prop).continuousAt.eventually (gt_mem_nhds (by simp [hδ]))
        · exact (show Continuous (fun p : E d × E d => (C : ℝ) * dist p.2 x) by fun_prop).continuousAt.eventually (gt_mem_nhds (by simp [hδ]))
    filter_upwards [near] with ⟨y,w⟩ hp
    let f := fun r => S s r y - S s r w - L r (y-w)
    let g := fun r => v r (S s r y) - v r (S s r w) - A r (L r (y-w))
    have hf (r) (hr : r ∈ Icc a b) : HasDerivWithinAt f (g r) (Icc a b) r :=
      ((H.ode s hs y r hr).sub (H.ode s hs w r hr)).sub (ld _ r hr)
    have hg (r) (hr : r ∈ Icc a b) : ‖g r‖ ≤ k * ‖f r‖ + η * (C+1) * ‖y-w‖ := by
      have l := H.bound s hs r hr
      have h := hD r hr _ ((l.dist_le_mul y x).trans_lt hp.1) _
        ((l.dist_le_mul w x).trans_lt hp.2)
      have eq : g r = A r (f r) + (v r (S s r y) - v r (S s r w) -
          A r (S s r y - S s r w)) := by simp only [f,g,map_sub]; abel
      rw [eq]
      refine (norm_add_le _ _).trans (add_le_add ((A r).le_of_opNorm_le
        ((hb r hr).trans (le_add_of_nonneg_right zero_le_one)) _) (h.trans ?_))
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hη.le
      simpa only [dist_eq_norm] using (l.dist_le_mul y w).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg)
    refine (estimate hk (by positivity) hf hg hs ht (by simp [f,H.init s hs,li])).trans ?_
    change η * (C+1) * ‖y-w‖ / k * B ≤ ε * ‖y-w‖
    unfold η
    apply le_of_eq
    field_simp
  have hst : s = t := by linarith [hs.1,hs.2,ht.1,ht.2]
  subst t
  rw [show S s s = id from funext (H.init s hs)]
  exact ⟨_,hasStrictFDerivAt_id _⟩



private theorem drift (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (x y : E d) :
    ‖S s t x - S s t y - (x-y)‖ ≤ K * C * ‖t-s‖ * ‖x-y‖ := by
  have h (r) (hr : r ∈ Icc a b) :
      ‖v r (S s r x) - v r (S s r y)‖ ≤ K * (C * ‖x-y‖) := by
    simpa only [dist_eq_norm] using ((H.lip r hr).dist_le_mul _ _).trans
      (mul_le_mul_of_nonneg_left ((H.bound s hs r hr).dist_le_mul x y) K.coe_nonneg)
  have j := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r hr => (H.ode s hs x r hr).sub (H.ode s hs y r hr)) h hs ht
  rw [show (K : ℝ) * C * ‖t-s‖ * ‖x-y‖ = K * (C * ‖x-y‖) * ‖t-s‖ by ring]
  simpa [H.init s hs] using j

private def pull (w : E d) : ℝ × E d →L[ℝ] E d :=
  ContinuousLinearMap.snd ℝ ℝ (E d) - (ContinuousLinearMap.fst ℝ ℝ (E d)).smulRight w

private theorem diagonal (hs : s ∈ Icc a b) (x : E d) :
    HasFDerivWithinAt (fun p : ℝ × E d => S p.1 s p.2) (pull (v s x))
      (Icc a b ×ˢ univ) (s,x) := by
  let U : Set (ℝ × E d) := Icc a b ×ˢ univ
  let F := fun p : ℝ × E d => p.2 - S s p.1 x
  have h := H.ode s hs x s hs
  rw [H.init s hs] at h
  have dF : HasFDerivWithinAt F (pull (v s x)) U (s,x) :=
    (hasFDerivWithinAt_snd).sub (h.hasFDerivWithinAt.comp (f := Prod.fst) (s := U) (s,x)
      (hasFDerivWithinAt_fst) (fun _ hp => hp.1))
  let R := fun p : ℝ × E d => S p.1 s p.2 - x - F p
  have small : R =o[𝓝[U] (s,x)] (fun p => F p - F (s,x)) := by
    apply IsLittleO.of_bound
    intro c hc
    have near : ∀ᶠ p : ℝ × E d in 𝓝 (s,x), (K : ℝ) * C * ‖s-p.1‖ < c :=
      (show Continuous (fun p : ℝ × E d => (K : ℝ) * C * ‖s-p.1‖) by fun_prop).continuousAt.eventually
        (gt_mem_nhds (by simp [hc]))
    filter_upwards [self_mem_nhdsWithin, near.filter_mono nhdsWithin_le_nhds] with p hp hpc
    have e := drift H hp.1 hs p.2 (S s p.1 x)
    rw [H.trans s hs _ hp.1 s hs,H.init s hs] at e
    simpa only [R,F,H.init s hs,sub_self,sub_zero] using e.trans
      (mul_le_mul_of_nonneg_right hpc.le (norm_nonneg _))
  apply HasFDerivWithinAt.of_isLittleO
  have j := (small.trans_isBigO dF.isBigO_sub).add dF.isLittleO
  apply j.congr' _ (EventuallyEq.rfl)
  filter_upwards with p
  simp only [R,F,H.init s hs,sub_self,sub_zero]
  abel


private theorem spaceCont (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    Continuous (fderiv ℝ (S s t)) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply Metric.continuousAt_iff.mpr
  intro ε he
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp
    ((hasStrictFDerivAt_iff_isLittleO.mp (spatial H hs ht x)).bound (half_pos he))
  refine ⟨δ,hδ,fun y hy => ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ?_ (half_lt_self he)
  apply ((spatial H hs ht y).hasFDerivAt.sub
    (fderiv ℝ (S s t) x).hasFDerivAt).le_of_lip' (half_pos he).le
  filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr hy)] with z hz
  have j := h (y := (z,y)) (by rw [Prod.dist_eq]; exact max_lt hz hy)
  simp only [Pi.sub_apply]
  rw [sub_sub_sub_comm, ← map_sub]
  exact j

private theorem jointCont (ht : t ∈ Icc a b) :
    ContinuousOn (fun p : ℝ × E d => fderiv ℝ (S p.1 t) p.2) (Icc a b ×ˢ univ) := by
  rintro ⟨s,x⟩ ⟨hs,_⟩
  let U : Set (ℝ × E d) := Icc a b ×ˢ univ
  let G := fun p : ℝ × E d => fderiv ℝ (S p.1 s) p.2
  have cg : ContinuousWithinAt G U (s,x) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hzero : Tendsto (fun p : ℝ × E d => (K : ℝ) * C * ‖s-p.1‖) (𝓝[U] (s,x)) (𝓝 0) := by
      simpa using (show Continuous (fun p : ℝ × E d => (K : ℝ) * C * ‖s-p.1‖) by
        fun_prop).continuousWithinAt (s := U) (x := (s,x)) |>.tendsto
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hzero
    filter_upwards [self_mem_nhdsWithin] with p hp
    have same : HasFDerivAt (S s s) (G (s,x)) p.2 := by
      change HasFDerivAt (S s s) (fderiv ℝ (S s s) x) p.2
      rw [show S s s = id from funext (H.init s hs), (hasFDerivAt_id x (𝕜 := ℝ)).fderiv]
      exact hasFDerivAt_id _
    apply ((spatial H hp.1 hs p.2).hasFDerivAt.sub
      same).le_of_lip' (by positivity)
    filter_upwards with y
    simp only [Pi.sub_apply,H.init s hs]
    rw [sub_sub_sub_comm]
    exact drift H hp.1 hs y p.2
  have cf := (spaceCont H hs ht).continuousAt.comp_continuousWithinAt
    (diagonal H hs x).continuousWithinAt
  have eq (p : ℝ × E d) (hp : p ∈ U) :
      fderiv ℝ (S p.1 t) p.2 = (fderiv ℝ (S s t) (S p.1 s p.2)).comp (G p) := by
    have j := (spatial H hs ht (S p.1 s p.2)).hasFDerivAt.comp p.2
      (spatial H hp.1 hs p.2).hasFDerivAt
    rw [show (S s t ∘ S p.1 s) = S p.1 t from funext (H.trans _ hp.1 s hs t ht)] at j
    exact j.fderiv
  exact (cf.clm_comp cg).congr (fun p hp => eq p hp) (eq _ ⟨hs,trivial⟩)


private theorem jointDeriv (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (x : E d) :
    HasFDerivWithinAt (fun p : ℝ × E d => S p.1 t p.2)
      ((fderiv ℝ (S s t) x).comp (pull (v s x))) (Icc a b ×ˢ univ) (s,x) := by
  have j := (spatial H hs ht (S s s x)).hasFDerivAt.comp_hasFDerivWithinAt
    (s,x) (diagonal H hs x)
  rw [H.init s hs] at j
  exact j.congr (fun p hp => (H.trans _ hp.1 s hs t ht _).symm) (H.trans s hs s hs t ht x).symm

private theorem joint (ht : t ∈ Icc a b) :
    ContDiffOn ℝ 1 (fun p : ℝ × E d => S p.1 t p.2) (Icc a b ×ˢ univ) := by
  have cp : ContinuousOn (fun p => pull (uncurry v p)) (Icc a b ×ˢ univ) :=
    continuousOn_const.sub (((ContinuousLinearMap.smulRightL ℝ (ℝ × E d) (E d))
      (ContinuousLinearMap.fst ℝ ℝ (E d))).continuous.comp_continuousOn H.smooth.continuousOn)
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by rfl, contDiffOn_succ_iff_hasFDerivWithinAt (by simp)]
  intro p hp
  rw [insert_eq_of_mem hp]
  exact ⟨_,self_mem_nhdsWithin,by simp,_,fun q hq => jointDeriv H hq.1 ht q.2,
    contDiffOn_zero.mpr ((jointCont H ht).clm_comp cp)⟩

omit H in
theorem backwardTests : backwardTestsSpec := by
  intro d a b v K S C hv hl hi hd hS hb hg t ht φ hφ hcomp
  let H : Flow a b v K C S := ⟨hv,hl,hi,hd,hS,hb⟩
  refine ⟨(hφ.of_le (by simp)).comp_contDiffOn (joint H ht), ?_, fun x => by simp [hi t ht], ?_⟩
  · obtain ⟨R,hR⟩ := hcomp.exists_bound_of_continuousOn (continuousOn_id (α := E d))
    refine ⟨_, isCompact_closedBall (0 : E d) (C * (1+R)), fun s hs x hx => ?_⟩
    by_contra h
    apply hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have e := hg t ht s hs (S s t x)
    rw [hS s hs t ht s hs,hi s hs] at e
    exact e.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (hR _ (subset_tsupport φ h))) C.coe_nonneg)
  · intro s hs x
    refine ⟨_, (hφ.differentiable (by simp) (S s t x)).hasFDerivAt.comp_hasFDerivWithinAt
      (s,x) (jointDeriv H hs ht x), ?_⟩
    simp [pull]

end A056.OTBackwardTests

