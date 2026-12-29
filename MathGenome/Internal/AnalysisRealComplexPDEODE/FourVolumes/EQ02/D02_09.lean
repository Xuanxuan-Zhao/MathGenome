import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.D02_09
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.LinearACGlobal
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.ParameterTube
open Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace FourVolumes.EQ02.D02_09
open ParameterTube
open private bound from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.LinearACGlobal
variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

open ContinuousLinearMap
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ P]
  {a b s : ℝ}

private def state : ((E × P) →L[ℝ] E) →L[ℝ] E →L[ℝ] E :=
  (compL ℝ E (E × P) E).flip (inl ℝ E P)

private def liftState : ((E × P) →L[ℝ] E) →L[ℝ] (P →L[ℝ] E) →L[ℝ] (P →L[ℝ] E) :=
  (compL ℝ P E E).comp state

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ P] in
private lemma state_le (D : (E × P) →L[ℝ] E) : ‖state D‖ ≤ ‖D‖ := by
  refine opNorm_le_bound _ (norm_nonneg _) fun y => ?_
  change ‖D (y,0)‖ ≤ _
  simpa [Prod.norm_def] using D.le_opNorm (y,0)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ P] in
private lemma lift_le (D : (E × P) →L[ℝ] E) : ‖liftState D‖ ≤ ‖D‖ := by
  refine opNorm_le_bound _ (norm_nonneg _) fun z =>
    (opNorm_comp_le (state D) z).trans (mul_le_mul_of_nonneg_right (state_le D) (norm_nonneg _))

private lemma estimate {A : ℝ → E →L[ℝ] E} {g y : ℝ → E} {m : ℝ → ℝ}
    (hs : s ∈ Icc a b) (iA : IntegrableOn A (Icc a b)) (im : IntegrableOn m (Icc a b))
    (hm : ∀ᵐ t ∂volume.restrict (Icc a b), ‖A t‖ ≤ m t)
    (ig : IntegrableOn g (Icc a b)) (hy : AbsolutelyContinuousOnInterval y a b)
    (h0 : y s = 0)
    (hd : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt y (A t (y t) + g t) t)
    (t : Icc a b) :
    ‖y t‖ ≤ (∫ r in Icc a b, ‖g r‖) * Real.exp (∫ r in Icc a b, m r) := by
  have ac : LocallyACOn (Icc a b) y := fun _ _ h =>
    hy.mono (by rwa [uIcc_of_le (hs.1.trans hs.2)])
  have h := bound iA ig (ordConnected_Icc.uIcc_subset hs t.property) ac
    ordConnected_Icc hs t.property hd
  rw [h0, norm_zero, zero_add] at h
  exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (integral_mono_ae iA.norm im hm)) (integral_nonneg fun _ => norm_nonneg _))

private def varEq (A : ℝ → (E × P) →L[ℝ] E) (Z : ℝ → P →L[ℝ] E)
    (a b s : ℝ) : Prop :=
  Z s = 0 ∧ AbsolutelyContinuousOnInterval Z a b ∧
    ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt Z
      ((A t).comp ((Z t).prod (ContinuousLinearMap.id ℝ P))) t

private lemma solve {A : ℝ → (E × P) →L[ℝ] E}
    (hs : s ∈ Icc a b) (ia : IntegrableOn A (Icc a b)) :
    ∃ Z, varEq A Z a b s := by
  rcases (hs.1.trans hs.2).eq_or_lt with e|lt
  · subst b
    exact ⟨fun _ => 0, rfl, .refl _ _, by simp⟩
  let B := (compL ℝ P (E × P) E).flip (inr ℝ E P)
  obtain ⟨Z,hz,_⟩ := LinearACGlobal.operatorIVP
    ⟨ordConnected_Icc, ⟨a,left_mem_Icc.mpr lt.le,b,right_mem_Icc.mpr lt.le,lt.ne⟩⟩
    (liftState.integrableOn_comp ia).locallyIntegrableOn
    (B.integrableOn_comp ia).locallyIntegrableOn s hs 0
  refine ⟨Z,hz.2.2,hz.1.2.2.1 a b (by rw [uIcc_of_le lt.le]),?_⟩
  filter_upwards [hz.1.2.2.2] with t ht
  convert ht using 1
  ext h
  change A t (Z t h,h) = A t (Z t h,0) + A t (0,h)
  rw [← map_add]
  simp

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma cont {Z : ℝ → E} (hs : s ∈ Icc a b)
    (hz : AbsolutelyContinuousOnInterval Z a b) : ContinuousOn Z (Icc a b) := by
  simpa only [uIcc_of_le (hs.1.trans hs.2)] using hz.continuousOn

private def bundle (Z : ℝ → P →L[ℝ] E) (hc : ContinuousOn Z (Icc a b)) :
    P →L[ℝ] C(↥(Icc a b), E) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun h => ⟨fun t => Z t h,
        (ContinuousLinearMap.apply ℝ E h).continuous.comp
          (continuousOn_iff_continuous_domRestrict.mp hc)⟩
      map_add' := by intros; ext; simp; rfl
      map_smul' := by intros; ext; simp; rfl }

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ P] in
private lemma graphCont {Z : ℝ → P →L[ℝ] E} (hz : ContinuousOn Z (Icc a b)) :
    ContinuousOn (fun t => (Z t).prod (ContinuousLinearMap.id ℝ P)) (Icc a b) := by
  have h := ((compL ℝ P E (E × P) (inl ℝ E P)).continuous.comp_continuousOn hz).add
    (continuousOn_const (c := inr ℝ E P))
  refine h.congr fun t _ => ?_
  ext v <;> simp

variable {m : ℝ → ℝ}
private def solves (F : ℝ → E → P → E) (X : P → ℝ → E) (q : P) (a b : ℝ) :=
  AbsolutelyContinuousOnInterval (X q) a b ∧
  ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt (X q) (F t (X q t) q) t

omit [FiniteDimensional ℝ P] in
private lemma remainder {F : ℝ → E → P → E} {X : P → ℝ → E} {q h : P} {Z : ℝ → P →L[ℝ] E}
    (hs : s ∈ Icc a b)
    (ia : IntegrableOn (coeff F X q) (Icc a b)) (im : IntegrableOn m (Icc a b))
    (hm : ∀ᵐ t ∂volume.restrict (Icc a b), ‖coeff F X q t‖ ≤ m t)
    (hz : varEq (coeff F X q) Z a b s)
    (hx : solves F X q a b) (hy : solves F X (q+h) a b) (he : X (q+h) s = X q s)
    (ig : IntegrableOn (error F X q h) (Icc a b)) (t : Icc a b) :
    ‖X (q+h) t - X q t - Z t h‖ ≤
      (∫ r in Icc a b, ‖error F X q h r‖) * Real.exp (∫ r in Icc a b, m r) := by
  let ev := ContinuousLinearMap.apply ℝ E h
  let y := fun r => X (q+h) r - X q r - Z r h
  have ac : AbsolutelyContinuousOnInterval y a b :=
    (hy.1.sub hx.1).sub (ev.lipschitzWith.comp_absolutelyContinuousOnInterval hz.2.1)
  have h0 : y s = 0 := by simp [y, he, hz.1]
  have hd : ∀ᵐ r ∂volume.restrict (Icc a b), HasDerivAt y (state (coeff F X q r) (y r) + error F X q h r) r := by
    filter_upwards [hy.2,hx.2,hz.2.2] with r dy dx dz
    have de := ev.hasFDerivAt.comp_hasDerivAt r dz
    refine ((dy.sub dx).sub de).congr_deriv (Eq.symm ?_)
    let D := coeff F X q r
    change D (X (q+h) r - X q r - Z r h,0) +
      (F r (X (q+h) r) (q+h) - F r (X q r) q - D ((X (q+h) r,q+h) - (X q r,q))) =
      F r (X (q+h) r) (q+h) - F r (X q r) q - D (Z r h,h)
    have e : ((X (q+h) r,q+h) - (X q r,q)) =
        (X (q+h) r - X q r - Z r h,(0:P)) + (Z r h,h) := by ext <;> simp
    rw [e, map_add]
    abel
  have iA := (state (E := E) (P := P)).integrableOn_comp ia
  have hh := estimate (E := E) (y := y) (m := m) (A := fun r => state (coeff F X q r))
    (g := error F X q h) hs iA im
    (hm.mono fun r hr => (state_le (coeff F X q r)).trans hr) ig ac h0 hd t
  exact hh

private lemma composeIntegrable {H G : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {u : ℝ → H} {J : Set ℝ}
    (L : H →L[ℝ] G) (hu : IntegrableOn u J) : IntegrableOn (fun t => L (u t)) J :=
  L.integrableOn_comp hu

private lemma compare {A B : ℝ → (E × P) →L[ℝ] E} {Z V : ℝ → P →L[ℝ] E}
    {m : ℝ → ℝ} (hs : s ∈ Icc a b)
    (ia : IntegrableOn A (Icc a b)) (ib : IntegrableOn B (Icc a b))
    (im : IntegrableOn m (Icc a b))
    (hm : ∀ᵐ t ∂volume.restrict (Icc a b), ‖B t‖ ≤ m t)
    (hz : varEq A Z a b s) (hv : varEq B V a b s)
    {M : ℝ} (hM : ∀ t ∈ Icc a b, ‖(Z t).prod (ContinuousLinearMap.id ℝ P)‖ ≤ M)
    (t : Icc a b) :
    ‖V t - Z t‖ ≤ ((∫ r in Icc a b, ‖B r - A r‖) * M) * Real.exp (∫ r in Icc a b, m r) := by
  let R := fun r => (Z r).prod (ContinuousLinearMap.id ℝ P)
  let g := fun r => (B r - A r).comp (R r)
  have cr : ContinuousOn R (Icc a b) := by
    exact graphCont (cont hs hz.2.1)
  have mg : AEStronglyMeasurable g (volume.restrict (Icc a b)) := by
    have c : Continuous (fun z : ((E × P) →L[ℝ] E) × (P →L[ℝ] (E × P)) =>
        z.1.comp z.2) := by fun_prop
    exact c.comp_aestronglyMeasurable ((ib.sub ia).aestronglyMeasurable.prodMk
      (cr.aestronglyMeasurable measurableSet_Icc))
  have bg : ∀ᵐ r ∂volume.restrict (Icc a b), ‖g r‖ ≤ ‖B r - A r‖ * M := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    exact (opNorm_comp_le (B r - A r) (R r)).trans (mul_le_mul_of_nonneg_left (hM r hr) (norm_nonneg _))
  have i := (ib.sub ia).norm.mul_const M
  have ig : IntegrableOn g (Icc a b) := i.mono' mg bg
  have h0 : (V - Z) s = 0 := by simp [hv.1,hz.1]
  have hd : ∀ᵐ r ∂volume.restrict (Icc a b),
      HasDerivAt (V - Z) (liftState (B r) ((V - Z) r) + g r) r := by
    filter_upwards [hv.2.2,hz.2.2] with r h1 h2
    refine (h1.sub h2).congr_deriv (Eq.symm ?_)
    ext h
    change B r (V r h - Z r h,0) + (B r (Z r h,h) - A r (Z r h,h)) =
      B r (V r h,h) - A r (Z r h,h)
    rw [← add_sub_assoc, ← map_add]
    simp
  have iA := composeIntegrable (H := (E × P) →L[ℝ] E)
    (G := (P →L[ℝ] E) →L[ℝ] (P →L[ℝ] E)) liftState ib
  have hh := estimate (m := m) (g := g) (E := P →L[ℝ] E) (A := fun r => liftState (B r))
    (y := V - Z) hs iA im
    (hm.mono fun r h => (lift_le (B r)).trans h) ig (hv.2.1.sub hz.2.1) h0 hd t
  have upper : (∫ r in Icc a b, ‖g r‖) ≤ (∫ r in Icc a b, ‖B r - A r‖) * M := by
    rw [← integral_mul_const]
    exact integral_mono_ae ig.norm i bg
  exact le_trans hh (mul_le_mul_of_nonneg_right upper (Real.exp_pos (∫ r in Icc a b, m r)).le)


theorem differentiation_conditional (tube : tubeType.{0,0}) : statement := by
  classical
  intro E _ _ _ P _ _ _ U F I x p a b s hc hx sub hs
  obtain ⟨r,m,W,X,C,ctrl,ho,hp,_,eq,hq,_⟩ := (tube hc hx sub hs).2
  have im := ctrl.2.1
  have data : ∀ q ∈ W, solves F X q a b ∧ X q s = x s := by
    intro q h
    obtain ⟨K,hK,hxq⟩ := (hq q h).1
    exact ⟨⟨hxq.1.2.2.1 a b (by rwa [uIcc_of_le (hs.1.trans hs.2)]),
      ae_restrict_of_ae_restrict_of_subset hK hxq.1.2.2.2⟩,hxq.2.2⟩
  have ia := fun q h => (hq q h).2.2.1
  have hm : ∀ q ∈ W, ∀ᵐ t ∂volume.restrict (Icc a b), ‖coeff F X q t‖ ≤ m t := by
    intro q h
    filter_upwards [ctrl.2.2.2.2,ae_restrict_mem measurableSet_Icc] with t ht hj
    exact (ht _ (Metric.ball_subset_closedBall ((hq q h).2.1 t hj))).2.2
  have ys : ∀ q ∈ W, ∃ Y : C(↥(Icc a b), E), ∀ t : Icc a b, Y t = X q t := by
    intro q h
    exact ⟨⟨_,continuousOn_iff_continuous_domRestrict.mp (cont hs (data q h).1.1)⟩,fun _ => rfl⟩
  choose! Y hY using ys
  choose! Z hZ using (fun q h => solve hs (ia q h))
  have ds : ∀ q ∈ W, ∃ D : P →L[ℝ] C(↥(Icc a b), E), ∀ h t, D h t = Z q t h :=
    fun q h => ⟨bundle (Z q) (cont hs (hZ q h).2.1),fun _ _ => rfl⟩
  choose! D hD using ds
  let K := Real.exp (∫ t in Icc a b, m t)
  have der : ∀ q ∈ W, HasFDerivAt Y (D q) q := by
    intro q hq'
    rw [hasFDerivAt_iff_tendsto, ← map_add_left_nhds_zero q, tendsto_map'_iff]
    have ht := ((hq q hq').2.2.2.2.2).mul_const K
    rw [zero_mul] at ht
    refine squeeze_zero' (Eventually.of_forall fun h => by dsimp; positivity) ?_ ht
    have ev : ∀ᶠ h in 𝓝 (0 : P), q + h ∈ W :=
      (continuous_const.add continuous_id).continuousAt.eventually
        (ho.eventually_mem (by simp [hq']))
    filter_upwards [ev,(hq q hq').2.2.2.2.1] with h hw ig
    simp only [Function.comp_apply, add_sub_cancel_left, div_eq_inv_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (ContinuousMap.norm_le _ (mul_nonneg (integral_nonneg fun _ => norm_nonneg _)
      (Real.exp_pos _).le)).mpr fun t => ?_
    simp only [ContinuousMap.sub_apply,hY _ hw,hY _ hq',hD _ hq']
    exact remainder hs (ia q hq') im (hm q hq') (hZ q hq') (data q hq').1
      (data _ hw).1 ((data _ hw).2.trans (data _ hq').2.symm) ig t
  have cd : ContinuousOn D W := by
    intro q h
    apply ContinuousAt.continuousWithinAt
    refine (tendsto_iff_norm_sub_tendsto_zero (f := D) (a := 𝓝 q) (b := D q)).mpr ?_
    obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (graphCont (cont hs (hZ q h).2.1))
    have ht := (((hq q h).2.2.2.1).mul_const M).mul_const K
    rw [zero_mul,zero_mul] at ht
    refine squeeze_zero' (Eventually.of_forall fun w => norm_nonneg (D w - D q)) ?_ ht
    filter_upwards [ho.mem_nhds h] with w hw
    have le := compare (ia := ia q h) (ib := ia w hw) hs im (hm w hw)
      (hZ q h) (hZ w hw) hM
    have hn := (norm_nonneg (Z w s - Z q s)).trans (le ⟨s,hs⟩)
    refine opNorm_le_bound _ hn fun v =>
      (ContinuousMap.norm_le _ (mul_nonneg hn (norm_nonneg v))).mpr fun t => ?_
    simp only [sub_apply,ContinuousMap.sub_apply,hD _ hw,hD _ h]
    exact ((Z w t - Z q t).le_opNorm v).trans (mul_le_mul_of_nonneg_right (le t) (norm_nonneg _))
  refine ⟨W,X,Y,ho,hp,eq,?_,fun q h =>
    ⟨(hq q h).1,hY q h,Z q,D q,der q h,hD q h,hZ q h⟩⟩
  apply (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) ho).mpr
  exact ⟨fun q h => (der q h).differentiableAt.differentiableWithinAt,
    by simp, contDiffOn_zero.mpr (cd.congr fun q h => (der q h).fderiv)⟩

end FourVolumes.EQ02.D02_09

theorem _root_.«FourVolumes».«EQ02».«D02_09».«differentiation» : _root_.«FourVolumes».«EQ02».«D02_09».«statement» :=
  @_root_.«FourVolumes».«EQ02».«D02_09».«differentiation_conditional» (@_root_.«FourVolumes».«EQ02».«ParameterTube».«tube».{0, 0})
