import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.LinearACGlobal
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.Linear
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.D02_06
open Set MeasureTheory Filter
open scoped Topology Matrix
noncomputable section
namespace FourVolumes.EQ02.LinearACGlobal
open D13Unified.Ch07.LinearSystemExistence

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I J K : Set ℝ} {A : ℝ → E →L[ℝ] E} {b x : ℝ → E}

private theorem bound {s t : ℝ} (hA : IntegrableOn A K) (hb : IntegrableOn b K)
    (sub : uIcc s t ⊆ K) (hac : LocallyACOn J x) (hJ : OrdConnected J)
    (hs : s ∈ J) (ht : t ∈ J)
    (hd : ∀ᵐ r ∂volume.restrict J, HasDerivAt x (A r (x r) + b r) r) :
    ‖x t‖ ≤ (‖x s‖ + ∫ r in K, ‖b r‖) * Real.exp (∫ r in K, ‖A r‖) := by
  have px := (ACVector.primitive_local (ACPrimitive.primitive_of_local_ac hJ hac hd)
    (hJ.uIcc_subset hs ht)).1
  have pz : PrimitiveOn (uIcc s t) (fun _ => (0 : E)) (fun _ => 0) := by
    intro a _ d _
    exact ⟨intervalIntegrable_const, by simp⟩
  have na : 0 ≤ᵐ[volume.restrict K] (fun r => ‖A r‖) :=
    Eventually.of_forall fun _ => norm_nonneg _
  have H := D02_05.paired px pz ((hA.mono_set sub).norm)
    (Eventually.of_forall fun _ => norm_nonneg _) ((hb.mono_set sub).norm)
    (Eventually.of_forall fun r => by
      simp only [sub_zero]
      exact (norm_add_le _ _).trans (add_le_add (A r |>.le_opNorm _) le_rfl))
  unfold D02_05.Spec.estimate at H
  simp only [sub_zero] at H
  let C := Real.exp (∫ r in K, ‖A r‖)
  have mono {L : Set ℝ} (hl : L ⊆ K) : Real.exp (∫ r in L, ‖A r‖) ≤ C :=
    Real.exp_le_exp.mpr (setIntegral_mono_set hA.norm na (Eventually.of_forall hl))
  refine H.trans ?_
  rw [add_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left (mono sub) (norm_nonneg _)) ?_
  rw [mul_comm _ (Real.exp _), ← integral_const_mul]
  let g := fun r => Real.exp (∫ z in uIcc r t, ‖A z‖) * ‖b r‖
  have ig : IntegrableOn (fun r => C * ‖b r‖) K := hb.norm.const_mul C
  have ng : 0 ≤ᵐ[volume.restrict K] (fun r => C * ‖b r‖) :=
    Eventually.of_forall fun _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  by_cases h : IntegrableOn g (uIcc s t)
  · refine (setIntegral_mono_on h (ig.mono_set sub) measurableSet_uIcc ?_).trans
      (setIntegral_mono_set ig ng (Eventually.of_forall sub))
    intro r hr
    exact mul_le_mul_of_nonneg_right
      (mono ((ordConnected_uIcc.uIcc_subset hr right_mem_uIcc).trans sub)) (norm_nonneg _)
  · exact (integral_undef h).le.trans (integral_nonneg_of_ae ng)

variable {𝕂 : Type} [RCLike 𝕂] {n : ℕ}

private def op (e : (Fin n → 𝕂) ≃L[ℝ] E) :
    (Fin n → Fin n → 𝕂) →L[ℝ] (E →L[ℝ] E) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => matrixOperatorIn e (Matrix.of M)
      map_add' := by
        intro M N
        ext u
        change e ((Matrix.of M + Matrix.of N) *ᵥ e.symm u) = _ + _
        rw [Matrix.add_mulVec, map_add]
        rfl
      map_smul' := by
        intro c M
        ext u
        change e ((c • Matrix.of M) *ᵥ e.symm u) = c • e (Matrix.of M *ᵥ e.symm u)
        rw [Matrix.smul_mulVec, map_smul] }

theorem segmentBound : Spec.segmentBound := by
  intro 𝕂 _ n I A b x ha hb hx E _ _ e s hs t ht
  let := e.toLinearEquiv.finiteDimensional
  have sub := hx.1.1.uIcc_subset hs ht
  have ia := (op e).integrableOn_comp ((ha.mono_set sub).integrableOn_isCompact isCompact_uIcc)
  have ib := e.toContinuousLinearMap.integrableOn_comp
    ((hb.mono_set sub).integrableOn_isCompact isCompact_uIcc)
  refine bound (x := e ∘ x) ia ib Subset.rfl (fun a d h =>
    e.toContinuousLinearMap.lipschitzWith.comp_absolutelyContinuousOnInterval (hx.2.2.1 a d h)) hx.1.1 hs ht ?_
  filter_upwards [hx.2.2.2] with r hr
  change HasDerivAt (e ∘ x) (e (A r *ᵥ e.symm (e (x r))) + e (b r)) r
  rw [e.symm_apply_apply, ← map_add]
  exact e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r hr

private theorem localField {T : Set ℝ} (ho : IsOpen T)
    (hA : ∀ t ∈ T, IntegrableAtFilter A (𝓝 t) volume)
    (hb : ∀ t ∈ T, IntegrableAtFilter b (𝓝 t) volume) :
    LocalCaratheodoryLipschitz (T ×ˢ univ) (fun t y => A t y + b t) := by
  refine ⟨ho.prod isOpen_univ, ?_⟩
  intro z hz
  obtain ⟨S, hs, ia⟩ := hA z.1 hz.1
  obtain ⟨V, hv, ib⟩ := hb z.1 hz.1
  obtain ⟨a,d,_,hn,sub⟩ := exists_Icc_mem_subset_of_mem_nhds
    (inter_mem (ho.mem_nhds hz.1) (inter_mem hs hv))
  have iA := ia.mono_set (show Icc a d ⊆ S from fun _ h => (sub h).2.1)
  have iB := ib.mono_set (show Icc a d ⊆ V from fun _ h => (sub h).2.2)
  let R := 1 + ‖z.2‖
  refine ⟨a,d,1,one_pos,subset_univ _,by simpa using hn,
    fun p hp => ⟨(sub hp.1).1, trivial⟩, ⟨?_,?_,?_⟩,?_⟩
  · intro y _
    letI := borel E
    haveI : BorelSpace E := ⟨rfl⟩
    exact (((ContinuousLinearMap.apply ℝ E y).integrable_comp iA).add iB).aemeasurable
  · exact Eventually.of_forall fun t => ((A t).continuous.add continuous_const).continuousOn
  · refine ⟨fun t => ‖A t‖ * R + ‖b t‖, (iA.norm.mul_const R).add iB.norm,
      Eventually.of_forall (fun t => by dsimp [R]; positivity), ?_⟩
    refine Eventually.of_forall fun t y hy => (norm_add_le _ _).trans
      (add_le_add ((A t).le_opNorm y |>.trans
        (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))) le_rfl)
    exact (norm_le_norm_sub_add y z.2).trans
      (add_le_add (by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hy) le_rfl)
  · refine ⟨fun t => ‖A t‖, iA.norm, Eventually.of_forall fun _ => norm_nonneg _,
      Eventually.of_forall fun t p _ => ?_⟩
    dsimp only
    rw [add_sub_add_right_eq_sub, ← map_sub]
    exact (A t).le_opNorm _

private theorem extended {F : Type} [NormedAddCommGroup F] {g : ℝ → F}
    (hi : OrdConnected I) (hg : LocallyIntegrableOn g I) :
    ∀ t ∈ I, IntegrableAtFilter (I.indicator g) (𝓝 t) volume := by
  intro t ht
  obtain ⟨S,hs,ig⟩ := hg t ht
  obtain ⟨V,hv,sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hs
  refine ⟨V,hv,(integrableOn_indicator_iff hi.measurableSet.nullMeasurableSet).mpr ?_⟩
  rw [inter_comm]
  exact ig.mono_set sub

private theorem covers {T : Set ℝ} (hi : OrdConnected I) (sub : I ⊆ T)
    (ia : LocallyIntegrableOn A I) (ib : LocallyIntegrableOn b I)
    (hf : LocalCaratheodory (T ×ˢ univ) (fun t y => A t y + b t))
    (hx : MaximalACSolution (T ×ˢ univ) (fun t y => A t y + b t) J x)
    (ho : IsOpen J) {s : ℝ} (hs : s ∈ I) (hsj : s ∈ J) : I ⊆ J := by
  have closed : ∀ r ∈ I, r ∈ closure J → r ∈ J := by
    intro r hr hc
    by_contra hn
    have ne : s ≠ r := fun h => hn (h ▸ hsj)
    have endpoint : r ∈ upperBounds J ∨ r ∈ lowerBounds J := by
      rcases ne.lt_or_gt with h | h
      · exact Or.inl fun t ht => le_of_not_gt fun ht' =>
          hn (hx.1.1.1.out hsj ht ⟨h.le,ht'.le⟩)
      · exact Or.inr fun t ht => le_of_not_gt fun ht' =>
          hn (hx.1.1.1.out ht hsj ⟨ht'.le,h.le⟩)
    have ev : ∀ᶠ t in 𝓝[J] r, t ∈ uIcc s r := by
      rcases endpoint with h | h
      · have sr := (h hsj).lt_of_ne ne
        rw [uIcc_of_le sr.le]
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          (Ioi_mem_nhds sr)] with t ht hl using ⟨le_of_lt hl,h ht⟩
      · have rs := (h hsj).lt_of_ne ne.symm
        rw [uIcc_comm, uIcc_of_le rs.le]
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          (Iio_mem_nhds rs)] with t ht hl using ⟨h ht,le_of_lt hl⟩
    have ss := hi.uIcc_subset hs hr
    have iA := (ia.mono_set ss).integrableOn_isCompact isCompact_uIcc
    have iB := (ib.mono_set ss).integrableOn_isCompact isCompact_uIcc
    let R := (‖x s‖ + ∫ t in uIcc s r, ‖b t‖) * Real.exp (∫ t in uIcc s r, ‖A t‖)
    have he := ACMaximal.escape hf hx r endpoint
      (uIcc s r ×ˢ Metric.closedBall (0 : E) R)
      (isCompact_uIcc.prod (isCompact_closedBall _ _))
      (fun _ h => ⟨sub (ss h.1), trivial⟩)
    have := mem_closure_iff_nhdsWithin_neBot.mp hc
    obtain ⟨t,⟨ht,htj⟩,out⟩ := ((ev.and eventually_mem_nhdsWithin).and he).exists
    apply out
    refine ⟨ht, Metric.mem_closedBall.mpr ?_⟩
    rw [dist_zero_right]
    exact bound iA iB (ordConnected_uIcc.uIcc_subset left_mem_uIcc ht)
      hx.1.2.2.1 hx.1.1.1 hsj htj hx.1.2.2.2
  intro t ht
  by_contra hn
  have cover : I ⊆ J ∪ (closure J)ᶜ := by
    intro u hu
    exact or_iff_not_imp_left.mpr fun h hc => h (closed u hu hc)
  obtain ⟨r,_,h,h'⟩ := (isPreconnected_iff_ordConnected.mpr hi)
    J (closure J)ᶜ ho isClosed_closure.isOpen_compl cover ⟨s,hs,hsj⟩
    ⟨t,ht,fun hc => hn (closed t ht hc)⟩
  exact h' (subset_closure h)

theorem operatorIVP (hi : SolutionInterval I) (ha : LocallyIntegrableOn A I)
    (hb : LocallyIntegrableOn b I) (s : ℝ) (hs : s ∈ I) (ξ : E) :
    ∃ x, ACIVP univ (fun t y => A t y + b t) I x s ξ ∧
      ∀ y, ACIVP univ (fun t y => A t y + b t) I y s ξ → EqOn y x I := by
  let L := I.indicator A
  let c := I.indicator b
  let T := {t | IntegrableAtFilter L (𝓝 t) volume ∧ IntegrableAtFilter c (𝓝 t) volume}
  have sub : I ⊆ T := fun t ht => ⟨extended hi.1 ha t ht, extended hi.1 hb t ht⟩
  have ho : IsOpen T := by
    apply isOpen_iff_mem_nhds.mpr
    rintro t ⟨⟨S,hS,iS⟩,⟨V,hV,iV⟩⟩
    filter_upwards [eventually_eventually_nhds.mpr hS,
      eventually_eventually_nhds.mpr hV] with u hu hv
    exact ⟨⟨S,hu,iS⟩,⟨V,hv,iV⟩⟩
  have hf := localField (A := L) (b := c) ho (fun _ h => h.1) (fun _ h => h.2)
  have hc : LocalCaratheodory (T ×ˢ univ) (fun t y => L t y + c t) := by
    refine ⟨hf.1, ?_⟩
    intro z hz
    obtain ⟨a,d,r,hr,hu,hn,hz',h,_⟩ := hf.2 z hz
    exact ⟨a,d,r,hr,hu,hn,hz',h⟩
  obtain ⟨J,x,hx,⟨hsj,ex⟩,oj⟩ := ACMaximal.exists_through hc s ξ ⟨sub hs,trivial⟩
  have ia : LocallyIntegrableOn L I := fun t ht =>
    (sub ht).1.filter_mono nhdsWithin_le_nhds
  have ib : LocallyIntegrableOn c I := fun t ht =>
    (sub ht).2.filter_mono nhdsWithin_le_nhds
  have ij := covers hi.1 sub ia ib hc hx oj hs hsj
  refine ⟨x, ⟨⟨hi, fun _ _ => trivial, fun a d h => hx.1.2.2.1 a d (h.trans ij), ?_⟩,
    hs,ex⟩, ?_⟩
  · filter_upwards [ae_restrict_mem hi.1.measurableSet,
      ae_restrict_of_ae_restrict_of_subset ij hx.1.2.2.2] with t ht hd
    simpa only [L,c,indicator_of_mem ht] using hd
  · intro y hy
    have hy' : ACSolution (T ×ˢ univ) (fun t u => L t u + c t) I y := by
      refine ⟨hi,fun _ h => ⟨sub h,trivial⟩,hy.1.2.2.1,?_⟩
      filter_upwards [ae_restrict_mem hi.1.measurableSet,hy.1.2.2.2] with t ht hd
      simpa only [L,c,indicator_of_mem ht] using hd
    have eq := D02_05.uniqueness hf hy' hx.1 (s := s) ⟨hs,hsj⟩ (hy.2.2.trans ex.symm)
    exact fun _ h => eq ⟨h,ij h⟩

theorem globalIVP : Spec.globalIVP := by
  intro 𝕂 _ n I A b hi ha hb s hs ξ
  exact operatorIVP hi ((op (ContinuousLinearEquiv.refl ℝ (Fin n → 𝕂))).locallyIntegrableOn_comp ha)
    hb s hs ξ

end FourVolumes.EQ02.LinearACGlobal
