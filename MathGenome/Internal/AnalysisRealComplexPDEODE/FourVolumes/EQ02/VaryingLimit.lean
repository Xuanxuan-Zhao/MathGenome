import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.VaryingLimit
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.StartControl
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.D02_05
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.D02_02
import Batteries.Tactic.OpenPrivate

open Set Filter MeasureTheory Metric
open scoped Topology
namespace FourVolumes.EQ02.VaryingLimit
open StartControl ACPrimitive
open private tube_of_speed from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.StartControl
open private firstExit from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.ACEscape
universe u v

theorem common : commonType.{u} := by
  intro E _ g I x a b ho hx hi hab h
  let X := fun t => ((x t, x t), (0 : ℝ))
  let G := fun j t (p : (E × E) × ℝ) =>
    (((0,0) : E × E), ‖g j t p.1.1 - g j t p.1.2‖ / ‖p.1.1 - p.1.2‖)
  have speed : CommonSpeed (fun _ => univ) G (Icc a b) X := by
    intro t ht
    obtain ⟨c,d,r,hr,hn,l,il,hl⟩ := h t ht
    refine ⟨c,d,r,hr,hn,fun _ => subset_univ _,_,il.norm,?_⟩
    intro j
    unfold AEForAllStates
    filter_upwards [hl j] with q hq p hp
    have hp' := mem_closedBall.mp hp
    simp only [X, Prod.dist_eq, max_le_iff] at hp'
    have H := hq p.1.1 hp'.1.1 p.1.2 hp'.1.2
    simp only [G, Prod.norm_def, norm_zero, max_self, max_le_iff, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))]
    refine ⟨abs_nonneg _, ?_⟩
    rcases (norm_nonneg (p.1.1 - p.1.2)).eq_or_lt with hz|hz
    · rw [← hz, div_zero]; exact abs_nonneg _
    exact ((div_le_iff₀ hz).mpr H).trans (le_abs_self _)
  obtain ⟨c,d,r,hc,hd,_,hr,_,m,im,nm,hm⟩ := tube_of_speed ho
    ((hx.prodMk hx).prodMk continuousOn_const) hi hab speed
  have sub := Icc_subset_Icc hc.le hd.le
  refine ⟨m,fun _ => im.mono_set sub,⟨_,fun _ => le_rfl⟩,r,hr,?_⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset sub hm] with t ht j
  refine ⟨nm t,?_⟩
  intro y hy z hz
  by_cases e : y = z
  · simp [e]
  have H := ht j ((y,z),0) (mem_closedBall.mpr (by
    simp only [X, Prod.dist_eq, max_le_iff, dist_self]
    exact ⟨⟨hy,hz⟩,hr.le⟩))
  simp only [G, Prod.norm_def, max_le_iff, Real.norm_eq_abs] at H
  exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr e))).mp
    ((le_abs_self _).trans H.2)

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {V : Set (ℝ × E)} {f : ℝ → E → E} {I : Set ℝ} {x : ℝ → E} {a b s : ℝ}
  {U : ℕ → Set (ℝ × E)} {g : ℕ → ℝ → E → E}

private lemma graphInt (hx : ACSolution V f I x) (hi : Icc a b ⊆ I) :
    IntegrableOn (fun t => f t (x t)) (Icc a b) := by
  rcases le_or_gt a b with hab|hab
  · rw [← uIcc_of_le hab, ← intervalIntegrable_iff']
    exact (primitive_of_local_ac hx.1.1 hx.2.2.1 hx.2.2.2 a
      (hi (left_mem_Icc.mpr hab)) b (hi (right_mem_Icc.mpr hab))).1
  simp [Icc_eq_empty_of_lt hab]

private lemma subInt (hx : ACSolution V f I x) (hi : Icc a b ⊆ I)
    (hg : ∀ j, LocalCaratheodory (U j) (g j)) (hm : CommonSpeed U g (Icc a b) x) (j : ℕ) :
    IntegrableOn (fun t => g j t (x t)) (Icc a b) := by
  refine (D02_02.compactGraph isCompact_Icc (subset_univ _) (hg j).2 x
    ((continuous_of_local_ac hx.1.1 hx.2.2.1).mono hi) ?_).1
  intro t ht
  obtain ⟨_,_,_,hr,hn,hu,_⟩ := hm t ht
  exact hu j ⟨mem_of_mem_nhds hn,mem_closedBall_self hr.le⟩

theorem parameter : parameterType.{u,v} := by
  intro E _ _ _ P _ D p q F V I x a b U m hx hi hg hs hq hc im hm
  have H := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Icc a b)) (l := atTop)
    (F := fun j t => ‖F t (x t) (q j) - F t (x t) p‖) (f := fun _ => (0 : ℝ))
    (fun t => m t + m t)
    (Eventually.of_forall fun j => ((subInt hx hi hg hs j).aestronglyMeasurable.sub
      (graphInt hx hi).aestronglyMeasurable).norm)
    (Eventually.of_forall fun j => hm.mono fun t ht => by
      rw [norm_norm]; exact (norm_sub_le _ _).trans (add_le_add (ht.2 j) ht.1))
    (im.add im) (hc.mono fun t ht => by
      simpa using ((ht.tendsto.comp hq).sub (tendsto_const_nhds (x := F t (x t) p))).norm)
  simpa [Residual, FieldSlice] using H

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma coarse {y : ℝ → E} {l c : ℝ → ℝ} {t : ℝ}
    (sub : uIcc s t ⊆ I) (il : IntegrableOn l I) (ic : IntegrableOn c I)
    (nl : ∀ᵐ q ∂volume.restrict I, 0 ≤ l q) (nc : ∀ q, 0 ≤ c q)
    (h : D02_05.Spec.estimate y x l c s t) :
    dist (y t) (x t) ≤ Real.exp (∫ q in I, l q) * (dist (y s) (x s) + ∫ q in I, c q) := by
  let A := Real.exp (∫ q in I, l q)
  have H (r) (hr : r ∈ uIcc s t) : Real.exp (∫ q in uIcc r t, l q) ≤ A :=
    Real.exp_le_exp.mpr (setIntegral_mono_set il nl
      (Eventually.of_forall ((ordConnected_uIcc.uIcc_subset hr right_mem_uIcc).trans sub)))
  rw [dist_eq_norm, dist_eq_norm, mul_add, mul_comm _ ‖_‖]
  refine le_trans h (add_le_add (mul_le_mul_of_nonneg_left (H s left_mem_uIcc) (norm_nonneg _)) ?_)
  by_cases ii : IntegrableOn (fun r => Real.exp (∫ q in uIcc r t, l q) * c r) (uIcc s t)
  · rw [← integral_const_mul]
    refine (integral_mono_ae ii ((ic.mono_set sub).const_mul A) ?_).trans
      (setIntegral_mono_set (ic.const_mul A)
        (Eventually.of_forall fun r => mul_nonneg (Real.exp_pos _).le (nc r)) (Eventually.of_forall sub))
    filter_upwards [ae_restrict_mem measurableSet_uIcc] with r hr
    exact mul_le_mul_of_nonneg_right (H r hr) (nc r)
  rw [integral_undef ii]
  exact mul_nonneg (Real.exp_pos _).le (integral_nonneg nc)

private lemma persist {W : Set (ℝ × E)} {G : ℝ → E → E} {K : Set ℝ} {y : ℝ → E}
    {r : ℝ} (hg : LocalCaratheodory W G) (hy : MaximalACSolution W G K y)
    (hs : s ∈ K ∩ Icc a b) (hx : ContinuousOn x (Icc a b))
    (hu : ∀ t ∈ Icc a b, ∀ z ∈ closedBall (x t) r, (t,z) ∈ W)
    (stay : ∀ t ∈ K ∩ Icc a b, dist (y t) (x t) ≤ r) : Icc a b ⊆ K := by
  let := FiniteDimensional.proper ℝ E
  let S := K ∩ Icc a b
  let B := Icc a b ×ˢ closedBall (0 : E) r
  let φ := fun p : ℝ × E => (p.1,p.2 + x p.1)
  have hc : IsCompact (φ '' B) := (isCompact_Icc.prod (isCompact_closedBall _ _)).image_of_continuousOn
    (continuousOn_fst.prodMk (continuousOn_snd.add (hx.comp continuousOn_fst (fun _ hp => hp.1))))
  have hw : φ '' B ⊆ W := by
    rintro _ ⟨⟨t,z⟩,⟨ht,hz⟩,rfl⟩
    exact hu t ht _ (mem_closedBall.mpr (by simpa [dist_eq_norm] using mem_closedBall.mp hz))
  have noEnd (p : ℝ) (hp : p ∈ closure S) (bd : p ∈ upperBounds K ∨ p ∈ lowerBounds K) : False := by
    have := mem_closure_iff_nhdsWithin_neBot.mp hp
    have he := (ACMaximal.escape hg hy p bd _ hc hw).filter_mono
      (nhdsWithin_mono p (show S ⊆ K from inter_subset_left))
    obtain ⟨q,hq,hqS⟩ := (he.and (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
    exact hq ⟨(q,y q - x q),⟨hqS.2,mem_closedBall.mpr (by
      simpa [dist_eq_norm] using stay q hqS)⟩,by simp [φ]⟩
  have ne : S.Nonempty := ⟨s,hs⟩
  intro t ht
  by_contra bad
  rcases le_total s t with st|ts
  · have bd : t ∈ upperBounds K := fun q hq => le_of_not_gt fun l =>
      bad (hy.1.1.1.out hs.1 hq ⟨st,l.le⟩)
    have bs : BddAbove S := ⟨t,fun _ h => bd h.1⟩
    refine noEnd _ (csSup_mem_closure ne bs) (.inl ?_)
    intro q hq
    rcases le_total q s with h|h
    · exact h.trans (le_csSup bs hs)
    exact le_csSup bs ⟨hq,hs.2.1.trans h,(bd hq).trans ht.2⟩
  · have bd : t ∈ lowerBounds K := fun q hq => le_of_not_gt fun l =>
      bad (hy.1.1.1.out hq hs.1 ⟨l.le,ts⟩)
    have bs : BddBelow S := ⟨t,fun _ h => bd h.1⟩
    refine noEnd _ (csInf_mem_closure ne bs) (.inr ?_)
    intro q hq
    rcases le_total s q with h|h
    · exact (csInf_le bs hs).trans h
    exact csInf_le bs ⟨hq,ht.1.trans (bd hq),h.trans hs.2.2⟩

theorem varying : varyingType.{u} := by
  intro E _ _ _ V f I x a b s U g l ho hx hi hs hg hm hl hd τ ξ hτ hξ ε he
  have cx := continuous_of_local_ac hx.1.1 hx.2.2.1
  obtain ⟨⟨c,d,R,hc,hd',_,hR,hu,_⟩,arr⟩ := control ho cx hi hs hg hm
  obtain ⟨il,⟨C,hC⟩,r,hr,lip⟩ := hl
  let δ := min ε (min R r)
  have hδ : 0 < δ := lt_min he (lt_min hR hr)
  let η := δ / Real.exp C / 2
  have hη : 0 < η := half_pos (div_pos hδ (Real.exp_pos _))
  let D := fun j t => ‖g j t (x t) - f t (x t)‖
  filter_upwards [arr τ ξ hτ hξ η hη, hd.eventually (gt_mem_nhds hη)] with j hj hj'
  refine ⟨hj.1,?_⟩
  intro K y hy hbase
  obtain ⟨hsK,hys⟩ := hj.2 K y hy hbase
  let B := Real.exp (∫ q in Icc a b, l j q) * (dist (y s) (x s) + ∫ q in Icc a b, D j q)
  have small : B < δ := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hC j))
      (add_nonneg dist_nonneg (integral_nonneg fun q => norm_nonneg _))) ?_
    rw [mul_comm, ← lt_div_iff₀ (Real.exp_pos C)]
    change (∫ q in Icc a b, D j q) < η at hj'
    unfold η at hj' hys
    linarith
  have idj : IntegrableOn (D j) (Icc a b) :=
    ((subInt hx hi hg hm j).sub (graphInt hx hi)).norm
  have bound (t : ℝ) (ht : t ∈ K ∩ Icc a b)
      (before : ∀ q ∈ uIcc s t, q ≠ t → dist (y q) (x q) < δ) :
      dist (y t) (x t) ≤ B := by
    have sub := ordConnected_Icc.uIcc_subset hs ht.2
    have sk := hy.1.1.1.uIcc_subset hsK ht.1
    have nl := lip.mono fun _ h => (h j).1
    have py := primitive_of_local_ac hy.1.1.1 hy.1.2.2.1 hy.1.2.2.2
    have px := primitive_of_local_ac hx.1.1 hx.2.2.1 hx.2.2.2
    refine coarse sub (il j) idj nl (fun _ => norm_nonneg _) (D02_05.paired
      (ACVector.primitive_local py sk).1 (ACVector.primitive_local px (sub.trans hi)).1
      ((il j).mono_set sub) (ae_restrict_of_ae_restrict_of_subset sub nl) (idj.mono_set sub) ?_)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset sub lip, ae_restrict_mem measurableSet_uIcc,
      Measure.ae_ne _ t] with q hq hq' hne
    have near : y q ∈ closedBall (x q) r := mem_closedBall.mpr
      ((before q hq' hne).le.trans ((min_le_right _ _).trans (min_le_right _ _)))
    exact (norm_sub_le_norm_sub_add_norm_sub _ (g j q (x q)) _).trans
      (add_le_add ((hq j).2 _ near _ (mem_closedBall_self hr.le)) le_rfl)
  have stay (t : ℝ) (ht : t ∈ K ∩ Icc a b) : dist (y t) (x t) < δ := by
    by_contra! bad
    have sk := hy.1.1.1.uIcc_subset hsK ht.1
    have sub := ordConnected_Icc.uIcc_subset hs ht.2
    have cy := continuous_of_local_ac hy.1.1.1 hy.1.2.2.1
    obtain ⟨p,hp,far,before⟩ := firstExit (z := (0 : E)) (r := δ)
      ((cy.mono sk).sub (cx.mono (sub.trans hi))) (by simpa [dist_eq_norm] using bad)
    simp only [dist_zero_right, Pi.sub_apply, ← dist_eq_norm] at before far
    exact (bound p ⟨sk hp,sub hp⟩ before).trans_lt small |>.not_ge far
  have full := persist (hg j) hy ⟨hsK,hs⟩ (cx.mono hi)
    (fun t ht => hu j t (Icc_subset_Icc hc.le hd'.le ht))
    (fun t ht => (stay t ht).le.trans ((min_le_right _ _).trans (min_le_left _ _)))
  refine ⟨full,fun t ht => ⟨(stay t ⟨full ht,ht⟩).trans_le (min_le_left _ _),
    bound t ⟨full ht,ht⟩ ?_⟩⟩
  intro q hq _
  have h := ordConnected_Icc.uIcc_subset hs ht hq
  exact stay q ⟨full h,h⟩

theorem counterexample : exampleType := by
  let n := fun j : ℕ => (j : ℝ) + 1
  let g := fun j (_ : ℝ) (u : ℝ) => min 1 (n j * |u|)
  have hn (j) : 0 < n j := by unfold n; positivity
  have speed (j t y) : ‖g j t y‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ g j t y from
      le_min zero_le_one (mul_nonneg (hn j).le (abs_nonneg _)))]
    exact min_le_left _ _
  have hg (j) : LocalCaratheodory univ (g j) := by
    refine ⟨isOpen_univ,?_⟩
    intro z _
    refine ⟨z.1 - 1,z.1 + 1,1,one_pos,subset_univ _,?_,subset_univ _,?_,?_,
      fun _ => 1,integrableOn_const isCompact_Icc.measure_lt_top.ne,Eventually.of_forall (fun _ => zero_le_one),
      Eventually.of_forall fun t y _ => speed j t y⟩
    · rw [nhdsWithin_univ]
      exact Icc_mem_nhds (by linarith) (by linarith)
    · exact fun _ _ => aemeasurable_const
    · exact Eventually.of_forall fun _ =>
        (continuous_const.min (continuous_const.mul continuous_id.abs)).continuousOn
  refine ⟨?_,hg,?_,?_,?_,tendsto_one_div_add_atTop_nhds_zero_nat,?_⟩
  · refine ⟨⟨ordConnected_univ,⟨0,mem_univ _,1,mem_univ _,zero_ne_one⟩⟩,fun _ _ => mem_univ _,
      fun _ _ _ => (contDiffOn_const).absolutelyContinuousOnInterval,
      Eventually.of_forall fun t => hasDerivAt_const t (0 : ℝ)⟩
  · intro t _
    exact ⟨t - 1,t + 1,1,one_pos,Icc_mem_nhds (by linarith) (by linarith),
      fun _ => subset_univ _,fun _ => 1,integrableOn_const isCompact_Icc.measure_lt_top.ne,
      fun j => Eventually.of_forall fun q y _ => speed j q y⟩
  · intro j
    refine ⟨integrableOn_const isCompact_Icc.measure_lt_top.ne,?_⟩
    intro t y z
    change ‖g j t y - g j t z‖ ≤ n j * ‖y - z‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    refine (abs_min_sub_min_le_max 1 (n j * |y|) 1 (n j * |z|)).trans (max_le ?_ ?_)
    · simpa using mul_nonneg (hn j).le (abs_nonneg (y - z))
    rw [← mul_sub, abs_mul, abs_of_pos (hn j)]
    exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub _ _) (hn j).le
  · simp [Residual]
  intro j
  let y := fun t : ℝ => 1 / n j + t
  have hy : ACSolution univ (g j) (Icc 0 1) y := by
    refine ⟨⟨ordConnected_Icc,⟨0,left_mem_Icc.mpr zero_le_one,1,right_mem_Icc.mpr zero_le_one,
      zero_ne_one⟩⟩,fun _ _ => mem_univ _,
      fun _ _ _ => (contDiffOn_const.add contDiffOn_id).absolutelyContinuousOnInterval,?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have ge : 1 ≤ n j * |y t| := by
      calc
        1 = n j * (1 / n j) := by field_simp [(hn j).ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left
          ((le_add_of_nonneg_right ht.1).trans (le_abs_self _)) (hn j).le
    rw [show g j t (y t) = 1 from min_eq_left ge]
    exact (hasDerivAt_id' t).const_add _
  obtain ⟨K,w,hw,⟨sub,eq⟩,_⟩ := ACMaximal.exists_extension (hg j) hy
  have h0 := left_mem_Icc.mpr (show (0 : ℝ) ≤ 1 from zero_le_one)
  have h1 := right_mem_Icc.mpr (show (0 : ℝ) ≤ 1 from zero_le_one)
  refine ⟨K,w,hw,⟨sub h0,?_⟩,sub,fun t ht => eq ht,?_⟩
  · rw [eq h0]; exact add_zero _
  rw [eq h1,dist_zero_right,Real.norm_eq_abs]
  exact (le_add_of_nonneg_left (one_div_pos.mpr (hn j)).le).trans (le_abs_self _)

end FourVolumes.EQ02.VaryingLimit
