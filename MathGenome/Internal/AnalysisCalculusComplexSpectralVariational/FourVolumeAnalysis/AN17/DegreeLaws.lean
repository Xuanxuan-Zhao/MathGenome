import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.C04_03
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.DegreeLaws

noncomputable section
namespace FourVolumeAnalysis.AN17.Brouwer
open D04 Forms MeasureTheory Set
open scoped ContDiff Topology
open private coeff top_zero from MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.RegularCount

variable {n : ℕ} {F : E n → E n} {U : Set (E n)} {y : E n}

theorem degree_id (ho : IsOpen U) (hb : Bornology.IsBounded U) (hy : y ∈ U) :
    degree id U y = 1 := by
  have hf : admissible id U y := by
    refine ⟨ho,hb,continuous_id.continuousOn,?_⟩
    rw [image_id, ho.frontier_eq]
    exact fun h => h.2 hy
  by_cases hn : n = 0
  · exact degree_conventions.2.2 hn _ _ _ hf ⟨_,hy⟩
  obtain ⟨h,e⟩ := degree_signed_count hf (Nat.one_le_iff_ne_zero.mpr hn) ⟨_,hy⟩
    univ isOpen_univ (subset_univ _) contDiff_id.contDiffOn (by
      intro x _ _
      rw [fderiv_id]
      exact Function.bijective_id)
  have hs : h.toFinset = {y} := by
    ext x
    simp
    rintro rfl
    exact hy
  apply Int.cast_injective (α := ℝ)
  rw [e, hs]
  simp [fderiv_id, ContinuousLinearMap.det]

private lemma gap {K : Set (E n)} (hk : IsCompact K) (hy : y ∉ K) :
    ∃ d : ℝ, 0 < d ∧ ∀ z ∈ K, d ≤ dist y z := by
  obtain ⟨d,hd,hs⟩ := Metric.mem_nhds_iff.mp (hk.isClosed.isOpen_compl.mem_nhds hy)
  exact ⟨d,hd,fun z hz => le_of_not_gt fun h =>
    hs (Metric.mem_ball.mpr (by rwa [dist_comm])) hz⟩

private lemma small_choice {d : ℝ} {G : E n → E n} {w : field n n}
    (hf : admissible F U y) (hn : 1 ≤ n) (hu : U.Nonempty)
    (hd : ∀ x ∈ frontier U, d ≤ dist y (F x))
    (hg : approximation F U (d / 4) G) (hw : testForm y (d / 4) w) :
    choice F U y G w := by
  have hne : (F '' frontier U).Nonempty := by
    by_contra h
    have hp := boundaryDistance_pos hf hn hu
    simp [boundaryDistance, not_nonempty_iff_eq_empty.mp h] at hp
  have hl : d ≤ boundaryDistance F U y := by
    apply (Metric.le_infDist hne).mpr
    rintro _ ⟨x,hx,rfl⟩
    exact hd x hx
  have he := div_le_div_of_nonneg_right hl (by norm_num : (0:ℝ) ≤ 4)
  obtain ⟨hs,η,hη,hb⟩ := hg
  obtain ⟨ha,hi,r,hr,ht,hc⟩ := hw
  exact ⟨hf,hn,hu,⟨hs,η,hη.trans_le he,hb⟩,ha,hi,r,hr,ht,hc.trans (Metric.ball_subset_ball he)⟩

theorem degree_additive (hf : admissible F U y) {ι : Type} [Fintype ι] (V : ι → Set (E n))
    (ho : ∀ i, IsOpen (V i)) (hs : ∀ i, V i ⊆ U)
    (hp : Pairwise (fun i j => Disjoint (V i) (V j)))
    (hc : ∀ x ∈ closure U, F x = y → x ∈ ⋃ i, V i) :
    (∀ i, admissible F (V i) y) ∧ degree F U y = ∑ i, degree F (V i) y := by
  classical
  let K := closure U \ ⋃ i, V i
  have hk : IsCompact K := hf.2.1.isCompact_closure.diff (isOpen_iUnion ho)
  have hy : y ∉ F '' K := by
    rintro ⟨x,hx,e⟩
    exact hx.2 (hc x hx.1 e)
  have hb (i : ι) : frontier (V i) ⊆ K := by
    intro x hx
    refine ⟨closure_mono (hs i) (frontier_subset_closure hx),?_⟩
    intro h
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    by_cases he : i = j
    · subst j
      rw [(ho i).frontier_eq] at hx
      exact hx.2 hj
    obtain ⟨z,hz,hzi⟩ := mem_closure_iff.mp (frontier_subset_closure hx) (V j) (ho j) hj
    exact Set.disjoint_left.mp (hp he) hzi hz
  have ha (i : ι) : admissible F (V i) y :=
    ⟨ho i,hf.2.1.subset (hs i),hf.2.2.1.mono (closure_mono (hs i)),
      fun h => hy (image_mono (hb i) h)⟩
  refine ⟨ha,?_⟩
  by_cases hu : ¬ U.Nonempty
  · have hv (i : ι) : ¬ (V i).Nonempty := fun h => hu (h.mono (hs i))
    simp [degree,hu,hv]
  replace hu := not_not.mp hu
  by_cases hn : n = 0
  · subst n
    obtain ⟨x,hx⟩ := hu
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hc x (subset_closure hx) (Subsingleton.elim ..))
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i),
      degree_conventions.2.2 rfl _ _ _ hf ⟨_,hx⟩,degree_conventions.2.2 rfl _ _ _ (ha i) ⟨_,hi⟩]
    intro j _ hji
    have hj : V j = ∅ := eq_empty_iff_forall_notMem.mpr fun z hz =>
      Set.disjoint_left.mp (hp hji) hz (by rwa [Subsingleton.elim z x])
    rw [hj,degree_conventions.2.1]
  have hn' := Nat.one_le_iff_ne_zero.mpr hn
  obtain ⟨d,hd,hl⟩ := gap (hk.image_of_continuousOn (hf.2.2.1.mono sdiff_subset)) hy
  obtain ⟨G,w,c,g,a⟩ := exists_choice hf hn' hu (d/4) (by positivity)
  let f := top (pullback G w)
  have hi := integrable_pullback hf.2.1 g.smoothAt a.1
  have he (i : ι) : (degree F (V i) y : ℝ) = ∫ x in V i, f x := by
    rcases (V i).eq_empty_or_nonempty with h|h
    · simp [h,degree_conventions.2.1]
    refine (degree_integral (small_choice (ha i) hn' h
      (fun x hx => hl _ (mem_image_of_mem F (hb i hx))) ?_ a (G := G))).1
    obtain ⟨⟨W,hW,hU,hG⟩,η,hη,hb'⟩ := g
    exact ⟨⟨W,hW,(closure_mono (hs i)).trans hU,hG⟩,η,hη,fun x hx => hb' x (closure_mono (hs i) hx)⟩
  have eq : U.indicator f = fun x => ∑ i, (V i).indicator f x := by
    funext x
    by_cases h : x ∈ ⋃ i, V i
    · obtain ⟨i,hx⟩ := mem_iUnion.mp h
      rw [indicator_of_mem (hs i hx), Finset.sum_eq_single_of_mem i (Finset.mem_univ i),
        indicator_of_mem hx]
      exact fun j _ hji => indicator_of_notMem (fun hj => Set.disjoint_left.mp (hp hji) hj hx) _
    rw [Finset.sum_eq_zero (fun i _ => indicator_of_notMem
      (fun hx => h (mem_iUnion.mpr ⟨i,hx⟩)) f)]
    by_cases hx : x ∈ U
    · have hz : G x ∉ tsupport w := by
        intro h'
        have h₁ := Metric.mem_ball.mp (a.support_ball h')
        rw [dist_comm] at h₁
        have h₂ := Metric.mem_ball.mp (g.mem_ball (subset_closure hx))
        have h₃ := hl _ (mem_image_of_mem F (show x ∈ K from ⟨subset_closure hx,h⟩))
        linarith [dist_triangle y (G x) (F x)]
      rw [indicator_of_mem hx]
      unfold f
      rw [coeff,top_zero hz,zero_mul]
    exact indicator_of_notMem hx _
  apply Int.cast_injective (α := ℝ)
  rw [(degree_integral c).1,Int.cast_sum]
  change (∫ x in U, f x) = _
  rw [← integral_indicator hf.1.measurableSet,eq,integral_finsetSum Finset.univ
    (f := fun i => (V i).indicator f) (fun i _ =>
      (integrable_indicator_iff (ho i).measurableSet).mpr (hi.mono_set (hs i)))]
  exact Finset.sum_congr rfl fun i _ => (integral_indicator (ho i).measurableSet).trans (he i).symm

theorem degree_excision (hf : admissible F U y) {V : Set (E n)} (ho : IsOpen V) (hs : V ⊆ U)
    (hc : ∀ x ∈ closure U, F x = y → x ∈ V) :
    admissible F V y ∧ degree F U y = degree F V y := by
  obtain ⟨ha,he⟩ := degree_additive hf (fun _ : Unit => V) (fun _ => ho) (fun _ => hs)
    (fun i j h => (h (Subsingleton.elim ..)).elim)
    (fun x hx e => mem_iUnion.mpr ⟨(),hc x hx e⟩)
  exact ⟨ha (),by simpa using he⟩

theorem degree_exists (hf : admissible F U y) (h : degree F U y ≠ 0) :
    ∃ x ∈ U, F x = y := by
  by_contra hn
  have hc : ∀ x ∈ closure U, F x = y → x ∈ (∅ : Set (E n)) := by
    intro x hx he
    by_cases hu : x ∈ U
    · exact (hn ⟨x,hu,he⟩).elim
    exact (hf.2.2.2 ⟨x,by rw [hf.1.frontier_eq]; exact ⟨hx,hu⟩,he⟩).elim
  exact h ((degree_excision hf isOpen_empty (empty_subset _) hc).2.trans
    (degree_conventions.2.1 _ _))

private lemma translate_test {δ : ℝ} {w : field n n} (hw : testForm 0 δ w) (y : E n) :
    testForm y δ (fun z => w (z - y)) := by
  obtain ⟨ha,hi,r,hr,hs,hb⟩ := hw
  change ContDiff ℝ ∞ w at ha
  refine ⟨ha.comp (contDiff_id.sub contDiff_const),?_,r,hr,?_,?_⟩
  · unfold Forms.integral at *
    rw [setIntegral_univ] at hi ⊢
    exact (integral_sub_right_eq_self (top w) y (μ := volume)).trans hi
  · intro z hz
    have h : z - y ∈ tsupport w :=
      tsupport_comp_subset_preimage (f := fun x => x - y) w (by fun_prop) hz
    intro i
    simpa using hs h i
  · intro z hz
    have h : z - y ∈ centeredBox 0 r := fun i => by simpa using hz i
    simpa [Metric.mem_ball,dist_eq_norm] using hb h

private lemma slice_integral {d : ℝ} {G : E n → E n} {w : field n n}
    (hf : admissible F U y) (hn : 1 ≤ n) (hu : U.Nonempty)
    (hd : ∀ x ∈ frontier U, d ≤ dist y (F x))
    (hg : approximation (fun x => F x - y) U (d / 4) G) (hw : testForm 0 (d / 4) w) :
    (degree F U y : ℝ) = integral U (pullback G w) := by
  have ha : approximation F U (d / 4) (fun x => G x + y) := by
    obtain ⟨⟨V,ho,hs,hg'⟩,η,hη,hb⟩ := hg
    refine ⟨⟨V,ho,hs,hg'.add contDiffOn_const⟩,η,hη,fun x hx => ?_⟩
    rw [show G x + y - F x = G x - (F x - y) by abel]
    exact hb x hx
  obtain ⟨h₁,h₂⟩ := degree_integral (small_choice hf hn hu hd ha (translate_test hw y))
  refine (h₁.trans h₂).trans ?_
  apply setIntegral_congr_fun hf.1.measurableSet
  intro x _
  simp only [coeff,fderiv_add_const]
  simp [top]

theorem degree_homotopy (H : ℝ × E n → E n) (y : ℝ → E n)
    (ho : IsOpen U) (hb : Bornology.IsBounded U)
    (hH : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ closure U)) (hy : ContinuousOn y (Icc 0 1))
    (hav : ∀ t ∈ Icc (0 : ℝ) 1, y t ∉ (fun x => H (t,x)) '' frontier U)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    degree (fun x => H (s,x)) U (y s) = degree (fun x => H (t,x)) U (y t) := by
  rcases U.eq_empty_or_nonempty with h|hu
  · simp [h,degree_conventions.2.1]
  cases n with
  | zero => simp [degree,hu]
  | succ k =>
    let I := Icc (0 : ℝ) 1
    let R := fun z : ℝ × E (k+1) => H z - y z.1
    have hr : ContinuousOn R (I ×ˢ closure U) :=
      hH.sub (hy.comp continuous_fst.continuousOn fun _ h => h.1)
    have hk : IsCompact (I ×ˢ closure U) := isCompact_Icc.prod hb.isCompact_closure
    have hc : IsCompact (R '' (I ×ˢ frontier U)) :=
      ((isCompact_Icc.prod (hb.isCompact_closure.of_isClosed_subset isClosed_frontier
        frontier_subset_closure))).image_of_continuousOn
          (hr.mono (fun _ h => ⟨h.1,frontier_subset_closure h.2⟩))
    have hz : 0 ∉ R '' (I ×ˢ frontier U) := by
      rintro ⟨⟨u,x⟩,h,e⟩
      exact hav u h.1 ⟨x,h.2,sub_eq_zero.mp e⟩
    obtain ⟨d,hd,hl⟩ := gap hc hz
    have hd' : 0 < d / 4 := by positivity
    obtain ⟨G,V,hV,hsub,hg,η,hη,he⟩ := smoothApproximation hk R hr hd'
    obtain ⟨w,hw⟩ := exists_testForm (0 : E (k+1)) hd'
    have eq (u : ℝ) (hu' : u ∈ I) :
        (degree (fun x => H (u,x)) U (y u) : ℝ) =
          integral U (pullback (fun x => G (u,x)) w) := by
      let L := fun x : E (k+1) => (u,x)
      have hL : ContDiff ℝ ∞ L := by unfold L; fun_prop
      have ha : admissible (fun x => H (u,x)) U (y u) :=
        ⟨ho,hb,hH.comp hL.continuous.continuousOn (fun _ hx => ⟨hu',hx⟩),hav u hu'⟩
      refine slice_integral ha (by omega) hu ?_ ?_ hw
      · intro x hx
        have h := hl _ (mem_image_of_mem R (show (u,x) ∈ I ×ˢ frontier U from ⟨hu',hx⟩))
        simpa [R] using h
      · refine ⟨⟨L ⁻¹' V,hV.preimage hL.continuous,fun x hx => hsub ⟨hu',hx⟩,
          hg.comp hL.contDiffOn (fun _ h => h)⟩,η,hη,fun x hx => ?_⟩
        simpa only [dist_eq_norm,R] using he (u,x) ⟨hu',hx⟩
    have hmiss : ∀ u ∈ I, ∀ x ∈ frontier U, G (u,x) ∉ tsupport w := by
      intro u h x hx hmem
      have h₁ := Metric.mem_ball.mp (hw.support_ball hmem)
      rw [dist_comm] at h₁
      have h₂ := he (u,x) ⟨h,frontier_subset_closure hx⟩
      have h₃ := hl _ (mem_image_of_mem R (show (u,x) ∈ I ×ˢ frontier U from ⟨h,hx⟩))
      linarith [dist_triangle (0 : E (k+1)) (G (u,x)) (R (u,x))]
    apply Int.cast_injective (α := ℝ)
    rw [eq s hs,eq t ht]
    have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun _ => (0 : ℝ)) (C := 0)
      (homotopy_deriv_zero U G w ho hb
        (fun z hz => hg.contDiffAt (hV.mem_nhds (hsub hz))) hw.1 hmiss)
      (by simp) ht hs
    simpa only [zero_mul,norm_le_zero_iff,sub_eq_zero] using h

end FourVolumeAnalysis.AN17.Brouwer
