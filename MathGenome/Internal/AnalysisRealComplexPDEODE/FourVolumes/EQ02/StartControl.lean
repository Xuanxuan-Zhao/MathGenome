import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.StartControl
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.ACMaximal
import Batteries.Tactic.OpenPrivate

open Set Filter MeasureTheory Metric
open scoped Topology Interval
namespace FourVolumes.EQ02.StartControl
open private shortInterval from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.D02_04
open private firstExit from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.ACEscape
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {U : ℕ → Set (ℝ × E)} {g : ℕ → ℝ → E → E} {I : Set ℝ} {x : ℝ → E} {a b s : ℝ}

private lemma enlarge {S : Set ℝ} (hab : a ≤ b) (h : S ∈ 𝓝ˢ (Icc a b)) :
    ∃ c d, c < a ∧ b < d ∧ Icc c d ⊆ S := by
  obtain ⟨c, _, ha, hn, hl⟩ := exists_Icc_mem_subset_of_mem_nhds
    (mem_nhdsSet_iff_forall.mp h a (left_mem_Icc.mpr hab))
  obtain ⟨_, d, hb, hm, hr⟩ := exists_Icc_mem_subset_of_mem_nhds
    (mem_nhdsSet_iff_forall.mp h b (right_mem_Icc.mpr hab))
  refine ⟨c, d, (Icc_mem_nhds_iff.mp hn).1, (Icc_mem_nhds_iff.mp hm).2, ?_⟩
  intro t ht
  rcases le_total t a with l|l
  · exact hl ⟨ht.1, l.trans ha.2⟩
  rcases le_total t b with r|r
  · exact subset_of_mem_nhdsSet h ⟨l,r⟩
  exact hr ⟨hb.1.trans r, ht.2⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma tube_of_speed (ho : IsOpen I) (hx : ContinuousOn x I) (hi : Icc a b ⊆ I)
    (hab : a ≤ b) (h : CommonSpeed U g (Icc a b) x) : Tube U g I x a b := by
  classical
  let J := Icc a b
  choose l u r hr hn hu hm using fun t : J => h t t.property
  choose m hint hb using hm
  let A (t : J) := Icc (l t) (u t)
  let W (t : J) := I ∩ A t ∩ x ⁻¹' ball (x t) (r t / 2)
  have hw (t : J) : W t ∈ 𝓝 (t : ℝ) := by
    have ht := ho.mem_nhds (hi t.property)
    exact inter_mem (inter_mem ht (hn t))
      ((hx.continuousAt ht).preimage_mem_nhds (ball_mem_nhds _ (half_pos (hr t))))
  obtain ⟨F, hF⟩ := (isCompact_Icc (a := a) (b := b)).elim_nhds_subcover_nhdsSet'
    (fun t ht => W ⟨t,ht⟩) (fun t ht => hw ⟨t,ht⟩)
  obtain ⟨c,d,hc,hd,hcov⟩ := enlarge hab hF
  obtain ⟨i,hiF,_⟩ := mem_iUnion₂.mp (subset_of_mem_nhdsSet hF (left_mem_Icc.mpr hab))
  obtain ⟨k,hk,hmin⟩ := F.exists_min_image r ⟨i,hiF⟩
  have pick (t : ℝ) (ht : t ∈ Icc c d) : ∃ z ∈ F, t ∈ W z := by
    obtain ⟨z,hz,hz'⟩ := mem_iUnion₂.mp (hcov ht)
    exact ⟨z,hz,hz'⟩
  have small (t : ℝ) (z : J) (hz : z ∈ F) (ht : t ∈ W z) :
      closedBall (x t) (r k / 2) ⊆ closedBall (x z) (r z) := by
    intro y hy
    have h1 := mem_closedBall.mp hy
    have h2 : dist (x t) (x z) < r z / 2 := mem_ball.mp ht.2
    exact mem_closedBall.mpr (by linarith [dist_triangle y (x t) (x z), hmin z hz])
  refine ⟨c,d,r k / 2,hc,hd,?_,half_pos (hr k),?_,?_⟩
  · intro t ht
    obtain ⟨z,_,hz⟩ := pick t ht
    exact hz.1.1
  · intro j t ht y hy
    obtain ⟨z,hz,hwz⟩ := pick t ht
    exact hu z j ⟨hwz.1.2, small t z hz hwz hy⟩
  let G (z : J) := (A z).indicator (m z)
  have hg (z : J) : Integrable (G z) volume :=
    (integrable_indicator_iff measurableSet_Icc).2 (hint z)
  refine ⟨fun t => ∑ z ∈ F, ‖G z t‖,
    (integrable_finsetSum F (f := fun z t => ‖G z t‖) (fun z _ => (hg z).norm)).integrableOn,
    fun t => Finset.sum_nonneg fun _ _ => norm_nonneg _, ?_⟩
  have hall : ∀ᵐ t ∂volume, ∀ j, ∀ z ∈ F, t ∈ A z →
      ∀ y ∈ closedBall (x z) (r z), ‖g j t y‖ ≤ m z t :=
    ae_all_iff.mpr fun j => (ae_ball_iff F.countable_toSet).mpr fun z _ =>
      (ae_restrict_iff' measurableSet_Icc).mp (hb z j)
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hall] with t ht ht' j y hy
  obtain ⟨z,hz,hwz⟩ := pick t ht
  refine (ht' j z hz hwz.1.2 y (small t z hz hwz hy)).trans ?_
  apply le_trans _ (Finset.single_le_sum (f := fun i => ‖G i t‖) (fun _ _ => norm_nonneg _) hz)
  rw [show G z t = m z t from indicator_of_mem hwz.1.2 _]
  exact le_abs_self _

private lemma reach {V : Set (ℝ × E)} {f : ℝ → E → E} {K : Set ℝ} {y : ℝ → E}
    {τ c d r : ℝ} {z : E} (hf : LocalCaratheodory V f) (hy : MaximalACSolution V f K y)
    (hτ : τ ∈ K) (ht : τ ∈ Ioo c d) (hs : s ∈ Ioo c d)
    (sub : Icc c d ×ˢ closedBall z r ⊆ V)
    (stay : ∀ q ∈ K, q ∈ Icc c d → dist (y q) z < r) : s ∈ K := by
  let := FiniteDimensional.proper ℝ E
  have noEnd (p : ℝ) (hp : p ∈ closure K) (hp' : p ∈ Ioo c d)
      (hb : p ∈ upperBounds K ∨ p ∈ lowerBounds K) : False := by
    have := mem_closure_iff_nhdsWithin_neBot.mp hp
    have he := ACMaximal.escape hf hy p hb _ (isCompact_Icc.prod (isCompact_closedBall z r)) sub
    have hn : Icc c d ∈ 𝓝[K] p := mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hp'.1 hp'.2)
    obtain ⟨q,hq,hqK,hq'⟩ := (he.and ((eventually_mem_set.mpr self_mem_nhdsWithin).and (eventually_mem_set.mpr hn))).exists
    exact hq ⟨hq', (stay q hqK hq').le⟩
  by_contra bad
  rcases le_total τ s with h|h
  · have hb : s ∈ upperBounds K := by
      intro t ht'
      exact le_of_not_gt fun l => bad (hy.1.1.1.out hτ ht' ⟨h,l.le⟩)
    have bd : BddAbove K := ⟨s,hb⟩
    exact noEnd _ (csSup_mem_closure ⟨τ,hτ⟩ bd)
      ⟨ht.1.trans_le (le_csSup bd hτ), (csSup_le ⟨τ,hτ⟩ hb).trans_lt hs.2⟩
      (.inl fun _ hq => le_csSup bd hq)
  · have hb : s ∈ lowerBounds K := by
      intro t ht'
      exact le_of_not_gt fun l => bad (hy.1.1.1.out ht' hτ ⟨l.le,h⟩)
    have bd : BddBelow K := ⟨s,hb⟩
    exact noEnd _ (csInf_mem_closure ⟨τ,hτ⟩ bd)
      ⟨hs.1.trans_le (le_csInf ⟨τ,hτ⟩ hb), (csInf_le bd hτ).trans_lt ht.2⟩
      (.inr fun _ hq => csInf_le bd hq)

private lemma arrival_of_speed (hs : s ∈ Icc a b)
    (hf : ∀ j, LocalCaratheodory (U j) (g j)) (h : CommonSpeed U g (Icc a b) x) :
    Arrival U g s (x s) := by
  obtain ⟨l,u,R,hR,hn,hU,m,hm,hb⟩ := h s hs
  intro τ ξ hτ hξ ε he
  let r := min ε R
  have hr : 0 < r / 2 := half_pos (lt_min he hR)
  obtain ⟨c,d,hc,hd,sub,small⟩ := shortInterval hn hm.norm hr
  filter_upwards [hτ.eventually (eventually_mem_set.mpr (Ioo_mem_nhds hc hd)),
    Metric.tendsto_nhds.mp hξ _ hr] with j ht near
  have htr : τ j ∈ Ioo c d := ht
  have ht' := Ioo_subset_Icc_self htr
  have hsub : Icc c d ×ˢ closedBall (x s) r ⊆ U j :=
    (Set.prod_mono sub (closedBall_subset_closedBall (min_le_right ε R))).trans (hU j)
  obtain ⟨L,w,hw,hw',_⟩ := ACMaximal.exists_through (hf j) (τ j) (ξ j)
    (hsub ⟨ht',mem_closedBall.mpr (near.le.trans (half_le_self (lt_min he hR).le))⟩)
  refine ⟨⟨L,w,hw,hw'⟩, ?_⟩
  intro K y hy hy0
  have stay (t : ℝ) (htK : t ∈ K) (htc : t ∈ Icc c d) : dist (y t) (x s) < r := by
    have sol := hy.1
    have seg := sol.1.1.uIcc_subset hy0.1 htK
    by_contra! bad
    obtain ⟨p,hseg,far,before⟩ := firstExit
      ((ACPrimitive.continuous_of_local_ac sol.1.1 sol.2.2.1).mono seg) bad
    have sp : Ι (τ j) p ⊆ Icc c d := uIoc_subset_uIcc.trans
      (ordConnected_Icc.uIcc_subset ht' (ordConnected_Icc.uIcc_subset ht' htc hseg))
    obtain ⟨hi,eq⟩ := ACPrimitive.primitive_of_local_ac sol.1.1 sol.2.2.1 sol.2.2.2
      _ hy0.1 _ (seg hseg)
    have bound : dist (y p) (y (τ j)) < r / 2 := by
      rw [dist_eq_norm, eq, add_sub_cancel_left]
      refine lt_of_le_of_lt intervalIntegral.norm_integral_le_integral_norm_uIoc
        (lt_of_le_of_lt (setIntegral_mono_ae_restrict (intervalIntegrable_iff.mp hi).norm
          (IntegrableOn.mono_set hm.norm (sp.trans sub)) ?_) ((setIntegral_mono_set (IntegrableOn.mono_set hm.norm sub)
            (Eventually.of_forall fun _ => norm_nonneg _)
            (Eventually.of_forall fun _ => @sp _)).trans_lt small))
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (sp.trans sub) (hb j),
        ae_restrict_mem measurableSet_uIoc, Measure.ae_ne _ p] with q hq hq' hne
      exact (hq (y q) ((before q (uIoc_subset_uIcc hq') hne).le.trans
        (min_le_right _ _))).trans (le_abs_self _)
    have hnear : dist (y (τ j)) (x s) < r / 2 := hy0.2.symm ▸ near
    linarith [dist_triangle (y p) (y (τ j)) (x s)]
  have hsK := reach (hf j) hy hy0.1 htr ⟨hc,hd⟩ hsub stay
  exact ⟨hsK, (stay s hsK ⟨hc.le,hd.le⟩).trans_le (min_le_left _ _)⟩

theorem control : controlType.{u} := by
  intro E _ _ _ U g I x a b s ho hx hi hs hf h
  exact ⟨tube_of_speed ho hx hi (hs.1.trans hs.2) h, arrival_of_speed hs hf h⟩

theorem fixed : fixedType.{u} := by
  intro E _ _ _ V f I x a b s ho hx hi hs hf
  refine control ho (ACPrimitive.continuous_of_local_ac hx.1.1 hx.2.2.1) hi hs
    (fun _ => hf) ?_
  intro t ht
  obtain ⟨l,u,r,hr,_,hn,hu,_,_,m,hm,_,hb⟩ := hf.2 (t,x t) (hx.2.1 t (hi ht))
  rw [nhdsWithin_univ] at hn
  exact ⟨l,u,r,hr,hn,fun _ => hu,m,hm,fun _ => hb⟩

end FourVolumes.EQ02.StartControl
