import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.PolygonHomotopy
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.GermChains
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Module
open Set Filter Topology Metric
namespace JointExpansions.AN14
private abbrev J := Icc (0 : ℝ) 1
open private moveCenter from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.GermChains

private lemma j0 : (0 : ℝ) ∈ J := left_mem_Icc.mpr zero_le_one
private lemma j1 : (1 : ℝ) ∈ J := right_mem_Icc.mpr zero_le_one
private lemma betweenJ {x y t : ℝ} (hx : x ∈ J) (hy : y ∈ J) (ht : t ∈ Icc x y) :
    t ∈ J := ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩

private lemma partition (P : ℝ → ℝ → Prop)
    (join : ∀ x y z, x ∈ J → y ∈ J → z ∈ J → x < y → y < z → P x y → P y z → P x z)
    (loc : ∀ t ∈ J, ∃ U ∈ 𝓝[J] t, ∀ x y, x ∈ J → y ∈ J → x < y → Icc x y ⊆ U → P x y) :
    P 0 1 := by
  choose U hU hP using fun i : J => loc i i.property
  let c := fun i : J => interior ((Subtype.val : J → ℝ) ⁻¹' U i)
  have cov : univ ⊆ ⋃ i, c i := by
    intro i _
    refine mem_iUnion.mpr ⟨i, mem_interior_iff_mem_nhds.mpr ?_⟩
    have h := hU i
    rw [nhdsWithin_eq_map_subtype_coe i.property] at h
    exact h
  obtain ⟨t,h0,hm,⟨m,he⟩,hs⟩ := exists_monotone_Icc_subset_open_cover_Icc
    (a := (0 : ℝ)) (b := 1) zero_le_one (c := c) (fun _ => isOpen_interior) cov
  have aux (n : ℕ) : (t n : ℝ) = 0 ∨ P 0 (t n) := by
    induction n with
    | zero => exact Or.inl h0
    | succ n ih =>
      rcases (show (t n : ℝ) ≤ t (n+1) from hm (Nat.le_succ n)).eq_or_lt with h|h
      · rwa [← h]
      obtain ⟨i,hi⟩ := hs n
      have step := hP i _ _ (t n).property (t (n+1)).property h (by
        intro r hr
        have hr' := interior_subset (hi (show (⟨r, betweenJ (t n).property (t (n+1)).property hr⟩ : J)
          ∈ Icc (t n) (t (n+1)) from hr))
        exact hr')
      right
      by_cases e : (t n : ℝ) = 0
      · rwa [e] at step
      exact join _ _ _ j0 (t n).property (t (n+1)).property
        (lt_of_le_of_ne (t n).property.1 (Ne.symm e)) h (ih.resolve_left e) step
  simpa [he m le_rfl] using aux m

private lemma splitCuts (P : ℝ → ℝ → Prop)
    (join : ∀ x y z, x < y → y < z → P x y → P y z → P x z)
    (S : Finset ℝ) (a b : ℝ) (hab : a < b)
    (h : ∀ x y, a ≤ x → x < y → y ≤ b → (∀ z ∈ S, z ∉ Ioo x y) → P x y) :
    P a b := by
  classical
  induction S using Finset.induction_on generalizing a b with
  | empty => exact h a b le_rfl hab le_rfl (by simp)
  | @insert z S _ ih =>
    have sub (u v : ℝ) (ha : a ≤ u) (hu : u < v) (hb : v ≤ b) (hz : z ∉ Ioo u v) :
        P u v := by
      apply ih u v hu
      intro x y hx hxy hy hs
      apply h x y (ha.trans hx) hxy (hy.trans hb)
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl|hw
      · exact fun e => hz ⟨hx.trans_lt e.1, e.2.trans_le hy⟩
      exact hs w hw
    by_cases hz : z ∈ Ioo a b
    · exact join a z b hz.1 hz.2 (sub a z le_rfl hz.1 hz.2.le (by simp))
        (sub z b hz.1.le hz.2 le_rfl (by simp))
    exact sub a b le_rfl hab le_rfl hz

private def Approx (H : ℝ × ℝ → ℂ) (T : Set ℝ) (ε x y : ℝ) : Prop :=
  ∃ K : ℝ × ℝ → ℂ, ContinuousOn K (J ×ˢ Icc x y) ∧
    ∀ s ∈ J, K (s,x) = H (s,x) ∧ K (s,y) = H (s,y) ∧
      PolygonOn x y (fun t => K (s,t)) ∧
      ∀ t ∈ Icc x y, dist (K (s,t)) (H (s,t)) < ε ∧ (s ∈ T → K (s,t) = H (s,t))

private lemma joinApprox {H T ε} (x y z : ℝ) (hxy : x < y) (hyz : y < z)
    (h : Approx H T ε x y) (g : Approx H T ε y z) : Approx H T ε x z := by
  classical
  obtain ⟨L,hl,l⟩ := h
  obtain ⟨R,hr,r⟩ := g
  let K := fun p : ℝ × ℝ => if p.2 ≤ y then L p else R p
  have left : EqOn K L (J ×ˢ Icc x y) := fun p hp => ite_eq_left hp.2.2
  have right : EqOn K R (J ×ˢ Icc y z) := by
    rintro ⟨s,t⟩ ⟨hs,ht⟩
    change s ∈ J at hs
    change t ∈ Icc y z at ht
    rcases ht.1.eq_or_lt with e|e
    · subst t
      exact (ite_eq_left (le_refl y)).trans ((l s hs).2.1.trans (r s hs).1.symm)
    exact ite_eq_right e.not_ge
  refine ⟨K, ?_, fun s hs => ⟨(left ⟨hs,le_rfl,hxy.le⟩).trans (l s hs).1,
    (right ⟨hs,hyz.le,le_rfl⟩).trans (r s hs).2.1, ?_, ?_⟩⟩
  · rw [← Icc_union_Icc_eq_Icc hxy.le hyz.le, prod_union]
    exact (hl.congr left).union_of_isClosed (hr.congr right)
      (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc)
  · obtain ⟨A,hA⟩ := (l s hs).2.2.1
    obtain ⟨B,hB⟩ := (r s hs).2.2.1
    refine ⟨insert y (A ∪ B), fun u v hu huv hv hS => ?_⟩
    by_cases e : v ≤ y
    · obtain ⟨a,b,hab⟩ := hA u v hu huv e (fun w hw => hS w (by simp [hw]))
      exact ⟨a,b,fun t ht => (left (show (s,t) ∈ J ×ˢ Icc x y from
        ⟨hs,hu.trans ht.1,ht.2.trans e⟩)).trans (hab t ht)⟩
    have d : y ≤ u := le_of_not_gt fun h' => hS y (by simp) ⟨h',lt_of_not_ge e⟩
    obtain ⟨a,b,hab⟩ := hB u v d huv hv (fun w hw => hS w (by simp [hw]))
    exact ⟨a,b,fun t ht => (right (show (s,t) ∈ J ×ˢ Icc y z from
      ⟨hs,d.trans ht.1,ht.2.trans hv⟩)).trans (hab t ht)⟩
  · intro t ht
    rw [← Icc_union_Icc_eq_Icc hxy.le hyz.le] at ht
    rcases ht with ht|ht
    · rw [left (show (s,t) ∈ J ×ˢ Icc x y from ⟨hs,ht⟩)]
      exact (l s hs).2.2.2 t ht
    rw [right (show (s,t) ∈ J ×ˢ Icc y z from ⟨hs,ht⟩)]
    exact (r s hs).2.2.2 t ht

private lemma slice {H : ℝ × ℝ → ℂ} (h : ContinuousOn H (J ×ˢ J))
    {s : ℝ} (hs : s ∈ J) : ContinuousOn (fun t => H (s,t)) J :=
  h.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => ⟨hs,ht⟩)

private lemma chord (x y t : ℝ) (a b : ℂ) (h : x < y) :
    (1 - (t-x)/(y-x)) • (a + x • b) + ((t-x)/(y-x)) • (a + y • b) = a + t • b := by
  have e : (t-x)/(y-x) * (y-x) = t-x := div_mul_cancel₀ _ (sub_ne_zero.mpr h.ne')
  calc
    _ = a + (x + (t-x)/(y-x) * (y-x)) • b := by module
    _ = _ := by rw [e, add_sub_cancel]

private lemma interpolate {H : ℝ × ℝ → ℂ} (hc : ContinuousOn H (J ×ˢ J))
    {ε : ℝ} (hε : 0 < ε) (T : Set ℝ) (S : Finset ℝ)
    (aff : ∀ s ∈ J, s ∈ T → ∀ x y, x ∈ J → x < y → y ∈ J →
      (∀ z ∈ S, z ∉ Ioo x y) → ∃ a b : ℂ, ∀ t ∈ Icc x y, H (s,t) = a + t • b) :
    Approx H T ε 0 1 := by
  obtain ⟨δ,hd,hu⟩ := uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hc) ε hε
  apply partition _ (fun x y z _ _ _ => joinApprox x y z)
  intro t ht
  refine ⟨ball t (δ/2), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (half_pos hd)), ?_⟩
  intro u v huJ hvJ huv hsub
  apply splitCuts _ joinApprox S u v huv
  intro x y hx hxy hy hs
  have sub : Icc x y ⊆ Icc u v := Icc_subset_Icc hx hy
  have xJ := betweenJ huJ hvJ (sub (left_mem_Icc.mpr hxy.le))
  have yJ := betweenJ huJ hvJ (sub (right_mem_Icc.mpr hxy.le))
  let w := fun r : ℝ => (r-x)/(y-x)
  let K := fun p : ℝ × ℝ => (1-w p.2) • H (p.1,x) + w p.2 • H (p.1,y)
  have cont (r : ℝ) (hr : r ∈ J) : ContinuousOn (fun p : ℝ × ℝ => H (p.1,r)) (J ×ˢ Icc x y) :=
    hc.comp (continuous_fst.prodMk continuous_const).continuousOn (fun _ hp => ⟨hp.1,hr⟩)
  have cw : Continuous (fun p : ℝ × ℝ => w p.2) :=
    (continuous_snd.sub continuous_const).div_const _
  refine ⟨K, (((continuous_const.sub cw).continuousOn.smul (cont x xJ)).add
    (cw.continuousOn.smul (cont y yJ))), fun s hsj => ⟨?_,?_,?_,?_⟩⟩
  · simp [K,w]
  · dsimp [K,w]
    rw [div_self (sub_ne_zero.mpr hxy.ne')]
    simp
  · refine ⟨∅, fun i j _ _ _ _ => ⟨H (s,x) - (x/(y-x)) • (H (s,y) - H (s,x)),
      (y-x)⁻¹ • (H (s,y) - H (s,x)), fun r _ => ?_⟩⟩
    dsimp [K,w]
    push_cast
    ring
  intro r hr
  constructor
  · have close (i : ℝ) (hi : i ∈ Icc x y) : H (s,i) ∈ ball (H (s,r)) ε := by
      apply hu _ ⟨hsj,betweenJ huJ hvJ (sub hi)⟩ _ ⟨hsj,betweenJ huJ hvJ (sub hr)⟩
      simp only [Prod.dist_eq, dist_self, max_lt_iff]
      exact ⟨hd, (dist_triangle_right i r t).trans_lt
        (by have hi' := mem_ball.mp (hsub (sub hi))
            have hr' := mem_ball.mp (hsub (sub hr))
            linarith)⟩
    have hp := sub_pos.mpr hxy
    exact convex_ball (H (s,r)) ε (close x ⟨le_rfl,hxy.le⟩) (close y ⟨hxy.le,le_rfl⟩)
      (sub_nonneg.mpr ((div_le_one hp).mpr (sub_le_sub hr.2 (le_refl x))))
      (div_nonneg (sub_nonneg.mpr hr.1) hp.le) (sub_add_cancel _ _)
  · intro hT
    obtain ⟨a,b,he⟩ := aff s hsj hT x y xJ hxy yJ hs
    dsimp [K,w]
    rw [he x ⟨le_rfl,hxy.le⟩, he y ⟨hxy.le,le_rfl⟩, he r hr]
    exact chord x y r a b hxy

theorem polygonRepresentative : Expected.polygonRepresentative := by
  intro D a b p ho hp
  obtain ⟨ε,hε,he⟩ := (isCompact_Icc.image_of_continuousOn hp.1).exists_thickening_subset_open
    ho hp.2.1.image_subset
  have hc : ContinuousOn (fun z : ℝ × ℝ => p z.2) (J ×ˢ J) :=
    hp.1.comp continuous_snd.continuousOn (fun _ hz => hz.2)
  obtain ⟨K,hK,h⟩ := interpolate hc hε ∅ ∅ (by simp)
  let q := fun t => K (0,t)
  have hq : ContinuousOn q J := slice hK j0
  obtain ⟨hx,hy,hp',hd⟩ := h 0 j0
  have close (t : ℝ) (ht : t ∈ J) : q t ∈ ball (p t) ε := (hd t ht).1
  have sub (t : ℝ) (ht : t ∈ J) : ball (p t) ε ⊆ D :=
    fun _ hz => he (mem_thickening_iff.mpr ⟨_,mem_image_of_mem p ht,hz⟩)
  refine ⟨q, ⟨hq, fun t ht => sub t ht (close t ht), hx.trans hp.2.2.1,
    hy.trans hp.2.2.2⟩, hp', ?_⟩
  let L := fun z : ℝ × ℝ => (1-z.1) • p z.2 + z.1 • q z.2
  have hl : ContinuousOn L (J ×ˢ J) :=
    ((continuous_const.sub continuous_fst).continuousOn.smul hc).add
      (continuous_fst.continuousOn.smul (hq.comp continuous_snd.continuousOn (fun _ hz => hz.2)))
  refine ⟨L,hl,fun s hs => ⟨slice hl hs, fun t ht => sub t ht
    (convex_ball (p t) ε (mem_ball_self hε) (close t ht) (sub_nonneg.mpr hs.2) hs.1
      (sub_add_cancel _ _)), ?_, ?_⟩, fun t _ => by simp [L]⟩
  · change q 0 = p 0 at hx
    unfold L
    dsimp only
    rw [hx, ← add_smul, sub_add_cancel, one_smul, hp.2.2.1]
  · change q 1 = p 1 at hy
    unfold L
    dsimp only
    rw [hy, ← add_smul, sub_add_cancel, one_smul, hp.2.2.2]

private lemma nearby {K : ℝ × ℝ → ℂ} (hc : ContinuousOn K (J ×ˢ J))
    {s : ℝ} (hs : s ∈ J) {F : ℝ → ℂ → ℂ} (hf : MerChain J (fun t => K (s,t)) F) :
    ∀ᶠ r in 𝓝[J] s, ∀ G, MerChain J (fun t => K (r,t)) G →
      F 0 =ᶠ[𝓝[≠] K (r,0)] G 0 → F 1 =ᶠ[𝓝[≠] K (r,1)] G 1 := by
  let P := fun x y : ℝ => ∀ᶠ r in 𝓝[J] s, ∀ G, MerChain J (fun t => K (r,t)) G →
      F x =ᶠ[𝓝[≠] K (r,x)] G x → F y =ᶠ[𝓝[≠] K (r,y)] G y
  apply partition P
  · intro x y z _ _ _ _ _ h g
    filter_upwards [h,g] with r hr gr using fun G hg he => gr G hg (hr G hg he)
  intro t ht
  obtain ⟨hm,he⟩ := hf.2 t ht
  have hm' : ∀ᶠ z in 𝓝 (K (s,t)), MeromorphicAt (F t) z := by
    filter_upwards [eventually_nhdsWithin_iff.mp hm.eventually_analyticAt] with z hz
    by_cases e : z = K (s,t)
    · exact e.symm ▸ hm
    exact (hz e).meromorphicAt
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hm'
  obtain ⟨δ,hd,hclose⟩ := Metric.continuousWithinAt_iff.mp
    (hc (s,t) ⟨hs,ht⟩) ε hε
  refine ⟨{u | F t =ᶠ[𝓝[≠] K (s,u)] F u} ∩ ball t δ,
    inter_mem he (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hd)), ?_⟩
  intro x y hx hy hxy hu
  have move (u : ℝ) (h : u ∈ Icc x y) :
      ∀ᶠ r in 𝓝[J] s, F t =ᶠ[𝓝[≠] K (r,u)] F u := by
    have c : ContinuousOn (fun r => K (r,u)) J :=
      hc.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ hr => ⟨hr,betweenJ hx hy h⟩)
    exact (c s hs).eventually (moveCenter (P := fun z => F t z = F u z) (hu h).1)
  filter_upwards [move x ⟨le_rfl,hxy.le⟩, move y ⟨hxy.le,le_rfl⟩,
    self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds s hd)] with r ex ey hr hd'
  intro G hg e
  have sub : Icc x y ⊆ J := fun _ h => betweenJ hx hy h
  have chain : MerChain (Icc x y) (fun u => K (r,u)) (fun _ => F t) := by
    refine ⟨hg.1.mono sub, fun u h => ⟨?_, Eventually.of_forall fun _ => EventuallyEq.rfl⟩⟩
    apply hball
    exact hclose ⟨hr,sub h⟩ (max_lt hd' (hu h).2)
  exact ey.symm.trans (merIdentity isPreconnected_Icc chain (restrictChain hg sub)
    (show x ∈ Icc x y from ⟨le_rfl,hxy.le⟩) (ex.trans e) y ⟨hxy.le,le_rfl⟩)


private lemma changePath {p q : ℝ → ℂ} {F : ℝ → ℂ → ℂ} (h : MerChain J p F)
    (hc : ContinuousOn q J) (e : EqOn q p J) : MerChain J q F := by
  refine ⟨hc, fun t ht => ⟨by rw [e ht]; exact (h.2 t ht).1, ?_⟩⟩
  filter_upwards [(h.2 t ht).2, self_mem_nhdsWithin] with u hu he
  rwa [e he]

theorem polygonHomotopy : Expected.polygonHomotopy := by
  classical
  intro D a b f ho _ cont p q F G _ _ hp hq hom hf hg
  obtain ⟨H,hc,paths,edges⟩ := hom
  have sub : H '' (J ×ˢ J) ⊆ D := by
    rintro _ ⟨⟨s,t⟩,⟨hs,ht⟩,rfl⟩
    exact (paths s hs).2.1 ht
  obtain ⟨ε,hε,he⟩ := ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
    hc).exists_thickening_subset_open ho sub
  obtain ⟨A,hA⟩ := hp
  obtain ⟨B,hB⟩ := hq
  obtain ⟨K,hK,h⟩ := interpolate hc hε {0,1} (A ∪ B) (by
    intro s _ hs x y hx hxy hy cuts
    rcases (show s = 0 ∨ s = 1 by simpa using hs) with rfl|rfl
    · obtain ⟨u,v,e⟩ := hA x y hx.1 hxy hy.2 (fun z hz => cuts z (by simp [hz]))
      exact ⟨u,v,fun t ht => (edges t (betweenJ hx hy ht)).1.trans (e t ht)⟩
    obtain ⟨u,v,e⟩ := hB x y hx.1 hxy hy.2 (fun z hz => cuts z (by simp [hz]))
    exact ⟨u,v,fun t ht => (edges t (betweenJ hx hy ht)).2.trans (e t ht)⟩)
  have path (s : ℝ) (hs : s ∈ J) : PlanePath D a b (fun t => K (s,t)) := by
    refine ⟨slice hK hs, fun t ht => he (mem_thickening_iff.mpr
      ⟨H (s,t),mem_image_of_mem H (show (s,t) ∈ J ×ˢ J from ⟨hs,ht⟩),
        ((h s hs).2.2.2 t ht).1⟩), (h s hs).1.trans (paths s hs).2.2.1,
      (h s hs).2.1.trans (paths s hs).2.2.2⟩
  let C := fun s => StartsChain a f (fun t => K (s,t))
  have existsC (s : ℝ) (hs : s ∈ J) : ∃ U, C s U :=
    cont b _ (path s hs) (h s hs).2.2.1
  let R := fun s r => ∀ U V, C s U → C r V → U 1 =ᶠ[𝓝[≠] b] V 1
  have main : R 0 1 := by
    refine isPreconnected_Icc.induction₂ R ?_ ?_ ?_ j0 j1
    · intro s hs
      obtain ⟨W,hw⟩ := existsC s hs
      have near : ∀ᶠ r in 𝓝[J] s, ∀ V, C r V → W 1 =ᶠ[𝓝[≠] b] V 1 := by
        filter_upwards [nearby hK hs hw.1, self_mem_nhdsWithin] with r hr hJ
        intro V hv
        have e0 : K (r,0) = a := (path r hJ).2.2.1
        have e1 : K (r,1) = b := (path r hJ).2.2.2
        rw [← e1]
        exact hr V hv.1 (by rw [e0]; exact hw.2.trans hv.2.symm)
      have self := near.self_of_nhdsWithin hs
      filter_upwards [near] with r hr using fun U V hu hv => (self U hu).symm.trans (hr V hv)
    · intro s r t _ hr _ hsr hrt U V hu hv
      obtain ⟨W,hw⟩ := existsC r hr
      exact (hsr U W hu hw).trans (hrt W V hw hv)
    · exact fun s r _ _ hsr U V hu hv => (hsr V U hv hu).symm
  apply main F G
  · exact ⟨changePath hf.1 (slice hK j0) fun t ht =>
      (((h 0 j0).2.2.2 t ht).2 (by simp)).trans (edges t ht).1, hf.2⟩
  exact ⟨changePath hg.1 (slice hK j1) fun t ht =>
    (((h 1 j1).2.2.2 t ht).2 (by simp)).trans (edges t ht).2, hg.2⟩

end JointExpansions.AN14
