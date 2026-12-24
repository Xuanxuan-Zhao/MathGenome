import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MFullness
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MCompactSetup
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Normed.Module.Connected

open Set Filter Function Metric
open scoped Topology unitInterval

namespace YeChenExp.MFullness

open Specs.YeChenExp.MFullness
open Specs.YeChenExp.Jordan (JordanBoundarySides)

private theorem closure_eq_inside_union_trace {C D E : Set ℂ}
    (hs : JordanBoundarySides C D E) : closure D = D ∪ C := by
  rw [← hs.frontier_inside, frontier, hs.open_inside.interior_eq]
  exact (union_sdiff_cancel subset_closure).symm

private theorem closure_inside_subset_ball {C D E : Set ℂ}
    (hs : JordanBoundarySides C D E) {R : ℝ} (hR : 0 ≤ R)
    (hC : C ⊆ closedBall 0 R) : closure D ⊆ closedBall 0 R := by
  intro z hz
  by_contra hzb
  have hzD : z ∈ D := by
    rw [closure_eq_inside_union_trace hs] at hz
    exact hz.resolve_right (fun hzC => hzb (hC hzC))
  have hzn : 0 < ‖z‖ := hR.trans_lt (lt_of_not_ge (hzb ∘ mem_closedBall_zero_iff.mpr))
  let ray : Set ℂ := (fun t : ℝ => t • z) '' Ici 1
  have hray : IsPreconnected ray :=
    (convex_Ici (1 : ℝ)).isPreconnected.image _ (by fun_prop)
  have hsub : ray ⊆ D ∪ E := by
    rw [hs.union_eq]
    rintro w ⟨t, ht, rfl⟩ hmem
    have ht' : 1 ≤ t := ht
    have hw := mem_closedBall_zero_iff.mp (hC hmem)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at hw
    apply hzb
    exact mem_closedBall_zero_iff.mpr
      ((le_mul_of_one_le_left hzn.le ht').trans hw)
  have hin : (ray ∩ D).Nonempty := ⟨z, ⟨1, mem_Ici.mpr le_rfl, one_smul ℝ z⟩, hzD⟩
  have hall := hray.subset_left_of_subset_union hs.open_inside hs.open_outside hs.disjoint hsub hin
  obtain ⟨S, hS⟩ := (isBounded_iff_subset_closedBall (0 : ℂ)).1 hs.bounded_inside
  let t : ℝ := max 1 ((S + 1) / ‖z‖)
  have ht : 1 ≤ t := le_max_left _ _
  have hb := mem_closedBall_zero_iff.mp (hS (hall ⟨t, ht, rfl⟩))
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at hb
  have hm := (div_le_iff₀ hzn).mp (le_max_right 1 ((S + 1) / ‖z‖))
  linarith

theorem jordanFillNear : jordanFillNear_type := by
  classical
  intro K hK hne hconn ε hε
  obtain ⟨r, hr⟩ := (isBounded_iff_subset_closedBall (0 : ℂ)).1 hK.isBounded
  have hr0 : 0 ≤ r := dist_nonneg.trans (mem_closedBall.mp (hr hne.some_mem))
  let R : ℝ := r + 1
  have hR : 0 ≤ R := by dsimp [R]; linarith
  let q : ℂ := ((R + 1 : ℝ) : ℂ)
  have hq : q ∉ closedBall 0 R := by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  have hqK : q ∈ Kᶜ := fun h => hq (closedBall_subset_closedBall (by dsimp [R]; linarith) (hr h))
  have hp := hK.isClosed.isOpen_compl.isConnected_iff_isPathConnected.mp hconn
  let bad : Set ℂ := closedBall 0 R ∩ {z | ε ≤ infDist z K}
  have hbad : IsCompact bad :=
    (isCompact_closedBall 0 R).inter_right (isClosed_le continuous_const (continuous_infDist_pt K))
  have hlocal (x : bad) : ∃ (s : ℝ) (L : Set ℂ), 0 < s ∧ IsCompact L ∧
      IsPreconnected L ∧ q ∈ L ∧ ball (x : ℂ) s ⊆ L ∧ L ⊆ Kᶜ := by
    have hxK : (x : ℂ) ∈ Kᶜ := by
      intro hx
      have hxε : ε ≤ infDist (x : ℂ) K := x.property.2
      rw [infDist_zero_of_mem hx] at hxε
      exact hε.not_ge hxε
    obtain ⟨p, hpK⟩ := hp.joinedIn x hxK q hqK
    obtain ⟨s, hs, hsK⟩ := isOpen_iff.mp hK.isClosed.isOpen_compl (x : ℂ) hxK
    have hs2 : 0 < s / 2 := by linarith
    have hball := closedBall_subset_ball (x := (x : ℂ)) (show s / 2 < s by linarith)
    have hxP : (x : ℂ) ∈ range p := ⟨0, p.source⟩
    refine ⟨s / 2, closedBall (x : ℂ) (s / 2) ∪ range p, hs2,
      (isCompact_closedBall _ _).union (isCompact_range p.continuous), ?_,
      Or.inr ⟨1, p.target⟩, ball_subset_closedBall.trans subset_union_left, ?_⟩
    · exact IsPreconnected.union (x : ℂ) (mem_closedBall_self hs2.le) hxP
        isPreconnected_closedBall (isPreconnected_range (f := (p : I → ℂ)) p.continuous)
    · exact union_subset (hball.trans hsK) (range_subset_iff.mpr hpK)
  choose s L hs hLc hLpre hqL hball hLK using hlocal
  obtain ⟨F, hF⟩ := hbad.elim_finite_subcover (fun x : bad => ball (x : ℂ) (s x))
    (fun _ => isOpen_ball) (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hs ⟨x, hx⟩)⟩)
  let S : Set ℂ := ⋃ x ∈ F, L x
  have hS : IsCompact S := F.isCompact_biUnion fun x _ => hLc x
  have hKS : K ⊆ Sᶜ := by
    intro z hz hzs
    obtain ⟨x, hx⟩ := mem_iUnion.mp hzs
    obtain ⟨_, hxL⟩ := mem_iUnion.mp hx
    exact hLK x hxL hz
  obtain ⟨δ, hδ, hthick⟩ := hK.exists_thickening_subset_open hS.isClosed.isOpen_compl hKS
  refine ⟨min 1 δ, lt_min zero_lt_one hδ, ?_⟩
  intro C D E sides hnear
  have hC : C ⊆ closedBall 0 R := by
    intro z hz
    obtain ⟨w, hw, hd⟩ := mem_thickening_iff.mp
      ((mem_thickening_iff_infDist_lt hne).2 ((hnear z hz).trans_le (min_le_left _ _)))
    exact mem_closedBall.mpr <| (dist_triangle z w 0).trans
      (by dsimp [R]; linarith [mem_closedBall.mp (hr hw)])
  have hcl := closure_inside_subset_ball sides hR hC
  intro z hz
  by_contra hn
  have hzbad : z ∈ bad := ⟨hcl hz, le_of_not_gt hn⟩
  obtain ⟨x, hx⟩ := mem_iUnion.mp (hF hzbad)
  obtain ⟨hxF, hzx⟩ := mem_iUnion.mp hx
  have havoid : L x ⊆ Cᶜ := by
    intro y hy hyC
    have hyS : y ∈ S := mem_iUnion.mpr ⟨x, mem_iUnion.mpr ⟨hxF, hy⟩⟩
    exact hthick ((mem_thickening_iff_infDist_lt hne).2
      ((hnear y hyC).trans_le (min_le_right _ _))) hyS
  have hqE : q ∈ E := by
    have hmem : q ∈ D ∪ E := sides.union_eq ▸ havoid (hqL x)
    exact hmem.resolve_left (fun hqD => hq (hcl (subset_closure hqD)))
  have hLE : L x ⊆ E := (hLpre x).subset_right_of_subset_union
    sides.open_inside sides.open_outside sides.disjoint (sides.union_eq.symm ▸ havoid)
    ⟨q, hqL x, hqE⟩
  have hzE := hLE (hball x hzx)
  rw [closure_eq_inside_union_trace sides] at hz
  exact hz.elim (fun hzD => Set.disjoint_left.mp sides.disjoint hzD hzE)
    (havoid (hball x hzx))

private theorem image_jordanSides_of_inversePair
    {C D E C' A B U V : Set ℂ} {h g : ℂ → ℂ}
    (hs : JordanBoundarySides C D E) (ht : JordanBoundarySides C' A B)
    (hp : D12Complex.BiholomorphicPair U V h g)
    (hdom : closure D ⊆ U) (htrace : h '' C = C') :
    h '' D = A ∧ BijOn h (closure D) (closure A) := by
  obtain ⟨⟨_, hh⟩, ⟨hV, hg⟩, hUV, _, hleft, hright⟩ := hp
  have hDU : D ⊆ U := subset_closure.trans hdom
  have hCU : C ⊆ U := (closure_eq_inside_union_trace hs ▸ subset_union_right).trans hdom
  have hhcont : ContinuousOn h (closure D) :=
    fun z hz => (hh z (hdom hz)).continuousAt.continuousWithinAt
  have hgcont : ContinuousOn g V := fun z hz => (hg z hz).continuousAt.continuousWithinAt
  have hclosed : IsCompact (h '' closure D) :=
    ((isCompact_iff_isClosed_bounded.mpr
      ⟨isClosed_closure, hs.bounded_inside.closure⟩)).image_of_continuousOn hhcont
  have himage : h '' closure D = (h '' D) ∪ C' := by
    rw [closure_eq_inside_union_trace hs, image_union, htrace]
  have hopen : IsOpen (h '' D) := by
    have he : h '' D = V ∩ g ⁻¹' D := by
      ext w
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨hUV (hDU hz), show g (h z) ∈ D by rwa [hleft (hDU hz)]⟩
      · rintro ⟨hw, hgw⟩
        exact ⟨g w, hgw, hright hw⟩
    rw [he]
    exact hgcont.isOpen_inter_preimage hV hs.open_inside
  have hdis : Disjoint (h '' D) C' := by
    rw [← htrace, Set.disjoint_left]
    rintro w ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    have hxy := hleft.injOn (hCU hy) (hDU hx) hyx
    subst y
    rw [← hs.frontier_inside, frontier, hs.open_inside.interior_eq] at hy
    exact hy.2 hx
  have huv : h '' D ⊆ A ∪ B := by
    rw [ht.union_eq, ← disjoint_compl_right_iff_subset, compl_compl]
    exact hdis
  have hconn := hs.connected_inside.isPreconnected.image h (hhcont.mono subset_closure)
  have hclsub : closure (h '' D) ⊆ (h '' D) ∪ C' := by
    rw [← himage]
    exact closure_minimal (image_mono subset_closure) hclosed.isClosed
  have htarget (W : Set ℂ) (hW : IsPreconnected W) (hWC : Disjoint W C')
      (hmeet : (W ∩ h '' D).Nonempty) : W ⊆ h '' D := by
    apply hW.subset_of_closure_inter_subset hopen hmeet
    intro w hw
    exact (hclsub hw.1).resolve_right (fun hwC => Set.disjoint_left.mp hWC hw.2 hwC)
  have hAC : Disjoint A C' := by
    rw [Set.disjoint_left]
    intro w hw
    have : w ∈ (A ∪ B) := Or.inl hw
    rwa [ht.union_eq] at this
  have hBC : Disjoint B C' := by
    rw [Set.disjoint_left]
    intro w hw
    have : w ∈ (A ∪ B) := Or.inr hw
    rwa [ht.union_eq] at this
  have hne : (h '' D).Nonempty := hs.connected_inside.nonempty.image h
  have hA : h '' D = A := by
    rcases hconn.subset_or_subset ht.open_inside ht.open_outside ht.disjoint huv with hA | hB
    · exact hA.antisymm (htarget A ht.connected_inside.isPreconnected hAC
        (hne.mono (fun w hw => ⟨hA hw, hw⟩)))
    · exfalso
      have hb := htarget B ht.connected_outside.isPreconnected hBC
        (hne.mono (fun w hw => ⟨hB hw, hw⟩))
      exact ht.unbounded_outside (hclosed.isBounded.subset (hb.trans (image_mono subset_closure)))
  have hclA : h '' closure D = closure A := by
    rw [himage, hA, closure_eq_inside_union_trace ht]
  refine ⟨hA, ?_, hleft.injOn.mono hdom, ?_⟩
  · intro z hz
    rw [← hclA]
    exact mem_image_of_mem h hz
  · exact hclA.ge

theorem jordanOrbitFill : jordanOrbitFill_type := by
  intro c μ d u P h C D E hmap hcurves hnear
  have hK : d.K.Nonempty := ⟨d.x, d.x_mem_K⟩
  have hfill ε (hε : 0 < ε) : ∀ᶠ n in freeFilter u,
      ∀ k ≤ P n, ∀ z ∈ closure (D n k), infDist z d.K < ε := by
    obtain ⟨δ, hδ, hfill⟩ := jordanFillNear d.K d.isCompact_K hK d.connected_compl_K ε hε
    filter_upwards [hcurves, hnear δ hδ] with n hn hnear_n
    exact fun k hk => hfill _ _ _ (hn.1 k hk) (hnear_n k hk)
  refine ⟨hfill, ?_⟩
  have hop := d.inversePair.1.1.inter d.inversePair.2.1.1
  obtain ⟨ε, hε, hthick⟩ :=
    d.isCompact_K.exists_thickening_subset_open hop (MCompactSetup.CompactData.subset_stepDomain d)
  filter_upwards [hcurves, hfill ε hε] with n hn hnear_n
  have hdom : ∀ k ≤ P n, closure (D n k) ⊆ MCompactSetup.stepDomain d :=
    fun k hk z hz => hthick ((mem_thickening_iff_infDist_lt hK).2 (hnear_n k hk z hz))
  have hstep (k : ℕ) (hk : k < P n) :
      h '' D n k = D n (k + 1) ∧ BijOn h (closure (D n k)) (closure (D n (k + 1))) := by
    have hs := hn.1 k hk.le
    have ht := hn.1 (k + 1) (Nat.succ_le_of_lt hk)
    have hd := hdom k hk.le
    have he := hn.2 k hk
    rcases hmap with rfl | rfl
    · exact image_jordanSides_of_inversePair hs ht d.inversePair (hd.trans inter_subset_left) he
    · obtain ⟨hf, hg, hmaps, hmaps', hleft, hright⟩ := d.inversePair
      exact image_jordanSides_of_inversePair hs ht
        ⟨hg, hf, hmaps', hmaps, hright, hleft⟩ (hd.trans inter_subset_right) he
  refine ⟨hdom, hstep, ?_⟩
  intro k
  induction k with
  | zero =>
    intro _
    simp [bijOn_id]
  | succ k ih =>
    intro hk
    obtain ⟨he, hb⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨he', hb'⟩ := hstep k (Nat.lt_of_succ_le hk)
    rw [Function.iterate_succ']
    refine ⟨?_, hb'.comp hb⟩
    calc
      (h ∘ h^[k]) '' D n 0 = h '' ((h^[k]) '' D n 0) :=
        (image_image h (h^[k]) (D n 0)).symm
      _ = D n (k + 1) := by rw [he, he']

end YeChenExp.MFullness
