import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MCircleAnalyticExtension
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.BoundaryCircle
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Cover
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.ExpLaws
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRegularLaw
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.NormalUltra
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Uniformization
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Topology.MetricSpace.Perfect

noncomputable section

open Filter Set Metric MeasureTheory
open scoped Topology Uniformity ENNReal
open Specs.YeChenExp
open Geometry (PlaneHolomorphicCover)
open Limits (HolomorphicConvergesOn freeFilter)
open MRegular (regularLocus)
open Scales (rescaledIterate)

namespace YeChenExp

private theorem holomorphic_limit_inside_circle {l : Filter ℕ} [l.NeBot]
    {F : ℕ → ℂ → ℂ} {H : ℂ → ℂ} {p : ℂ} {s : ℝ} (hs : 0 < s)
    (hEntire : ∀ n, Differentiable ℂ (F n))
    (hCircle : TendstoUniformlyOn F H l (sphere p s)) :
    ∃ K, HolomorphicConvergesOn l (fun _ => univ) (ball p s) F K := by
  have hc : UniformCauchySeqOn F l (ball p s) := by
    intro u hu
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_uniformity_dist.mp hu
    have hu' : {q : ℂ × ℂ | dist q.1 q.2 < ε / 2} ∈ 𝓤 ℂ :=
      Metric.mem_uniformity_dist.mpr ⟨ε / 2, by positivity, by intro a b h; exact h⟩
    filter_upwards [hCircle.uniformCauchySeqOn _ hu'] with n hn x hx
    apply hsub
    rw [dist_eq_norm]
    have hbound : ‖(F n.1 - F n.2) x‖ ≤ ε / 2 := by
      apply Complex.norm_le_of_forall_mem_frontier_norm_le
        (show Bornology.IsBounded (ball p s) from isBounded_ball)
        (((hEntire n.1).sub (hEntire n.2)).diffContOnCl) _ (subset_closure hx)
      intro y hy
      rw [frontier_ball p hs.ne'] at hy
      exact le_of_lt (by simpa only [mem_ofPred_eq, dist_eq_norm, Pi.sub_apply] using hn y hy)
    exact hbound.trans_lt (half_lt_self hε)
  classical
  have hlim : ∀ x, ∃ k, x ∈ ball p s → Tendsto (fun n => F n x) l (𝓝 k) := by
    intro x
    by_cases hx : x ∈ ball p s
    · obtain ⟨k, hk⟩ := cauchy_map_iff_exists_tendsto.mp (hc.cauchy_map hx)
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun hx' => (hx hx').elim⟩
  choose K hK using hlim
  have hu := hc.tendstoUniformlyOn_of_tendsto hK
  have hd := hu.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun n => (hEntire n).differentiableOn) isOpen_ball
  refine ⟨K, ⟨isOpen_ball, fun x hx => hd.differentiableAt (isOpen_ball.mem_nhds hx)⟩,
    Eventually.of_forall (fun n => ⟨isOpen_univ, fun x _ => hEntire n x⟩), ?_⟩
  intro C _ hC
  exact ⟨Eventually.of_forall fun _ => subset_univ _, hu.mono hC⟩

private theorem plane_cover_ne_on_open {W X V : Set ℂ} {H : ℂ → ℂ}
    (hH : PlaneHolomorphicCover W X H) (hV : IsOpen V) (hVW : V ⊆ W)
    (hVne : V.Nonempty) :
    ∃ x ∈ V, ∃ y ∈ V, H x ≠ H y := by
  obtain ⟨x, hx⟩ := hVne
  obtain ⟨S, T, g, hxS, hS, _, _, _, _, hg, _, _⟩ := hH.2.2.2 x (hVW hx)
  have hinj := hg.injOn
  by_contra! hc
  have heq : V ∩ S = {x} := by
    apply Subset.antisymm
    · intro y hy
      exact hinj hy.2 hxS (hc y hy.1 x hx)
    · exact singleton_subset_iff.mpr ⟨hx, hxS⟩
  exact not_isOpen_singleton x (heq ▸ hV.inter hS)

private theorem frontier_component_inter_ball_subset {p x : ℂ} {ρ : ℝ}
    {W : Set ℂ} (hW : IsOpen W) :
    frontier (connectedComponentIn (W ∩ ball p ρ) x) ∩ ball p ρ ⊆
      frontier W := by
  let V := W ∩ ball p ρ
  let C := connectedComponentIn V x
  have hV : IsOpen V := hW.inter isOpen_ball
  have hC : IsOpen C := hV.connectedComponentIn
  intro q hq
  have hqCl : q ∈ closure C := frontier_subset_closure hq.1
  rw [hW.frontier_eq]
  refine ⟨closure_mono ((connectedComponentIn_subset V x).trans inter_subset_left) hqCl, ?_⟩
  intro hqW
  have hqV : q ∈ V := ⟨hqW, hq.2⟩
  let Q := connectedComponentIn V q
  have hQ : IsOpen Q := hV.connectedComponentIn
  obtain ⟨y, hyQ, hyC⟩ := _root_.mem_closure_iff.mp hqCl Q hQ (mem_connectedComponentIn hqV)
  have heq : C = Q := (connectedComponentIn_eq hyC).trans (connectedComponentIn_eq hyQ).symm
  exact ((hC.frontier_eq ▸ hq.1 : q ∈ closure C \ C).2)
    (by rw [heq]; exact mem_connectedComponentIn hqV)

private theorem exists_circle_in_cover {W X A : Set ℂ} {H : ℂ → ℂ} {p v : ℂ}
    (hW : IsOpen W) (hA : IsOpen A) (hp : p ∈ frontier W ∩ A)
    (hH : PlaneHolomorphicCover W X H) (hv : v ∈ X) (hX : Xᶜ.Countable)
    (hcluster : ∀ p ∈ frontier W ∩ A, ∀ w ∈ X, ∀ t : ℕ → ℂ,
      (∀ n, t n ∈ W) → Tendsto t atTop (𝓝 p) → ¬ Tendsto (H ∘ t) atTop (𝓝 w)) :
    ∃ s > 0, ball p s ⊆ A ∧ sphere p s ⊆ W := by
  obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.mp hA p hp.2
  have hsep : ∃ ε > 0, ∀ z ∈ W ∩ ball p ε, ε ≤ ‖H z - v‖ := by
    by_contra! hn
    have hh : ∀ n : ℕ, ∃ z ∈ W ∩ ball p (1 / ((n : ℝ) + 1)),
        ‖H z - v‖ < 1 / ((n : ℝ) + 1) := fun n => hn _ (by positivity)
    choose z hz hdist using hh
    have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    have hseq : Tendsto z atTop (𝓝 p) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      exact squeeze_zero (fun _ => dist_nonneg) (fun n => le_of_lt (hz n).2) ht
    have hvals : Tendsto (H ∘ z) atTop (𝓝 v) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) ht
      simpa only [dist_eq_norm, Function.comp_apply] using (hdist n).le
    exact hcluster p hp v hv z (fun n => (hz n).1) hseq hvals
  obtain ⟨ε, hε, hsep⟩ := hsep
  let R := min ρ ε
  have hR : 0 < R := lt_min hρ hε
  have hRA : ball p R ⊆ A := (ball_subset_ball (min_le_left _ _)).trans hsub
  have hxCl : p ∈ closure W := frontier_subset_closure hp.1
  obtain ⟨x, hxR, hxW⟩ := _root_.mem_closure_iff.mp hxCl (ball p R) isOpen_ball (mem_ball_self hR)
  let C := connectedComponentIn (W ∩ ball p R) x
  have hxC : x ∈ C := mem_connectedComponentIn ⟨hxW, hxR⟩
  have hC := (hW.inter (isOpen_ball : IsOpen (ball p R))).connectedComponentIn (x := x)
  have hCV : C ⊆ W ∩ ball p R := connectedComponentIn_subset _ _
  have hCW : C ⊆ W := hCV.trans inter_subset_left
  have hCR : C ⊆ ball p R := hCV.trans inter_subset_right
  have hpC : p ∉ C := fun h => (hW.frontier_eq ▸ hp.1).2 (hCW h)
  let b : ℂ := p + ((R + 1 : ℝ) : ℂ)
  have hbp : dist b p = R + 1 := by
    rw [dist_eq_norm, show b - p = ((R + 1 : ℝ) : ℂ) by simp [b],
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hbC : b ∉ C := by
    intro hb
    have hd := mem_ball.mp (hCR hb)
    rw [hbp] at hd
    linarith
  have hpb : p ≠ b := by
    intro h
    have : dist b p = 0 := dist_eq_zero.mpr h.symm
    linarith
  have hCD : D12Complex.IsDomain C := ⟨⟨x, hxC⟩, hC, isPreconnected_connectedComponentIn⟩
  obtain ⟨π, hπ, _⟩ := Uniformization.plane_disk_cover hCD hpb hpC hbC x hxC
  have hHol := (Cover.plane_holomorphic_iff _ _).mp hH.2.1
  have hae := boundary_circle p R C π H v Xᶜ hCD hCR hπ.1
    ⟨hC, fun z hz => hHol.2 z (hCW hz)⟩
    (plane_cover_ne_on_open hH hC hCW ⟨x, hxC⟩)
    ⟨ε, hε, fun z hz => hsep z ⟨hCW hz, ball_subset_ball (min_le_right _ _) (hCR hz)⟩⟩
    hX (by simpa using hv) (fun q hq a z hz hlim hval => by
      intro ha
      exact hcluster q ⟨frontier_component_inter_ball_subset hW hq, hRA hq.2⟩
        a ha z (fun n => hCW (hz n)) hlim hval)
  have hmeasure : volume (Ioo 0 (R / 2)) ≠ 0 := by
    rw [Real.volume_Ioo, sub_zero]
    exact (ENNReal.ofReal_pos.mpr (half_pos hR)).ne'
  obtain ⟨s, hs, hsC⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hmeasure hae
  exact ⟨s, hs.1, (ball_subset_ball (by linarith [hs.2])).trans hRA, hsC.trans hCW⟩

private theorem closure_contains_of_arbitrarily_small_circles {W A : Set ℂ}
    (hW : IsOpen W) (hA : IsOpen A) (hconn : IsPreconnected A)
    (hmeet : (A ∩ W).Nonempty)
    (hcircles : ∀ p ∈ frontier W ∩ A, ∀ ε > 0, ∃ s ∈ Ioo 0 ε, sphere p s ⊆ W) :
    A ⊆ closure W := by
  intro x hx
  by_contra hxW
  let V := A \ closure W
  let C := connectedComponentIn V x
  have hV : IsOpen V := hA.sdiff isClosed_closure
  have hxC : x ∈ C := mem_connectedComponentIn ⟨hx, hxW⟩
  have hC : IsOpen C := hV.connectedComponentIn
  have hCV : C ⊆ V := connectedComponentIn_subset _ _
  obtain ⟨p, hpCl, hpA, hpC⟩ : ∃ p ∈ closure C, p ∈ A ∧ p ∉ C := by
    by_contra! hnone
    have hsub : A ⊆ C := hconn.subset_of_closure_inter_subset hC
      ⟨x, hx, hxC⟩ (fun p hp => hnone p hp.1 hp.2)
    obtain ⟨y, hyA, hyW⟩ := hmeet
    exact (hCV (hsub hyA)).2 (subset_closure hyW)
  have hpWcl : p ∈ closure W := by
    by_contra hn
    let C' := connectedComponentIn V p
    have hpC' : p ∈ C' := mem_connectedComponentIn ⟨hpA, hn⟩
    obtain ⟨y, hyC', hyC⟩ := _root_.mem_closure_iff.mp hpCl C'
      (hV.connectedComponentIn (x := p)) hpC'
    have he : C = C' := (connectedComponentIn_eq hyC).trans (connectedComponentIn_eq hyC').symm
    exact hpC (he.symm ▸ hpC')
  have hfront : p ∈ frontier W := by
    rw [hW.frontier_eq]
    refine ⟨hpWcl, ?_⟩
    intro hpW
    obtain ⟨y, hyW, hyC⟩ := _root_.mem_closure_iff.mp hpCl W hW hpW
    exact (hCV hyC).2 (subset_closure hyW)
  have hxp : 0 < dist x p := dist_pos.mpr (fun h => hpC (h ▸ hxC))
  obtain ⟨s, hs, hsW⟩ := hcircles p ⟨hfront, hpA⟩ (dist x p) hxp
  obtain ⟨y, hyB, hyC⟩ := _root_.mem_closure_iff.mp hpCl (ball p s)
    isOpen_ball (mem_ball_self hs.1)
  have hdistC : IsPreconnected ((fun z : ℂ => dist z p) '' C) :=
    isPreconnected_connectedComponentIn.image _ (continuous_id.dist continuous_const).continuousOn
  have hvals := hdistC.Icc_subset (mem_image_of_mem (fun z : ℂ => dist z p) hyC)
    (mem_image_of_mem (fun z : ℂ => dist z p) hxC)
  obtain ⟨q, hqC, hq⟩ := hvals ⟨(mem_ball.mp hyB).le, hs.2.le⟩
  exact (hCV hqC).2 (subset_closure (hsW (mem_sphere.mpr hq)))

/-- If the omitted set is countable, the covering limit extends
holomorphically throughout any connected open region with the stated
no-cluster property. The extension can take omitted values on the frontier. -/
private theorem holomorphic_extension_of_no_cluster {l : Filter ℕ} [l.NeBot]
    {F : ℕ → ℂ → ℂ} {W X A : Set ℂ} {H : ℂ → ℂ} {v : ℂ}
    (hW : IsOpen W) (hA : IsOpen A) (hconn : IsPreconnected A)
    (hmeet : (A ∩ W).Nonempty)
    (hcover : PlaneHolomorphicCover W X H)
    (hconv : HolomorphicConvergesOn l (fun _ => univ) W F H)
    (hEntire : ∀ n, Differentiable ℂ (F n))
    (hv : v ∈ X) (hX : Xᶜ.Countable)
    (hcluster : ∀ p ∈ frontier W ∩ A, ∀ w ∈ X, ∀ t : ℕ → ℂ,
      (∀ n, t n ∈ W) → Tendsto t atTop (𝓝 p) → ¬ Tendsto (H ∘ t) atTop (𝓝 w)) :
    ∃ K, HolomorphicConvergesOn l (fun _ => univ) (W ∪ A) F K ∧ EqOn K H W ∧
      ∀ x ∈ A, K x ∈ X ↔ x ∈ W := by
  have hcircles (p : ℂ) (hp : p ∈ frontier W ∩ A) (ε : ℝ) (hε : 0 < ε) :
      ∃ s ∈ Ioo 0 ε, sphere p s ⊆ W := by
    obtain ⟨s, hs, hB, hS⟩ := exists_circle_in_cover hW (hA.inter isOpen_ball)
      (show p ∈ frontier W ∩ (A ∩ ball p (ε / 2)) from
        ⟨hp.1, hp.2, mem_ball_self (half_pos hε)⟩)
      hcover hv hX (fun q hq => hcluster q ⟨hq.1, hq.2.1⟩)
    have hle : s ≤ ε / 2 := by
      by_contra! hlt
      let q := p + ((ε / 2 : ℝ) : ℂ)
      have hdist : dist q p = ε / 2 := by
        simp [q, dist_eq_norm, hε.le]
      have hq : q ∈ ball p s := mem_ball.mpr (hdist.trans_lt hlt)
      exact hdist.not_lt (mem_ball.mp (hB hq).2)
    exact ⟨s, ⟨hs, hle.trans_lt (half_lt_self hε)⟩, hS⟩
  have hAcl : A ⊆ closure W :=
    closure_contains_of_arbitrarily_small_circles hW hA hconn hmeet hcircles
  have hlocal : ∀ x ∈ W ∪ A, ∃ (V : Set ℂ) (g : ℂ → ℂ),
      IsOpen V ∧ x ∈ V ∧ HolomorphicConvergesOn l (fun _ => univ) V F g := by
    intro x hx
    by_cases hxW : x ∈ W
    · exact ⟨W, H, hW, hxW, hconv⟩
    have hxA : x ∈ A := hx.resolve_left hxW
    have hfront : x ∈ frontier W := by
      rw [hW.frontier_eq]
      exact ⟨hAcl hxA, hxW⟩
    obtain ⟨s, hs, _, hS⟩ := exists_circle_in_cover hW hA ⟨hfront, hxA⟩ hcover hv hX hcluster
    obtain ⟨g, hg⟩ := holomorphic_limit_inside_circle hs hEntire
      (hconv.2.2 (isCompact_sphere x s) hS).2
    exact ⟨ball x s, g, isOpen_ball, mem_ball_self hs, hg⟩
  classical
  let K : ℂ → ℂ := fun x => if h : ∃ w, Tendsto (fun n => F n x) l (𝓝 w)
    then Classical.choose h else 0
  have hEq {V : Set ℂ} {g : ℂ → ℂ}
      (hg : HolomorphicConvergesOn l (fun _ => univ) V F g) : EqOn K g V := by
    intro x hx
    have ht := (hg.2.2 isCompact_singleton (singleton_subset_iff.mpr hx)).2.tendsto_at
      (mem_singleton x)
    have he : ∃ w, Tendsto (fun n => F n x) l (𝓝 w) := ⟨g x, ht⟩
    exact (dite_eq_left he).trans (tendsto_nhds_unique (Classical.choose_spec he) ht)
  have hOpen : IsOpen (W ∪ A) := hW.union hA
  have hloc : TendstoLocallyUniformlyOn F K l (W ∪ A) := by
    apply (tendstoLocallyUniformlyOn_TFAE F K l hOpen).out 3 1 |>.mp
    intro x hx
    obtain ⟨V, g, hV, hxV, hg⟩ := hlocal x hx
    obtain ⟨L, ⟨hLx, hL⟩, hLV⟩ := (compact_basis_nhds x).mem_iff.mp (hV.mem_nhds hxV)
    exact ⟨L, nhdsWithin_le_nhds hLx, (hg.2.2 hL hLV).2.congr_right
      (fun z hz => (hEq hg (hLV hz)).symm)⟩
  have hdiff (x : ℂ) (hx : x ∈ W ∪ A) : DifferentiableAt ℂ K x :=
    ((hloc.differentiableOn (Eventually.of_forall fun n => (hEntire n).differentiableOn)
      hOpen) x hx).differentiableAt (hOpen.mem_nhds hx)
  refine ⟨K, ⟨⟨hOpen, hdiff⟩, hconv.2.1, ?_⟩, hEq hconv, ?_⟩
  · intro L hL hLV
    exact ⟨Eventually.of_forall fun _ => subset_univ _, (tendstoLocallyUniformlyOn_iff_forall_isCompact hOpen).mp hloc L hLV hL⟩
  · intro x hx
    constructor
    · intro hxX
      by_contra hxW
      have hfront : x ∈ frontier W := by
        rw [hW.frontier_eq]
        exact ⟨hAcl hx, hxW⟩
      obtain ⟨t, htW, ht⟩ := mem_closure_iff_seq_limit.mp (hAcl hx)
      apply hcluster x ⟨hfront, hx⟩ (K x) hxX t htW ht
      refine ((hdiff x (mem_union_right W hx)).continuousAt.tendsto.comp ht).congr ?_
      exact fun n => hEq hconv (htW n)
    · intro hxW
      obtain ⟨hmaps, _⟩ := hcover.2.2.1
      rw [hEq hconv hxW]
      exact hmaps hxW

open private holomorphic_rescaled from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRegularLaw

/-- The analytic part of the extension needs only countability at the
chosen cutoff. The extended image through the regular component stays regular
and omits zero, and membership in the original covering domain is detected
by membership of the extended value in the covering base. -/
theorem rescaledIterate_holomorphic_extension_of_no_cluster
    {c : ℂ} {μ : ℂ → ℂ} {U : Limits.FreeUltrafilter} {r : ℕ → ℝ} {i : ℕ → ℕ}
    {W X A : Set ℂ} {H : ℂ → ℂ} {v : ℂ}
    (hMR : MRegime.MRegime c μ) (hr : Scales.IsScale U r)
    (hip : ∀ᶠ n in freeFilter U, 0 < i n)
    (hW : IsOpen W) (hA : IsOpen A) (hconn : IsPreconnected A)
    (hmeet : (A ∩ W).Nonempty) (hAsub : A ⊆ regularLocus U r μ)
    (hcover : PlaneHolomorphicCover W X H)
    (hconv : HolomorphicConvergesOn (freeFilter U) (fun _ => univ) W
      (rescaledIterate c r i) H)
    (hv : v ∈ X) (hX : Xᶜ.Countable)
    (hcluster : ∀ p ∈ frontier W ∩ A, ∀ w ∈ X, ∀ t : ℕ → ℂ,
      (∀ n, t n ∈ W) → Tendsto t atTop (𝓝 p) → ¬ Tendsto (H ∘ t) atTop (𝓝 w)) :
    ∃ K, HolomorphicConvergesOn (freeFilter U) (fun _ => univ) (W ∪ A)
      (rescaledIterate c r i) K ∧ EqOn K H W ∧
      MapsTo K A (regularLocus U r μ) ∧
      (∀ x ∈ A, K x ≠ 0) ∧
      (∀ x ∈ A, K x ∈ X ↔ x ∈ W) ∧ (A \ W).Countable ∧ IsOpen (K '' A) := by
  let : (freeFilter U).NeBot := U.1.neBot
  obtain ⟨K, hK, hEq, hbase⟩ := holomorphic_extension_of_no_cluster hW hA hconn hmeet
    hcover hconv (fun n x => (holomorphic_rescaled c r i n).2 x (mem_univ x))
    hv hX hcluster
  have hSub : A ⊆ W ∪ A := subset_union_right
  have hKA : HolomorphicConvergesOn (freeFilter U) (fun _ => univ) A
      (rescaledIterate c r i) K :=
    ⟨⟨hA, fun x hx => hK.1.2 x (hSub hx)⟩, hK.2.1,
      fun _ hL hLA => hK.2.2 hL (hLA.trans hSub)⟩
  obtain ⟨x, hx, y, hy, hne⟩ := plane_cover_ne_on_open hcover
    (hA.inter hW) inter_subset_right hmeet
  have hnc : ∃ x ∈ A, ∃ y ∈ A, K x ≠ K y :=
    ⟨x, hx.1, y, hy.1, fun h => hne ((hEq hx.2).symm.trans (h.trans (hEq hy.2)))⟩
  have hdom : D12Complex.IsDomain A := ⟨⟨x, hx.1⟩, hA, hconn⟩
  have htransport := rescaledIterate_preserves_regularField c U r i (Julia.J c) A μ K
    hMR.1.1 hr hMR.1.2.2.2 hdom hnc hKA
  have hOmit : ∀ᶠ n in freeFilter U, ∀ z ∈ (univ : Set ℂ),
      rescaledIterate c r i n z ≠ 0 := by
    filter_upwards [hip] with n hn z _
    exact div_ne_zero (iterate_ne_zero hMR.1.1 hn _)
      (Complex.ofReal_ne_zero.mpr (hr.1 n).ne')
  have hd : DifferentiableOn ℂ K A := fun x hx => (hKA.1.2 x hx).differentiableWithinAt
  have hAna : AnalyticOnNhd ℂ K A := hd.analyticOnNhd hA
  have hOpenImage : IsOpen (K '' A) := by
    rcases hAna.is_constant_or_isOpen hconn with hconst | hopen
    · obtain ⟨w, hw⟩ := hconst
      exact False.elim (hnc.elim fun x ⟨hx, y, hy, hne⟩ => hne ((hw x hx).trans (hw y hy).symm))
    · exact hopen A Subset.rfl hA
  have hcount : (A \ W).Countable := by
    have hfib (w : ℂ) : (A ∩ K ⁻¹' {w}).Countable := by
      apply IsLindelof.of_coe.countable_of_isDiscrete
      rcases hAna.eqOn_or_eventually_ne_of_preconnected
        (g := fun _ => w) (fun _ _ => analyticAt_const) hconn with heq | hne
      · exact False.elim (hnc.elim fun x ⟨hx, y, hy, hxy⟩ =>
          hxy ((heq hx).trans (heq hy).symm))
      · simpa only [inter_comm, preimage, mem_singleton_iff] using
          (isDiscrete_of_codiscreteWithin (s := {x | K x = w}) hne)
    apply (hX.biUnion fun w _ => hfib w).mono
    intro x hx
    exact mem_biUnion (fun hk => hx.2 ((hbase x hx.1).mp hk))
      ⟨hx.1, mem_singleton (K x)⟩
  refine ⟨K, hK, hEq, fun x hx => (htransport.2.1 x hx).mp (hAsub hx), ?_, hbase, hcount, hOpenImage⟩
  rcases omitted_moving_value_ultralimit U (fun _ => univ) A (rescaledIterate c r i)
    K (fun _ => 0) 0 hdom hKA tendsto_const_nhds hOmit with hne | hzero
  · exact hne
  · exact False.elim (hnc.elim fun x ⟨hx, y, hy, hne⟩ =>
      hne ((hzero hx).trans (hzero hy).symm))

private theorem disjoint_of_no_isolated_points_in_open {V S : Set ℂ}
    (hV : IsOpen V) (hS : IsClosed S) (hcount : S.Countable)
    (hacc : ∀ w ∈ V ∩ S, AccPt w (𝓟 S)) : Disjoint V S := by
  rw [Set.disjoint_left]
  intro w hwV hwS
  have hpre : Preperfect (V ∩ S) := fun q hq =>
    (hacc q hq).nhds_inter (hV.mem_nhds hq.1)
  have hcl : closure (V ∩ S) ⊆ S := closure_minimal inter_subset_right hS
  obtain ⟨f, hf, _, hinj⟩ :=
    hpre.perfect_closure.exists_nat_bool_injection ⟨w, subset_closure ⟨hwV, hwS⟩⟩
  let : Countable S := hcount.to_subtype
  let g : (ℕ → Bool) → S := fun x => ⟨f x, hcl (hf (mem_range_self x))⟩
  have hg : Function.Injective g := fun _ _ he => hinj (congrArg Subtype.val he)
  let : Countable (ℕ → Bool) := hg.countable
  obtain ⟨a, ha⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := ha (fun k => !(a k k))
  have hdiag := congrFun hn n
  cases h : a n n <;> simp [h] at hdiag

/-- If membership in the covering source is detected by the image avoiding a
closed countable set, any failure of containment produces an isolated
omitted value in the open image. -/
theorem isolated_omitted_value_of_not_subset {A W S : Set ℂ} {K : ℂ → ℂ}
    (hS : IsClosed S) (hcount : S.Countable) (hopen : IsOpen (K '' A))
    (hbase : ∀ x ∈ A, K x ∉ S ↔ x ∈ W) (hfail : ¬ A ⊆ W) :
    ∃ x ∈ A, x ∉ W ∧ K x ∈ S ∧ ¬ AccPt (K x) (𝓟 S) := by
  obtain ⟨p, hpA, hpW⟩ := not_subset.mp hfail
  have hpS : K p ∈ S := by
    by_contra hp
    exact hpW ((hbase p hpA).mp hp)
  by_contra! hn
  have hacc : ∀ w ∈ (K '' A) ∩ S, AccPt w (𝓟 S) := by
    rintro _ ⟨⟨x, hx, rfl⟩, hxS⟩
    exact hn x hx (fun hxW => (hbase x hx).mpr hxW hxS) hxS
  exact Set.disjoint_left.mp (disjoint_of_no_isolated_points_in_open hopen hS hcount hacc)
    (mem_image_of_mem K hpA) hpS

end YeChenExp
