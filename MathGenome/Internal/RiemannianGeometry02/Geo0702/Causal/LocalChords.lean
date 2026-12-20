import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.LocalChords
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.LocalReach
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.NormalNeighborhoods
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.AuxiliaryLength
import Mathlib.Data.EReal.BigOperators
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false

namespace Geo0702.Causal.LocalChords

open SmoothManifolds.AtlasData SmoothManifolds.MaximalFlowData
open P202.ConnectionData P202.GeodesicData P202.MetricData P202.CompleteExponentialData
open Geo0701.PseudoMetricData.Specs (IsLeviCivita)
open Specs.Geo0702.Causal.Conventions Specs.Geo0702.Causal.NormalData
  Specs.Geo0702.Causal.LocalChords
open Set Filter
open scoped Topology

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

private theorem chord_continuousAt {C : Connection (tangentBundle S)}
    {F : CurveFamily (Phase S)} {U : Set M}
    (N : ConvexNormalNeighborhood C F U) (g : LorentzMetric S)
    {p q : M} (hp : p ∈ U) (hq : q ∈ U) :
    ContinuousAt (fun z : M × M => chordLength N g z.1 z.2) (p, q) := by
  have hlog : ContinuousAt (fun z : M × M => (⟨z.1, N.log z.1 z.2⟩ : Phase S)) (p, q) :=
    (N.logSmooth (p, q) ⟨hp, hq⟩).1
  have henergy : ContinuousAt (fun z : M × M =>
      Specs.Geo0702.Causal.NormalData.ConvexNormalNeighborhood.logEnergy
        N g.toPseudoMetric z.1 z.2) (p, q) :=
    ConeTopology.continuousAt_pairing g.toPseudoMetric Prod.fst
      (fun z : M × M => N.log z.1 z.2) (fun z : M × M => N.log z.1 z.2) hlog hlog
  exact Real.continuous_sqrt.continuousAt.comp henergy.neg

theorem chord_continuous : ChordContinuous.{u} := by
  intro n M _ S C F U N g z hz
  exact (chord_continuousAt N g hz.1 hz.2).continuousWithinAt

private theorem exists_finite_cover (X : Spacetime S) (h : RiemannianMetric S)
    {K : Set M} (hK : IsCompact K) :
    ∃ (C : Connection (tangentBundle S)) (F : CurveFamily (Phase S)) (k : ℕ)
      (W : Fin k → ChordNeighborhood X.timeOrientation h C F),
      IsLeviCivita X.metric.toPseudoMetric C ∧ K ⊆ ⋃ i, (W i).small := by
  classical
  let : T2Space M := S.topologicalManifold.hausdorff
  let : LocallyCompactSpace M :=
    SmoothManifolds.TopologicalManifold.locallyCompactSpace S.topologicalManifold
  obtain ⟨C, F, hC, _, hnormal⟩ := NormalNeighborhoods.exists_for_metric X h
  have hpoint (x : M) :
      ∃ W : ChordNeighborhood X.timeOrientation h C F, x ∈ W.small := by
    obtain ⟨U, N, hx, _, htime, _, _⟩ := hnormal x univ isOpen_univ (mem_univ x)
    obtain ⟨V, hV, hxV, hVU, hcompact⟩ :=
      exists_open_between_and_isCompact_closure isCompact_singleton N.isOpen
        (singleton_subset_iff.mpr hx)
    exact ⟨⟨V, U, hV, hcompact, hVU, N, htime⟩, hxV (mem_singleton x)⟩
  choose V hV using hpoint
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x => (V x).small)
    (fun x => (V x).small_open) (fun x _ => mem_iUnion.mpr ⟨x, hV x⟩)
  let e := t.equivFin
  refine ⟨C, F, t.card, fun i => V (e.symm i), hC, ?_⟩
  intro x hx
  obtain ⟨y, hy⟩ := mem_iUnion.mp (ht hx)
  obtain ⟨hyt, hxy⟩ := mem_iUnion.mp hy
  exact mem_iUnion.mpr ⟨e ⟨y, hyt⟩, by simpa using hxy⟩

private theorem dyadic_monotone (m : ℕ) : Monotone (dyadicNode m) := by
  intro i j hij
  exact div_le_div_of_nonneg_right (by exact_mod_cast (show i.val ≤ j.val from hij))
    (by positivity)

private theorem dyadic_first (m : ℕ) : dyadicNode m 0 = 0 := by
  simp [dyadicNode]

private theorem dyadic_last (m : ℕ) : dyadicNode m (Fin.last (2 ^ m)) = 1 := by
  simp [dyadicNode, show (2 : ℝ) ^ m ≠ 0 by positivity]

private theorem dyadic_mem (m : ℕ) (i : Fin (2 ^ m + 1)) :
    dyadicNode m i ∈ Icc (0 : ℝ) 1 := by
  simpa only [dyadic_first, dyadic_last] using
    (show dyadicNode m i ∈ Icc (dyadicNode m 0) (dyadicNode m (Fin.last (2 ^ m))) from
      ⟨dyadic_monotone m (Fin.zero_le i), dyadic_monotone m (Fin.le_last i)⟩)

private theorem dyadic_order (m : ℕ) (i : Fin (2 ^ m)) :
    dyadicNode m i.castSucc ≤ dyadicNode m i.succ :=
  dyadic_monotone m (Nat.le_succ i.val)

private theorem dyadic_width (m : ℕ) (i : Fin (2 ^ m)) :
    dyadicNode m i.succ - dyadicNode m i.castSucc = 1 / (2 : ℝ) ^ m := by
  simp [dyadicNode, Fin.val_succ, Nat.cast_add, add_div]

theorem dyadic_local_bounds : DyadicLocalBounds.{u} := by
  classical
  intro n M _ S X h c hc
  let : ConnectedSpace M := X.connected
  obtain ⟨d, htop, hdist⟩ := P202.Geometry.CompleteExponentialMinimizers.lengthDistance_metric h
  let : MetricSpace M := d.replaceTopology htop.symm
  have hd (p q : M) : dist p q = lengthDistance h p q := hdist p q
  have hcompact : IsCompact (c '' Icc (0 : ℝ) 1) :=
    isCompact_Icc.image_of_continuousOn hc.2.1.1
  obtain ⟨C, F, k, W, hC, hcover⟩ := exists_finite_cover X h hcompact
  refine ⟨C, F, k, W, hC, hcover, ?_⟩
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric
    hcompact (fun i => (W i).small_open) hcover
  obtain ⟨K, hK, hlip⟩ := (charts_iff_distance_lipschitz h c 0 1).mp hc.2.1
  have hpow : Tendsto (fun m : ℕ => (2 : ℝ) ^ m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp (hpow.eventually_gt_atTop (K / δ))
  refine ⟨m₀, ?_⟩
  intro m hm
  let a (i : Fin (2 ^ m)) := dyadicNode m i.castSucc
  let b (i : Fin (2 ^ m)) := dyadicNode m i.succ
  have ha (i : Fin (2 ^ m)) : a i ∈ Icc (0 : ℝ) 1 := dyadic_mem m i.castSucc
  have hb (i : Fin (2 ^ m)) : b i ∈ Icc (0 : ℝ) 1 := dyadic_mem m i.succ
  have hab (i : Fin (2 ^ m)) : a i ≤ b i := dyadic_order m i
  have hsub (i : Fin (2 ^ m)) : Icc (a i) (b i) ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc (ha i).1 (hb i).2
  have hmesh : K / (2 : ℝ) ^ m < δ := by
    have hdpos : 0 < (2 : ℝ) ^ m := by positivity
    have hm' := (div_lt_iff₀ hδ).mp (hm₀ m hm)
    exact (div_lt_iff₀ hdpos).mpr (by simpa [mul_comm] using hm')
  have hsmall (i : Fin (2 ^ m)) :
      ∃ j, MapsTo c (Icc (a i) (b i)) (W j).small := by
    obtain ⟨j, hj⟩ := hball (c (a i)) (mem_image_of_mem c (ha i))
    refine ⟨j, fun t ht => hj (Metric.mem_ball.mpr ?_)⟩
    rw [hd]
    calc
      lengthDistance h (c t) (c (a i)) ≤ K * |t - a i| :=
        hlip t (hsub i ht) (a i) (ha i)
      _ ≤ K * (b i - a i) := by
        rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
        exact mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 _) hK
      _ < δ := by
        rw [show b i - a i = _ from dyadic_width m i, ← mul_div_assoc, mul_one]
        exact hmesh
  choose select hselect using hsmall
  have hnormal (i : Fin (2 ^ m)) :
      MapsTo c (Icc (a i) (b i)) (W (select i)).normal :=
    fun _ ht => (W (select i)).closure_subset (subset_closure (hselect i ht))
  refine ⟨select, ?_, ?_⟩
  · intro i
    have hca := causal_restrict hc (ha i).1 (hab i) (hb i).2
    have hcomp := LocalReach.causal_comparison (W (select i)).data X.timeOrientation
      hC c (a i) (b i) hca (hnormal i)
    exact ⟨hselect i, hcomp.1 _ ⟨hab i, le_rfl⟩⟩
  intro cseq hcseq hconv
  have hpoint (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      Tendsto (fun j => cseq j t) atTop (𝓝 (c t)) :=
    Metric.tendsto_nhds.mpr (fun ε hε => (hconv ε hε).mono (fun j hj => by
      rw [hd]
      exact hj t ht))
  have hstay : ∀ᶠ j in atTop, ∀ i : Fin (2 ^ m),
      MapsTo (cseq j) (Icc (a i) (b i)) (W (select i)).normal := by
    rw [Filter.eventually_all]
    intro i
    let Ui := W (select i)
    obtain ⟨ε, hε, htube⟩ := Ui.compact_closure.exists_thickening_subset_open
      Ui.data.isOpen Ui.closure_subset
    filter_upwards [hconv ε hε] with j hj
    intro t ht
    apply htube
    exact Metric.mem_thickening_iff.mpr
      ⟨c t, subset_closure (hselect i ht), (hd _ _).trans_lt (hj t (hsub i ht))⟩
  let Q (f : ℝ → M) (i : Fin (2 ^ m)) :=
    chordLength (W (select i)).data X.metric (f (a i)) (f (b i))
  have hsum : Tendsto (fun j => ∑ i, Q (cseq j) i) atTop (𝓝 (∑ i, Q c i)) := by
    apply tendsto_finsetSum Finset.univ
    intro i _
    exact (chord_continuousAt (W (select i)).data X.metric
      (hnormal i ⟨le_rfl, hab i⟩) (hnormal i ⟨hab i, le_rfl⟩)).tendsto.comp
      ((hpoint (a i) (ha i)).prodMk_nhds (hpoint (b i) (hb i)))
  have hbound : ∀ᶠ j in atTop,
      Specs.Geo0702.Causal.Conventions.lorentzianLength X.metric.toPseudoMetric (cseq j) 0 1 ≤
        ∑ i, Q (cseq j) i := by
    filter_upwards [hstay] with j hj
    have hcfull : IsFutureCausalOn X.timeOrientation (cseq j)
        (dyadicNode m 0) (dyadicNode m (Fin.last (2 ^ m))) := by
      simpa only [dyadic_first, dyadic_last] using hcseq j
    have hadd := (causal_subdivision_lengths (dyadicNode m) (cseq j)
      (fun _ => cseq j) (dyadic_monotone m) hcfull (fun _ => Set.eqOn_refl _ _)).1
    rw [dyadic_first, dyadic_last] at hadd
    rw [hadd]
    exact Finset.sum_le_sum (fun i _ =>
      (LocalReach.causal_comparison (W (select i)).data X.timeOrientation hC
        (cseq j) (a i) (b i)
        (causal_restrict (hcseq j) (ha i).1 (hab i) (hb i).2) (hj i)).2)
  change _ ≤ ∑ i, (Q c i : EReal)
  rw [← EReal.coe_finsetSum]
  have hlim := (continuous_coe_real_ereal.continuousAt.tendsto.comp hsum).limsup_eq
  exact (limsup_le_limsup (hbound.mono (fun _ hj => EReal.coe_le_coe_iff.mpr hj))).trans_eq hlim

end Geo0702.Causal.LocalChords
