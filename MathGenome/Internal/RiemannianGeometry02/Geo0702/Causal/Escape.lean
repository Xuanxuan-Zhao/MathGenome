import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.Escape
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.ArcLength
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.CompactLength
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.TimeFunctions
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.AuxMetric
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

namespace Geo0702.Causal.Escape

open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.TangentData
open SmoothManifolds.TangentBundleData
open P202.MetricData P202.CurveData P202.CompleteExponentialData
open P202.ConnectionData P202.GeodesicData
open Specs.Geo0702.Causal.NormalData
open Specs.Geo0702.Causal.Conventions Specs.Geo0702.Causal.GlobalHyperbolicity
open Specs.Geo0702.Causal.ArcLength Specs.Geo0702.Causal.ArcRules
open Specs.Geo0702.Causal.Escape
open Set Filter Function MeasureTheory Topology
open scoped Topology

open private log_self from MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.EndpointCriterion
open private lengthDistance_metric from MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.AuxiliaryLength
open private locallyLipschitz_congr causal_velocity_congr join_right future_smul reverseOrientation from MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.ArcRules

universe u v

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
  {X : Spacetime S} {c d : ℝ → M} {I : Set ℝ} {a : ℝ}

private theorem continuousOn_of_compact_intervals {Y : Type v} [TopologicalSpace Y]
    {f : ℝ → Y} (h : ∀ u ∈ I, ∀ v ∈ I, u ≤ v → ContinuousOn f (Icc u v)) :
    ContinuousOn f I := by
  intro t ht
  obtain ⟨u, hu, hut, hU⟩ : ∃ u ∈ I, u ≤ t ∧ Ici u ∈ 𝓝[I] t := by
    by_cases H : ∃ u ∈ I, u < t
    · obtain ⟨u, hu, hut⟩ := H
      exact ⟨u, hu, hut.le, nhdsWithin_le_nhds (Ici_mem_nhds hut)⟩
    · exact ⟨t, ht, le_rfl, mem_of_superset self_mem_nhdsWithin
        (fun u hu => le_of_not_gt fun hut => H ⟨u, hu, hut⟩)⟩
  obtain ⟨v, hv, htv, hV⟩ : ∃ v ∈ I, t ≤ v ∧ Iic v ∈ 𝓝[I] t := by
    by_cases H : ∃ v ∈ I, t < v
    · obtain ⟨v, hv, htv⟩ := H
      exact ⟨v, hv, htv.le, nhdsWithin_le_nhds (Iic_mem_nhds htv)⟩
    · exact ⟨t, ht, le_rfl, mem_of_superset self_mem_nhdsWithin
        (fun v hv => le_of_not_gt fun htv => H ⟨v, hv, htv⟩)⟩
  exact (h u hu v hv (hut.trans htv) t ⟨hut, htv⟩).mono_of_mem_nhdsWithin (inter_mem hU hV)

private theorem causal_congr {g : LorentzMetric S} {o : TimeOrientation g} {u v : ℝ}
    (hc : IsFutureCausalOn o c u v) (he : EqOn c d (Icc u v)) :
    IsFutureCausalOn o d u v := by
  refine ⟨hc.1, locallyLipschitz_congr hc.2.1 he.symm, ?_⟩
  filter_upwards [hc.2.2, ae_restrict_mem measurableSet_Ioo] with t ht ht'
  exact causal_velocity_congr ht (mem_of_superset (Icc_mem_nhds ht'.1 ht'.2) he)

/-- Using interval integrals gives a signed length parameter on either side of the anchor. -/
private theorem global_length_clock (h : RiemannianMetric S)
    (hc : IsFutureCausalOnInterval X.timeOrientation c I) (ha : a ∈ I) :
    let s := accumulatedLength h c a
    ContinuousOn s I ∧ MonotoneOn s I ∧
    ∀ u ∈ I, ∀ v ∈ I, u ≤ v →
      s v - s u = accumulatedLength h c u v := by
  intro s
  have hArc (u : ℝ) (hu : u ∈ I) (v : ℝ) (hv : v ∈ I) (huv : u ≤ v) :=
    hc.2 u v huv (hc.1.out hu hv)
  have hadd (u : ℝ) (hu : u ∈ I) (v : ℝ) (hv : v ∈ I) (huv : u ≤ v) :
      s v - s u = accumulatedLength h c u v := by
    have hi (t : ℝ) (ht : t ∈ I) : IntervalIntegrable (speed h c) volume a t := by
      by_cases hat : a ≤ t
      · exact (Geo0702.Causal.speeds_intervalIntegrable hat
          (hArc a ha t ht hat).2.1).1 h
      · have hta := le_of_not_ge hat
        exact ((Geo0702.Causal.speeds_intervalIntegrable hta
          (hArc t ht a ha hta).2.1).1 h).symm
    have he := intervalIntegral.integral_add_adjacent_intervals (hi u hu).symm (hi v hv)
    rw [intervalIntegral.integral_symm a u] at he
    change (∫ r in a..v, speed h c r) - (∫ r in a..u, speed h c r) =
      (∫ r in u..v, speed h c r)
    linarith
  refine ⟨continuousOn_of_compact_intervals (fun u hu v hv huv => ?_), ?_, hadd⟩
  · obtain ⟨e, hf⟩ := ArcLength.length_factorization X h c u v (hArc u hu v hv huv)
    have hs : EqOn (fun t => s u + accumulatedLength h c u t) s (Icc u v) := by
      intro t ht
      linarith [hadd u hu t (hc.1.out hu hv ht) ht.1]
    exact (continuousOn_const.add hf.2.1).congr (fun t ht => (hs ht).symm)
  · intro u hu v hv huv
    obtain ⟨e, hf⟩ := ArcLength.length_factorization X h c u v (hArc u hu v hv huv)
    linarith [hf.1, hadd u hu v hv huv]

/-- Compact arclength representatives determine a single curve on the clock image. -/
private theorem reparametrize_interval (h : RiemannianMetric S)
    (hc : IsFutureCausalOnInterval X.timeOrientation c I) (ha : a ∈ I) :
    let s := accumulatedLength h c a
    let L := s '' I
    ContinuousOn s I ∧ MonotoneOn s I ∧
    ∃ d : ℝ → M, EqOn c (d ∘ s) I ∧
      IsFutureCausalOnInterval X.timeOrientation d L ∧
      ∀ x ∈ L, ∀ y ∈ L, lengthDistance h (d x) (d y) ≤ |x - y| := by
  classical
  intro s L
  let : ConnectedSpace M := X.connected
  obtain ⟨hs, hm, hadd⟩ := global_length_clock h hc ha
  change ContinuousOn s I at hs
  change MonotoneOn s I at hm
  change (∀ u ∈ I, ∀ v ∈ I, u ≤ v → s v - s u = accumulatedLength h c u v) at hadd
  have hI : IsPreconnected I := hc.1.isPreconnected
  have hL : OrdConnected L := (hI.image _ hs).ordConnected
  have hdistance (u : ℝ) (hu : u ∈ I) (v : ℝ) (hv : v ∈ I) :
      lengthDistance h (c u) (c v) ≤ |s u - s v| := by
    suffices ford : ∀ x ∈ I, ∀ y ∈ I, x ≤ y →
        lengthDistance h (c x) (c y) ≤ s y - s x by
      rcases le_total u v with huv | hvu
      · rw [abs_of_nonpos (sub_nonpos.mpr (hm hu hv huv)), neg_sub]
        exact ford u hu v hv huv
      · rw [abs_of_nonneg (sub_nonneg.mpr (hm hv hu hvu))]
        obtain ⟨m, _, hdist⟩ := lengthDistance_metric h
        let : MetricSpace M := m
        rw [← hdist, dist_comm (c u) (c v), hdist]
        exact ford v hv u hu hvu
    intro x hx y hy hxy
    have hxy' := hc.1.out hx hy
    rw [hadd x hx y hy hxy]
    exact Geo0702.Causal.distance_le_integral_speed h (hc.2 x y hxy hxy').2.1
      x ⟨le_rfl, hxy⟩ y ⟨hxy, le_rfl⟩ hxy
  let d (x : ℝ) : M := if hx : x ∈ L then c (Classical.choose hx) else c a
  have he : EqOn c (d ∘ s) I := by
    intro t ht
    have hm' : s t ∈ L := mem_image_of_mem s ht
    dsimp [Function.comp, d]
    rw [dite_eq_left hm']
    have hchoose := Classical.choose_spec hm'
    obtain ⟨m, _, hdist⟩ := lengthDistance_metric h
    have hzero := hdistance t ht _ hchoose.1
    rw [hchoose.2, sub_self, abs_zero, ← hdist] at hzero
    let : MetricSpace M := m
    exact dist_le_zero.mp hzero
  refine ⟨hs, hm, d, he, ⟨hL, ?_⟩, ?_⟩
  · intro x y hxy hsub
    obtain ⟨u, hu, hux⟩ := hsub (left_mem_Icc.mpr hxy)
    obtain ⟨v, hv, hvy⟩ := hsub (right_mem_Icc.mpr hxy)
    obtain ⟨u, v, hu, hv, hux, hvy, huv⟩ :
        ∃ u v : ℝ, u ∈ I ∧ v ∈ I ∧ s u = x ∧ s v = y ∧ u ≤ v := by
      by_cases huv : u ≤ v
      · exact ⟨u, v, hu, hv, hux, hvy, huv⟩
      · have h : y = x := le_antisymm (hvy ▸ hux ▸ hm hv hu (le_of_not_ge huv)) hxy
        exact ⟨u, u, hu, hu, hux, hux.trans h.symm, le_rfl⟩
    obtain ⟨e, hf, hcausal, _⟩ :=
      ArcLength.arc_length_reparametrization X h c u v (hc.2 u v huv (hc.1.out hu hv))
    have hlen : accumulatedLength h c u v = y - x := by rw [← hadd u hu v hv huv, hux, hvy]
    have h1 := hcausal
    rw [hlen] at h1
    have h2 : IsFutureCausalOn X.timeOrientation (fun t => e (1 * t + -x)) x y :=
      (Geo0702.Causal.causal_affine hxy zero_lt_one (by simpa [sub_eq_add_neg] using h1)).1
    refine causal_congr h2 ?_
    intro t ht
    have hm' : 1 * t + -x ∈ Icc 0 (accumulatedLength h c u v) := by
      rw [hlen]
      constructor <;> linarith [ht.1, ht.2]
    have himg := (hf.2.2.2.2.1 u ⟨le_rfl, huv⟩ v ⟨huv, le_rfl⟩ huv).1
    have hz0 : accumulatedLength h c u u = 0 := intervalIntegral.integral_same
    rw [hz0] at himg
    obtain ⟨z, hz, hzt⟩ := himg.symm ▸ hm'
    have hzI := hc.1.out hu hv hz
    have hst : s z = t := by linarith [hadd u hu z hzI hz.1]
    have hz' := hf.2.2.2.1 hz
    change c z = e (accumulatedLength h c u z) at hz'
    rw [hzt] at hz'
    have hz'' := he hzI
    change c z = d (s z) at hz''
    rw [hst] at hz''
    exact hz'.symm.trans hz''
  · rintro x ⟨u, hu, rfl⟩ y ⟨v, hv, rfl⟩
    rw [← show c u = d (s u) from he hu, ← show c v = d (s v) from he hv]
    exact hdistance u hu v hv

/-- A bounded Lipschitz clock image acquires its right endpoint when the tail is compact. -/
private theorem adjoin_right_endpoint (h : RiemannianMetric S) {L : Set ℝ}
    (hL : L.Nonempty) (hB : BddAbove L)
    (hd : IsFutureCausalOnInterval X.timeOrientation d L)
    (hLip : ∀ x ∈ L, ∀ y ∈ L, lengthDistance h (d x) (d y) ≤ |x - y|)
    {K : Set M} (hK : IsCompact K) (hTail : sSup L ∉ L → ∀ᶠ t in 𝓝[L] (sSup L), d t ∈ K) :
    ∃ e : ℝ → M, EqOn d e L ∧ IsFutureCausalOnInterval X.timeOrientation e (insert (sSup L) L) := by
  classical
  let b := sSup L
  by_cases hb : b ∈ L
  · exact ⟨d, fun _ _ => rfl, by rwa [insert_eq_of_mem hb]⟩
  let : ConnectedSpace M := X.connected
  obtain ⟨metric, htop, hdist⟩ := lengthDistance_metric h
  let : MetricSpace M := metric
  have hKm : @IsCompact M metric.toUniformSpace.toTopologicalSpace K := by rwa [htop]
  have hTm : ∀ᶠ t in 𝓝[L] b, d t ∈ K := hTail hb
  let hne : NeBot (𝓝[L] b) := mem_closure_iff_nhdsWithin_neBot.mp (csSup_mem_closure hL hB)
  have hC : Cauchy (map d (𝓝[L] b)) := by
    refine Metric.uniformity_basis_dist.cauchy_iff.mpr ⟨hne.map _, ?_⟩
    intro ε hε
    let A := L ∩ Metric.ball b (ε / 2)
    have hA : A ∈ 𝓝[L] b :=
      inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Metric.ball_mem_nhds _ (by positivity)))
    refine ⟨d '' A, show d ⁻¹' (d '' A) ∈ 𝓝[L] b from
      mem_of_superset hA (fun _ hx => mem_image_of_mem d hx), ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    change dist (d x) (d y) < ε
    rw [hdist]
    have hxy : dist x y ≤ dist x b + dist y b := by
      simpa only [dist_comm b y] using dist_triangle x b y
    exact (hLip x hx.1 y hy.1).trans_lt
      (by rw [← Real.dist_eq]; linarith [show dist x b < ε / 2 from hx.2,
        show dist y b < ε / 2 from hy.2])
  obtain ⟨p, hp, hlim⟩ := hKm.isComplete _ hC (le_principal_iff.mpr hTm)
  let e (t : ℝ) := if t = b then p else d t
  have he : EqOn d e L := fun t ht => by
    have htb : t ≠ b := fun h => hb (h ▸ ht)
    simp [e, htb]
  have hbound : ∀ t ∈ L, t ≤ b := fun _ ht => le_csSup hB ht
  have hcross (t : ℝ) (ht : t ∈ L) : dist (d t) p ≤ |t - b| := by
    refine le_of_tendsto_of_tendsto (g := fun r : ℝ => |t - r|) ((show Tendsto (fun _ : ℝ => d t) (𝓝[L] b)
        (@nhds M metric.toUniformSpace.toTopologicalSpace (d t)) from
          @tendsto_const_nhds M metric.toUniformSpace.toTopologicalSpace ℝ (d t) (𝓝[L] b)).dist hlim) ?_ ?_
    · exact ((continuous_const.sub continuous_id).abs.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin (s := L) (a := b)] with q hq
      rw [hdist]
      exact hLip t ht q hq
  have hLip' (x : ℝ) (hx : x ∈ insert b L) (y : ℝ) (hy : y ∈ insert b L) :
      lengthDistance h (e x) (e y) ≤ |x - y| := by
    rw [← hdist]
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · simp
    · rw [show e b = p by simp [e], ← he hy, dist_comm, abs_sub_comm]
      exact hcross y hy
    · rw [show e b = p by simp [e], ← he hx]
      exact hcross x hx
    · rw [← he hx, ← he hy, hdist]
      exact hLip x hx y hy
  have hfill (x : ℝ) (hx : x ∈ L) (t : ℝ) (hxt : x ≤ t) (htb : t < b) : t ∈ L := by
    obtain ⟨y, hy, hty⟩ := exists_lt_of_lt_csSup hL htb
    exact hd.1.out hx hy ⟨hxt, hty.le⟩
  refine ⟨e, he, ⟨⟨?_⟩, ?_⟩⟩
  · intro x hx y hy t ht
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact Or.inl (le_antisymm ht.2 ht.1)
    · exact Or.inl (le_antisymm (ht.2.trans (hbound y hy)) ht.1)
    · rcases ht.2.eq_or_lt with he | hl
      · exact Or.inl he
      · exact Or.inr (hfill x hx t ht.1 hl)
    · exact Or.inr (hd.1.out hx hy ht)
  · intro x y hxy hsub
    refine ⟨hxy, (Geo0702.Causal.charts_iff_distance_lipschitz h e x y).2
      ⟨1, zero_le_one, fun u hu v hv => by simpa using hLip' u (hsub hu) v (hsub hv)⟩, ?_⟩
    have hyb : y ≤ b := by
      rcases hsub (right_mem_Icc.mpr hxy) with rfl | hy
      · exact le_rfl
      · exact hbound y hy
    by_cases hEq : x = y
    · subst y
      simp
    have hxb : x < b := (lt_of_le_of_ne hxy hEq).trans_le hyb
    have hx : x ∈ L := by
      rcases hsub (left_mem_Icc.mpr hxy) with H | H
      · exact False.elim (hxb.ne H)
      · exact H
    -- The velocity test on the interior is covered by compact subarcs ending below the cut.
    let A (q : ℚ) := if x < (q : ℝ) ∧ (q : ℝ) < y then Ioo x (q : ℝ) else ∅
    have hUnion : Ioo x y = ⋃ q : ℚ, A q := by
      ext t
      constructor
      · intro ht
        obtain ⟨q, htq, hqy⟩ := exists_rat_btwn ht.2
        exact mem_iUnion.mpr ⟨q, by simpa [A, ht.1.trans htq, hqy] using
          (show t ∈ Ioo x (q : ℝ) from ⟨ht.1, htq⟩)⟩
      · rintro ht
        obtain ⟨q, hq⟩ := mem_iUnion.mp ht
        by_cases H : x < (q : ℝ) ∧ (q : ℝ) < y
        · have htq : t ∈ Ioo x (q : ℝ) := by simpa [A, H] using hq
          exact ⟨htq.1, htq.2.trans H.2⟩
        · simp [A, H] at hq
    rw [hUnion, ae_restrict_iUnion_iff]
    intro q
    by_cases H : x < (q : ℝ) ∧ (q : ℝ) < y
    · have hsub' : Icc x (q : ℝ) ⊆ L :=
        fun t ht => hfill x hx t ht.1 (ht.2.trans_lt (H.2.trans_le hyb))
      simpa only [A, ite_eq_left H] using
        (causal_congr (hd.2 x q H.1.le hsub') (he.mono hsub')).2.2
    · simp [A, H]

/-- A small nonzero future timelike logarithm supplies a radial continuation. -/
private theorem exists_departing_arc (X : Spacetime S) (h : RiemannianMetric S) (p : M) :
    ∃ f : ℝ → M, IsFutureCausalOn X.timeOrientation f 0 1 ∧ f 0 = p ∧
      ∃ t ∈ Ioo (0 : ℝ) 1, f t ≠ f 1 := by
  obtain ⟨C, F, hC, _, hn⟩ := NormalNeighborhoods.exists_for_metric X h
  obtain ⟨U, N, hp, _, _, _, _⟩ := hn p univ isOpen_univ (mem_univ p)
  let := fiberTopology S p
  obtain ⟨v, hv, hcomp⟩ := X.timeOrientation.component p
  have hvf : v ∈ X.timeOrientation.future p := by
    rw [hcomp]
    exact mem_connectedComponentIn hv
  let V := N.log p '' U
  have hV : V ∈ 𝓝 (0 : TangentSpace S p) := (N.fiberOpen p hp).mem_nhds (N.fiberZero p hp)
  let cover := S.smoothStructure.property.1.1 p
  let E := (tangentStructure S).fiberCoordinates.equiv (Classical.choose cover)
    (Classical.choose_spec cover).1 p (Classical.choose_spec cover).2
  have hE : IsInducing E := ⟨rfl⟩
  have hz : Tendsto (fun r : ℝ => r • v) (𝓝 0) (𝓝 (0 : TangentSpace S p)) := by
    rw [hE.tendsto_nhds_iff]
    have hmap : (E ∘ fun r : ℝ => r • v) = fun r : ℝ => r • E v := by
      funext r
      exact E.map_smul r v
    rw [hmap, map_zero]
    have hcont : Continuous (fun r : ℝ => r • E v) := continuous_id.smul continuous_const
    simpa only [zero_smul] using hcont.continuousAt (x := (0 : ℝ)).tendsto
  have hpos : ∀ᶠ r in 𝓝[Ioi (0 : ℝ)] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, hrv⟩ := (hpos.and ((hz.eventually hV).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨q, hq, he⟩ := hrv
  have hqne : q ≠ p := by
    intro hqp
    subst q
    rw [log_self N hp] at he
    exact (smul_ne_zero hr.ne' hv.1) he.symm
  have hfut : N.log p q ∈ X.timeOrientation.closedFuture p := by
    rw [he]
    exact subset_closure (future_smul hr hvf)
  obtain ⟨hf, _, hstart, hend, _⟩ :=
    LocalReach.radial_connector N X.timeOrientation hC ⟨p, hp⟩ ⟨q, hq⟩ hfut
  refine ⟨_, hf, hstart, ?_⟩
  by_contra! H
  have hc := (hf.2.1.1 0 (by simp)).mono Ioo_subset_Icc_self
  have hconst : ∀ᶠ t in 𝓝[Ioo (0 : ℝ) 1] 0, (F.curve ⟨p, N.log p q⟩ t).1 = q := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (H t ht).trans hend
  let hne : NeBot (𝓝[Ioo (0 : ℝ) 1] 0) :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo zero_ne_one]; simp)
  let : T2Space M := S.topologicalManifold.hausdorff
  have hlimit := tendsto_nhds_unique_of_eventuallyEq hc tendsto_const_nhds hconst
  exact hqne (hlimit.symm.trans hstart)

private theorem extend_from_clock (h : RiemannianMetric S)
    (hc : IsFutureCausalOnInterval X.timeOrientation c I) (ha : a ∈ I)
    (K : Set M) (hK : IsCompact K) (hmap : MapsTo c (I ∩ Ici a) K)
    (B : ℝ) (hB : 0 ≤ B)
    (hlen : ∀ t ∈ I ∩ Ici a, accumulatedLength h c a t ≤ B) :
    HasFutureCausalExtension X c I := by
  let s := accumulatedLength h c a
  let L := s '' I
  obtain ⟨hs, hm, d, he, hd, hLip⟩ := reparametrize_interval h hc ha
  have hsa : s a = 0 := intervalIntegral.integral_same
  have h0 : (0 : ℝ) ∈ L := ⟨a, ha, hsa⟩
  have hne : L.Nonempty := ⟨0, h0⟩
  have hbounded : BddAbove L := by
    refine ⟨B, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    rcases le_total a t with hat | hta
    · exact hlen t ⟨ht, hat⟩
    · exact (hm ht ha hta).trans (hsa.le.trans hB)
  let b := sSup L
  have hle (t : ℝ) (ht : t ∈ L) : t ≤ b := le_csSup hbounded ht
  obtain ⟨e, hde, hE⟩ := adjoin_right_endpoint h hne hbounded hd hLip hK (by
    intro hb
    have hb0 : 0 < b := lt_of_le_of_ne (hle 0 h0) (fun h => hb (show b ∈ L by rwa [← h]))
    filter_upwards [self_mem_nhdsWithin (s := L) (a := b),
      nhdsWithin_le_nhds (Ioi_mem_nhds hb0)] with r hr hr0
    obtain ⟨t, ht, rfl⟩ := hr
    have hat : a ≤ t := le_of_not_ge fun hta => not_lt_of_ge ((hm ht ha hta).trans hsa.le) hr0
    rw [← show c t = d (s t) from he ht]
    exact hmap ⟨ht, hat⟩)
  obtain ⟨f, hf, hf0, v, hv, hvne⟩ := exists_departing_arc X h (e b)
  let f' : ℝ → M := fun t => f (1 * t + -b)
  have hf' : IsFutureCausalOn X.timeOrientation f' b (b + 1) :=
    (Geo0702.Causal.causal_affine (by linarith) zero_lt_one
      (by convert hf using 1 <;> ring)).1
  have hmatch : e b = f' b := by simpa [f'] using hf0.symm
  let J := L ∪ Icc b (b + 1)
  let D := Specs.Geo0702.Causal.ArcRules.join e f' b
  have hbj : b ∈ J := Or.inr ⟨le_rfl, by linarith⟩
  have hleft (t : ℝ) (ht : t ∈ J) (htb : t ≤ b) : t ∈ insert b L := by
    rcases ht with ht | ht
    · exact Or.inr ht
    · exact Or.inl (le_antisymm htb ht.1)
  have hright (t : ℝ) (ht : t ∈ J) (hbt : b ≤ t) : t ∈ Icc b (b + 1) := by
    rcases ht with ht | ht
    · exact ⟨hbt, (hle t ht).trans (by linarith)⟩
    · exact ht
  have hJ : OrdConnected J := by
    constructor
    intro x hx y hy t ht
    rcases le_total t b with htb | hbt
    · have hx' := hleft x hx (ht.1.trans htb)
      have hmin : min y b ∈ insert b L := by
        by_cases hyb : y ≤ b
        · rw [min_eq_left hyb]; exact hleft y hy hyb
        · rw [min_eq_right (le_of_not_ge hyb)]; exact mem_insert _ _
      have hin := hE.1.out hx' hmin (show t ∈ Icc x (min y b) from
        ⟨ht.1, le_min ht.2 htb⟩)
      exact hin.elim (fun h => h ▸ hbj) Or.inl
    · exact Or.inr ⟨hbt, ht.2.trans (hright y hy (hbt.trans ht.2)).2⟩
  have hD : IsFutureCausalOnInterval X.timeOrientation D J := by
    refine ⟨hJ, fun x y hxy hsub => ?_⟩
    by_cases hyb : y ≤ b
    · exact causal_congr (hE.2 x y hxy (fun t ht => hleft t (hsub ht) (ht.2.trans hyb)))
        (fun t ht => by simp [D, Specs.Geo0702.Causal.ArcRules.join, ht.2.trans hyb])
    by_cases hbx : b ≤ x
    · exact causal_congr (Geo0702.Causal.causal_restrict hf' hbx hxy
        (hright y (hsub (right_mem_Icc.mpr hxy)) (hbx.trans hxy)).2)
        (fun t ht => (join_right hmatch
          (show t ∈ Icc b (b + 1) from hright t (hsub ht) (hbx.trans ht.1))).symm)
    · exact Geo0702.Causal.causal_join
        (hE.2 x b (le_of_not_ge hbx) (fun t ht =>
          hleft t (hsub ⟨ht.1, ht.2.trans (le_of_not_ge hyb)⟩) ht.2))
        (Geo0702.Causal.causal_restrict hf' le_rfl (le_of_not_ge hyb)
          (hright y (hsub (right_mem_Icc.mpr hxy)) (le_of_not_ge hyb)).2) hmatch
  have hDL (t : ℝ) (ht : t ∈ L) : D t = d t := by
    simpa [D, Specs.Geo0702.Causal.ArcRules.join, hle t ht] using (hde ht).symm
  have htrace : SameOrientedCurve c I D L := by
    let α : I → L := fun t => ⟨s t, mem_image_of_mem s t.property⟩
    have hdcont : ContinuousOn d L := continuousOn_of_compact_intervals fun x hx y hy hxy =>
      (hd.2 x y hxy (hd.1.out hx hy)).2.1.1
    refine ⟨L, hd.1, fun t => d t, α, id, continuousOn_iff_continuous_domRestrict.mp hdcont,
      (continuousOn_iff_continuous_domRestrict.mp hs).subtype_mk _, ?_, ?_,
      continuous_id, monotone_id, surjective_id, ?_, fun t => hDL t t.property⟩
    · intro x y hxy
      exact hm x.property y.property hxy
    · rintro ⟨t, u, hu, rfl⟩
      exact ⟨⟨u, hu⟩, rfl⟩
    · exact fun t => he t.property
  refine ⟨D, J, b, hD, hbj, ?_, b + v, Or.inr ⟨by linarith [hv.1], by linarith [hv.2]⟩,
    b + 1, Or.inr ⟨by linarith, le_rfl⟩, by linarith [hv.1], by linarith [hv.2], ?_⟩
  · by_cases hb : b ∈ L
    · right
      have hset : J ∩ Iic b = L := by
        ext t
        constructor
        · rintro ⟨ht | ht, htb⟩
          · exact ht
          · exact (le_antisymm htb ht.1).symm ▸ hb
        · exact fun ht => ⟨Or.inl ht, hle t ht⟩
      rwa [hset]
    · left
      have hset : J ∩ Iio b = L := by
        ext t
        constructor
        · rintro ⟨ht | ht, htb⟩
          · exact ht
          · exact False.elim ((not_lt_of_ge ht.1) htb)
        · exact fun ht => ⟨Or.inl ht, lt_of_le_of_ne (hle t ht) (fun h => hb (h ▸ ht))⟩
      rwa [hset]
  · simpa only [D, Specs.Geo0702.Causal.ArcRules.join, ite_eq_right (show ¬ b + v ≤ b by linarith [hv.1]),
      ite_eq_right (show ¬ b + 1 ≤ b by linarith), f'] using
      (show f (1 * (b + v) + -b) ≠ f (1 * (b + 1) + -b) by
        convert hvne using 2 <;> ring)

theorem futureExtensionOfCompactTail : FutureExtensionOfCompactTail.{u} := by
  intro n M inst S X hX c I hc a ha K hK hmap
  obtain ⟨h⟩ := Geo0702.exists_riemannianMetric S
  obtain ⟨B, hB, hlen⟩ := Geo0702.Causal.compactLengthBound X hX.1 h K hK
  apply extend_from_clock h hc ha K hK hmap B hB
  intro t ht
  exact hlen c a t (hc.2 a t ht.2 (hc.1.out ha ht.1))
    (fun u hu => hmap ⟨hc.1.out ha ht.1 hu, hu.1⟩)

private theorem causal_reflection {g : LorentzMetric S} {o : TimeOrientation g} {u v : ℝ}
    (hc : IsFutureCausalOn o c (-v) (-u)) :
    let f := fun t : ℝ => c (-t)
    IsFutureCausalOn (reverseOrientation o) f u v ∧
      ∀ h : RiemannianMetric S, accumulatedLength h f u v = accumulatedLength h c (-v) (-u) := by
  intro f
  obtain ⟨op, hop, hr⟩ := Geo0702.Causal.causal_reverse o
  have H : op = reverseOrientation o := by
    have hh : op.future = (reverseOrientation o).future := funext hop
    generalize reverseOrientation o = oq at hh ⊢
    cases op
    cases oq
    cases hh
    rfl
  subst op
  have hr := hr hc
  have huv : u ≤ v := by linarith [hc.1]
  have h1 : 1 * u + (-v + -u) = -v := by ring
  have h2 : 1 * v + (-v + -u) = -u := by ring
  have hA := Geo0702.Causal.causal_affine huv zero_lt_one
    (m := 1) (k := -v + -u) (by rw [h1, h2]; exact hr.1)
  have he : (fun t : ℝ => c (-v + -u - (1 * t + (-v + -u)))) = f := by
    funext t
    congr 1
    ring
  rw [he] at hA
  refine ⟨hA.1, fun h => ?_⟩
  exact (by simpa only [accumulatedLength, h1, h2] using hA.2.2 h :
    accumulatedLength h f u v = accumulatedLength h (fun t => c (-v + -u - t)) (-v) (-u)).trans
    (hr.2.2 h)

private theorem reverse_twice {g : LorentzMetric S} (o : TimeOrientation g) :
    reverseOrientation (reverseOrientation o) = o := by
  suffices h : (reverseOrientation (reverseOrientation o)).future = o.future by
    generalize reverseOrientation (reverseOrientation o) = o' at h ⊢
    cases o'
    cases o
    cases h
    rfl
  funext p
  ext v
  change -(-v) ∈ o.future p ↔ v ∈ o.future p
  exact (congrArg (fun w : TangentSpace S p => w ∈ o.future p) (neg_neg v)).to_iff

private def reflected (I : Set ℝ) : Set ℝ := (fun t => -t) ⁻¹' I

private theorem ordConnected_reflected (h : OrdConnected I) : OrdConnected (reflected I) :=
  ⟨fun _ hx _ hy _ ht => h.out hy hx ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩⟩

private theorem interval_reflection {g : LorentzMetric S} {o : TimeOrientation g}
    (hc : IsFutureCausalOnInterval o c I) :
    IsFutureCausalOnInterval (reverseOrientation o) (fun t => c (-t)) (reflected I) := by
  refine ⟨ordConnected_reflected hc.1, fun x y hxy hsub => ?_⟩
  exact (causal_reflection (hc.2 (-y) (-x) (neg_le_neg hxy) (fun t ht => by
    have h := hsub (show -t ∈ Icc x y from ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    simpa [reflected] using h))).1

private def reflectSubtype (I : Set ℝ) (t : reflected I) : I := ⟨-t, t.property⟩

private theorem reflectSubtype_continuous (I : Set ℝ) : Continuous (reflectSubtype I) :=
  continuous_subtype_val.neg.subtype_mk _

private theorem reflectSubtype_surjective (I : Set ℝ) : Surjective (reflectSubtype I) := by
  intro t
  refine ⟨⟨-t, ?_⟩, Subtype.ext (neg_neg t.val)⟩
  simp [reflected]

private theorem trace_reflected {J : Set ℝ} (h : SameOrientedCurve c I d J) :
    SameOrientedCurve (fun t => c (-t)) (reflected I) (fun t => d (-t)) (reflected J) := by
  obtain ⟨L, hL, e, α, β, he, hα, hmα, hsurα, hβ, hmβ, hsurβ, hc, hd⟩ := h
  let R (t : L) : reflected L := ⟨-t, by simp [reflected]⟩
  have hR : Continuous R := continuous_subtype_val.neg.subtype_mk _
  have hRsur : Surjective R := fun t => ⟨reflectSubtype L t, Subtype.ext (neg_neg t.val)⟩
  refine ⟨reflected L, ordConnected_reflected hL, e ∘ reflectSubtype L,
    R ∘ α ∘ reflectSubtype I, R ∘ β ∘ reflectSubtype J,
    he.comp (reflectSubtype_continuous L),
    hR.comp (hα.comp (reflectSubtype_continuous I)), ?_, hRsur.comp (hsurα.comp (reflectSubtype_surjective I)),
    hR.comp (hβ.comp (reflectSubtype_continuous J)), ?_, hRsur.comp (hsurβ.comp (reflectSubtype_surjective J)),
    ?_, ?_⟩
  · intro x y hxy
    change -(α (reflectSubtype I x)).val ≤ -(α (reflectSubtype I y)).val
    exact neg_le_neg (show (α (reflectSubtype I y)).val ≤ (α (reflectSubtype I x)).val from
      hmα (show reflectSubtype I y ≤ reflectSubtype I x from neg_le_neg (show x.val ≤ y.val from hxy)))
  · intro x y hxy
    change -(β (reflectSubtype J x)).val ≤ -(β (reflectSubtype J y)).val
    exact neg_le_neg (show (β (reflectSubtype J y)).val ≤ (β (reflectSubtype J x)).val from
      hmβ (show reflectSubtype J y ≤ reflectSubtype J x from neg_le_neg (show x.val ≤ y.val from hxy)))
  · intro t
    simpa [R, reflectSubtype, Function.comp_def] using hc (reflectSubtype I t)
  · intro t
    simpa [R, reflectSubtype, Function.comp_def] using hd (reflectSubtype J t)

theorem pastExtensionOfCompactTail : PastExtensionOfCompactTail.{u} := by
  intro n M inst S X hX c I hc a ha K hK hmap
  let Y : Spacetime S := ⟨X.metric, reverseOrientation X.timeOrientation, X.connected⟩
  let f : ℝ → M := fun t => c (-t)
  have hf : IsFutureCausalOnInterval Y.timeOrientation f (reflected I) := interval_reflection hc
  have ha' : -a ∈ reflected I := by simpa [reflected] using ha
  have hm : MapsTo f (reflected I ∩ Ici (-a)) K :=
    fun t ht => hmap ⟨ht.1, (show -t ≤ a by linarith [show -a ≤ t from ht.2])⟩
  obtain ⟨h⟩ := Geo0702.exists_riemannianMetric S
  obtain ⟨B, hB, hb⟩ := Geo0702.Causal.compactLengthBound X hX.1 h K hK
  have hlen (t : ℝ) (ht : t ∈ reflected I ∩ Ici (-a)) :
      accumulatedLength h f (-a) t ≤ B := by
    have hta : -t ≤ a := by linarith [show -a ≤ t from ht.2]
    have hsub := hc.1.out ht.1 ha
    have hArc := hc.2 (-t) a hta hsub
    have hArc' : IsFutureCausalOn X.timeOrientation c (-t) (-(-a)) := by simpa using hArc
    have href := (causal_reflection hArc').2 h
    rw [neg_neg] at href
    rw [href]
    exact hb c (-t) a hArc (fun u hu => hmap ⟨hsub hu, hu.2⟩)
  obtain ⟨d, J, b, hd, hbJ, htrace, v, hv, w, hw, hbv, hvw, hne⟩ :=
    extend_from_clock (X := Y) h hf ha' K hK hm B hB hlen
  have hd' := interval_reflection hd
  change IsFutureCausalOnInterval (reverseOrientation (reverseOrientation X.timeOrientation))
    (fun t => d (-t)) (reflected J) at hd'
  rw [reverse_twice] at hd'
  refine ⟨fun t => d (-t), reflected J, -b, hd', by simpa [reflected] using hbJ, ?_,
    -w, by simpa [reflected] using hw, -v, by simpa [reflected] using hv,
    neg_lt_neg hvw, neg_lt_neg hbv, by simpa using hne.symm⟩
  have hII : reflected (reflected I) = I := by ext t; simp [reflected]
  rcases htrace with htrace | htrace
  · left
    have hJJ : reflected (J ∩ Iio b) = reflected J ∩ Ioi (-b) := by
      ext t
      change (-t ∈ J ∧ -t < b) ↔ (-t ∈ J ∧ -b < t)
      exact and_congr_right (fun _ => ⟨fun h => by linarith, fun h => by linarith⟩)
    have ht := trace_reflected htrace
    simpa only [f, neg_neg, hII, hJJ] using ht
  · right
    have hJJ : reflected (J ∩ Iic b) = reflected J ∩ Ici (-b) := by
      ext t
      change (-t ∈ J ∧ -t ≤ b) ↔ (-t ∈ J ∧ -b ≤ t)
      exact and_congr_right (fun _ => ⟨fun h => by linarith, fun h => by linarith⟩)
    have ht := trace_reflected htrace
    simpa only [f, neg_neg, hII, hJJ] using ht

end Geo0702.Causal.Escape
