import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ShortLoopHomotopy
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0101
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0107
import MathGenome.Internal.RiemannianGeometry01.Geo0701.FreeLoops
import MathGenome.Internal.RiemannianGeometry01.Geo0701.GeodesicSegments

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Geo0701.ShortLoopHomotopy

open Specs.Geo0701.ShortLoopHomotopy
open SmoothManifolds.AtlasData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.CurveData
  P202.CurveConnectionData P202.GeodesicData P202.CompleteExponentialData P202.ConvexNormalData
open P202.Geometry
open _root_.D13Unified (OpenTimeInterval)
open unitInterval Set Filter
open scoped Topology ENNReal

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}

private theorem small_neighborhoods [CompactSpace M] [ConnectedSpace M]
    (g : RiemannianMetric S) (C : Connection (tangentBundle S))
    (h : ∀ p : M, ∃ U, IsConvexNormalNeighborhood S g C p U) :
    ∃ δ > 0, SmallNeighborhoods g C δ := by
  obtain ⟨d, htop, hd⟩ := C0101.lengthDistance_metric g
  let : MetricSpace M := d.replaceTopology htop.symm
  have hdist (x y : M) : dist x y = lengthDistance g x y := hd x y
  choose U hU using h
  have hcover : (univ : Set M) ⊆ ⋃ p, U p :=
    fun x _ => mem_iUnion.mpr ⟨x, (hU x).2.1⟩
  obtain ⟨ε, hε, hball⟩ := lebesgue_number_lemma_of_metric
    isCompact_univ (fun p => (hU p).1) hcover
  refine ⟨ε / 3, by positivity, ?_⟩
  intro A hA
  by_cases hne : A.Nonempty
  · obtain ⟨x, hx⟩ := hne
    obtain ⟨p, hp⟩ := hball x (mem_univ x)
    refine ⟨p, U p, ?_, hU p⟩
    intro y hy
    apply hp
    rw [Metric.mem_ball, hdist]
    exact (hA y hy x hx).trans_lt (by linarith)
  · obtain ⟨p⟩ := (inferInstance : Nonempty M)
    exact ⟨p, U p, fun x hx => (hne ⟨x, hx⟩).elim, hU p⟩

private theorem extend_minimizer
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
    {x y : M} {γ : PiecewiseC1Curve S 0 1} (hγ : IsMinimizingGeodesic S g C x y γ) :
    ∃ (J : OpenTimeInterval) (q : ℝ → Phase S),
      Icc 0 1 ⊆ J.carrier ∧ IsGeodesicOn S C J.carrier q ∧
      EqOn γ (fun t => (q t).1) (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, tangentNorm g (q t).1 (q t).2 = lengthDistance g x y := by
  obtain ⟨V, hV, htrace⟩ := hγ.2.2.1
  obtain ⟨J, q, hsub, hq, hEq⟩ := GeodesicSegments.extend_closed C V zero_lt_one
    (fun t ht => ParallelTransport.hasVelocityWithinAt_mono (hV t ht).1 (subset_univ _))
    (fun t ht => SecondVariation.hasCovariantDerivativeWithinAt_mono C (hV t ht).2 (subset_univ _))
  have htrace' : EqOn γ (fun t => (q t).1) (Icc 0 1) :=
    fun t ht => (htrace ht).trans (congrArg (fun w : Phase S => w.1) (hEq ht)).symm
  have hlength : length g γ = tangentNorm g (q 0).1 (q 0).2 := by
    simpa [length] using GeodesicCriticalityCorners.geodesic_piece_length_of_eqOn
      g C hC J q hq zero_lt_one hsub γ htrace'
  refine ⟨J, q, hsub, hq, htrace', fun t ht => ?_⟩
  rw [GeodesicIVP.constant_speed S g C hC J q hq t (hsub ht) 0 (hsub (0 : I).property),
    ← hlength]
  exact hγ.2.2.2

theorem connector_exists : connector_existsType.{u} := by
  classical
  intro n M _ _ _ S g
  obtain ⟨C, _, hC, _, _, _, _, hConvex⟩ := C0107.gauss_normal S g
  have hlocal (p : M) : ∃ U, IsConvexNormalNeighborhood S g C p U := by
    obtain ⟨U, _, hU⟩ := hConvex p univ univ_mem
    exact ⟨U, hU⟩
  obtain ⟨δ, hδ, hsmall⟩ := small_neighborhoods g C hlocal
  have hpair (z : ClosePairs g δ) :
      ∃ (p : M) (U : Set M), z.val.1 ∈ U ∧ z.val.2 ∈ U ∧
        IsConvexNormalNeighborhood S g C p U := by
    obtain ⟨d, htop, hd⟩ := C0101.lengthDistance_metric g
    let : MetricSpace M := d.replaceTopology htop.symm
    have hdist (x y : M) : dist x y = lengthDistance g x y := hd x y
    have hdiam : ∀ x ∈ ({z.val.1, z.val.2} : Set M), ∀ y ∈ ({z.val.1, z.val.2} : Set M),
        lengthDistance g x y ≤ 2 * δ := by
      intro x hx y hy
      rw [← hdist]
      have hz : dist z.val.1 z.val.2 ≤ 2 * δ := by rw [hdist]; exact z.property
      rcases (show x = z.val.1 ∨ x = z.val.2 by simpa using hx) with rfl | rfl <;>
        rcases (show y = z.val.1 ∨ y = z.val.2 by simpa using hy) with rfl | rfl
      · simpa using (show 0 ≤ 2 * δ by positivity)
      · exact hz
      · simpa [dist_comm] using hz
      · simpa using (show 0 ≤ 2 * δ by positivity)
    obtain ⟨p, U, hsub, hU⟩ := hsmall _ hdiam
    exact ⟨p, U, hsub (by simp), hsub (by simp), hU⟩
  have hex (z : ClosePairs g δ) :
      ∃ γ : PiecewiseC1Curve S 0 1, IsMinimizingGeodesic S g C z.val.1 z.val.2 γ := by
    obtain ⟨p, U, hx, hy, _, _, _, localSeg, hlocal, _⟩ := hpair z
    obtain ⟨γ, _, hγ⟩ := (hlocal _ hx _ hy).1
    exact ⟨γ, hγ⟩
  choose γ hγ using hex
  let f : ClosePairs g δ × I → M := fun z => γ z.1 z.2
  have hf : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro z
    obtain ⟨p, U, hx, hy, hopen, _, _, localSeg, hlocal, _⟩ := hpair z.1
    let j : ClosePairs g δ × I → ℝ × (M × M) := fun w => (w.2.val, w.1.val)
    have hj : Continuous j :=
      (continuous_subtype_val.comp continuous_snd).prodMk (continuous_subtype_val.comp continuous_fst)
    have hc : ContinuousAt (fun w : ℝ × (M × M) => localSeg w.2.1 w.2.2 w.1) (j z) :=
      ((hlocal _ hx _ hy).2.2.2.2 z.2 z.2.property).1
    apply (hc.comp (hj.continuousAt (x := z))).congr_of_eventuallyEq
    have hn := (hopen.prod hopen).mem_nhds (show z.1.val ∈ U ×ˢ U from ⟨hx, hy⟩)
    have he : ∀ᶠ w in 𝓝 z, w.1.val ∈ U ×ˢ U :=
      (continuous_subtype_val.comp continuous_fst).continuousAt.eventually hn
    filter_upwards [he] with w hw
    exact (hlocal _ hw.1 _ hw.2).2.2.1 _ (hγ w.1) w.2.property
  let connector : C(ClosePairs g δ × I, M) := ⟨f, hf⟩
  refine ⟨C, δ, connector, hC, hδ, hsmall, ?_⟩
  constructor
  · exact fun z => (hγ z).1
  · exact fun z => (hγ z).2.1
  · intro z heq t
    obtain ⟨p, U, hx, hy, _, _, _, localSeg, hlocal, _⟩ := hpair z
    have h := hlocal _ hx _ hy
    exact (h.2.2.1 _ (hγ z) t.property).trans (h.2.2.2.1 heq _ t.property)
  · intro z
    obtain ⟨J, q, hsub, hq, heq, hs⟩ := extend_minimizer g C hC (hγ z)
    exact ⟨γ z, J, q, hγ z, hsub, hq, fun t => ⟨rfl, heq t.property, hs t t.property⟩⟩
  · intro z p U hU hx hy t
    obtain ⟨_, _, _, localSeg, hlocal, _⟩ := hU
    have h := hlocal _ hx _ hy
    change γ z t ∈ U
    rw [h.2.2.1 _ (hγ z) t.property]
    exact h.2.1 _ t.property

theorem close_loops : close_loopsType.{u} := by
  intro n M _ S g C δ connector hδ hc α β h
  let pair (t : I) : ClosePairs g δ := ⟨(α.2 t, β.2 t), (h t).trans (by linarith)⟩
  have hp : Continuous pair := (α.2.continuous.prodMk β.2.continuous).subtype_mk _
  let H : C(I × I, M) :=
    ⟨fun w => connector (pair w.2, w.1),
      connector.continuous.comp ((hp.comp continuous_snd).prodMk continuous_fst)⟩
  refine ⟨H, fun t => hc.source (pair t), fun t => hc.target (pair t), fun s => ?_⟩
  have hpair : pair 0 = pair 1 := Subtype.ext (Prod.ext
    (α.2.source.trans α.2.target.symm) (β.2.source.trans β.2.target.symm))
  change connector (pair 0, s) = connector (pair 1, s)
  rw [hpair]

theorem arc_replacement : arc_replacementType.{u} := by
  intro n M _ S g C δ connector hδ hc a hd p U hU ha
  dsimp only
  let z : ClosePairs g δ := ⟨(a 0, a 1), (hd 0 1).trans (by linarith)⟩
  let b : I → M := fun t => connector (z, t)
  have hb : Continuous b := connector.continuous.comp (continuous_const.prodMk continuous_id)
  have hbU (t : I) : b t ∈ U := hc.stays z hU (ha 0) (ha 1) t
  obtain ⟨_, _, _, localSeg, hlocal, _⟩ := hU
  let j : I × I → ℝ × (M × M) := fun w => (w.1.val, a w.2, b w.2)
  have hj : Continuous j := (continuous_subtype_val.comp continuous_fst).prodMk
    ((a.continuous.comp continuous_snd).prodMk (hb.comp continuous_snd))
  let H : C(I × I, M) := ⟨fun w => localSeg (a w.2) (b w.2) w.1, by
    rw [continuous_iff_continuousAt]
    intro w
    have hc : ContinuousAt (fun v : ℝ × (M × M) => localSeg v.2.1 v.2.2 v.1) (j w) :=
      ((hlocal _ (ha w.2) _ (hbU w.2)).2.2.2.2 w.1 w.1.property).1
    exact hc.comp (hj.continuousAt (x := w))⟩
  refine ⟨H, fun s t => (hlocal _ (ha t) _ (hbU t)).2.1 s s.property, ?_, ?_, ?_⟩
  · intro t
    obtain ⟨γ, heq, hγ⟩ := (hlocal _ (ha t) _ (hbU t)).1
    exact (heq (0 : I).property).symm.trans hγ.1
  · intro t
    obtain ⟨γ, heq, hγ⟩ := (hlocal _ (ha t) _ (hbU t)).1
    exact (heq (1 : I).property).symm.trans hγ.2.1
  · intro s
    have hb0 : b 0 = a 0 := hc.source z
    have hb1 : b 1 = a 1 := hc.target z
    exact ⟨(hlocal _ (ha 0) _ (hbU 0)).2.2.2.1 hb0.symm s s.property,
      (hlocal _ (ha 1) _ (hbU 1)).2.2.2.1 hb1.symm s s.property⟩

theorem short_loops_trivial : short_loops_trivialType.{u} := by
  intro n M _ _ S g C δ connector hδ hc α hlen
  obtain ⟨d, htop, hd⟩ := C0101.lengthDistance_metric g
  let : MetricSpace M := d.replaceTopology htop.symm
  have hdist (x y : M) : dist x y = lengthDistance g x y := hd x y
  have hv := FreeLoops.length_eq_eVariationOn g α (inferInstance : MetricSpace M) hdist
  have hs (t : I) : lengthDistance g (α.2 t) ((FreeLoops.constant α.1).2 t) ≤ δ := by
    have hle := eVariationOn.edist_le (fun s : I => α.2 s) (mem_univ t) (mem_univ 0)
    rw [edist_dist, hdist, ← hv, α.2.source] at hle
    exact (ENNReal.ofReal_le_ofReal_iff hδ.le).mp (hle.trans hlen)
  exact fun hn => hn ⟨α.1, close_loops g C connector hδ hc α (FreeLoops.constant α.1) hs⟩

end Geo0701.ShortLoopHomotopy
