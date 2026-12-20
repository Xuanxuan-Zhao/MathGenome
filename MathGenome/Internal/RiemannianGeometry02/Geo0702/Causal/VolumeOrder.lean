import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.VolumeOrder
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.ClosedOrder
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.PushUp

set_option autoImplicit false

namespace Geo0702.Causal.VolumeOrder

open SmoothManifolds.AtlasData (SmoothManifold)
open Specs.Geo0702.Causal.Conventions
open Specs.Geo0702.Causal.GlobalHyperbolicity Specs.Geo0702.Causal.Relations
open Specs.Geo0702.Causal.VolumeOrder
open Geo0702.Causal.ClosedOrder
open Geo0702.Causal.Chronology Geo0702.Causal.PushUp
open MeasureTheory Set

universe u

noncomputable def logVolumeRatio : LogVolumeRatioType.{u} := @logVolumeRatioValue

theorem causalAntisymmetric : CausalAntisymmetric.{u} := by
  intro n M _ S X hX p q hpq hqp
  by_contra hne
  let : T2Space M := S.topologicalManifold.hausdorff
  obtain ⟨V, hV, hpV, hVU⟩ :=
    hX p ({q}ᶜ) isClosed_singleton.isOpen_compl (by simpa using hne)
  obtain ⟨a, b, c, hc, ha, hb⟩ := hpq
  obtain ⟨l, r, d, hd, hl, hr⟩ := hqp
  have hlr : l < r := by
    refine lt_of_le_of_ne hd.1 ?_
    intro he
    exact hne (hr.symm.trans (by rwa [← he]))
  let z := b + (r - l)
  have hbz : b < z := by dsimp [z]; linarith
  have hstart : (1 : ℝ) * b + (l - b) = l := by ring
  have hend : 1 * z + (l - b) = r := by dsimp [z]; ring
  let e := fun t : ℝ => d (1 * t + (l - b))
  have he : IsFutureCausalOn X.timeOrientation e b z :=
    (causal_affine (l := b) (r := z) (m := 1) (k := l - b) hbz.le one_pos
      (by rwa [hstart, hend])).1
  have hmatch : c b = e b := by
    change c b = d (1 * b + (l - b))
    rw [hstart, hb, hl]
  let loop := Specs.Geo0702.Causal.ArcRules.join c e b
  have hloop : IsFutureCausalOn X.timeOrientation loop a z := causal_join hc he hmatch
  have hloopA : loop a = p := by
    simpa [loop, Specs.Geo0702.Causal.ArcRules.join, hc.1] using ha
  have hloopZ : loop z = p := by
    change (if z ≤ b then c z else d (1 * z + (l - b))) = p
    rw [ite_eq_right hbz.not_ge, hend, hr]
  have hloopB : loop b = q := by
    simpa [loop, Specs.Geo0702.Causal.ArcRules.join] using hb
  have hqV : q ∈ V := by
    rw [← hloopB]
    exact hV.2 a z loop hloop (by rwa [hloopA]) (by rwa [hloopZ]) ⟨hc.1, hbz.le⟩
  exact hVU hqV (mem_singleton q)

section

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
variable (X : Spacetime S)

private theorem isOpen_chronologicalPast (p : M) : IsOpen (chronologicalPast X p) :=
  (chronological_open X).preimage (Continuous.prodMk_left p)

private theorem isOpen_chronologicalFuture (p : M) : IsOpen (chronologicalFuture X p) :=
  (chronological_open X).preimage (Continuous.prodMk_right p)

private theorem past_nonempty (p : M) : (chronologicalPast X p).Nonempty := by
  obtain ⟨x, _, hx, _⟩ := mem_closure_iff.mp (nearby_timelike X p).1 univ isOpen_univ (mem_univ p)
  exact ⟨x, hx⟩

private theorem future_nonempty (p : M) : (chronologicalFuture X p).Nonempty := by
  obtain ⟨x, _, hx, _⟩ := mem_closure_iff.mp (nearby_timelike X p).2 univ isOpen_univ (mem_univ p)
  exact ⟨x, hx⟩

end

private theorem realMeasure_lt_of_open_difference {M : Type u} [TopologicalSpace M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {s t U : Set M} (hs : IsOpen s) (hst : s ⊆ t) (hU : IsOpen U) (hUne : U.Nonempty)
    (hUsub : U ⊆ t \ s) : (μ s).toReal < (μ t).toReal := by
  have hpos := (hU.measure_pos μ hUne).trans_le (measure_mono hUsub)
  rw [measure_sdiff hst hs.measurableSet.nullMeasurableSet (measure_ne_top μ s)] at hpos
  exact (ENNReal.toReal_lt_toReal (measure_ne_top μ s) (measure_ne_top μ t)).2
    (tsub_pos_iff_lt.mp hpos)

theorem chronologicalVolumeStrict : ChronologicalVolumeStrict.{u} := by
  intro n M _ S X hX μ _ _ p q hpq hne
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  have hqp : ¬ CausalReachable X q p :=
    fun h => hne (causalAntisymmetric X hX.1 hpq h)
  have hpastSub : chronologicalPast X p ⊆ chronologicalPast X q :=
    fun _ hx => chronological_then_causal X hx hpq
  have hfutureSub : chronologicalFuture X q ⊆ chronologicalFuture X p :=
    fun _ hx => causal_then_chronological X hpq hx
  have hpast : IsOpen (causalPast X p)ᶜ := (causalPastClosed X hX p).isOpen_compl
  have hfuture : IsOpen (causalFuture X q)ᶜ := (causalFutureClosed X hX q).isOpen_compl
  obtain ⟨x, hxJ, hxI, _⟩ :=
    mem_closure_iff.mp (nearby_timelike X q).1 _ hpast hqp
  obtain ⟨y, hyJ, hyI, _⟩ :=
    mem_closure_iff.mp (nearby_timelike X p).2 _ hfuture hqp
  constructor
  · refine realMeasure_lt_of_open_difference μ (isOpen_chronologicalPast X p) hpastSub
      ((isOpen_chronologicalPast X q).inter hpast) ⟨x, hxI, hxJ⟩ ?_
    exact fun _ hz => ⟨hz.1, fun h => hz.2 (chronological_causal X h)⟩
  · refine realMeasure_lt_of_open_difference μ (isOpen_chronologicalFuture X q) hfutureSub
      ((isOpen_chronologicalFuture X p).inter hfuture) ⟨y, hyI, hyJ⟩ ?_
    exact fun _ hz => ⟨hz.1, fun h => hz.2 (chronological_causal X h)⟩

theorem logVolumeRatioStrict : LogVolumeRatioStrict.{u} := by
  intro n M _ S X hX μ _ _ p q hpq hne
  let : MeasurableSpace M := borel M
  obtain ⟨hpast, hfuture⟩ := chronologicalVolumeStrict X hX μ hpq hne
  have hpastPos (x : M) : 0 < (μ (chronologicalPast X x)).toReal :=
    ENNReal.toReal_pos ((isOpen_chronologicalPast X x).measure_ne_zero μ (past_nonempty X x))
      (measure_ne_top μ _)
  have hfuturePos (x : M) : 0 < (μ (chronologicalFuture X x)).toReal :=
    ENNReal.toReal_pos ((isOpen_chronologicalFuture X x).measure_ne_zero μ (future_nonempty X x))
      (measure_ne_top μ _)
  apply Real.log_lt_log (div_pos (hpastPos p) (hfuturePos p))
  exact (div_lt_div_of_pos_right hpast (hfuturePos p)).trans
    (div_lt_div_of_pos_left (hpastPos q) (hfuturePos q) hfuture)

end Geo0702.Causal.VolumeOrder
