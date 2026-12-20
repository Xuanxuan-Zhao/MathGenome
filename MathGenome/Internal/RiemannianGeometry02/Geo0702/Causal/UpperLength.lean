import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.UpperLength
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.LocalChords
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.ChordIntegral

set_option autoImplicit false

namespace Geo0702.Causal.UpperLength

open SmoothManifolds.ModelData
open Specs.Geo0702.Causal.UpperLength Specs.Geo0702.Causal.LocalChords
  Specs.Geo0702.Causal.ChordIntegral
open Filter

universe u

/-- D02.09. Bound the length limsup by the chord sum at each sufficiently
fine dyadic level, then let the level tend to infinity. -/
theorem upper_semicontinuity : UpperSemicontinuity.{u} := by
  classical
  intro n M _ S X h cseq c hcseq hc hconv hlip
  let : ConnectedSpace M := X.connected
  obtain ⟨C, F, k, W, _, hcover, m₀, hm₀⟩ :=
    LocalChords.dyadic_local_bounds X h c hc
  choose select hselect hbound using hm₀
  have chartFor (i : Fin k) : ∃ e : ModelChart n .euclidean M,
      e ∈ S.smoothStructure.val ∧ (W i).normal ⊆ e.source := by
    obtain ⟨e, he, hsubset, _⟩ := (W i).timeChart
    exact ⟨e, he, hsubset⟩
  choose chart chart_mem normal_subset_chart using chartFor
  let patches (i : Fin k) : ChordPatch C F :=
    { normalSet := (W i).normal
      normal := (W i).data
      chart := chart i
      chart_mem := chart_mem i
      smallSet := (W i).small
      isOpen_smallSet := (W i).small_open
      isCompact_closure := (W i).compact_closure
      smallSet_subset_chart := fun _ hp =>
        normal_subset_chart i ((W i).closure_subset (subset_closure hp))
      closure_subset_normal := (W i).closure_subset }
  let choosePatch (m : ℕ) : Fin (2 ^ m) → Fin k :=
    if hm : m₀ ≤ m then select m hm
    else fun _ => select m₀ le_rfl ⟨0, by positivity⟩
  have choosePatch_eq (m : ℕ) (hm : m₀ ≤ m) : choosePatch m = select m hm :=
    dite_eq_left hm
  have hchoose : ∀ᶠ m in atTop, ∀ i : Fin (2 ^ m),
      let P := patches (choosePatch m i)
      Set.MapsTo c (Set.Icc (grid m i.val) (grid m (i.val + 1))) P.smallSet ∧
        P.normal.log (c (grid m i.val)) (c (grid m (i.val + 1))) ∈
          X.timeOrientation.closedFuture (c (grid m i.val)) := by
    filter_upwards [eventually_ge_atTop m₀] with m hm
    intro i
    rw [choosePatch_eq m hm]
    exact hselect m hm i
  have hsum := (ChordIntegral.dyadic_chord_convergence X.timeOrientation h c hc hlip
    patches hcover choosePatch hchoose).2.2
  apply ge_of_tendsto (continuous_coe_real_ereal.continuousAt.tendsto.comp hsum)
  filter_upwards [eventually_ge_atTop m₀] with m hm
  change _ ≤ ((∑ i : Fin (2 ^ m), chord X.metric c patches choosePatch m i : ℝ) : EReal)
  rw [EReal.coe_finsetSum]
  have chord_eq (i : Fin (2 ^ m)) :
      chord X.metric c patches choosePatch m i =
        chordLength (W (select m hm i)).data X.metric
          (c (dyadicNode m i.castSucc)) (c (dyadicNode m i.succ)) := by
    unfold chord
    rw [choosePatch_eq m hm]
    rfl
  simpa only [chord_eq] using hbound m hm cseq hcseq hconv

end Geo0702.Causal.UpperLength
