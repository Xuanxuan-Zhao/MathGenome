import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.PushUp
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.Chronology
import Mathlib.Topology.UnitInterval

set_option autoImplicit false

namespace Geo0702.Causal.PushUp

open SmoothManifolds.AtlasData SmoothManifolds.MaximalFlowData SmoothManifolds.TangentData
open P202.ConnectionData P202.GeodesicData P202.MetricData
open _root_.Geo0701.PseudoMetricData.Specs (IsLeviCivita)
open Specs.Geo0702.Causal.Chronology (TimelikeReachableIn)
open Specs.Geo0702.Causal.NormalData
open Specs.Geo0702.Causal.PushUp
open Chronology Set Filter MeasureTheory
open scoped Topology

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
  {X : Spacetime S} {g : LorentzMetric S} {o : TimeOrientation g}
  {C : Connection (tangentBundle S)} {F : CurveFamily (Phase S)} {U : Set M}
  {c : ℝ → M} {a b : ℝ}

open private chronological_iff_arc from MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.Chronology
open private past_centers future_of_closed_energy_neg length_nonneg from MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.LocalReach
open private join_left join_right integral_congr_Ioo lorentzianSpeed_congr
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.ArcRules

/-- Prepending a timelike arc inside the same normal neighborhood makes
the radial replacement timelike. -/
private theorem local_push_up (N : ConvexNormalNeighborhood C F U)
    (hC : IsLeviCivita g.toPseudoMetric C) {p : M}
    (hc : IsFutureCausalOn o c a b) (hm : MapsTo c (Icc a b) U)
    (ht : TimelikeReachableIn o U p (c a)) :
    TimelikeReachableIn o U p (c b) := by
  obtain ⟨l, r, d, hd, hdU, hl, hr⟩ := ht
  let L := a + (l - r)
  let e (t : ℝ) := d (1 * t + (r - a))
  have hL : L < a := by dsimp [L]; linarith [hd.1]
  have hstart : 1 * L + (r - a) = l := by dsimp [L]; ring
  have hend : 1 * a + (r - a) = r := by ring
  have he : IsFutureTimelikeOn o e L a :=
    timelike_affine (m := 1) (k := r - a) hL one_pos (by rwa [hstart, hend])
  have heU : MapsTo e (Icc L a) U := by
    intro t ht
    apply hdU
    rw [← hstart, ← hend]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hea : e a = c a := by simpa only [e, hend] using hr
  have heL : e L = p := by simpa only [e, hstart] using hl
  obtain ⟨hec, hpos⟩ := timelike_positive_length he
  let j := Specs.Geo0702.Causal.ArcRules.join e c a
  have hj := causal_join hec hc hea
  have hleft : EqOn j e (Icc L a) := join_left
  have hright : EqOn j c (Icc a b) := join_right hea
  have hjU : MapsTo j (Icc L b) U := by
    intro t ht
    rcases le_total t a with h | h
    · rw [hleft ⟨ht.1, h⟩]
      exact heU ⟨ht.1, h⟩
    · rw [hright ⟨h, ht.2⟩]
      exact hm ⟨h, ht.2⟩
  have hfirst : lorentzianLength g.toPseudoMetric j L a =
      lorentzianLength g.toPseudoMetric e L a := by
    apply integral_congr_Ioo hL.le
    have hj' := causal_restrict hj le_rfl hL.le hc.1
    filter_upwards [hj'.2.2, ae_restrict_mem measurableSet_Ioo] with t hv ht
    exact lorentzianSpeed_congr hv.1
      (mem_of_superset (Icc_mem_nhds ht.1 ht.2) (fun _ hs => hleft hs))
  have hint := (speeds_intervalIntegrable hj.1 hj.2.1).2 g
  have hsum : lorentzianLength g.toPseudoMetric j L a +
      lorentzianLength g.toPseudoMetric j a b = lorentzianLength g.toPseudoMetric j L b := by
    exact intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set (by rw [uIcc_of_le hL.le, uIcc_of_le hj.1]; exact Icc_subset_Icc_right hc.1))
      (hint.mono_set (by rw [uIcc_of_le hc.1, uIcc_of_le hj.1]; exact Icc_subset_Icc_left hL.le))
  have hjpos : 0 < lorentzianLength g.toPseudoMetric j L b := by
    rw [← hsum, hfirst]
    exact add_pos_of_pos_of_nonneg hpos (length_nonneg (g := g) hc.1)
  have hjL : j L = p := (hleft (left_mem_Icc.mpr hL.le)).trans heL
  have hjb : j b = c b := hright (right_mem_Icc.mpr hc.1)
  obtain ⟨hcone, hbound⟩ := LocalReach.causal_comparison N o hC j L b hj hjU
  have hclosed := hcone b (right_mem_Icc.mpr hj.1)
  rw [hjL, hjb] at hclosed hbound
  have hp : p ∈ U := heL ▸ heU (left_mem_Icc.mpr hL.le)
  have hq := hm (right_mem_Icc.mpr hc.1)
  exact (local_chronology N o hC ⟨p, hp⟩ ⟨c b, hq⟩).mpr
    (future_of_closed_energy_neg o hclosed (neg_pos.mp (Real.sqrt_pos.mp (hjpos.trans_le hbound))))

private theorem push_up_piece (N : ConvexNormalNeighborhood C F U)
    (hC : IsLeviCivita X.metric.toPseudoMetric C) {p : M}
    (hc : IsFutureCausalOn X.timeOrientation c a b) (hm : MapsTo c (Icc a b) U)
    (hp : Chronological X p (c a)) :
    Chronological X p (c b) := by
  have hopen : IsOpen {x | Chronological X p x} :=
    (chronological_open X).preimage (continuous_const.prodMk continuous_id)
  let x : U := ⟨c a, hm (left_mem_Icc.mpr hc.1)⟩
  obtain ⟨z, (hzp : Chronological X p z), hzU, hzlog⟩ :=
    mem_closure_iff.mp (past_centers N X.timeOrientation hC x) _ hopen hp
  have hlocal := (local_chronology N X.timeOrientation hC ⟨z, hzU⟩ x).mpr hzlog
  obtain ⟨l, r, d, hd, _, hl, hr⟩ := local_push_up N hC hc hm hlocal
  exact chronological_transitive X hzp (chronological_iff_arc.mpr ⟨l, r, d, hd, hl, hr⟩)

theorem chronological_then_causal : ChronologicalThenCausalType.{u} := by
  intro n M _ S X p r q hpq
  rintro ⟨a, b, c, hc, ha, hb⟩
  obtain ⟨h, C, F, hC, _, hN⟩ := NormalNeighborhoods.exists_normal_neighborhoods X
  have hlocal (x : Icc a b) :
      ∃ U : Set M, ∃ N : ConvexNormalNeighborhood C F U, c x ∈ U := by
    obtain ⟨U, N, hx, _⟩ := hN (c x) univ isOpen_univ (mem_univ _)
    exact ⟨U, N, hx⟩
  choose U N hx using hlocal
  let V (x : Icc a b) := (fun t : Icc a b => c t.val) ⁻¹' U x
  have hV (x : Icc a b) : IsOpen (V x) :=
    (N x).isOpen.preimage (continuousOn_iff_continuous_domRestrict.mp hc.2.1.1)
  have hcover : univ ⊆ ⋃ x, V x := fun x _ => mem_iUnion.mpr ⟨x, hx x⟩
  obtain ⟨node, hzero, hmono, ⟨k, hlast⟩, hpieces⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc hc.1 hV hcover
  have hstep (i : ℕ) : Chronological X p (c (node i)) := by
    induction i with
    | zero => simpa only [hzero, ha] using hpq
    | succ i ih =>
      obtain ⟨x, hpiece⟩ := hpieces i
      have hab' : (node i : ℝ) ≤ node (i + 1) := hmono (Nat.le_succ i)
      have hc' := causal_restrict hc (node i).property.1 hab' (node (i + 1)).property.2
      apply push_up_piece (N x) hC hc' _ ih
      intro t ht
      exact hpiece (a := ⟨t, (node i).property.1.trans ht.1,
        ht.2.trans (node (i + 1)).property.2⟩) ht
  simpa only [hlast k le_rfl, hb] using hstep k

private theorem reverse_chronological {op : TimeOrientation X.metric}
    (hrev : ∀ x, op.future x = X.timeOrientation.past x) {p q : M}
    (h : Chronological X p q) : Chronological { X with timeOrientation := op } q p := by
  obtain ⟨a, b, c, hc, ha, hb⟩ := chronological_iff_arc.mp h
  apply chronological_iff_arc.mpr
  refine ⟨a, b, fun t => c (a + b - t), timelike_reverse hrev hc, ?_, ?_⟩
  · simpa only [add_sub_cancel_left] using hb
  · simpa only [add_sub_cancel_right] using ha

theorem causal_then_chronological : CausalThenChronologicalType.{u} := by
  intro n M _ S X p r q hcausal hchrono
  obtain ⟨op, hrev, hreverse⟩ := causal_reverse X.timeOrientation
  let Y : Spacetime S := { X with timeOrientation := op }
  have hback (x : M) : X.timeOrientation.future x = Y.timeOrientation.past x := by
    ext v
    change v ∈ X.timeOrientation.future x ↔ -v ∈ op.future x
    rw [hrev]
    change v ∈ X.timeOrientation.future x ↔ -(-v) ∈ X.timeOrientation.future x
    exact Iff.of_eq (congrArg (fun w : TangentSpace S x => w ∈ X.timeOrientation.future x)
      (neg_neg v).symm)
  have h₁ : Chronological Y q r := reverse_chronological hrev hchrono
  obtain ⟨a, b, c, hc, ha, hb⟩ := hcausal
  have h₂ : CausalReachable Y r p := by
    refine ⟨a, b, fun t => c (a + b - t), (hreverse hc).1, ?_, ?_⟩
    · simpa only [add_sub_cancel_left] using hb
    · simpa only [add_sub_cancel_right] using ha
  exact reverse_chronological (X := Y) (op := X.timeOrientation) hback
    (chronological_then_causal Y h₁ h₂)

theorem no_chronological_subarc : NoChronologicalSubarcType.{u} := by
  intro n M _ S X p q c a b hc ha hb hn s hs t ht hst hh
  have h₁ : CausalReachable X p (c s) :=
    ⟨a, s, c, causal_restrict hc le_rfl hs.1 hs.2, ha, rfl⟩
  have h₂ : CausalReachable X (c t) q :=
    ⟨t, b, c, causal_restrict hc ht.1 ht.2 le_rfl, rfl, hb⟩
  exact hn (chronological_then_causal X (causal_then_chronological X h₁ hh) h₂)

end Geo0702.Causal.PushUp
