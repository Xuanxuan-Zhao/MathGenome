import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.CompactSupportCompleteness
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.MaximalSmoothFlow
import Mathlib.Tactic.Linarith

/-! A compact set has a common two-sided restart time for the maximal flow. -/
namespace Geo06.CompactSupportCompleteness

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.BoundaryData _root_.SmoothManifolds.TangentBundleData
  _root_.SmoothManifolds.VectorFieldData Set
open Specs.Geo06.MaximalIntegralCurves (IsIntegralCurveOnValue IsMaximalThroughValue)
open Specs.Geo06.MaximalSmoothFlow (CurveFamily IsMaximalFamily flowDomain)
open Specs.Geo06.CompactSupportCompleteness

universe u

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {B : TangentBundleStructure S} {X : SmoothField B}
  {F : CurveFamily M}

/-- Visits to a compact set permit a common increment and decrement of time. -/
private theorem uniform_extension (hboundary : intrinsicBoundary S = ∅)
    (hF : IsMaximalFamily X F) {K : Set M} (hK : IsCompact K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p t, t ∈ (F.interval p).carrier → F.curve p t ∈ K →
      t + δ ∈ (F.interval p).carrier ∧ t - δ ∈ (F.interval p).carrier := by
  have hD := (MaximalSmoothFlow.domain_open_smooth S B hboundary X F hF).1
  have hzero : {0} ×ˢ K ⊆ flowDomain F := by
    rintro ⟨t, q⟩ ⟨ht, _⟩
    obtain rfl : t = 0 := mem_singleton_iff.mp ht
    exact (hF q).1
  obtain ⟨U, V, hU, _, h0U, hKV, hUV⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := (0 : ℝ))) hK hD hzero
  obtain ⟨l, r, ⟨hl, hr⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hU.mem_nhds (h0U (mem_singleton 0)))
  let δ := min (-l) r / 2
  have hd : 0 < δ := div_pos (lt_min (neg_pos.mpr hl) hr) (by norm_num)
  have hdl : δ < -l := by
    dsimp [δ]
    linarith [min_le_left (-l) r]
  have hdr : δ < r := by
    dsimp [δ]
    linarith [min_le_right (-l) r]
  have hpU : δ ∈ U := hsub ⟨hl.trans hd, hdr⟩
  have hnU : -δ ∈ U := hsub ⟨by linarith, (neg_neg_of_pos hd).trans hr⟩
  refine ⟨δ, hd, fun p t ht hvisit => ?_⟩
  have hpos : δ ∈ (F.interval (F.curve p t)).carrier :=
    hUV (show (δ, F.curve p t) ∈ U ×ˢ V from ⟨hpU, hKV hvisit⟩)
  have hneg : -δ ∈ (F.interval (F.curve p t)).carrier :=
    hUV (show (-δ, F.curve p t) ∈ U ×ˢ V from ⟨hnU, hKV hvisit⟩)
  have hshift := (MaximalSmoothFlow.lifespan_flow_law S B hboundary X F hF p t ht).1
  rw [hshift] at hpos hneg
  exact ⟨hpos, by simpa only [mem_ofPred_eq, ← sub_eq_add_neg] using hneg⟩

/-- Compare the given maximal curve with the family on its actual time interval. -/
private theorem compare_family (hboundary : intrinsicBoundary S = ∅)
    {p : M} {I : D13Unified.OpenTimeInterval} {γ : ℝ → M}
    (hγ : IsMaximalThroughValue X p I γ) :
    ∃ F : CurveFamily M, IsMaximalFamily X F ∧
      I.carrier = (F.interval p).carrier ∧ EqOn γ (F.curve p) I.carrier := by
  obtain ⟨F, hF⟩ := MaximalSmoothFlow.maximal_family_exists S B hboundary X
  exact ⟨F, hF, MaximalIntegralCurves.maximal_unique S B hboundary X p I (F.interval p)
    γ (F.curve p) hγ (hF p)⟩

theorem escape_right : escape_rightType.{u} := by
  intro n a M _ S B hboundary X p I γ hγ b hb K hK
  obtain ⟨F, hF, hI, hagree⟩ := compare_family hboundary hγ
  obtain ⟨δ, hd, hδ⟩ := uniform_extension hboundary hF hK
  refine ⟨δ, hd, fun t ht hbt hvisit => ?_⟩
  rw [hagree ht] at hvisit
  have hnext := (hδ p t (hI ▸ ht) hvisit).1
  rw [← hI] at hnext
  have hbound := hb.1 hnext
  linarith

theorem escape_left : escape_leftType.{u} := by
  intro n a M _ S B hboundary X p I γ hγ b hb K hK
  obtain ⟨F, hF, hI, hagree⟩ := compare_family hboundary hγ
  obtain ⟨δ, hd, hδ⟩ := uniform_extension hboundary hF hK
  refine ⟨δ, hd, fun t ht htb hvisit => ?_⟩
  rw [hagree ht] at hvisit
  have hprev := (hδ p t (hI ▸ ht) hvisit).2
  rw [← hI] at hprev
  have hbound := hb.1 hprev
  linarith

private theorem complete_of_compact_range (hboundary : intrinsicBoundary S = ∅)
    (hF : IsMaximalFamily X F) {K : Set M} (hK : IsCompact K) {p : M}
    (hrange : ∀ t ∈ (F.interval p).carrier, F.curve p t ∈ K) :
    (F.interval p).carrier = univ := by
  obtain ⟨δ, hd, hδ⟩ := uniform_extension hboundary hF hK
  have hAbove : ¬ BddAbove (F.interval p).carrier := by
    intro hb
    obtain ⟨t, ht, hbt⟩ := exists_lt_of_lt_csSup (F.interval p).nonempty
      (sub_lt_self (sSup (F.interval p).carrier) hd)
    have hbound := le_csSup hb (hδ p t ht (hrange t ht)).1
    linarith
  have hBelow : ¬ BddBelow (F.interval p).carrier := by
    intro hb
    obtain ⟨t, ht, htb⟩ := exists_lt_of_csInf_lt (F.interval p).nonempty
      (lt_add_of_pos_right (sInf (F.interval p).carrier) hd)
    have hbound := csInf_le hb (hδ p t ht (hrange t ht)).2
    linarith
  exact (F.interval p).ordConnected.isPreconnected.eq_univ_of_unbounded hBelow hAbove

private theorem complete_of_equilibrium_visit (hboundary : intrinsicBoundary S = ∅)
    (hF : IsMaximalFamily X F) {p : M} {t : ℝ} (ht : t ∈ (F.interval p).carrier)
    (hz : X.val (F.curve p t) = 0) : (F.interval p).carrier = univ := by
  let q := F.curve p t
  have hconst : IsIntegralCurveOnValue X univ (fun _ => q) := by
    refine ⟨continuous_const.continuousOn, fun s _ e _ _ => ⟨contDiffAt_const, ?_⟩⟩
    simpa only [show X.val q = 0 from hz, map_zero] using hasDerivAt_const s (e q).val
  let J : D13Unified.OpenTimeInterval :=
    ⟨⟨univ, ⟨0, mem_univ _⟩, ordConnected_univ⟩, isOpen_univ⟩
  have hwhole := ((hF q).2.2.2 J (fun _ => q) (mem_univ 0) rfl hconst).1
  have hshift := (MaximalSmoothFlow.lifespan_flow_law S B hboundary X F hF p t ht).1
  apply eq_univ_of_forall
  intro s
  have hs : s - t ∈ (F.interval q).carrier := hwhole (mem_univ _)
  rw [show (F.interval q).carrier = _ from hshift] at hs
  simpa only [mem_ofPred_eq, add_sub_cancel] using hs

theorem compact_support_complete : compact_support_completeType.{u} := by
  intro n a M _ S B hboundary X hK p I γ hγ
  obtain ⟨F, hF, hI, _⟩ := compare_family hboundary hγ
  rw [hI]
  by_cases hrange : ∀ t ∈ (F.interval p).carrier, F.curve p t ∈ sectionSupport X.val
  · exact complete_of_compact_range hboundary hF hK hrange
  · push Not at hrange
    obtain ⟨t, ht, hout⟩ := hrange
    apply complete_of_equilibrium_visit hboundary hF ht
    by_contra hz
    exact hout (subset_closure hz)

theorem compact_manifold_complete : compact_manifold_completeType.{u} := by
  intro n a M _ _ S B hboundary X p I γ hγ
  exact compact_support_complete S B hboundary X isClosed_closure.isCompact p I γ hγ

end Geo06.CompactSupportCompleteness
