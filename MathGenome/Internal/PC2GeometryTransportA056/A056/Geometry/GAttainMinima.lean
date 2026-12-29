import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GAttainMinima
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GLatticeCell
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

open scoped Pointwise Topology
open Set Filter Module
namespace A056.Geometry
open GLattice

variable {n : ℕ} (K : ConvexBody (E n)) (B : E n ≃ₗ[ℝ] E n)

private theorem eventually_subset_dilation (a : ℝ) :
    ∀ᶠ t in 𝓝 a, (lattice B : Set (E n)) ∩ t • (K : Set (E n)) ⊆
      (lattice B : Set (E n)) ∩ a • (K : Set (E n)) := by
  let D := Icc (a - 1) (a + 1) ×ˢ (K : Set (E n))
  have hD : IsCompact D := isCompact_Icc.prod K.isCompact
  let f : ℝ × E n → E n := fun p => p.1 • p.2
  have hf : Continuous f := continuous_fst.smul continuous_snd
  have hfin := lattice_finite_inter B (hD.image hf).isBounded
  have hall : ∀ᶠ t in 𝓝 a, ∀ x ∈ f '' D ∩ (lattice B : Set (E n)),
      t ∈ Icc (a - 1) (a + 1) → x ∈ t • (K : Set (E n)) → x ∈ a • (K : Set (E n)) := by
    rw [hfin.eventually_all]
    intro x _
    by_cases hx : x ∈ a • (K : Set (E n))
    · exact Eventually.of_forall fun _ _ _ => hx
    have hc := ((hD.inter_right (isClosed_singleton.preimage hf :
      IsClosed (f ⁻¹' {x}))).image continuous_fst).isClosed
    have ha : a ∉ Prod.fst '' (D ∩ f ⁻¹' {x}) := by
      rintro ⟨⟨t,y⟩, ⟨⟨_,hy⟩, he⟩, rfl⟩
      exact hx ⟨y,hy,he⟩
    filter_upwards [hc.isOpen_compl.mem_nhds ha] with t ht htI htK
    obtain ⟨y,hy,he⟩ := htK
    exact False.elim (ht ⟨(t,y), ⟨⟨htI,hy⟩,he⟩,rfl⟩)
  filter_upwards [hall, Icc_mem_nhds (sub_lt_self a zero_lt_one)
    (lt_add_one a)] with t ht htI
  rintro x ⟨hx, y, hy, he⟩
  exact ⟨hx, ht x ⟨⟨(t,y), ⟨htI,hy⟩,he⟩,hx⟩ htI ⟨y,hy,he⟩⟩

private def levels (i : Fin n) := {t : ℝ | 0 < t ∧ i.val + 1 ≤
  Module.finrank ℝ (Submodule.span ℝ ((lattice B : Set (E n)) ∩ t • (K : Set (E n))))}

private theorem minimum_mem (h0 : (K : Set (E n)) ∈ 𝓝 0) (i : Fin n) :
    successiveMinimum K (lattice B) i ∈ levels K B i := by
  have hb := (NormedSpace.isVonNBounded_iff ℝ).mpr
    (finite_range (columns B)).isCompact.isBounded
  obtain ⟨t, ht, hsub⟩ := (hb h0).exists_pos
  have hn : (levels K B i).Nonempty := by
    refine ⟨t, ht, ?_⟩
    have hs : range (columns B) ⊆ (lattice B : Set (E n)) ∩ t • (K : Set (E n)) :=
      fun _ hx => ⟨Submodule.subset_span hx, hsub t (le_abs_self t) hx⟩
    have hd := Submodule.finrank_mono (Submodule.span_mono (R := ℝ) hs)
    rw [(columns B).span_eq, finrank_top, finrank_euclideanSpace_fin] at hd
    exact i.isLt.trans_le hd
  let a := successiveMinimum K (lattice B) i
  have hl : 0 ∈ lowerBounds (levels K B i) := fun _ h => h.1.le
  have ha : 0 ≤ a := le_csInf hn hl
  have hfreq : ∃ᶠ t in 𝓝 a, t ∈ levels K B i :=
    mem_closure_iff_frequently.mp (csInf_mem_closure hn ⟨0,hl⟩)
  obtain ⟨s, hs, hsub'⟩ := (hfreq.and_eventually (eventually_subset_dilation K B a)).exists
  have hd := hs.2.trans (Submodule.finrank_mono (Submodule.span_mono (R := ℝ) hsub'))
  refine ⟨lt_of_le_of_ne ha ?_, hd⟩
  intro he
  change 0 = a at he
  rw [← he] at hd
  have hz : (lattice B : Set (E n)) ∩ (0 : ℝ) • (K : Set (E n)) ⊆ (⊥ : Submodule ℝ (E n)) := by
    rintro x ⟨_,y,_,rfl⟩
    exact zero_smul ℝ y
  have hbad := hd.trans (Submodule.finrank_mono (Submodule.span_le.mpr hz))
  simp at hbad

private theorem selectIndependent (S : Fin n → Set (E n))
    (h : ∀ i, i.val + 1 ≤ Module.finrank ℝ (Submodule.span ℝ (S i)))
    (k : ℕ) (hk : k ≤ n) :
    ∃ u : Fin k → E n, LinearIndependent ℝ u ∧ ∀ i, u i ∈ S (Fin.castLE hk i) := by
  induction k with
  | zero => exact ⟨Fin.elim0, linearIndependent_empty_type, fun i => i.elim0⟩
  | succ k ih =>
    obtain ⟨v,hv,hm⟩ := ih (Nat.le_of_succ_le hk)
    let j : Fin n := ⟨k,hk⟩
    have hn : ¬ S j ⊆ (Submodule.span ℝ (range v) : Set (E n)) := by
      intro hs
      have hd := (h j).trans (Submodule.finrank_mono (Submodule.span_le.mpr hs))
      have hc : Module.finrank ℝ (Submodule.span ℝ (range v)) ≤ k := by
        rw [finrank_span_eq_card hv, Fintype.card_fin]
      exact Nat.not_succ_le_self k (hd.trans hc)
    obtain ⟨x,hx,hx'⟩ := not_subset.mp hn
    refine ⟨Fin.snoc v x, hv.finSnoc hx', ?_⟩
    intro i
    induction i using Fin.lastCases with
    | last => rw [Fin.snoc_last]; exact hx
    | cast i => rw [Fin.snoc_castSucc]; exact hm i

theorem attainMinima (L : Submodule ℤ (E n)) (hL : isFull L)
    (hs : -(K : Set (E n)) = (K : Set (E n)))
    (hi : (interior (K : Set (E n))).Nonempty) :
    (∀ i, 0 < successiveMinimum K L i) ∧ Monotone (successiveMinimum K L) ∧
    ∃ u : Fin n → E n, LinearIndependent ℝ u ∧
      ∀ i, u i ∈ L ∧ u i ∈ successiveMinimum K L i • (K : Set (E n)) := by
  obtain ⟨B,rfl⟩ := hL
  obtain ⟨x,hx⟩ := hi
  have hy : -x ∈ interior (K : Set (E n)) := by
    apply mem_interior_iff_mem_nhds.mpr
    rw [← hs]
    exact continuous_neg.continuousAt.preimage_mem_nhds
      (by simpa only [neg_neg] using mem_interior_iff_mem_nhds.mp hx)
  have h0 := K.convex.interior.midpoint_mem hx hy
  rw [midpoint_self_neg, mem_interior_iff_mem_nhds] at h0
  have hm := minimum_mem K B h0
  refine ⟨fun i => (hm i).1, ?_, ?_⟩
  · intro i j hij
    apply csInf_le (s := levels K B i) ⟨0,fun _ h => h.1.le⟩
    exact ⟨(hm j).1, (Nat.succ_le_succ hij).trans (hm j).2⟩
  · exact selectIndependent (fun i => (lattice B : Set (E n)) ∩
      successiveMinimum K (lattice B) i • (K : Set (E n))) (fun i => (hm i).2) n le_rfl

private theorem mem_scaled_unit {t : ℝ} (ht : 0 ≤ t) (v : E n) :
    v ∈ t • (unitBody (E n) : Set (E n)) ↔ ‖v‖ ≤ t := by
  change v ∈ t • Metric.closedBall (0 : E n) 1 ↔ _
  rw [smul_closedBall t _ zero_le_one, smul_zero, mul_one, Real.norm_of_nonneg ht,
    Metric.mem_closedBall, dist_zero_right]

theorem firstMinimum [NeZero n] (L : Submodule ℤ (E n)) (hL : isFull L) :
    IsLeast {r : ℝ | ∃ v ∈ L, v ≠ (0 : E n) ∧ ‖v‖ = r} (euclideanMinimum L 0) := by
  have hlower (v : E n) (hv : v ∈ L) (hne : v ≠ 0) :
      euclideanMinimum L 0 ≤ ‖v‖ := by
    unfold euclideanMinimum successiveMinimum
    refine csInf_le ⟨0, fun _ h => h.1.le⟩ ⟨norm_pos_iff.mpr hne, ?_⟩
    have hs : ({v} : Set (E n)) ⊆ (L : Set (E n)) ∩
        ‖v‖ • (unitBody (E n) : Set (E n)) :=
      singleton_subset_iff.mpr ⟨hv, (mem_scaled_unit (norm_nonneg v) v).mpr le_rfl⟩
    have hd := Submodule.finrank_mono (Submodule.span_mono (R := ℝ) hs)
    rw [finrank_span_singleton hne] at hd
    exact hd
  obtain ⟨hp, _, u, hu, hm⟩ := attainMinima (unitBody (E n)) L hL
    (by change -Metric.closedBall (0 : E n) 1 = Metric.closedBall 0 1
        rw [neg_closedBall, neg_zero])
    ⟨0, mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ zero_lt_one)⟩
  refine ⟨⟨u 0, (hm 0).1, hu.ne_zero 0, le_antisymm ?_
    (hlower _ (hm 0).1 (hu.ne_zero 0))⟩, ?_⟩
  · exact (mem_scaled_unit (hp 0).le _).mp (hm 0).2
  · rintro _ ⟨v,hv,hne,rfl⟩
    exact hlower v hv hne

end A056.Geometry
