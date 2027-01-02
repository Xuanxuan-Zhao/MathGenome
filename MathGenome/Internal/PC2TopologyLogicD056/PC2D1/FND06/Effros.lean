import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Effros
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C01_02
import Mathlib.Topology.MetricSpace.Bounded

namespace PC2D1.FND06.Effros
open TopologicalSpace Set Metric Filter Topology
universe u
namespace Realization
abbrev hit := @PC2D1.FND06.Effros.hit.{u}
abbrev effrosSpace := @PC2D1.FND06.Effros.effrosSpace.{u}
end Realization

variable {X : Type u} [TopologicalSpace X]

theorem measurable_hit {U : Set X} (h : IsOpen U) : MeasurableSet (hit U) :=
  MeasurableSpace.measurableSet_generateFrom ⟨U, h, rfl⟩

variable [SecondCountableTopology X]

private def encode (F : Closeds X) (i : countableBasis X) : Prop := F ∈ hit i.val

private def decode (c : countableBasis X → Prop) : Closeds X :=
  ⟨{x | ∀ i : countableBasis X, x ∈ i.val → c i}, by
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun i => ?_
    by_cases h : c i
    · simp [h]
    · simpa [h, Set.compl_def] using (isOpen_of_mem_countableBasis i.property).isClosed_compl⟩

private theorem decode_encode (F : Closeds X) : decode (encode F) = F := by
  ext x
  constructor
  · intro hx
    by_contra hn
    obtain ⟨U, hu, hxu, hs⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open
      (show x ∈ (F : Set X)ᶜ from hn) F.isClosed.isOpen_compl
    obtain ⟨y, hy, hyu⟩ := hx ⟨U, hu⟩ hxu
    exact hs hyu hy
  · exact fun hx i hi => ⟨x, hx, hi⟩

private theorem enc_meas : Measurable (encode (X := X)) := by
  apply Measurable.of_eval
  intro i
  exact measurableSet_setOfPred.mp (measurable_hit (isOpen_of_mem_countableBasis i.property))

private theorem dec_meas : Measurable (fun c : range (encode (X := X)) => decode c.val) := by
  let := (countable_countableBasis X).to_subtype
  apply measurable_generateFrom
  rintro _ ⟨U, hu, rfl⟩
  have e : (fun c : range (encode (X := X)) => decode c.val) ⁻¹' hit U =
      {c | ∃ i : countableBasis X, i.val ⊆ U ∧ c.val i} := by
    ext ⟨c, F, rfl⟩
    change decode (encode F) ∈ hit U ↔ ∃ i : countableBasis X, i.val ⊆ U ∧ encode F i
    rw [decode_encode]
    constructor
    · rintro ⟨x, hx, hxu⟩
      obtain ⟨V, hv, hxv, hs⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open hxu hu
      exact ⟨⟨V,hv⟩, hs, x, hx, hxv⟩
    · rintro ⟨i, hs, x, hx, hxi⟩
      exact ⟨x, hx, hs hxi⟩
  rw [e, measurableSet_setOfPred]
  exact Measurable.exists fun i => measurable_const.and
    ((measurable_pi_apply i).comp measurable_subtype_coe)

section MetricCode
variable {Y : Type u} [MetricSpace Y] [SecondCountableTopology Y]

private def valid (r : ℕ → ℝ) (c : countableBasis Y → Prop) : Prop :=
  (∀ i j : countableBasis Y, i.val ⊆ j.val → c i → c j) ∧
  ∀ i : countableBasis Y, ∀ n : ℕ, c i → ∃ j : countableBasis Y, c j ∧
    (closure j.val ⊆ i.val ∧ Bornology.IsBounded (closure j.val) ∧
      diam (closure j.val) ≤ 2 * r n)

private theorem valid_meas (r : ℕ → ℝ) : MeasurableSet {c : countableBasis Y → Prop | valid r c} := by
  let := (countable_countableBasis Y).to_subtype
  rw [measurableSet_setOfPred]
  unfold valid
  exact (Measurable.forall fun i => Measurable.forall fun j =>
    measurable_const.imp ((measurable_pi_apply i).imp (measurable_pi_apply j))).and
    (Measurable.forall fun i => Measurable.forall fun _ =>
      (measurable_pi_apply i).imp (Measurable.exists fun j =>
        (measurable_pi_apply j).and measurable_const))

private theorem valid_encode {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (F : Closeds Y) :
    valid r (encode F) := by
  constructor
  · rintro i j hs ⟨x, hx, hi⟩
    exact ⟨x, hx, hs hi⟩
  · rintro i n ⟨x, hx, hi⟩
    obtain ⟨d, hd, hs⟩ := nhds_basis_closedBall.mem_iff.mp
      ((isOpen_of_mem_countableBasis i.property).mem_nhds hi)
    obtain ⟨V, hv, hxv, hsub⟩ := (isBasis_countableBasis Y).exists_subset_of_mem_open
      (mem_ball_self (lt_min hd (hr n)) : x ∈ ball x _) isOpen_ball
    have hcl := closure_minimal (hsub.trans ball_subset_closedBall) isClosed_closedBall
    have hb := hcl.trans (closedBall_subset_closedBall (min_le_right d (r n)))
    exact ⟨⟨V,hv⟩, ⟨x,hx,hxv⟩, hcl.trans
      ((closedBall_subset_closedBall (min_le_left _ _)).trans hs),
      isBounded_closedBall.subset hb, diam_le_of_subset_closedBall (hr n).le hb⟩

private theorem realize [CompleteSpace Y] {r : ℕ → ℝ} (ht : Tendsto r atTop (𝓝 0))
    {c : countableBasis Y → Prop} (hc : valid r c) (i : countableBasis Y) (hi : c i) :
    encode (decode c) i := by
  choose step hstep using fun (j : {j // c j}) n => hc.2 j.val n j.property
  let f : ℕ → {j // c j} := Nat.rec ⟨i,hi⟩ (fun n j => ⟨step j n, (hstep j n).1⟩)
  let s := fun n : ℕ => closure (f (n+1)).val.val
  have hs (n : ℕ) : s n ⊆ (f n).val.val ∧ Bornology.IsBounded (s n) ∧
      diam (s n) ≤ 2 * r n := (hstep (f n) n).2
  have ha : Antitone s := antitone_nat_of_succ_le fun n =>
    (hs (n+1)).1.trans subset_closure
  have hd : Tendsto (fun n => diam (s n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ht.const_mul 2 : Tendsto (fun n => 2 * r n) atTop (𝓝 0))
      (fun _ => diam_nonneg) (fun n => (hs n).2.2)
  have hne (N : ℕ) : (⋂ n ≤ N, s n).Nonempty := by
    obtain ⟨x,hx⟩ := nonempty_of_mem_countableBasis (f (N+1)).val.property
    exact ⟨x, mem_iInter₂.mpr fun n hn => ha hn (subset_closure hx)⟩
  obtain ⟨x,hx⟩ := nonempty_iInter_of_nonempty_biInter (s := s)
    (fun _ => isClosed_closure) (fun n => (hs n).2.1) hne hd
  have hxs := mem_iInter.mp hx
  refine ⟨x, ?_, (hs 0).1 (hxs 0)⟩
  intro j hj
  obtain ⟨ε, he, hsub⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_of_mem_countableBasis j.property).mem_nhds hj)
  obtain ⟨n,hn⟩ := (hd.eventually (gt_mem_nhds he)).exists
  apply hc.1 (f (n+1)).val j _ (f (n+1)).property
  intro y hy
  exact hsub (mem_ball.mpr ((dist_le_diam_of_mem (hs n).2.1
    (subset_closure hy) (hxs n)).trans_lt hn))

end MetricCode

private theorem range_meas {Y : Type u} [MetricSpace Y] [SecondCountableTopology Y]
    [CompleteSpace Y] : MeasurableSet (range (encode (X := Y))) := by
  obtain ⟨r, -, hr, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  suffices range (encode (X := Y)) = {c | valid r c} by
    rw [this]
    exact valid_meas r
  ext c
  constructor
  · rintro ⟨F, rfl⟩
    exact valid_encode hr F
  · intro hc
    refine ⟨decode c, funext fun i => propext ⟨?_, realize ht hc i⟩⟩
    rintro ⟨x, hx, hxi⟩
    exact hx i hxi

theorem standard (Y : Type u) [TopologicalSpace Y] [PolishSpace Y] :
    StandardBorelSpace (Closeds Y) := by
  letI := upgradeIsCompletelyMetrizable Y
  let := (countable_countableBasis Y).to_subtype
  have h : MeasurableEmbedding (encode (X := Y)) :=
    MeasurableEmbedding.of_measurable_inverse_on_range enc_meas range_meas dec_meas decode_encode
  have hb := (C01_02.standardBorel_trace_iff (range (encode (X := Y)))).mpr h.measurableSet_range
  obtain ⟨t, ht, hp⟩ := hb.polish
  let e := h.equivRange
  letI : TopologicalSpace (Closeds Y) := t.induced e
  refine ⟨inferInstance, ⟨?_⟩, e.toEquiv.polishSpace_induced⟩
  rw [borel_comap, ← ht.measurable_eq]
  exact e.measurableEmbedding.comap_eq.symm

end PC2D1.FND06.Effros
