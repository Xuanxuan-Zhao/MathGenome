import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTSelectorTree

open MeasureTheory Set TopologicalSpace
namespace A056.Transport.SelectorTree

variable {A B : Type*} [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
  [MetricSpace B]

private theorem cell_cover {c : ℕ → B} (hc : DenseRange c) (s : List ℕ) :
    cell c s = ⋃ i, cell c (i :: s) := by
  apply Subset.antisymm
  · intro b hb
    obtain ⟨i, hi⟩ := hc.exists_dist_lt b
      (pow_pos (half_pos (zero_lt_one : (0 : ℝ) < 1)) (s.length + 1))
    exact mem_iUnion.mpr ⟨i, by rw [cell]; exact ⟨hb, Metric.mem_closedBall.mpr hi.le⟩⟩
  · exact iUnion_subset fun i => by rw [cell]; exact inter_subset_left

private noncomputable def hull (ξ : Measure A) (P : List ℕ → Set A) : List ℕ → Set A
  | [] => toMeasurable ξ (P []) ∩ closure (P [])
  | i :: s => (toMeasurable ξ (P (i :: s)) ∩ closure (P (i :: s))) ∩ hull ξ P s

theorem exists_tree [SeparableSpace B] [Nonempty B]
    (ξ : Measure A) [IsProbabilityMeasure ξ] (F : Set (A × B))
    (hf : ∀ a, ∃ b, (a,b) ∈ F) :
    ∃ (c : ℕ → B) (H : List ℕ → Set A), IsTree ξ F c H := by
  let c := denseSeq B
  have hc : DenseRange c := denseRange_denseSeq B
  let P := projection F c
  let H := hull ξ P
  have nested (s : List ℕ) (i : ℕ) : cell c (i :: s) ⊆ cell c s := by
    rw [cell]
    exact inter_subset_left
  have pc (s : List ℕ) : P s = ⋃ i, P (i :: s) := by
    apply Subset.antisymm
    · rintro a ⟨b, hb, hab⟩
      rw [cell_cover hc] at hb
      obtain ⟨i, hi⟩ := mem_iUnion.mp hb
      exact mem_iUnion.mpr ⟨i, b, hi, hab⟩
    · exact iUnion_subset fun i a ⟨b, hb, hab⟩ => ⟨b, nested s i hb, hab⟩
  have hm (s) : MeasurableSet (H s) := by
    unfold H
    induction s with
    | nil => rw [hull]; exact (measurableSet_toMeasurable ..).inter isClosed_closure.measurableSet
    | cons i s ih =>
      rw [hull]
      exact ((measurableSet_toMeasurable ..).inter isClosed_closure.measurableSet).inter ih
  have sub (s) : P s ⊆ H s := by
    unfold H
    induction s with
    | nil => rw [hull]; exact subset_inter (subset_toMeasurable ..) subset_closure
    | cons i s ih =>
      rw [hull]
      apply subset_inter (subset_inter (subset_toMeasurable ..) subset_closure)
      exact (show P (i :: s) ⊆ P s by rw [pc s]; exact subset_iUnion (fun j => P (j :: s)) i).trans ih
  have upper (s) : H s ⊆ toMeasurable ξ (P s) ∩ closure (P s) := by
    unfold H
    cases s with
    | nil => rw [hull]
    | cons i s => rw [hull]; exact inter_subset_left
  have mass (s) : ξ (H s) = ξ (P s) := by
    exact le_antisymm ((measure_mono ((upper s).trans inter_subset_left)).trans
      (measure_toMeasurable _).le) (measure_mono (sub s))
  have dec (s i) : H (i :: s) ⊆ H s := by
    unfold H
    rw [hull]
    exact inter_subset_right
  refine ⟨c, H, hc, ?_, nested, cell_cover hc, pc, ?_, hm, sub,
    fun s => (upper s).trans inter_subset_right, mass, dec, ?_⟩
  · intro s
    induction s with
    | nil => rw [cell]; exact isClosed_univ
    | cons i s ih => rw [cell]; exact ih.inter Metric.isClosed_closedBall
  · apply eq_univ_of_forall
    intro a
    obtain ⟨b, hab⟩ := hf a
    exact sub [] ⟨b, by rw [cell]; exact mem_univ _, hab⟩
  · unfold failures
    apply measure_iUnion_null
    intro s
    have hu : MeasurableSet (⋃ i, H (i :: s)) := MeasurableSet.iUnion fun i => hm _
    rw [measure_sdiff (iUnion_subset (dec s)) hu.nullMeasurableSet (measure_ne_top ξ _),
      mass, tsub_eq_zero_iff_le]
    apply measure_mono
    rw [pc s]
    exact iUnion_mono fun i => sub _

end A056.Transport.SelectorTree
