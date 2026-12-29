import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D03.U203.Main
import Mathlib.Topology.Constructions
import Mathlib.Topology.Sequences

namespace NotesR057.D03.U203

/-- R057-D03-203. Extract in the product of the individual compact balls. -/
theorem pointwiseExtraction : Specs.NotesR057.D03.U203.pointwiseExtraction := by
  intro K E _ _ F D hD hb
  by_cases he : D = ∅
  · subst D
    exact ⟨id, strictMono_id, fun _ => rfl, fun _ => 0, fun x => False.elim x.property⟩
  letI : Countable D := hD.to_subtype
  have bounds := fun x : D => hb x.val x.property
  let r : D → ℝ := fun x => Classical.choose (bounds x)
  let B (x : D) := Metric.closedBall (0 : E) (r x)
  letI : ∀ x : D, CompactSpace (B x) := fun x =>
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 (r x))
  let u : ℕ → ((x : D) → B x) := fun n x => ⟨F n x.val, by
    change dist (F n x.val) 0 ≤ r x
    rw [dist_zero_right]
    exact Classical.choose_spec (bounds x) n⟩
  obtain ⟨L, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq u
  refine ⟨φ, hφ, fun h => (he h).elim, fun x => (L x).val, fun x => ?_⟩
  exact (continuous_subtype_val.tendsto (L x)).comp (tendsto_pi_nhds.mp hlim x)

/-- R057-D03-203. Use the family's single bound at every coordinate. -/
theorem uniformExtraction : Specs.NotesR057.D03.U203.uniformExtraction := by
  intro E _ _ K F D hD hb
  obtain ⟨M, _, hM⟩ := hb
  obtain ⟨φ, hφ, _, hL⟩ := pointwiseExtraction (fun n x => F n x) D hD
    (fun x _ => ⟨M, fun n => hM (F n) ⟨n, rfl⟩ x⟩)
  exact ⟨φ, hφ, hL⟩

end NotesR057.D03.U203
