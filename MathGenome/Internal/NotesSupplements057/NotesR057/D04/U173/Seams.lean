import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D04.U173.Seams
import MathGenome.Internal.MultivariableAnalysis.D04.C15.FiniteGeometricUnionIntegral
import MathGenome.Internal.MultivariableAnalysis.D04.C14.GraphTransitionsAndIntrinsicBoundary

/-! R057-D04-173. Construct the exact seam set of a mixed family. -/
open Set
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C15.CellsChainsAndIntegrals.Model
open D04.GeometricUnion

namespace NotesR057.D04.U173

variable {d n : ℕ}

private def Covered (k : ℕ) (A : Set (E n)) : Prop :=
  ∃ P : Set (CompactSeam k n), P.Countable ∧
    A ⊆ ⋃ p : P, p.val.map '' p.val.parameter

private lemma covered_iUnion {k : ℕ} {ι : Type} [Countable ι]
    (B : ι → Set (E n)) (h : ∀ i, Covered k (B i)) :
    Covered k (⋃ i, B i) := by
  unfold Covered at *
  choose P hP hB using h
  refine ⟨⋃ i, P i, Set.countable_iUnion hP, iUnion_subset fun i x hx => ?_⟩
  obtain ⟨p, hp⟩ := mem_iUnion.mp (hB i hx)
  exact mem_iUnion.mpr ⟨⟨p.val, mem_iUnion.mpr ⟨i, p.property⟩⟩, hp⟩

private lemma lower_covered {B : Set (E n)} (h : LowerPiece d n B) :
    Covered (d+1) B := by
  cases h with
  | parameter hm S f hf => exact local_parameter_compact_cover hm S f hf
  | embedded hm _ hM => exact embedded_compact_cover hm _ hM
  | boundary M hM =>
    exact embedded_compact_cover (Nat.lt_succ_self d) _
      (D04.boundaryless_iff.mp (D04.intrinsic_boundary_manifold hM)).1
  | face a i ε =>
    let b := cellFace a i ε
    apply local_parameter_compact_cover (Nat.lt_succ_self d) (cube d) (cellExtension b)
    intro x hx
    have hU := (extension_spec b).1.mem_nhds ((extension_spec b).2.1 hx)
    exact ⟨extensionDomain b, cellExtension b, hU,
      (D04.Cells.extension_C1 b).contDiffAt hU, fun _ _ => rfl⟩

/-- The auxiliary images may extend past the intersections. Only the
intersections enter the compact carrier. -/
theorem mixed_overlap_seams : mixed_overlap_seamsType := by
  intro d n ι _ A hA h
  refine ⟨⟨_, compact_overlap_carrier A hA, ?_⟩, rfl⟩
  change Covered (d+1) (⋃ i, ⋃ j : {j : ι // j ≠ i}, A i ∩ A j.val)
  apply covered_iUnion
  intro i
  apply covered_iUnion
  intro j
  obtain ⟨T, ht, hT, hsub⟩ := h i j.val (Ne.symm j.property)
  have : Countable T := ht.to_subtype
  obtain ⟨P, hp, hcov⟩ := covered_iUnion (k := d+1) (fun B : T => B.val)
    (fun B => lower_covered (hT B.val B.property))
  refine ⟨P, hp, hsub.trans (Subset.trans ?_ hcov)⟩
  intro x hx
  obtain ⟨B, hB, hxB⟩ := mem_sUnion.mp hx
  exact mem_iUnion.mpr ⟨⟨B, hB⟩, hxB⟩

end NotesR057.D04.U173
