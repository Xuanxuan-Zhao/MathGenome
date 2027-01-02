import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.G2_6
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.BinaryMetric
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.G1_4
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.G1_7
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.G2_5

open Filter Topology TopologicalSpace

namespace PC2D1.TOP01.Binary
attribute [local instance] metric

theorem cantorMetric :
    Specs.distance ∧ Specs.ultrametric ∧ Specs.clopen ∧ Specs.ball ∧ Specs.basis :=
  ⟨distance, ultrametric, clopen, ball, basis⟩

theorem cantorCompact : CompactSpace X :=
  compactProduct (fun _ : ℕ => Bool)

theorem cantorSubsequence :
    ∀ x : ℕ → X, ∃ a : X, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 a) :=
  (compact_iff_subsequence X).mp cantorCompact

theorem cantorNonempty : Nonempty X := ⟨fun _ => false⟩

theorem cantorDimension : DimValue.Dim X = 0 := by
  letI := cantorCompact
  letI := cantorNonempty
  have h : DimValue.DimLE X 0 := by
    apply (G2_5.dimLE_zero_iff_clopen_basis X).mpr
    refine isTopologicalBasis_of_isOpen_of_nhds (fun _ hs => hs.2) ?_
    intro x U hx hu
    obtain ⟨S, ⟨y, k, rfl⟩, hmem, hsub⟩ := basis.isOpen_iff.mp hu x hx
    exact ⟨_, clopen y k, hmem, hsub⟩
  simpa using (DimTest.dim_eq_iff_isLeast X 0).mpr ⟨h, fun _ _ => Nat.zero_le _⟩

end PC2D1.TOP01.Binary
