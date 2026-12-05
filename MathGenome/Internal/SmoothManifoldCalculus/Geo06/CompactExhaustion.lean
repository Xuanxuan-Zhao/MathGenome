import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.CompactExhaustion
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ManifoldTopology
import Mathlib.Topology.Compactness.SigmaCompact

import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ManifoldTopology
namespace Geo06.CompactExhaustion

open Set

universe u

theorem exists_compact_exhaustion_conditional
    (localCompactness : Specs.Geo06.ManifoldTopology.locallyCompactSpaceType.{u}) :
    Specs.Geo06.CompactExhaustion.exists_compact_exhaustionType.{u} := by
  intro n kind M _ A
  let : LocallyCompactSpace M := localCompactness A
  let : SecondCountableTopology M := A.secondCountable
  let K := CompactExhaustion.choice M
  refine ⟨K, K.isCompact, K.subset_interior_succ, eq_univ_of_forall ?_⟩
  intro x
  obtain ⟨j, hx⟩ := K.exists_mem x
  exact mem_iUnion.mpr ⟨j + 1, mem_iUnion.mpr
    ⟨Nat.succ_le_succ (Nat.zero_le j), K.subset_interior_succ j hx⟩⟩

end Geo06.CompactExhaustion

universe v8_closure_0c631f2f89131811_u0
theorem _root_.«Geo06».«CompactExhaustion».«exists_compact_exhaustion» : _root_.«Specs».«Geo06».«CompactExhaustion».«exists_compact_exhaustionType».{v8_closure_0c631f2f89131811_u0} :=
  @_root_.«Geo06».«CompactExhaustion».«exists_compact_exhaustion_conditional».{v8_closure_0c631f2f89131811_u0} (@_root_.«Geo06».«ManifoldTopology».«locallyCompactSpace».{v8_closure_0c631f2f89131811_u0})
