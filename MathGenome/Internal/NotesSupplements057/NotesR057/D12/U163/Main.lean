import MathGenome.Internal.NotesSupplements057.NotesR057.D12.U163.Extension

open Metric Set Filter D12Complex D12Complex.PunctureIrregularity
open scoped Topology

namespace NotesR057.D12.U163

/-- R057-D12-163. Deleting zero preserves the Green function away from the pole. -/
theorem punctured_green (a : ℂ) (ha : a ∈ puncturedDisk) :
    EqOn (canonicalGreen puncturedDisk a) (canonicalGreen (ball 0 1) a)
      (puncturedDisk \ {a}) ∧
    Tendsto (canonicalGreen puncturedDisk a) (𝓝[puncturedDisk] 0)
      (𝓝 (canonicalGreen (ball 0 1) a 0)) ∧
    0 < canonicalGreen (ball 0 1) a 0 := by
  have hd : IsDomain (ball (0 : ℂ) 1) :=
    ⟨⟨a, ha.1⟩, isOpen_ball, (convex_ball (0 : ℂ) 1).isPreconnected⟩
  have hg : IsLeastPositiveGreen (ball 0 1) a (canonicalGreen (ball 0 1) a) :=
    CanonicalGreen.canonical_green _ a hd isBounded_ball ha.1
  have he : EqOn (canonicalGreen puncturedDisk a) (canonicalGreen (ball 0 1) a)
      (puncturedDisk \ {a}) := by
    obtain ⟨v, hv, hev, _⟩ := punctured_extension a ha
    intro z hz
    exact le_antisymm (punctured_comparison a ha z hz).2
      ((hg.2 v hv z ⟨hz.1.1, hz.2⟩).trans_eq (hev hz))
  have h0 : (0 : ℂ) ∈ ball 0 1 \ {a} :=
    ⟨mem_ball_self zero_lt_one, Ne.symm (show a ≠ 0 from ha.2)⟩
  refine ⟨he, ?_, hg.1.2.2 0 h0⟩
  have hn := hg.1.1.1.mem_nhds h0
  have hc : ContinuousAt (canonicalGreen (ball 0 1) a) 0 :=
    hg.1.1.2.1.continuousOn.continuousAt hn
  apply (hc.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hn] with z hz hz'
  exact (he ⟨hz, hz'.2⟩).symm

end NotesR057.D12.U163
