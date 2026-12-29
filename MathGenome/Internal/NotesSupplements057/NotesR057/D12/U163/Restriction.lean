import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D12.U163.Restriction

/-! R057-D12-163. The disk Green function controls the punctured-disk one. -/
open Metric Set D12Complex D12Complex.PunctureIrregularity
open scoped Topology

namespace NotesR057.D12.U163

private lemma disk_green (a : ℂ) (ha : a ∈ puncturedDisk) :
    IsPositiveGreen (ball 0 1) a (canonicalGreen (ball 0 1) a) := by
  have hd : IsDomain (ball (0 : ℂ) 1) :=
    ⟨⟨a, ha.1⟩, isOpen_ball, (convex_ball (0 : ℂ) 1).isPreconnected⟩
  exact (CanonicalGreen.canonical_green _ a hd isBounded_ball ha.1).1

theorem disk_competitor (a : ℂ) (ha : a ∈ puncturedDisk) :
    IsPositiveGreen puncturedDisk a (canonicalGreen (ball 0 1) a) := by
  obtain ⟨hg, ⟨r, hr, _, h, hh, he⟩, hp⟩ := disk_green a ha
  have hs : puncturedDisk \ {a} ⊆ ball 0 1 \ {a} :=
    fun _ hz => ⟨hz.1.1, hz.2⟩
  refine ⟨⟨disk_open.sdiff isClosed_singleton, hg.2.1.mono hs,
    fun z hz => hg.2.2 z (hs hz)⟩, ?_, fun z hz => hp z (hs hz)⟩
  obtain ⟨s, hspos, hsub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (ball_mem_nhds a hr) (disk_open.mem_nhds ha))
  have hsr : ball a s ⊆ ball a r := fun _ hz => (hsub hz).1
  exact ⟨s, hspos, fun _ hz => (hsub hz).2, h,
    ⟨isOpen_ball, hh.2.1.mono hsr, fun z hz => hh.2.2 z (hsr hz)⟩,
    fun _ hz => he ⟨hsr hz.1, hz.2⟩⟩

theorem punctured_comparison (a : ℂ) (ha : a ∈ puncturedDisk)
    (z : ℂ) (hz : z ∈ puncturedDisk \ {a}) :
    0 < canonicalGreen puncturedDisk a z ∧
    canonicalGreen puncturedDisk a z ≤ canonicalGreen (ball 0 1) a z := by
  obtain ⟨hd, hb, _⟩ := punctured_disk_geometry
  have h := CanonicalGreen.canonical_green _ a hd hb ha
  exact ⟨h.1.2.2 z hz, h.2 _ (disk_competitor a ha) z hz⟩

theorem punctured_bound (a : ℂ) (ha : a ∈ puncturedDisk) :
    ∃ r : ℝ, 0 < r ∧ ball 0 r \ {0} ⊆ puncturedDisk \ {a} ∧
      ∃ M : ℝ, ∀ z ∈ ball 0 r \ {0}, |canonicalGreen puncturedDisk a z| ≤ M := by
  let g := canonicalGreen (ball 0 1) a
  have hg : HarmonicOn (ball 0 1 \ {a}) g := (disk_green a ha).1
  have h0 : (0 : ℂ) ∈ ball 0 1 \ {a} :=
    ⟨mem_ball_self zero_lt_one, Ne.symm (show a ≠ 0 from ha.2)⟩
  have hn := hg.1.mem_nhds h0
  have hc : ContinuousAt g 0 := hg.2.1.continuousOn.continuousAt hn
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem hn (hc.preimage_mem_nhds (Iio_mem_nhds (lt_add_one (g 0)))))
  have hs : ball 0 r \ {0} ⊆ puncturedDisk \ {a} :=
    fun _ hz => ⟨⟨(hsub hz.1).1.1, hz.2⟩, (hsub hz.1).1.2⟩
  refine ⟨r, hr, hs, g 0 + 1, ?_⟩
  intro z hz
  obtain ⟨hp, hle⟩ := punctured_comparison a ha z (hs hz)
  rw [abs_of_pos hp]
  exact hle.trans (le_of_lt (show g z < g 0 + 1 from (hsub hz.1).2))

end NotesR057.D12.U163
