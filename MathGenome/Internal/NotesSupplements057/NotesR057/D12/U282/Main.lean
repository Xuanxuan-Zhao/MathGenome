import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D12.U282.Main
import MathGenome.Internal.NotesSupplements057.NotesR057.D12.U282.Cycle
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch08.ResidueCycle

open Set Metric MeasureTheory
open D12Complex D12Complex.IndentedHalfDisk.Definitions

namespace NotesR057.D12.U282

/-- R057-D12-282. The closed disk controls the index even when Ω has holes. -/
theorem finiteIndentedHalfDisk : Specs.NotesR057.D12.U282.finiteIndentedHalfDisk_type := by
  intro A f r Ω hr hA hΩ hsub hf
  have hAΩ : (A : Set ℂ) ⊆ Ω := by
    intro a ha
    apply hsub
    rw [mem_closedBall, dist_zero_right]
    exact (hA a ha).le
  obtain ⟨η, hη, cycles⟩ := indentedCycle A r hr hA
  refine ⟨η, hη, ?_⟩
  intro ε hε
  obtain ⟨Γ, ht, hdisk, hav, hi, hext, calcOn, _⟩ := cycles ε hε
  have htrace := hdisk.trans hsub
  have hzero : ∀ w ∉ Ω, Γ.index w = 0 :=
    fun w hw => hext w (fun h => hw (hsub h))
  have hc : ContinuousOn f Γ.trace := by
    intro z hz
    exact (hf.2 z ⟨htrace hz, disjoint_left.mp hav hz⟩).continuousAt.continuousWithinAt
  obtain ⟨hd, ho, hs, hint⟩ := calcOn f hc
  refine ⟨hd, ho, hs, ⟨Γ, ht, hdisk, hav, hi, hzero, hint⟩, ?_⟩
  obtain ⟨s, hm, heq⟩ := ResidueCycle.residue_theorem Ω (A : Set ℂ) f Γ hΩ hAΩ
    (A.finite_toSet.isClosed.preimage continuous_subtype_val) A.finite_toSet.isDiscrete
    hf htrace hav hzero
  have active : s = A.filter (fun a => 0 < a.im) := by
    ext a
    rw [hm, Finset.mem_filter, Finset.mem_coe]
    by_cases ha : a ∈ A
    · simp [ha, hi a ha]
    · simp [ha]
  rw [← hint, heq, active]
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  obtain ⟨haA, hpos⟩ := Finset.mem_filter.mp ha
  rw [hi a haA, if_pos hpos, one_mul]

/-- R057-D12-282. With no real excluded points every radius family is admissible. -/
theorem noRealSingularities : Specs.NotesR057.D12.U282.noRealSingularities_type := by
  intro A f r Ω hr hA hΩ hsub hf hnr ε
  haveI : IsEmpty (realSingularities A) :=
    ⟨fun x => hnr _ ((IndentedHalfDisk.mem_realSingularities A _).mp x.property)
      (Complex.ofReal_im _)⟩
  obtain ⟨η, _, h⟩ := finiteIndentedHalfDisk A f r Ω hr hA hΩ hsub hf
  obtain ⟨hd, ho, _, cycle, heq⟩ := h ε (fun x => isEmptyElim x)
  have full : deletedDiameter (realSingularities A) r ε = Icc (-r) r := by
    simp [deletedDiameter]
  rw [full] at hd
  refine ⟨full, by simp, hd, ho, cycle, ?_⟩
  simpa [boundaryIntegral, full] using heq

end NotesR057.D12.U282
