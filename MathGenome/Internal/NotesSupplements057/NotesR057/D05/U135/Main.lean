import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D05.U135.Main
import Mathlib.Data.Fintype.EquivFin

namespace NotesR057.D05.U135

/-- R057-D05-135. The summation functional separates each finite family
of coordinates from the full family. -/
theorem infiniteCoordinates : Specs.NotesR057.D05.U135.infiniteCoordinates := by
  intro K _ f g
  have outside (s : Finset ℕ) : ∃ j ∉ s,
      (∀ i ∈ s, f i (Finsupp.single j 1) = 0) ∧ g (Finsupp.single j 1) = 1 := by
    obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset s
    refine ⟨j, hj, ?_, by simp [g]⟩
    intro i hi
    have hji : j ≠ i := fun e => hj (e.symm ▸ hi)
    exact Finsupp.single_eq_of_ne hji.symm
  refine ⟨?_, ?_, ?_, outside⟩
  · apply eq_bot_iff.mpr
    intro x hx
    change x = 0
    ext i
    exact LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hx i)
  · intro hg
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hg
    obtain ⟨j, _, hzero, hone⟩ := outside c.support
    apply zero_ne_one (α := K)
    rw [← hone, ← hc, Finsupp.sum, LinearMap.sum_apply]
    exact (Finset.sum_eq_zero fun i hi => by simp [hzero i hi]).symm
  · intro x
    simp [g, Finsupp.linearCombination_apply, Finsupp.sum]

end NotesR057.D05.U135
