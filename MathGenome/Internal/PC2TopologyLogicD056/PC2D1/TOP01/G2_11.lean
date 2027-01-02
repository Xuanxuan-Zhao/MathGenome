import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.G2_11
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.G2_8
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.G2_9
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.G2_10

namespace PC2D1.TOP01
open CubeSpec

theorem cubeCover {n : ℕ} {ι : Type*} [Finite ι] (U : ι → Set (Cube n))
    (hU : Covers.OpenCover U)
    (h : ∀ i j, (U i ∩ lowerFace j).Nonempty → ¬ (U i ∩ upperFace j).Nonempty) :
    ∃ (x : Cube n) (s : Finset ι), n + 1 ≤ s.card ∧ ∀ i ∈ s, x ∈ U i := by
  classical
  let z : Cube n := ⟨0, by intro j; simp⟩
  by_cases hn : 1 ≤ n
  swap
  · obtain ⟨i, hi⟩ := hU.1 z
    exact ⟨z, {i}, by rw [Finset.card_singleton]; omega, by simpa using hi⟩
  letI : Nonempty (Cube n) := ⟨z⟩
  letI := Fintype.ofFinite ι
  let L := fun i (j : Fin n) => (U i ∩ lowerFace j).Nonempty
  let O := fun i => ⋂ j : Fin n, if L i j then {v : Fin n → ℝ | v j < 0}
    else {v : Fin n → ℝ | 0 < v j}
  have ho (i) : IsOpen (O i) := by
    apply isOpen_iInter_of_finite
    intro j
    split
    · exact isOpen_lt (continuous_apply j) continuous_const
    · exact isOpen_lt continuous_const (continuous_apply j)
  have he (i) : (O i).Nonempty := by
    refine ⟨fun j => if L i j then -1 else 1, Set.mem_iInter.mpr ?_⟩
    intro j
    by_cases hj : L i j <;> simp [hj]
  obtain ⟨v, hv, hind, -⟩ := generalPosition hn O ho he
  obtain ⟨w, hw, hr, -, hp⟩ := G2_8.subordinate_weights U hU
  let A (x : Cube n) := Finset.univ.filter fun i => x ∈ U i
  have mem (x) (i) : i ∈ A x ↔ x ∈ U i := by simp [A]
  have ne (x) : (A x).Nonempty := by
    obtain ⟨i, hi⟩ := hU.1 x
    exact ⟨i, (mem x i).mpr hi⟩
  let G (x : Cube n) := ∑ i, w i x • v i
  have active (x) : G x = ∑ i ∈ A x, w i x • v i := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have hz : w i x = 0 :=
      le_antisymm (le_of_not_gt (fun p => hi ((mem x i).mpr ((hp i x).mp p)))) (hr i x).1
    rw [hz, zero_smul]
  let F (x : Cube n) := (coordinateEquiv n).symm (G x)
  have hc : Continuous F := by
    apply (coordinateEquiv n).symm.continuous.comp (f := G)
    exact continuous_finsetSum _ fun i _ => (hw i).smul continuous_const
  have coord (x) (j : Fin n) : F x j = ∑ i ∈ A x, w i x * v i j := by
    change G x j = _
    rw [active, Finset.sum_apply]
    rfl
  have hl (j : Fin n) (x) (hx : x ∈ lowerFace j) : F x j < 0 := by
    rw [coord]
    apply Finset.sum_neg _ (ne x)
    intro i hi
    have hi' := (mem x i).mp hi
    have hj : L i j := ⟨x, hi', hx⟩
    apply mul_neg_of_pos_of_neg ((hp i x).mpr hi')
    have t := Set.mem_iInter.mp (hv i) j
    rw [if_pos hj] at t
    exact t
  have hu (j : Fin n) (x) (hx : x ∈ upperFace j) : 0 < F x j := by
    rw [coord]
    apply Finset.sum_pos _ (ne x)
    intro i hi
    have hi' := (mem x i).mp hi
    have hj : ¬ L i j := fun p => h i j p ⟨x, hi', hx⟩
    apply mul_pos ((hp i x).mpr hi')
    have t := Set.mem_iInter.mp (hv i) j
    rw [if_neg hj] at t
    exact t
  obtain ⟨x, hx⟩ := inwardZero n hn F hc hl hu
  refine ⟨x, A x, ?_, fun i => (mem x i).mp⟩
  by_contra! hsmall
  have hg : G x = 0 := by
    apply (coordinateEquiv n).symm.injective
    rw [map_zero]
    exact hx
  rw [active] at hg
  obtain ⟨i, hi⟩ := ne x
  exact ((hp i x).mpr ((mem x i).mp hi)).ne'
    (linearIndepOn_finset_iff.mp (hind (A x) (by omega)) (fun k => w k x) hg i hi)

end PC2D1.TOP01
