import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Words
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.WordComparison
import Mathlib.Data.Finset.Lattice.Fold

namespace Geo05

variable {G : Type*} [Group G] {S T : Set G}

private theorem exists_wordLength_le_mul (hSf : S.Finite)
    (hS : Subgroup.closure S = ⊤) (hT : Subgroup.closure T = ⊤) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ g : G, wordLength hT g ≤ C * wordLength hS g := by
  let P := Group.Generators.ofSet hS
  let Q := Group.Generators.ofSet hT
  let C := hSf.toFinset.sup Q.wordLength + 1
  have hgen (s : S) : Q.wordLength (s : G) ≤ C :=
    (Finset.le_sup (f := Q.wordLength) (hSf.mem_toFinset.mpr s.property)).trans (Nat.le_succ _)
  have hword (w : List (S × Bool)) : Q.wordLength (P.wordProd w) ≤ C * w.length := by
    induction w with
    | nil => simp
    | cons letter w ih =>
      obtain ⟨s, b⟩ := letter
      have hletter : Q.wordLength (cond b (P.val s) (P.val s)⁻¹) ≤ C := by
        change Q.wordLength (cond b (s : G) (s : G)⁻¹) ≤ C
        cases b <;> simpa using hgen s
      rw [P.wordProd_cons, List.length_cons, Nat.mul_succ, Nat.add_comm]
      exact (Q.wordLength_mul_le _ _).trans (Nat.add_le_add hletter ih)
  refine ⟨C, Nat.succ_le_succ (Nat.zero_le _), fun g => ?_⟩
  obtain ⟨w, hw, rfl⟩ := P.exists_isGeodesic g
  change Q.wordLength (P.wordProd w) ≤ C * P.wordLength (P.wordProd w)
  rw [hw.eq]
  exact hword w

/-- The identity between two finite generating-set word metrics is bilipschitz. -/
theorem wordDist_comparison (hSf : S.Finite) (hTf : T.Finite)
    (hS : Subgroup.closure S = ⊤) (hT : Subgroup.closure T = ⊤) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ g k : G,
      wordDist hS g k / C ≤ wordDist hT g k ∧ wordDist hT g k ≤ C * wordDist hS g k := by
  obtain ⟨A, hA, hST⟩ := exists_wordLength_le_mul hSf hS hT
  obtain ⟨B, _, hTS⟩ := exists_wordLength_le_mul hTf hT hS
  let C := max A B
  have hC : 1 ≤ C := hA.trans (le_max_left _ _)
  have hC_real : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
  refine ⟨(C : ℝ), hC_real, fun g k => ⟨?_, ?_⟩⟩
  · rw [div_le_iff₀ (lt_of_lt_of_le zero_lt_one hC_real), mul_comm]
    have h := (hTS (g⁻¹ * k)).trans (Nat.mul_le_mul_right _ (le_max_right A B))
    unfold wordDist
    exact_mod_cast h
  · have h := (hST (g⁻¹ * k)).trans (Nat.mul_le_mul_right _ (le_max_left A B))
    unfold wordDist
    exact_mod_cast h

end Geo05
