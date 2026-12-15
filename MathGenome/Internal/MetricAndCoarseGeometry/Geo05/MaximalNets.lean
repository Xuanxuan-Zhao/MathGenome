import Mathlib.Order.Zorn
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Approximation
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MaximalNets

namespace Geo05

universe u

abbrev IsSeparated : Specs.Geo05.IsSeparatedType.{u} := @Specs.Geo05.IsSeparated

abbrev IsMaximalSeparated : Specs.Geo05.IsMaximalSeparatedType.{u} :=
  @Specs.Geo05.IsMaximalSeparated

theorem exists_maximalSeparated {X : Type u} [MetricSpace X] [Nonempty X]
    {r : ℝ} (_hr : 0 < r) :
    ∃ V : Set X, IsMaximalSeparated r V := by
  refine zorn_subset {V : Set X | IsSeparated r V} ?_
  intro chain hSeparated hChain
  refine ⟨⋃₀ chain, ?_, fun _ hS => Set.subset_sUnion_of_mem hS⟩
  intro x hx y hy hxy
  obtain ⟨A, hA, hxA⟩ := Set.mem_sUnion.mp hx
  obtain ⟨B, hB, hyB⟩ := Set.mem_sUnion.mp hy
  have hSepA : IsSeparated r A := hSeparated hA
  have hSepB : IsSeparated r B := hSeparated hB
  rcases hChain.total hA hB with hAB | hBA
  · exact hSepB (hAB hxA) hyB hxy
  · exact hSepA hxA (hBA hyB) hxy

theorem maximalSeparated_exists_dist_lt {X : Type u} [MetricSpace X] [Nonempty X]
    {r : ℝ} {V : Set X} (_hr : 0 < r) (hV : IsMaximalSeparated r V)
    {x : X} (hx : x ∉ V) : ∃ v ∈ V, dist x v < r := by
  classical
  by_contra h
  have hFar (v : X) (hv : v ∈ V) : r ≤ dist x v :=
    le_of_not_gt fun hlt => h ⟨v, hv, hlt⟩
  have hSep : IsSeparated r V := hV.1
  have hInsert : IsSeparated r (insert x V) := by
    intro a ha b hb hab
    rcases Set.mem_insert_iff.mp ha with haEq | haV
    · rcases Set.mem_insert_iff.mp hb with hbEq | hbV
      · exact (hab (haEq.trans hbEq.symm)).elim
      · rw [haEq]
        exact hFar b hbV
    · rcases Set.mem_insert_iff.mp hb with hbEq | hbV
      · rw [hbEq, dist_comm]
        exact hFar a haV
      · exact hSep haV hbV hab
  have hEq : insert x V = V :=
    Maximal.eq_of_superset hV hInsert (Set.subset_insert x V)
  exact hx (hEq ▸ Set.mem_insert x V)

theorem maximalSeparated_isNet {X : Type u} [MetricSpace X] [Nonempty X]
    {r : ℝ} {V : Set X} (hr : 0 < r) (hV : IsMaximalSeparated r V) :
    IsNet ⟨r, hr.le⟩ Set.univ V := by
  classical
  refine ⟨Set.subset_univ V, isDenseWithin_iff.mpr ?_⟩
  intro x _
  by_cases hx : x ∈ V
  · exact ⟨x, hx, (dist_self x).trans_le hr.le⟩
  · obtain ⟨v, hv, hdist⟩ := maximalSeparated_exists_dist_lt hr hV hx
    exact ⟨v, hv, hdist.le⟩

end Geo05
