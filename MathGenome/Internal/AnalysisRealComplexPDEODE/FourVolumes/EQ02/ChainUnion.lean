import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.Curves
import Mathlib.Order.Zorn

open Set Filter MeasureTheory
open scoped Topology
namespace FourVolumes.EQ02.ChainUnion
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {U : Set (ℝ × E)} {f : ℝ → E → E} {I J : Set ℝ} {x y : ℝ → E}

private lemma segment_nhds {t : ℝ} (ht : t ∈ I) :
    ∃ a ∈ I, ∃ b ∈ I, Icc a b ∈ 𝓝[I] t := by
  have l : ∃ a ∈ I, Ici a ∈ 𝓝[I] t := by
    by_cases h : ∃ a ∈ I, a < t
    · obtain ⟨a, ha, hat⟩ := h
      exact ⟨a, ha, mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hat)⟩
    · exact ⟨t, ht, mem_of_superset self_mem_nhdsWithin fun a ha =>
        le_of_not_gt fun ha' => h ⟨a, ha, ha'⟩⟩
  have r : ∃ b ∈ I, Iic b ∈ 𝓝[I] t := by
    by_cases h : ∃ b ∈ I, t < b
    · obtain ⟨b, hb, htb⟩ := h
      exact ⟨b, hb, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds htb)⟩
    · exact ⟨t, ht, mem_of_superset self_mem_nhdsWithin fun b hb =>
        le_of_not_gt fun hb' => h ⟨b, hb, hb'⟩⟩
  obtain ⟨a, ha, la⟩ := l
  obtain ⟨b, hb, rb⟩ := r
  exact ⟨a, ha, b, hb, inter_mem la rb⟩

private lemma solution_of_pieces (hne : I.Nontrivial)
    (pieces : ∀ a ∈ I, ∀ b ∈ I, ∃ J y, IntegralSolution U f J y ∧
      a ∈ J ∧ b ∈ J ∧ ExtendsCurve J y I x) :
    IntegralSolution U f I x := by
  obtain ⟨s, hs⟩ := hne.nonempty
  refine ⟨s, ⟨?_, hne⟩, hs, ?_, ?_, ?_, ?_⟩
  · constructor
    intro a ha b hb
    obtain ⟨J, y, ⟨_, hJ, _⟩, ha', hb', hsub, _⟩ := pieces a ha b hb
    exact (hJ.1.out ha' hb').trans hsub
  · intro a ha
    obtain ⟨J, y, ⟨_, _, _, hg, _⟩, ha', _, _, he⟩ := pieces a ha a ha
    rw [he ha']
    exact hg a ha'
  · intro t ht
    obtain ⟨a, ha, b, hb, hn⟩ := segment_nhds ht
    obtain ⟨J, y, ⟨_, hJ, _, _, hc, _⟩, ha', hb', _, he⟩ := pieces a ha b hb
    have hmem : J ∈ 𝓝[I] t := mem_of_superset hn (hJ.1.out ha' hb')
    exact (hc.congr he t (mem_of_mem_nhdsWithin ht hmem)).mono_of_mem_nhdsWithin hmem
  · intro a ha b hb
    obtain ⟨J, y, ⟨_, hJ, _, _, _, hi, _⟩, ha', hb', _, he⟩ := pieces a ha b hb
    apply (hi a ha' b hb').congr
    intro r hr
    exact congrArg (f r) (he (hJ.1.uIcc_subset ha' hb' (uIoc_subset_uIcc hr))).symm
  · intro t ht
    obtain ⟨J, y, ⟨c, hJ, hc', _, _, hi, eq⟩, hs', ht', _, he⟩ := pieces s hs t ht
    have heq : EqOn (fun r => f r (x r)) (fun r => f r (y r)) (uIcc s t) :=
      fun r hr => congrArg (f r) (he (hJ.1.uIcc_subset hs' ht' hr))
    rw [he ht', he hs', intervalIntegral.integral_congr heq, eq t ht', eq s hs',
      add_assoc, intervalIntegral.integral_add_adjacent_intervals (hi c hc' s hs') (hi s hs' t ht')]

private def curveGraph (I : Set ℝ) (x : ℝ → E) : Set (ℝ × E) :=
  {z | z.1 ∈ I ∧ z.2 = x z.1}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma graph_subset :
    curveGraph I x ⊆ curveGraph J y ↔ ExtendsCurve I x J y := by
  constructor
  · intro h
    have H (t : ℝ) (ht : t ∈ I) : (t, x t) ∈ curveGraph J y :=
      h (show (t, x t) ∈ curveGraph I x from ⟨ht, rfl⟩)
    exact ⟨fun t ht => (H t ht).1, fun t ht => (H t ht).2.symm⟩
  · rintro ⟨h, e⟩ z ⟨hz, ez⟩
    exact ⟨h hz, ez.trans (e hz).symm⟩

private def solutions (U : Set (ℝ × E)) (f : ℝ → E → E) : Set (Set (ℝ × E)) :=
  {G | ∃ I x, IntegralSolution U f I x ∧ G = curveGraph I x}

private lemma union_solution {C : Set (Set (ℝ × E))} (sub : C ⊆ solutions U f)
    (chain : IsChain (· ⊆ ·) C) (ne : C.Nonempty) : ⋃₀ C ∈ solutions U f := by
  classical
  have pair {p q : ℝ × E} (hp : p ∈ ⋃₀ C) (hq : q ∈ ⋃₀ C) :
      ∃ J y, IntegralSolution U f J y ∧ curveGraph J y ∈ C ∧
        p ∈ curveGraph J y ∧ q ∈ curveGraph J y := by
    obtain ⟨A, hA, pa⟩ := mem_sUnion.mp hp
    obtain ⟨B, hB, qb⟩ := mem_sUnion.mp hq
    obtain ⟨G, hG, ag, bg⟩ := chain.directedOn A hA B hB
    obtain ⟨J, y, hy, rfl⟩ := sub hG
    exact ⟨J, y, hy, hG, ag pa, bg qb⟩
  let D : Set ℝ := {t | ∃ v, (t, v) ∈ ⋃₀ C}
  let z : ℝ → E := fun t => if h : t ∈ D then Classical.choose h else 0
  have hz (t : ℝ) (ht : t ∈ D) : (t, z t) ∈ ⋃₀ C := by
    simp only [z, dite_eq_left ht]
    exact Classical.choose_spec ht
  have graph : ⋃₀ C = curveGraph D z := by
    ext ⟨t, v⟩
    constructor
    · intro hv
      have ht : t ∈ D := ⟨v, hv⟩
      obtain ⟨J, y, _, _, hv', hz'⟩ := pair hv (hz t ht)
      exact ⟨ht, hv'.2.trans hz'.2.symm⟩
    · rintro ⟨ht, he⟩
      change v = z t at he
      rw [he]
      exact hz t ht
  have extend {J : Set ℝ} {y : ℝ → E} (h : curveGraph J y ∈ C) :
      ExtendsCurve J y D z := by
    apply graph_subset.mp
    rw [← graph]
    exact subset_sUnion_of_mem h
  refine ⟨D, z, solution_of_pieces ?_ ?_, graph⟩
  · obtain ⟨G, hG⟩ := ne
    obtain ⟨J, y, ⟨_, hJ, _⟩, rfl⟩ := sub hG
    exact hJ.2.mono (extend hG).1
  · intro a ha b hb
    obtain ⟨J, y, hy, hG, hA, hB⟩ := pair (hz a ha) (hz b hb)
    exact ⟨J, y, hy, hA.1, hB.1, extend hG⟩

theorem exists_maximal_extension (hx : IntegralSolution U f I x) :
    ∃ J y, MaximalIntegralSolution U f J y ∧ ExtendsCurve I x J y := by
  have start : curveGraph I x ∈ solutions U f := ⟨I, x, hx, rfl⟩
  obtain ⟨G, hsub, hmax⟩ := zorn_subset_nonempty (solutions U f)
    (fun C sub chain ne => ⟨⋃₀ C, union_solution sub chain ne,
      fun _ h => subset_sUnion_of_mem h⟩) _ start
  obtain ⟨J, y, hy, rfl⟩ := hmax.1
  refine ⟨J, y, ⟨hy, ?_⟩, graph_subset.mp hsub⟩
  intro K z hk he
  have mem : curveGraph K z ∈ solutions U f := ⟨K, z, hk, rfl⟩
  exact (graph_subset.mp (hmax.2 mem (graph_subset.mpr he))).1

end FourVolumes.EQ02.ChainUnion
