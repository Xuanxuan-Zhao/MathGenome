import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.ChainUnion
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C01_01
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.PeanoBox
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.Overlap

open Set Filter
open scoped Topology
namespace FourVolumes.EQ02
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {U : Set (ℝ × E)} {f : ℝ → E → E} {I : Set ℝ} {x : ℝ → E}

theorem MaximalClassicalSolution.isOpen (hm : MaximalClassicalSolution U f I x)
    (ho : IsOpen U) (hf : ContinuousOn (Function.uncurry f) U) : IsOpen I := by
  refine isOpen_iff_mem_nhds.mpr ?_
  intro t ht
  obtain ⟨h, hh, y, hy, _, he⟩ := peano_local
    (mem_interior_iff_mem_nhds.mpr (ho.mem_nhds (hm.1.2.1 t ht))) hf
  have hl : t - h < t := sub_lt_self _ hh
  have hr : t < t + h := lt_add_of_pos_right _ hh
  have left : ∃ a ∈ I, a < t := by
    by_contra! hn
    have k := hy.restrict ⟨ordConnected_Icc, ⟨_, left_mem_Icc.mpr hl.le, _, right_mem_Icc.mpr hl.le, hl.ne⟩⟩
      (Icc_subset_Icc le_rfl hr.le)
    obtain ⟨z, hz, ex, _⟩ := hm.1.glue k ⟨t, ht, hl.le, le_rfl⟩ (by
      intro r m
      rw [le_antisymm m.2.2 (hn r m.1), he])
    exact hl.not_ge (hn _ (hm.2 _ z hz ⟨subset_union_left, ex⟩
      (Or.inr (left_mem_Icc.mpr hl.le))))
  have right : ∃ b ∈ I, t < b := by
    by_contra! hn
    have k := hy.restrict ⟨ordConnected_Icc, ⟨_, left_mem_Icc.mpr hr.le, _, right_mem_Icc.mpr hr.le, hr.ne⟩⟩
      (Icc_subset_Icc hl.le le_rfl)
    obtain ⟨z, hz, ex, _⟩ := hm.1.glue k ⟨t, ht, le_rfl, hr.le⟩ (by
      intro r m
      rw [le_antisymm (hn r m.1) m.2.1, he])
    exact hr.not_ge (hn _ (hm.2 _ z hz ⟨subset_union_left, ex⟩
      (Or.inr (right_mem_Icc.mpr hr.le))))
  obtain ⟨a, ha, hat⟩ := left
  obtain ⟨b, hb, htb⟩ := right
  exact mem_of_superset (Icc_mem_nhds hat htb) (hm.1.1.1.out ha hb)

private theorem toIntegral (hx : ClassicalSolution U f I x) : IntegralSolution U f I x := by
  obtain ⟨s, hs⟩ := hx.1.2.nonempty
  exact ⟨s, hx.rebase hs⟩

theorem ClassicalSolution.exists_maximal_extension (hx : ClassicalSolution U f I x)
    (ho : IsOpen U) (hf : ContinuousOn (Function.uncurry f) U) :
    ∃ J y, MaximalClassicalSolution U f J y ∧ ExtendsCurve I x J y ∧ IsOpen J := by
  obtain ⟨J, y, ⟨⟨s, hi, hs, hg, hc, _, eq⟩, maxJ⟩, ext⟩ :=
    ChainUnion.exists_maximal_extension (toIntegral hx)
  have hm : MaximalClassicalSolution U f J y :=
    ⟨((ivp_iff_integral hi hs hg hc hf).mpr eq).1,
      fun K z hz => maxJ K z (toIntegral hz)⟩
  exact ⟨J, y, hm, ext, hm.isOpen ho hf⟩

private theorem classical_of_local (hi : SolutionInterval I)
    (pieces : ∀ t ∈ I, ∃ J ∈ 𝓝 t, ∃ y, ClassicalSolution U f J y ∧ EqOn x y J) :
    ClassicalSolution U f I x := by
  have data : ∀ t ∈ I, (t, x t) ∈ U ∧ ContinuousAt (fun r => f r (x r)) t ∧
      HasDerivAt x (f t (x t)) t := by
    intro t ht
    obtain ⟨J, hJ, y, hy, e⟩ := pieces t ht
    have m := mem_of_mem_nhds hJ
    have ef : EqOn (fun r => f r (x r)) (fun r => f r (y r)) J :=
      fun r hr => congrArg (f r) (e hr)
    refine ⟨?_, ((hy.2.2.2.1.congr ef) t m).continuousAt hJ, ?_⟩
    · rw [e m]
      exact hy.2.1 t m
    · rw [e m]
      exact ((hy.2.2.2.2 t m).congr (fun _ hr => e hr) (e m)).hasDerivAt hJ
  exact ⟨hi, fun t ht => (data t ht).1,
    fun t ht => (data t ht).2.2.continuousAt.continuousWithinAt,
    fun t ht => (data t ht).2.1.continuousWithinAt,
    fun t ht => (data t ht).2.2.hasDerivWithinAt⟩

theorem TwoSidedLocalUniqueness.exists_unique_maximal {s : ℝ} {ξ : E}
    (hu : TwoSidedLocalUniqueness U f)
    (hl : ∀ t z, (t, z) ∈ U → ∃ J ∈ 𝓝 t, ∃ y, ClassicalIVP U f J y t z)
    (hs : (s, ξ) ∈ U) :
    ∃ I x, MaximalClassicalSolution U f I x ∧ BasedAt I x s ξ ∧ IsOpen I ∧
      (∀ J y, ClassicalIVP U f J y s ξ → ExtendsCurve J y I x) ∧
      ∀ t ∈ I, ∀ J y, MaximalClassicalSolution U f J y → BasedAt J y t (x t) →
        SameCurve I x J y := by
  classical
  let D := {t | ∃ J y, ClassicalIVP U f J y s ξ ∧ t ∈ J}
  have sub : ∀ J y, ClassicalIVP U f J y s ξ → J ⊆ D :=
    fun J y h _ ht => ⟨J, y, h, ht⟩
  have vals : ∀ t : ℝ, ∃ v : E, ∀ J y, ClassicalIVP U f J y s ξ → t ∈ J → v = y t := by
    intro t
    by_cases ht : t ∈ D
    · obtain ⟨K, z, hz, hK⟩ := ht
      exact ⟨z t, fun J y hy hJ => hu.eqOn_overlap hz.1 hy.1
        ⟨hz.2.1, hy.2.1⟩ (hz.2.2.trans hy.2.2.symm) ⟨hK, hJ⟩⟩
    · exact ⟨ξ, fun J y hy hJ => (ht (sub J y hy hJ)).elim⟩
  choose x hx using vals
  have largest : ∀ J y, ClassicalIVP U f J y s ξ → ExtendsCurve J y D x :=
    fun J y h => ⟨sub J y h, fun t ht => hx t J y h ht⟩
  obtain ⟨A, _, a, ha⟩ := hl s ξ hs
  have base : BasedAt D x s ξ :=
    ⟨sub A a ha ha.2.1, (hx s A a ha ha.2.1).trans ha.2.2⟩
  have hi : SolutionInterval D := by
    refine ⟨⟨?_⟩, ha.1.1.2.mono (sub A a ha)⟩
    intro p hp q hq
    obtain ⟨J, y, hy, hj⟩ := hp
    obtain ⟨K, z, hz, hk⟩ := hq
    have conn := (IsPreconnected.union' (show (J ∩ K).Nonempty from
      ⟨s, hy.2.1, hz.2.1⟩) hy.1.1.1.isPreconnected hz.1.1.1.isPreconnected).ordConnected
    exact (conn.out (Or.inl hj) (Or.inr hk)).trans (union_subset (sub J y hy) (sub K z hz))
  have pieces : ∀ t ∈ D, ∃ J ∈ 𝓝 t, ∃ y, ClassicalIVP U f J y s ξ := by
    rintro t ⟨J, y, hy, ht⟩
    obtain ⟨K, hn, z, hz⟩ := hl t (y t) (hy.1.2.1 t ht)
    have m : t ∈ J ∩ K := ⟨ht, hz.2.1⟩
    obtain ⟨w, hw, ey, _⟩ := hy.1.glue hz.1 ⟨t, m⟩
      (hu.eqOn_overlap hy.1 hz.1 m hz.2.2.symm)
    exact ⟨J ∪ K, mem_of_superset hn subset_union_right, w, hw,
      Or.inl hy.2.1, (ey hy.2.1).trans hy.2.2⟩
  have sol : ClassicalSolution U f D x := by
    apply classical_of_local hi
    intro t ht
    obtain ⟨J, hn, y, hy⟩ := pieces t ht
    exact ⟨J, hn, y, hy.1, (largest J y hy).2⟩
  have hm : MaximalClassicalSolution U f D x := by
    refine ⟨sol, ?_⟩
    intro J y hy e
    exact sub J y ⟨hy, e.1 base.1, (e.2 base.1).trans base.2⟩
  refine ⟨D, x, hm, base, ?_, largest, ?_⟩
  · refine isOpen_iff_mem_nhds.mpr ?_
    intro t ht
    obtain ⟨J, hn, y, hy⟩ := pieces t ht
    exact mem_of_superset hn (sub J y hy)
  · intro t ht J y hy byVal
    have m : t ∈ D ∩ J := ⟨ht, byVal.1⟩
    have eq := hu.eqOn_overlap sol hy.1 m byVal.2.symm
    obtain ⟨z, hz, ex, ey⟩ := sol.glue hy.1 ⟨t, m⟩ eq
    have dj : D ⊆ J := subset_union_left.trans (hy.2 _ z hz ⟨subset_union_right, ey⟩)
    have jd : J ⊆ D := subset_union_right.trans (hm.2 _ z hz ⟨subset_union_left, ex⟩)
    exact ⟨Subset.antisymm dj jd, fun _ h => eq ⟨h, dj h⟩⟩

end FourVolumes.EQ02
