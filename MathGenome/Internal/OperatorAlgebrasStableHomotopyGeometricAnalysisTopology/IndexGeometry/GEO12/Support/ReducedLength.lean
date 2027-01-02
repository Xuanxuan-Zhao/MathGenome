import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ReducedLength

noncomputable section
open Filter
open scoped Topology
namespace IndexGeometry.GEO12.Support.ReducedLength

abbrev RegularDomain := @_root_.IndexGeometry.GEO12.ReducedLength.RegularDomain
abbrev CurveAC := @_root_.IndexGeometry.GEO12.ReducedLength.CurveAC
abbrev speedSq := @_root_.IndexGeometry.GEO12.ReducedLength.speedSq
abbrev Admissible := @_root_.IndexGeometry.GEO12.ReducedLength.Admissible
abbrev action := @_root_.IndexGeometry.GEO12.ReducedLength.action
abbrev leastAction := @_root_.IndexGeometry.GEO12.ReducedLength.leastAction
abbrev ordinary := @_root_.IndexGeometry.GEO12.ReducedLength.ordinary
abbrev Singular := @_root_.IndexGeometry.GEO12.ReducedLength.Singular

/-- Values outside the regular domain do not enter the local limit. -/
theorem eventually_regular {M : Manifold} {T : ℝ} {p : M} {b : ℕ → ℝ}
    (hb : ∀ i, b i ∈ Set.Ioo 0 T) (hlim : Tendsto b atTop (𝓝 T))
    {z : ℝ × M} (hz : z ∈ Set.Ioo 0 T ×ˢ connectedComponent p) :
    ∃ U ∈ 𝓝[Set.Ioo 0 T ×ˢ connectedComponent p] z,
      ∀ᶠ i in atTop, ∀ y ∈ U, RegularDomain T (b i) p y.1 y.2 := by
  obtain ⟨a, ha, haT⟩ := exists_between hz.1.2
  refine ⟨{y : ℝ × M | y.1 < a} ∩ (Set.Ioo 0 T ×ˢ connectedComponent p),
    inter_mem (mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt continuous_fst continuous_const).mem_nhds ha)) self_mem_nhdsWithin, ?_⟩
  filter_upwards [hlim.eventually (lt_mem_nhds haT)] with i hi
  intro y hy
  exact ⟨hy.2.1.1.le, lt_trans hy.1 hi, (hb i).2, hy.2.2⟩

end IndexGeometry.GEO12.Support.ReducedLength
