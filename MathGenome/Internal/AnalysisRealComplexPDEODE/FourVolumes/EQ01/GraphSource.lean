import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.GraphSource
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.SemigroupFacts
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.C02_07
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Semigroups.LaplaceResolvent
import MathGenome.Internal.LinearPDE.P201.Common.IntegratedMild

open Set MeasureTheory ExpandedFA ExpandedFA.Semigroups Unbounded
open P201.Common.IntegratedMild (graphInclusion graphGenerator)
open scoped NNReal
namespace FourVolumes.EQ01.GraphSource
open Evolution

theorem graph_convolution : Expected.GraphConvolution := by
  intro 𝕜 X _ _ _ _ S b hb f F hF he
  let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  let : IsScalarTower ℝ 𝕜 X := IsScalarTower.restrictScalars ℝ 𝕜 X
  let A := Generator S
  let g := fun s => A (GraphDomain.toDomain A (F s))
  have hf : IntegrableOn f (Icc 0 (b : ℝ)) :=
    ((graphInclusion A).integrable_comp hF).congr he.symm
  have hg : IntegrableOn g (Icc 0 (b : ℝ)) :=
    (graphGenerator A).integrable_comp hF
  obtain ⟨hfi, hfc, _⟩ := C02_07.mild S b hb 0 f hf
  obtain ⟨hgi, hgc, _⟩ := C02_07.mild S b hb 0 g hg
  refine ⟨hf, hg, hgc, ?_⟩
  have hpair (t : Icc (0 : ℝ) (b : ℝ)) :
      (mildSolution S 0 f t, mildSolution S 0 g t) ∈ A.graph := by
    let L := A.graph.restrictScalars ℝ
    have hi := (hfi t t.property).1
    have hj := (hgi t t.property).1
    have hm := LaplaceResolvent.integral_mem_closed_submodule L
      (SemigroupFacts.generator_closed S) (hi.prodMk hj) (by
        have hes := ae_restrict_of_ae_restrict_of_subset
          (show Ioc (0 : ℝ) t.val ⊆ Icc 0 (b : ℝ) from
            fun _ h => ⟨h.1.le, h.2.trans t.property.2⟩) he
        filter_upwards [hes] with s hs
        let r := (t.val - s).toNNReal
        let x := GraphDomain.toDomain A (F s)
        have hd := SemigroupFacts.domain_invariant S r x x.property
        change (S.operators r (f s), S.operators r (A x)) ∈ A.graph
        rw [hs]
        exact A.mem_graph_iff.mpr ⟨⟨_, hd⟩, rfl,
          SemigroupFacts.generator_commutes S r x hd⟩)
    rw [integral_pair hi hj] at hm
    simp only [mildSolution, Evolution.Expected.mildSolutionValue,
      P201.Common.IntegratedMild.mildSolution, InhomogeneousEvolutionSpec.solution,
      map_zero, zero_add, intervalIntegral.integral_of_le t.property.1]
    exact hm
  choose v hv hw using fun t => A.mem_graph_iff.mp (hpair t)
  refine ⟨fun t => v t, ?_, fun t => ⟨hv t, hw t⟩⟩
  apply continuous_iff_continuousAt.mpr
  intro t
  apply (ClassicalEvolution.tendsto_graph_iff A).mpr
  change Filter.Tendsto (fun i => (v i : X)) _ _ ∧ Filter.Tendsto (fun i => A (v i)) _ _
  simp only [GraphDomain.toDomain, hv, hw]
  exact ⟨(continuousOn_iff_continuous_domRestrict.mp hfc).continuousAt,
    (continuousOn_iff_continuous_domRestrict.mp hgc).continuousAt⟩

end FourVolumes.EQ01.GraphSource
