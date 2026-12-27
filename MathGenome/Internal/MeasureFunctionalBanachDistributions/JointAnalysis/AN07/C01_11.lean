import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.C01_11
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Hilbert.OrthonormalExpansion
import Mathlib.Topology.Algebra.InfiniteSum.Order

namespace JointAnalysis.AN07.C01_11

open ExpandedFA.Hilbert

theorem bessel : Spec.Bessel := by
  intro 𝕜 E I _ _ _ e he x
  refine ⟨PreHilbertBesselParseval.countable_coefficient_support 𝕜 E I e he x,
    csSup_le (Set.range_nonempty _) ?_⟩
  rintro _ ⟨J, rfl⟩
  exact PreHilbertBesselParseval.finite_bessel 𝕜 E I e he x J

theorem exists_maximal : Spec.ExistsMaximal :=
  OrthonormalExpansion.exists_maximal_orthonormal_family

theorem expansion : Spec.Expansion := by
  intro 𝕜 H I _ _ _ _ e he hmax
  have hm : OrthonormalExpansion.IsMaximalOrthonormal 𝕜 H I e := ⟨he, hmax⟩
  refine ⟨(OrthonormalExpansion.maximal_iff_total 𝕜 H I e he).mp hm, ?_⟩
  intro x
  refine ⟨OrthonormalExpansion.finiteSubsetNet_expansion 𝕜 H I e hm x, ?_⟩
  have hs := (OrthonormalExpansion.parseval 𝕜 H I e hm x).1
  exact (isLUB_hasSum (fun i => sq_nonneg _) hs).csSup_eq (Set.range_nonempty _)

end JointAnalysis.AN07.C01_11
