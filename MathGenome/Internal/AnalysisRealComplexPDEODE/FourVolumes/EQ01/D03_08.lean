import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.D03_08
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.RestrictedResolvents
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.D03_06
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Semigroups.GeneratorDeterminesSemigroup

namespace FourVolumes.EQ01.D03_08
open RestrictedResolvents SpaceComparison.Expected
open ExpandedFA.Semigroups.GeneratorDeterminesSemigroup
open scoped NNReal
universe u v w

set_option maxHeartbeats 1000000 in
theorem result : Spec.result.{u,v,w} := by
  intro 𝕜 V _ _ _ _ H _ _ _ i a α hp ha K hc hm hd
  letI : ∀ n, CompleteSpace (K n) := fun n => (hc n).completeSpace_coe
  let Y := fun n => pivot i (K n)
  let P := fun n => (Y n).orthogonalProjectionOnto
  let J := fun n => (Y n).subtypeL
  obtain ⟨hPJ, T, e, b, U, hg, ht, he, hb, hu, hcU, hr⟩ :=
    RestrictedResolvents.result i a α hp ha K hc hm hd
  refine ⟨T, e, b, U, hg, ht, he, hb, hu, hcU, ?_⟩
  intro S W hs hw x d
  have bound : CommonBoundAtValue T U 1 0 1 :=
    ⟨zero_lt_one, fun t => by simpa using ht t, fun n t => by simpa using hcU n t⟩
  obtain ⟨_, hcomp, hrecon⟩ := D03_06.approximation T U P J 1 0 1 bound hPJ
  have h := hrecon.mp (hcomp.mp (hr 1 zero_lt_one).2.2) x (d + 1) (by positivity)
  have hS := generator_determines_semigroup S T (hs.trans hg.symm)
  have hW := fun n => generator_determines_semigroup (W n) (U n)
    ((hw n).trans (hu n).symm)
  simp only [hS, hW]
  exact h.mono (Set.Icc_subset_Icc le_rfl (le_add_of_nonneg_right zero_le_one))

end FourVolumes.EQ01.D03_08
