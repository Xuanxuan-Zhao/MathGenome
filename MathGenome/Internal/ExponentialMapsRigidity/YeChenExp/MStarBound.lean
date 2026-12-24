import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M153
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MCutoffBound
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MStarBound
import Mathlib.Data.Set.Countable

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M153
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MCutoffBound
namespace YeChenExp

open Specs.YeChenExp

/-- The positive rational cutoffs give the countable union, and the cutoff
estimate supplies the bounds at every positive real cutoff. -/
theorem singular_candidate_set_countable_and_cutoff_bound_conditional
    (countability : M153.countability_and_exclusion_of_identity_limits_type)
    (cutoffBound : MCutoffBound.cutoff_bound_type) :
    MStarBound.singular_candidate_set_countable_and_cutoff_bound_type := by
  intro c μ hregime
  constructor
  · intro U r hscale
    unfold MSingularSet.singularCandidateSet
    apply Set.Countable.insert
    apply Set.countable_iUnion
    intro δ
    have hδ : 0 < (δ.1 : ℝ) := by exact_mod_cast δ.2
    exact (countability c μ U r hregime hscale).2.1 (δ.1 : ℝ) hδ
  · intro Γ hΓ
    exact cutoffBound c μ Γ hregime hΓ

end YeChenExp

theorem _root_.«YeChenExp».«singular_candidate_set_countable_and_cutoff_bound» : _root_.«Specs».«YeChenExp».«MStarBound».«singular_candidate_set_countable_and_cutoff_bound_type» :=
  @_root_.«YeChenExp».«singular_candidate_set_countable_and_cutoff_bound_conditional» (@_root_.«YeChenExp».«countability_and_exclusion_of_identity_limits») (@_root_.«YeChenExp».«cutoff_bound»)
