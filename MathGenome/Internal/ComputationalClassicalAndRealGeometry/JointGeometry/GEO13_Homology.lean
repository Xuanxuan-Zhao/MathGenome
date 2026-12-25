import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Homology

/-! The GEO-13 interface uses the canonical P202 singular theory. -/
noncomputable section

open CategoryTheory.Limits
open scoped BigOperators

namespace JointGeometry.Homology

abbrev Pair := @Specs.Pair
abbrev chains := @Specs.chains
abbrev reducedChains := @Specs.reducedChains
abbrev relativeChains := @Specs.relativeChains
abbrev reducedRelativeChains := @Specs.reducedRelativeChains
abbrev homologyFunctor := @Specs.homologyFunctor
abbrev reducedHomologyFunctor := @Specs.reducedHomologyFunctor
abbrev relativeHomologyFunctor := @Specs.relativeHomologyFunctor
abbrev reducedRelativeHomologyFunctor := @Specs.reducedRelativeHomologyFunctor
abbrev cochains := @Specs.cochains
abbrev relativeCochains := @Specs.relativeCochains
abbrev cohomologyFunctor := @Specs.cohomologyFunctor
abbrev relativeCohomologyFunctor := @Specs.relativeCohomologyFunctor
abbrev relativeChainFunctor := @Specs.relativeChainFunctor
abbrev reducedRelativeChainFunctor := @Specs.reducedRelativeChainFunctor
abbrev reducedCochains := @Specs.reducedCochains
abbrev reducedCohomologyFunctor := @Specs.reducedCohomologyFunctor
abbrev reducedRelativeCochains := @Specs.reducedRelativeCochains
abbrev reducedRelativeCohomologyFunctor := @Specs.reducedRelativeCohomologyFunctor
abbrev H := @Specs.H
abbrev HR := @Specs.HR
abbrev reducedH := @Specs.reducedH
abbrev reducedHR := @Specs.reducedHR
abbrev HC := @Specs.HC
abbrev HCR := @Specs.HCR
abbrev reducedHC := @Specs.reducedHC
abbrev reducedHCR := @Specs.reducedHCR
abbrev alexanderWhitney := @Specs.alexanderWhitney
abbrev shuffle := @Specs.shuffle
abbrev cochainCup := @Specs.cochainCup
abbrev cup := @Specs.cup
abbrev relativeCup := @Specs.relativeCup
abbrev capProducts := @Specs.capProducts
abbrev homologyCross := @Specs.homologyCross
abbrev cohomologyCross := @Specs.cohomologyCross
abbrev kronecker := @Specs.kronecker
abbrev relativeKronecker := @Specs.relativeKronecker
abbrev FiniteType := @Specs.FiniteType
abbrev eulerNumber := @Specs.eulerNumber
abbrev ordinaryEuler := @Specs.ordinaryEuler
abbrev relativeEuler := @Specs.relativeEuler

/-- Every cutoff beyond the nonzero homology gives the same alternating Betti sum. -/
theorem eulerNumber_eq_sum : Specs.Expected.eulerNumber_eq_sum := by
  intro F _ V h N hN
  unfold Specs.eulerNumber
  apply finsum_eq_sum_of_support_subset
  intro n hn
  by_contra hnRange
  have hnN : N ≤ n := Nat.le_of_not_gt (fun hlt => hnRange (Finset.mem_range.mpr hlt))
  let _ := ModuleCat.subsingleton_of_isZero (hN n hnN)
  exact hn (by simp [Module.finrank_zero_of_subsingleton])

end JointGeometry.Homology
