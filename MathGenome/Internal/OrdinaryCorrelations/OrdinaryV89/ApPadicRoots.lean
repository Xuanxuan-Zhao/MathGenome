import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApPadicRoots
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Compatible
import Batteries.Tactic.OpenPrivate

open MeasureTheory

namespace OrdinaryV89.ApPadicRoots

open LocalUniformity.Compatible

theorem singletonMassBound : ApPadicRootsSpec.singletonMassBoundStatement := by
  intro p _ x m
  rw [← Results.cylinderMass p m (residue p m x)]
  exact measure_mono (Set.singleton_subset_iff.mpr rfl)

theorem singletonNull : ApPadicRootsSpec.singletonNullStatement :=
  Results.singletonNull

theorem finiteRoots : ApPadicRootsSpec.finiteRootsStatement := by
  intro p _ P hP
  let f := Int.castRingHom ℚ_[p]
  have hmap : P.map f ≠ 0 :=
    (Polynomial.map_ne_zero_iff (Int.cast_injective (α := ℚ_[p]))).mpr hP
  simpa only [Polynomial.IsRoot, Polynomial.eval_map] using
    Polynomial.finite_setOfPred_isRoot hmap

theorem polynomialNull : ApPadicRootsSpec.polynomialNullStatement :=
  Results.polynomialNull

open private LocalUniformity.Compatible.Results.residue_eval from
  MathGenome.Internal.LocalUniformity.LocalUniformity2026.Compatible in
theorem congruenceMass : ApPadicRootsSpec.congruenceMassStatement := by
  intro p _ d P m
  simpa only [LocalUniformity.Compatible.Results.residue_eval, residueZeros, Set.mem_ofPred_eq] using
    Results.rootProportionMeasure p d P m

theorem rootProportionLimit : ApPadicRootsSpec.rootProportionLimitStatement :=
  Results.rootProportionRealLimit

end OrdinaryV89.ApPadicRoots
