import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.NilDefs
import Mathlib.MeasureTheory.Function.Floor

open MeasureTheory
open scoped BigOperators

namespace OrdinaryV89.NilDefs

noncomputable section

/-! The ordinary local estimates use the same geometry and tests as LocalUniformity. -/

abbrev NilpotentLieGroup := LocalUniformity.NilpotentLieGroup
abbrev IsLattice := @LocalUniformity.IsLattice
abbrev FilteredLieGroup := LocalUniformity.FilteredLieGroup
abbrev FilteredNilmanifold := LocalUniformity.FilteredNilmanifold
abbrev quotient := @LocalUniformity.FilteredNilmanifold.Quotient
abbrev lieLayer := @LocalUniformity.FilteredNilmanifold.lieLayer
abbrev AdaptedPolynomial := @LocalUniformity.FilteredNilmanifold.AdaptedPolynomial
abbrev eval := @LocalUniformity.FilteredLieGroup.AdaptedPolynomial.eval
abbrev orderedExponential := @LocalUniformity.orderedExponential
abbrev AdaptedIntegralBasis := @LocalUniformity.AdaptedIntegralBasis
abbrev chainDistance := @LocalUniformity.AdaptedIntegralBasis.chainDistance
abbrev quotientDistance := @LocalUniformity.AdaptedIntegralBasis.quotientDistance
abbrev structureConstantsHeightAtMost :=
  @LocalUniformity.AdaptedIntegralBasis.structureConstantsHeightAtMost
abbrev complexityAtMost := @LocalUniformity.FilteredNilmanifold.complexityAtMost
abbrev IsFixedObservable := @LocalUniformity.AtomSpec.IsFixedObservable
abbrev nilsequence := @LocalUniformity.AtomSpec.nilsequence
abbrev localCorrelation := @LocalUniformity.AtomSpec.localCorrelation
abbrev localUniformity := @LocalUniformity.AtomSpec.localUniformity

theorem localCorrelation_nat.{u, v} : NilDefsSpec.localCorrelationNatStatement.{u, v} := by
  intro N k M F f x H hx
  unfold LocalUniformity.AtomSpec.localCorrelation
  congr 1
  funext g
  congr 1
  change (∑ n ∈ Finset.Ioc ⌊x⌋ ⌊x + H⌋,
    LocalUniformity.zeroExtend f n * LocalUniformity.AtomSpec.nilsequence F g n) = _
  have hxFloor : 0 ≤ ⌊x⌋ := Int.floor_nonneg.mpr hx
  have hmem (n : ℕ) : n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + H⌋₊ ↔
      (n : ℤ) ∈ Finset.Ioc ⌊x⌋ ⌊x + H⌋ := by
    simp only [Finset.mem_Ioc, ← Int.floor_toNat]
    omega
  symm
  refine Finset.sum_bij (fun n _ => (n : ℤ)) (fun n hn => (hmem n).mp hn)
    (fun a _ b _ hab => Int.ofNat.inj hab) ?_ ?_
  · intro n hn
    have hnNonneg : 0 ≤ n := hxFloor.trans (Finset.mem_Ioc.mp hn).1.le
    have hcast : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hnNonneg
    exact ⟨n.toNat, (hmem n.toNat).mpr (hcast ▸ hn), hcast⟩
  · intro n hn
    have hnPos : 0 < (n : ℤ) := hxFloor.trans_lt (Finset.mem_Ioc.mp ((hmem n).mp hn)).1
    simp only [LocalUniformity.zeroExtend, ite_eq_left hnPos, Int.toNat_natCast,
      LocalUniformity.AtomSpec.nilsequence, Int.cast_natCast]

theorem measurable_localCorrelation.{u, v} :
    NilDefsSpec.measurableLocalCorrelationStatement.{u, v} := by
  intro N k M F f H
  let endpoints (x : ℝ) : ℤ × ℤ := (⌊x⌋, ⌊x + H⌋)
  have hEndpoints : Measurable endpoints :=
    Int.measurable_floor.prodMk (Int.measurable_floor.comp (measurable_id.add_const H))
  let correlation (p : ℤ × ℤ) : ℝ := ⨆ g : M.AdaptedPolynomial,
    ‖∑ n ∈ Finset.Ioc p.1 p.2,
      LocalUniformity.zeroExtend f n * nilsequence F g n‖
  change Measurable (correlation ∘ endpoints)
  exact (measurable_of_countable correlation).comp hEndpoints

end

end OrdinaryV89.NilDefs
