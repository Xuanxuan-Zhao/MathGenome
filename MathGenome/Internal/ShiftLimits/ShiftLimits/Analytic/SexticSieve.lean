import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Analytic.SexticSieve
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticLargeSieve
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticSieveDefs
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticIdealSizes

namespace ShiftLimits.Analytic.SexticSieve

open OrdinaryV89

theorem restricted : Spec.restrictedStatement := by
  intro S hS ε hε
  obtain ⟨C, hC, hbound⟩ := (SexticLargeSieve.restricted S hS).2 ε hε
  exact ⟨C, hC, fun A B hA hB => hbound (A, B) hA hB⟩

theorem all_rows : Spec.allRowsStatement := by
  intro S hS ε hε
  obtain ⟨C, hC, hbound⟩ := (SexticLargeSieve.all_rows S hS).2 ε hε
  exact ⟨C, hC, fun A B hA hB z => hbound ⟨(A, B), z⟩ hA hB⟩

theorem columns_finite : Spec.columnsFiniteStatement :=
  SexticSieveDefs.columns_finite

theorem element_rows_finite : Spec.elementRowsFiniteStatement :=
  fun A => (SexticIdealSizes.element_count.1 A).1

theorem sieve_norm_empty : Spec.emptyNormStatement :=
  SexticSieveDefs.sieve_norm_empty

end ShiftLimits.Analytic.SexticSieve
