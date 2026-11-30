import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Congruences.DayTheorem
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Congruences.DayNecessity
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Congruences.DaySufficiency
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.RelativeFreeInClass

universe s w

namespace UniversalAlgebra.SetAlgClass

open DayNecessitySpec (modularLaw principal)

variable {S : Signature.{s}} [Small.{w} S.Symbol] (K : SetAlgClass.{s, w} S)

private theorem free_modular_law (hK : K.IsVariety) (hModular : K.CongruenceModular) :
    modularLaw K := by
  let _ : Small.{w} (Term S (Fin 4)) :=
    Term.small_of_small_symbols_and_variables S (Fin 4) inferInstance inferInstance
  have hTerm : Nonempty (Term S (Fin 4)) := ⟨Term.var 0⟩
  let F := SetRelativeFree.bundled K (Fin 4) hTerm
  let e := SetRelativeFree.bundledIso K (Fin 4) hTerm
  have hFree : K F := (SetRelativeFree.free_in_class K hTerm hK.1 hK.2.2.1 hK.2.2.2).1
  let g : Fin 4 → F.Carrier := e.toEquiv ∘ SetRelativeFree.generator K
  apply (e.dayModularLaw_iff (SetRelativeFree.generator K)).2
  let γ := principal F.algebra (g 1) (g 2)
  exact hModular F hFree
    (principal F.algebra (g 0) (g 3) ⊔ γ)
    (principal F.algebra (g 0) (g 1) ⊔ principal F.algebra (g 2) (g 3)) γ le_sup_right

/-- A variety is congruence modular if and only if it has a common sequence
of Day terms. -/
theorem congruenceModular_iff_hasDayTerms (hK : K.IsVariety) :
    K.CongruenceModular ↔ K.HasDayTerms := by
  constructor
  · intro hModular
    exact hasDayTerms_of_free_modular_law K hK (free_modular_law K hK hModular)
  · rintro ⟨n, m, hDay⟩ B hB
    exact (hDay B hB).congruenceModular

/-- A single modular-law instance in the free algebra on four generators is
equivalent to the existence of a common sequence of Day terms. -/
theorem free_modular_law_iff_hasDayTerms (hK : K.IsVariety) :
    modularLaw K ↔ K.HasDayTerms :=
  ⟨hasDayTerms_of_free_modular_law K hK, fun hDay =>
    free_modular_law K hK ((congruenceModular_iff_hasDayTerms K hK).2 hDay)⟩

end UniversalAlgebra.SetAlgClass
