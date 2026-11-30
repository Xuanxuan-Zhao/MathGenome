import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Congruences.JonssonNecessity
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Congruences.JonssonSufficiency
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.RelativeFreeInClass

universe s w

namespace UniversalAlgebra.SetAlgClass

/-- Jónsson's theorem for varieties of nonempty algebras in the set model. -/
theorem congruenceDistributive_iff_hasJonssonTerms {S : Signature.{s}}
    [Small.{w} S.Symbol] (V : SetAlgClass.{s, w} S) (hV : V.IsVariety) :
    V.CongruenceDistributive ↔ V.HasJonssonTerms := by
  refine ⟨?_, HasJonssonTerms.congruenceDistributive⟩
  intro hDist
  apply V.hasJonssonTerms_of_free_congruenceDistributive hV
  let _ : Small.{w} (Term S (Fin 3)) :=
    Term.small_of_small_symbols_and_variables S (Fin 3) inferInstance inferInstance
  have hX : Nonempty (Term S (Fin 3)) := ⟨Term.var 0⟩
  obtain ⟨hIso, _, hSub, hProd⟩ := hV
  have hMember := (SetRelativeFree.free_in_class V hX hIso hSub hProd).1
  exact (SetRelativeFree.bundledIso V (Fin 3) hX).congruenceDistributive_iff.mpr
    (hDist _ hMember)

end UniversalAlgebra.SetAlgClass
