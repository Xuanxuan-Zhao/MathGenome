import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Congruences.MalcevNecessity
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Congruences.MalcevSufficiency

universe s w

namespace UniversalAlgebra

/-- Mal'cev's theorem for varieties of nonempty finitary algebras. -/
theorem SetAlgClass.congruencePermutable_iff_hasMalcevTerm {S : Signature.{s}}
    [Small.{w} S.Symbol] (K : SetAlgClass.{s, w} S) (hK : K.IsVariety) :
    K.CongruencePermutable ↔ K.HasMalcevTerm := by
  constructor
  · exact K.hasMalcevTerm_of_congruencePermutable hK
  · rintro ⟨p, hp⟩ A hA
    letI : Nonempty A.Carrier := A.nonempty
    exact (hp A hA).congruencePermutable

end UniversalAlgebra
