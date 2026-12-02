import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Tame.TaylorExcludesUnaryType
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Tame.UnaryTypeWitness

universe s w

namespace TopicsUA.Tame

open UniversalAlgebra

/-- A locally finite variety omits type 1 exactly when it has a Taylor term. -/
theorem omitsTypeOne_iff_hasTaylorTerm {S : Signature.{s}} (V : SetAlgClass.{s, w} S)
    (hV : V.IsVariety) (hfin : V.IsLocallyFinite) :
    OmitsTypeOne V ↔ HasTaylorTerm V := by
  refine ⟨?_, omitsTypeOne_of_hasTaylorTerm V hV hfin⟩
  intro homits
  by_contra hno
  exact homits ((mem_varietyTypeSet_iff V 0).mpr (exists_unary_type_witness V hV hfin hno))

end TopicsUA.Tame
