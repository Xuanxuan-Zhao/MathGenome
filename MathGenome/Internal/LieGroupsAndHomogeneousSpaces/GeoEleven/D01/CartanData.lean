import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.CartanData

/-! The Killing form, Cartan eigenspaces, and Cartan adjoint for GEO-11, D01.09. -/

namespace GeoEleven.D01.CartanData

open Specs.GeoEleven.D01.CartanData
  (DataType KillingFormType CartanFormType EigenspaceType AdjointType IsAdjoint
    killingFormValue cartanFormValue kValue pValue adjointValue
    normedAddCommGroup innerProductSpace)

abbrev Data : DataType := Specs.GeoEleven.D01.CartanData.Data

noncomputable abbrev killingForm : KillingFormType := killingFormValue

noncomputable abbrev cartanForm : CartanFormType := cartanFormValue

abbrev k : EigenspaceType := kValue

abbrev p : EigenspaceType := pValue

noncomputable abbrev adjoint : AdjointType := adjointValue

theorem adjoint_iff : IsAdjoint := by
  intro L _ _ _ d A T
  let := normedAddCommGroup d
  let := innerProductSpace d
  constructor
  · rintro rfl x y
    exact (LinearMap.adjoint_inner_right A x y).symm
  · intro h
    have hA : A = LinearMap.adjoint T := (LinearMap.eq_adjoint_iff A T).2 h
    change T = LinearMap.adjoint A
    rw [hA, LinearMap.adjoint_adjoint]

end GeoEleven.D01.CartanData
