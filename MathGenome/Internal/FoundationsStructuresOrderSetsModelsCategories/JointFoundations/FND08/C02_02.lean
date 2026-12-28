import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.C02_02
import Mathlib.CategoryTheory.Limits.ConeCategory
import Mathlib.CategoryTheory.Limits.Yoneda

open CategoryTheory CategoryTheory.Limits Opposite
namespace JointFoundations.FND08

universe w v i u

theorem universalCone : Specs.JointFoundations.FND08.universalCone.{w,v,i,u} := by
  intro J _ C _ D s
  exact s.isLimitEquivIsTerminal.nonempty_congr

theorem universalCocone : Specs.JointFoundations.FND08.universalCocone.{w,v,i,u} := by
  intro J _ C _ D s
  exact s.isColimitEquivIsInitial.nonempty_congr

theorem oppositeColimit : Specs.JointFoundations.FND08.oppositeColimit.{w,v,i,u} := by
  intro J _ C _ D s
  exact ⟨Nonempty.map fun h => h.op, Nonempty.map fun h => h.unop⟩

theorem uniqueLimitIso : Specs.JointFoundations.FND08.uniqueLimitIso.{w,v,i,u} := by
  intro J _ C _ D s t hs ht
  have fac := hs.conePointUniqueUpToIso_hom_comp ht
  exact ⟨hs.conePointUniqueUpToIso ht, fac,
    fun e he => Iso.ext (ht.hom_ext fun j => (he j).trans (fac j).symm)⟩

theorem uniqueColimitIso : Specs.JointFoundations.FND08.uniqueColimitIso.{w,v,i,u} := by
  intro J _ C _ D s t hs ht
  have fac := hs.comp_coconePointUniqueUpToIso_hom ht
  exact ⟨hs.coconePointUniqueUpToIso ht, fac,
    fun e he => Iso.ext (hs.hom_ext fun j => (he j).trans (fac j).symm)⟩

theorem representCones : Specs.JointFoundations.FND08.representCones.{w,v,i,u} := by
  intro J _ C _ D s hs
  exact ⟨hs.representableBy, fun _ _ _ => rfl⟩

theorem fromConeRepresentation :
    Specs.JointFoundations.FND08.fromConeRepresentation.{w,v,i,u} := by
  intro J _ C _ D X R
  exact ⟨IsLimit.ofRepresentableBy R⟩

theorem representCocones : Specs.JointFoundations.FND08.representCocones.{w,v,i,u} := by
  intro J _ C _ D s hs
  exact ⟨hs.corepresentableBy, fun _ _ _ => rfl⟩

theorem fromCoconeRepresentation :
    Specs.JointFoundations.FND08.fromCoconeRepresentation.{w,v,i,u} := by
  intro J _ C _ D X R
  exact ⟨IsColimit.ofCorepresentableBy R⟩

theorem compatibleTupleLimit : Specs.JointFoundations.FND08.compatibleTupleLimit.{w,i,u} := by
  intro J _ D
  exact ⟨Types.limitConeIsLimit D⟩

theorem homMapsLimit : Specs.JointFoundations.FND08.homMapsLimit.{w,v,i,u} := by
  intro J _ C _ D s hs A
  exact ⟨s.isLimitCoyonedaEquiv hs (op A)⟩

theorem homMapsColimit : Specs.JointFoundations.FND08.homMapsColimit.{w,v,i,u} := by
  intro J _ C _ D s hs A
  exact ⟨s.isColimitYonedaEquiv hs A⟩

theorem emptyLimit : Specs.JointFoundations.FND08.emptyLimit.{w,v,i,u} := by
  intro J _ _ C _ D s
  exact (isLimitEquivIsTerminalOfIsEmpty C s).nonempty_congr

theorem emptyColimit : Specs.JointFoundations.FND08.emptyColimit.{w,v,i,u} := by
  intro J _ _ C _ D s
  exact (isColimitEquivIsInitialOfIsEmpty C s).nonempty_congr

end JointFoundations.FND08
