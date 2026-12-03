import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Devissage.QuillenDevissage
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.SmallModuleModels
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Operations

/-! Restriction of scalars and dévissage for a nilpotent two-sided ideal. -/

open CategoryTheory CategoryTheory.Limits

universe u v

namespace KTheoryFoundations.Specs.NilpotentIdeal

open C02Modules C02SmallModels

variable {R : Type u} [Ring R] (I : Ideal R) [I.IsTwoSided]

/-- The quotient map on the scalar rings for right modules. -/
abbrev quotientMap : Rᵐᵒᵖ →+* (R ⧸ I)ᵐᵒᵖ := (Ideal.Quotient.mk I).op

theorem quotientMap_surjective : Function.Surjective (quotientMap I) := by
  intro a
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (I := I) a.unop
  exact ⟨MulOpposite.op r, congrArg MulOpposite.op hr⟩

/-- Restriction along a surjective scalar map preserves finite generation. -/
theorem finite_restrictScalars {A B : Type*} [Ring A] [Ring B]
    (q : A →+* B) (hq : Function.Surjective q)
    (M : ModuleCat.{v} B) [Module.Finite B M] :
    Module.Finite A ((ModuleCat.restrictScalars q).obj M) := by
  let N := (ModuleCat.restrictScalars q).obj M
  let : RingHomSurjective q := ⟨hq⟩
  let f : N →ₛₗ[q] M :=
    { AddMonoidHom.id M with map_smul' := fun _ _ => rfl }
  exact (f.finite_iff_of_bijective Function.bijective_id).mpr inferInstance

/-- Restrict a finite right module along the quotient map. -/
noncomputable def finiteRestriction :
    finiteModuleCategoryValue.{u,v} (R ⧸ I) ⥤ finiteModuleCategoryValue.{u,v} R :=
  (finiteRightModulePropertyValue R).lift
    (inclusionValue (R ⧸ I) ⋙ ModuleCat.restrictScalars (quotientMap I)) fun M => by
      let : Module.Finite (R ⧸ I)ᵐᵒᵖ M.obj := M.property
      exact finite_restrictScalars _ (quotientMap_surjective I) M.obj

/-- The scalar action of every element of the ideal vanishes. -/
def Killed (M : ModuleCat.{v} Rᵐᵒᵖ) : Prop :=
  ∀ (r : Rᵐᵒᵖ), r.unop ∈ I → ∀ x : M, r • x = 0

def QuotientModuleIdentification : Prop :=
  ∀ (R : Type u) [Ring R] (I : Ideal R) [I.IsTwoSided],
    (finiteRestriction.{u,v} I).Full ∧ (finiteRestriction.{u,v} I).Faithful ∧
      ∀ M : finiteModuleCategoryValue.{u,v} R,
        (∃ N, Nonempty ((finiteRestriction I).obj N ≅ M)) ↔ Killed I M.obj

/-- The map is induced by restriction, as witnessed by its commuting square
with the comparison functors to the finite module categories. -/
def NilpotentIdealGTheory : Prop :=
  ∀ (R : Type u) [Ring R] [IsNoetherianRing Rᵐᵒᵖ] (I : Ideal R) [I.IsTwoSided],
    IsNilpotent I →
    ∃ _ : IsNoetherianRing (R ⧸ I)ᵐᵒᵖ,
    ∃ abQ : Abelian (SmallFiniteModule (R ⧸ I)), ∃ abR : Abelian (SmallFiniteModule R),
    letI _abQInst := abQ
    letI _abRInst := abR
    letI _addQ : Preadditive (SmallFiniteModule (R ⧸ I)) := abQ.toPreadditive
    letI _addR : Preadditive (SmallFiniteModule R) := abR.toPreadditive
    letI _bipQ : HasFiniteBiproducts (SmallFiniteModule (R ⧸ I)) := Abelian.hasFiniteBiproducts
    letI _bipR : HasFiniteBiproducts (SmallFiniteModule R) := Abelian.hasFiniteBiproducts
    ∃ (S : ExactStructureData (SmallFiniteModule (R ⧸ I)))
      (T : ExactStructureData (SmallFiniteModule R)),
      Devissage.IsAbelianExactStructure S ∧ Devissage.IsAbelianExactStructure T ∧
      ∃ F : SmallFiniteModule (R ⧸ I) ⥤ SmallFiniteModule R,
        Nonempty (F ⋙ moduleComparison.{u,0} R ≅
          moduleComparison.{u,0} (R ⧸ I) ⋙ finiteRestriction.{u,u} I) ∧
        F.Full ∧ F.Faithful ∧
        (∀ M, Devissage.InImage F M ↔ Killed I ((moduleComparison.{u,0} R).obj M).obj) ∧
        Devissage.ClosedUnderSubquotients F ∧
        (∀ M, Devissage.FilteredBy F M ⊤) ∧
        ∃ hF : C01.isExactFunctorValue S T F,
        ∃ maps : C04.ExactMaps hF,
          P202Specs.Topology.HasHomotopyInverse maps.space.map

end KTheoryFoundations.Specs.NilpotentIdeal
