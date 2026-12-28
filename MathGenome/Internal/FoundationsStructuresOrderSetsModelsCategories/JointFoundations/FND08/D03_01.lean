import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.D03_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.BifibrantWhitehead
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.ReplacementLocalization

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty
open HomotopicalAlgebra DerivedFormalization DerivedFormalization.Model

namespace JointFoundations.FND08.D03_01
universe w v u

/-- Use only the two factorizations, independently of the size of diagrams
for which limits and colimits were assumed. -/
theorem functorialReplacements (C : Type u) [Category.{v} C] [ModelCategory C]
    [HasFunctorialFactorization (cofibrations C) (trivialFibrations C)]
    [HasFunctorialFactorization (trivialCofibrations C) (fibrations C)] :
    Nonempty (Model.Replacement C) := by
  let a : (Functor.const C).obj (⊥_ C) ⟶ 𝟭 C :=
    ⟨initial.to, fun _ _ _ => initialIsInitial.hom_ext _ _⟩
  let b : 𝟭 C ⟶ (Functor.const C).obj (⊤_ C) :=
    ⟨terminal.from, fun _ _ _ => terminalIsTerminal.hom_ext _ _⟩
  let q := ((functorialFactorizationData (cofibrations C)
    (trivialFibrations C)).functorCategory C).factorizationData a
  let r := ((functorialFactorizationData (trivialCofibrations C)
    (fibrations C)).functorCategory C).factorizationData b
  refine ⟨⟨q.Z, r.Z, q.p, r.i, ?_, ?_, q.hp, r.hi⟩⟩
  · exact fun X => (isCofibrant_iff_of_isInitial (q.i.app X) initialIsInitial).2
      ((cofibration_iff _).2 (q.hi X))
  · exact fun X => (isFibrant_iff_of_isTerminal (r.p.app X) terminalIsTerminal).2
      ((fibration_iff _).2 (r.hp X))

theorem replacements : Specs.JointFoundations.FND08.D03_01.replacements.{w,v,u} := by
  intro C _ W Cof Fib h
  obtain ⟨m, hw, hc, hf, _, _, q, r⟩ := (Models.axioms_iff_model.{w,v,u} C W Cof Fib).mp h
  exact ⟨m, hw, hc, hf, functorialReplacements C⟩

theorem cylindersAndPaths : Specs.JointFoundations.FND08.D03_01.cylindersAndPaths.{v,u} := by
  intro C _ _ X
  obtain ⟨P, hp⟩ := HomotopicalAlgebra.Cylinder.exists_very_good X
  obtain ⟨T, ht⟩ := HomotopicalAlgebra.PathObject.exists_very_good X
  exact ⟨⟨⟨P, hp.toIsGood⟩, hp⟩, ⟨⟨T, ht.toIsGood⟩, ht⟩,
    fun _ => cylinderEndpoints, fun _ => pathObjectEvaluations⟩

theorem homotopy : Specs.JointFoundations.FND08.D03_01.homotopy.{v,u} := by
  intro C _ _ A B _ _
  obtain ⟨l, r⟩ := homotopyEquivalence A B
  exact ⟨l, r, fun f g => ⟨leftHomotopic_iff_rightHomotopic f g,
    leftHomotopyClass_mk_eq_iff f g, fun P => leftHomotopic_iff_exists_on_cylinder P f g,
    fun P => rightHomotopic_iff_exists_into_pathObject P f g⟩⟩

theorem quotientModel : Specs.JointFoundations.FND08.D03_01.quotientModel.{v,u} := by
  intro C _ _
  exact ⟨BifibrantObject.toHoCat_obj_surjective, inferInstance, fun f g =>
    homotopyClass_map_eq_iff f g⟩

private theorem reflectOnBifibrant {C : Type u} [Category.{v} C] [ModelCategory C]
    {X Y : BifibrantObject C} (f : X ⟶ Y) (hi : IsIso (BifibrantObject.toHoCat.map f)) :
    weakEquivalences C f.hom := by
  let F := BifibrantObject.toHoCat (C := C)
  obtain ⟨g, hg⟩ := F.map_surjective (inv (F.map f))
  refine (bifibrantWhitehead f.hom).2 ⟨g.hom,
    (homotopyClass_map_eq_iff (f ≫ g) (𝟙 X)).mp ?_,
    (homotopyClass_map_eq_iff (g ≫ f) (𝟙 Y)).mp ?_⟩
  · change F.map (f ≫ g) = F.map (𝟙 X)
    rw [F.map_comp, hg, IsIso.hom_inv_id, F.map_id]
  · change F.map (g ≫ f) = F.map (𝟙 Y)
    rw [F.map_comp, hg, IsIso.inv_hom_id, F.map_id]

theorem localization : Specs.JointFoundations.FND08.D03_01.localization.{v,u} := by
  intro C _ _ r
  refine ⟨ReplacementLocalization.isLocalization r, ?_⟩
  intro X Y f
  refine ⟨fun h => ?_, ReplacementLocalization.inverts r f⟩
  apply (r.map_weakEquivalence_iff f).1.mp
  apply (r.map_weakEquivalence_iff (r.Q.map f)).2.mp
  exact reflectOnBifibrant (r.toBifibrant.map f) h

theorem naturalHom : Specs.JointFoundations.FND08.D03_01.naturalHom.{v,u} := by
  intro C _ _ r
  have := ReplacementLocalization.isLocalization r
  let L := r.localization
  refine ⟨fun {_ _} [_] [_] => homotopyClassToLocalizationHom L, ?_⟩
  intro A B _ _
  exact ⟨homotopyClassToLocalizationHom_bijective L A B,
    homotopyClassToLocalizationHom_mk L,
    fun k h => homotopyClassToLocalizationHom_precomp L k h,
    fun k h => homotopyClassToLocalizationHom_postcomp L k h⟩

end JointFoundations.FND08.D03_01
