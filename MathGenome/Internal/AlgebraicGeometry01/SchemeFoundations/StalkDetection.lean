import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.StalkDetection
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

/-! Stalks and local detection for rings and modules. -/

universe u w

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open TopCat.Presheaf

namespace SchemeFoundations.StalkDetection

open Specs

section Concrete

variable {C : Type w} [Category.{u} C] [HasColimits.{u} C]
  {FC : C → C → Type*} {CC : C → Type u}
  [∀ A B, FunLike (FC A B) (CC A) (CC B)] [ConcreteCategory.{u} C FC]
  [PreservesFilteredColimits (forget C)] {X : TopCat.{u}}

theorem basis_germ_presentation (F : X.Presheaf C) (x : X)
    {B : Set (Opens X)} (hB : Opens.IsBasis B) : GermPresentation F x B := by
  refine ⟨exists_mem_germ_eq_of_isBasis hB F x, ?_⟩
  intro U V hxU hxV s t
  constructor
  · intro h
    obtain ⟨W, hxW, hW, hWU, hWV, e⟩ := germ_eq_of_isBasis hB F x hxU hxV h
    exact ⟨W, hxW, hW, homOfLE hWU, homOfLE hWV, e⟩
  · rintro ⟨W, hxW, _, i, j, e⟩
    exact F.germ_ext W hxW i j e

private theorem stalks_by_germs (F : X.Presheaf C) : StalksByGerms F := by
  have hAll : Opens.IsBasis (Set.univ : Set (Opens X)) :=
    Opens.isBasis_iff_nbhd.mpr fun {U} {_} hx => ⟨U, Set.mem_univ _, hx, le_rfl⟩
  exact fun x => ⟨basis_germ_presentation F x hAll, fun _ => basis_germ_presentation F x⟩

end Concrete

variable {X : TopCat.{u}}

theorem commRingStalksByGerms : CommRingStalksByGerms.{u} :=
  fun F => stalks_by_germs F

theorem commRingSectionsDeterminedByGerms : CommRingSectionsDeterminedByGerms.{u} :=
  fun F => section_ext F

theorem commRingIsoDetectedOnStalks : CommRingIsoDetectedOnStalks.{u} :=
  fun f => isIso_iff_stalkFunctor_map_iso f

theorem moduleStalksByGerms : ModuleStalksByGerms.{u} :=
  fun _ _ F => stalks_by_germs F

theorem moduleSectionsDeterminedByGerms : ModuleSectionsDeterminedByGerms.{u} :=
  fun _ _ F => section_ext F

theorem moduleIsoDetectedOnStalks : ModuleIsoDetectedOnStalks.{u} :=
  fun {_} _ _ {_ _} f => isIso_iff_stalkFunctor_map_iso f

theorem ringedStalksByGerms : RingedStalksByGerms.{u} :=
  fun {_} _ M => stalks_by_germs M.presheaf

theorem ringedSectionsDeterminedByGerms : RingedSectionsDeterminedByGerms.{u} :=
  fun O M => section_ext ((SheafOfModules.toSheaf (asRingSheaf O)).obj M)

theorem ringedGermSmul : RingedGermSmul.{u} :=
  fun O M => PresheafOfModules.germ_smul (R := O.presheaf) M

variable (O : X.Sheaf CommRingCat.{u})

private theorem isIso_of_underlying_sheaf_isIso
    {M N : SheafOfModules.{u} (asRingSheaf O)} (f : M ⟶ N)
    [IsIso ((SheafOfModules.toSheaf (asRingSheaf O)).map f)] : IsIso f := by
  let G := SheafOfModules.toSheaf (asRingSheaf O)
  have hApp (U : (Opens X)ᵒᵖ) : IsIso (f.val.app U) := by
    let K := forget₂ (ModuleCat ((asRingSheaf O).obj.obj U)) AddCommGrpCat
    have : IsIso (G.map f).hom := (sheafToPresheaf _ _).map_isIso (G.map f)
    have : IsIso (K.map (f.val.app U)) :=
      inferInstanceAs (IsIso ((G.map f).hom.app U))
    exact isIso_of_reflects_iso (f.val.app U) K
  let i : M.val ≅ N.val :=
    PresheafOfModules.isoMk (fun U => asIso (f.val.app U)) (fun {_ _} g => f.val.naturality g)
  have : IsIso ((SheafOfModules.forget.{u} (asRingSheaf O)).map f) :=
    inferInstanceAs (IsIso i.hom)
  exact (SheafOfModules.fullyFaithfulForget.{u} (asRingSheaf O)).isIso_of_isIso_map f

theorem ringedStalkMapLinear : RingedStalkMapLinear.{u} := by
  intro X O M N f x a m fₓ
  obtain ⟨U, hxU, r, hr⟩ := O.presheaf.exists_germ_eq a
  obtain ⟨V, hVU, hxV, s, hs⟩ := exists_le_germ_eq (X := X) M.val.presheaf m hxU
  let sV : M.val.obj (op V) := s
  have hsV : germ (X := X) M.val.presheaf V x hxV sV = m := hs
  let rV : O.presheaf.obj (op V) := O.presheaf.map (homOfLE hVU).op r
  have hrV : O.presheaf.germ V x hxV rV = a :=
    (O.presheaf.germ_res_apply (homOfLE hVU) x hxV r).trans hr
  let φ : (M.val.presheaf : X.Presheaf AddCommGrpCat.{u}) ⟶ N.val.presheaf :=
    ((SheafOfModules.toSheaf (asRingSheaf O)).map f).hom
  have hGermMap (t : M.val.obj (op V)) :
      fₓ (germ (X := X) M.val.presheaf V x hxV t) =
        germ (X := X) N.val.presheaf V x hxV (f.val.app (op V) t) :=
    stalkFunctor_map_germ_apply V x hxV φ t
  rw [← hrV, ← hsV, ← ringedGermSmul O M.val x V hxV rV sV,
    hGermMap (rV • sV), hGermMap sV, (f.val.app (op V)).hom.map_smul,
    ringedGermSmul O N.val x V hxV]

theorem ringedIsoDetectedOnStalks : RingedIsoDetectedOnStalks.{u} := by
  intro X O M N f
  let G := SheafOfModules.toSheaf (asRingSheaf O)
  let g := G.map f
  have hStalks : IsIso g ↔ ∀ x : X,
      IsIso ((stalkFunctor AddCommGrpCat x).map g.hom) :=
    isIso_iff_stalkFunctor_map_iso (X := X) g
  constructor
  · intro hf x
    have h : IsIso ((stalkFunctor AddCommGrpCat x).map g.hom) :=
      hStalks.mp (G.map_isIso f) x
    let fₓ : moduleStalk O M.val x ⟶ moduleStalk O N.val x :=
      (stalkFunctor AddCommGrpCat x).map g.hom
    have : IsIso fₓ := h
    let l : moduleStalk O M.val x →ₗ[O.presheaf.stalk x] moduleStalk O N.val x :=
      { toFun := fₓ
        map_add' := fₓ.hom.map_add
        map_smul' := ringedStalkMapLinear O f x }
    exact ⟨LinearEquiv.ofBijective l (ConcreteCategory.bijective_of_isIso fₓ), fun _ => rfl⟩
  · intro h
    have : IsIso g := hStalks.mpr fun x => by
      obtain ⟨e, he⟩ := h x
      exact (ConcreteCategory.isIso_iff_bijective _).mpr
        (show Function.Bijective _ from (funext he) ▸ e.bijective)
    exact isIso_of_underlying_sheaf_isIso O f

end SchemeFoundations.StalkDetection
