import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RelativeFlatLocus
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineRelativeFlatLocus
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AssociatedAffineSheaves
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace SchemeFoundations.RelativeFlatLocus

open Specs.SchemeFoundations.RelativeFlatLocus
open Scheme.Modules

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

attribute [local instance] stalkModule

open private relativeFlatAt_iff_base from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineRelativeFlatLocus
open private finiteSectionsFromSpec from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules

private theorem joint_germs {X : Scheme.{u}} (F : X.Modules) (x : X)
    (r : X.presheaf.stalk x) (m : F.presheaf.stalk x) :
    ∃ (U : X.Opens) (hx : x ∈ U) (a : Γ(X, U)) (s : Γ(F, U)),
      X.presheaf.germ U x hx a = r ∧ F.presheaf.germ U x hx s = m := by
  obtain ⟨U, hxU, a, rfl⟩ := X.presheaf.exists_germ_eq r
  obtain ⟨V, hxV, s, rfl⟩ := F.presheaf.exists_germ_eq m
  refine ⟨U ⊓ V, ⟨hxU, hxV⟩, X.presheaf.map (homOfLE inf_le_left).op a,
    F.presheaf.map (homOfLE inf_le_right).op s, ?_, ?_⟩
  · exact X.presheaf.germ_res_apply (homOfLE inf_le_left) _ _ _
  · exact F.presheaf.germ_res_apply (homOfLE inf_le_right) _ _ _

private theorem germ_smul {X : Scheme.{u}} (F : X.Modules) (x : X)
    (U : X.Opens) (hx : x ∈ U) (a : Γ(X, U)) (s : Γ(F, U)) :
    F.presheaf.germ U x hx (a • s) =
      X.presheaf.germ U x hx a • F.presheaf.germ U x hx s :=
  PresheafOfModules.germ_smul (R := X.presheaf) F.val x U hx a s

private theorem stalkMap_germ_appLE {X S : Scheme.{u}} (f : X ⟶ S)
    (U : S.Opens) (V : X.Opens) (hle : V ≤ f ⁻¹ᵁ U)
    (x : X) (hx : x ∈ V) (a : Γ(S, U)) :
    f.stalkMap x (S.presheaf.germ U (f x) (hle hx) a) =
      X.presheaf.germ V x hx (f.appLE U V hle a) := by
  rw [Scheme.Hom.germ_stalkMap_apply f U x (hle hx) a]
  exact (X.presheaf.germ_res_apply (homOfLE hle) x hx (f.app U a)).symm

private def stalkIso {X : Scheme.{u}} {F G : X.Modules} (e : F ≅ G) (x : X) :
    (F.presheaf.stalk x) ≃ₗ[X.presheaf.stalk x] (G.presheaf.stalk x) where
  __ := ((toPresheaf X ⋙ TopCat.Presheaf.stalkFunctor _ x).mapIso e).addCommGroupIsoToAddEquiv
  map_smul' r m := by
    obtain ⟨U, hx, a, s, rfl, rfl⟩ := joint_germs F x r m
    let g : F.presheaf.stalk x ⟶ G.presheaf.stalk x :=
      (TopCat.Presheaf.stalkFunctor _ x).map e.hom.mapPresheaf
    have hg (t : Γ(F, U)) : g (F.presheaf.germ U x hx t) =
        G.presheaf.germ U x hx (e.hom.app U t) :=
      TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx e.hom.mapPresheaf t
    change g (X.presheaf.germ U x hx a • F.presheaf.germ U x hx s) =
      X.presheaf.germ U x hx a • g (F.presheaf.germ U x hx s)
    rw [← germ_smul F, hg, hg, Hom.app_smul, germ_smul G]

private theorem restrict_stalk_smul {X Y : Scheme.{u}} (i : X ⟶ Y) [IsOpenImmersion i]
    (F : Y.Modules) (x : X) (r : X.presheaf.stalk x) (m : (F.restrict i).presheaf.stalk x) :
    (restrictStalkNatIso i x).hom.app F (r • m) =
      inv (i.stalkMap x) r •
        (show F.presheaf.stalk (i x) from (restrictStalkNatIso i x).hom.app F m) := by
  obtain ⟨U, hx, a, s, rfl, rfl⟩ := joint_germs (F.restrict i) x r m
  have hg (t : Γ(F.restrict i, U)) :
      (restrictStalkNatIso i x).hom.app F ((F.restrict i).presheaf.germ U x hx t) =
        F.presheaf.germ (i ''ᵁ U) (i x) ⟨x, hx, rfl⟩ ((F.restrictAppIso i U).hom t) := by
    exact congr($(germ_restrictStalkNatIso_hom_app i x F hx) t)
  have ha :
      inv (i.stalkMap x) (X.presheaf.germ U x hx a) =
        Y.presheaf.germ (i ''ᵁ U) (i x) ⟨x, hx, rfl⟩ ((i.appIso U).inv a) := by
    apply (asIso (i.stalkMap x)).commRingCatIsoToRingEquiv.injective
    change i.stalkMap x (inv (i.stalkMap x) _) = i.stalkMap x (Y.presheaf.germ _ _ _ _)
    rw [← CommRingCat.comp_apply, IsIso.inv_hom_id, CommRingCat.id_apply,
      stalkMap_germ_appLE i (i ''ᵁ U) U (i.preimage_image_eq U).ge x hx,
      ← Scheme.Hom.appIso_hom']
    exact congr($(Iso.inv_hom_id_assoc (i.appIso U) (X.presheaf.germ U x hx)) a).symm
  rw [← germ_smul, hg, hg, ha, smul_restrictAppIso_hom_apply, germ_smul]

private theorem chart_stalkMap_germ {X : Scheme.{u}} {V : X.Opens} (hV : IsAffineOpen V)
    (q : PrimeSpectrum Γ(X, V)) (b : Γ(X, V))
    (hq : hV.fromSpec q ∈ V) :
    hV.fromSpec.stalkMap q (X.presheaf.germ V (hV.fromSpec q) hq b) =
      StructureSheaf.toStalk Γ(X, V) q b := by
  rw [Scheme.Hom.germ_stalkMap_apply hV.fromSpec V q hq b, hV.fromSpec_app_self_apply]
  exact (Spec Γ(X, V)).presheaf.germ_res_apply (eqToHom hV.fromSpec_preimage_self) q hq _

/-- The tilde stalk identification on an affine chart, linear over its ring of sections. -/
private def chartStalkEquiv {X : Scheme.{u}} {V : X.Opens} (hV : IsAffineOpen V)
    (F : X.Modules) (M : ModuleCat.{u} Γ(X, V)) (e : tilde M ≅ F.restrict hV.fromSpec)
    (q : PrimeSpectrum Γ(X, V)) (hq : hV.fromSpec q ∈ V) :
    letI : Module Γ(X, V) (F.presheaf.stalk (hV.fromSpec q)) :=
      Module.compHom _ (X.presheaf.germ V (hV.fromSpec q) hq).hom
    LocalizedModule q.asIdeal.primeCompl M ≃ₗ[Γ(X, V)] (F.presheaf.stalk (hV.fromSpec q)) := by
  let B := Γ(X, V)
  letI : Module B (F.presheaf.stalk (hV.fromSpec q)) :=
    Module.compHom _ (X.presheaf.germ V (hV.fromSpec q) hq).hom
  haveI : IsLocalizedModule q.asIdeal.primeCompl (tilde.toStalk M q).hom :=
    (AssociatedAffineSheaves.module_coordinates B M).2.2 q
  let l := IsLocalizedModule.linearEquiv q.asIdeal.primeCompl
    (LocalizedModule.mkLinearMap q.asIdeal.primeCompl M) (tilde.toStalk M q).hom
  let z : (Spec Γ(X, V) : Scheme) := q
  let t := stalkIso e z
  let r : (F.restrict hV.fromSpec).presheaf.stalk q ≃+ F.presheaf.stalk (hV.fromSpec q) :=
    ((restrictStalkNatIso hV.fromSpec q).app F).addCommGroupIsoToAddEquiv
  refine { (l.toAddEquiv.trans t.toAddEquiv).trans r with map_smul' := fun b m => ?_ }
  change r (t (l (b • m))) =
    X.presheaf.germ V (hV.fromSpec q) hq b • r (t (l m))
  rw [l.map_smul]
  let bGerm : (Spec B).presheaf.stalk z := StructureSheaf.toStalk B q b
  change r (t (bGerm • (show (tilde M).presheaf.stalk z from l m))) = _
  rw [t.map_smul]
  change (restrictStalkNatIso hV.fromSpec q).hom.app F
    (bGerm • t (show (tilde M).presheaf.stalk z from l m)) = _
  rw [restrict_stalk_smul]
  dsimp only [bGerm]
  rw [← chart_stalkMap_germ hV q b hq,
    ← CommRingCat.comp_apply, IsIso.hom_inv_id, CommRingCat.id_apply]
  rfl

private theorem flatAt_on_chart {X S : Scheme.{u}} (f : X ⟶ S)
    {U : S.Opens} {V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hle : V ≤ f ⁻¹ᵁ U) (F : X.Modules)
    (M : ModuleCat.{u} Γ(X, V)) (e : tilde M ≅ F.restrict hV.fromSpec)
    (q : PrimeSpectrum Γ(X, V)) :
    letI : Algebra Γ(S, U) Γ(X, V) := (f.appLE U V hle).hom.toAlgebra
    flatAt f F (hV.fromSpec q) ↔ SchemeFoundations.Specs.relativeFlatAt (A := Γ(S, U)) M q := by
  let A := Γ(S, U)
  let B := Γ(X, V)
  let φ := f.appLE U V hle
  letI : Algebra A B := φ.hom.toAlgebra
  letI : Module A M := Module.restrictScalars A B M
  letI : IsScalarTower A B M := IsScalarTower.restrictScalars A B M
  let x := hV.fromSpec q
  have hx : x ∈ V := by
    change x ∈ (V : Set X)
    rw [← hV.range_fromSpec]
    exact Set.mem_range_self q
  let y : U := ⟨f x, hle hx⟩
  let L := S.presheaf.stalk (f x)
  let N := F.presheaf.stalk x
  let Q := LocalizedModule q.asIdeal.primeCompl M
  letI : Algebra A L := S.presheaf.algebra_section_stalk y
  letI : IsLocalization.AtPrime L (hU.primeIdealOf y).asIdeal := hU.isLocalization_stalk y
  letI : Module L N := Module.compHom _ (f.stalkMap x).hom
  letI : Module A N := Module.compHom _ (S.presheaf.germ U (f x) (hle hx)).hom
  letI : IsScalarTower A L N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI : Module B N := Module.compHom _ (X.presheaf.germ V x hx).hom
  let bIso := chartStalkEquiv hV F M e q hx
  let aIso : Q ≃ₗ[A] N :=
    { bIso.toAddEquiv with
      map_smul' := fun a m => by
        change bIso (a • m) = f.stalkMap x (S.presheaf.germ U (f x) (hle hx) a) • bIso m
        rw [← IsScalarTower.algebraMap_smul B a m, bIso.map_smul]
        exact congrArg (fun c : X.presheaf.stalk x => c • bIso m)
          (stalkMap_germ_appLE f U V hle x hx a).symm }
  change Module.Flat L N ↔ SchemeFoundations.Specs.relativeFlatAt (A := A) M q
  rw [Module.flat_iff_of_isLocalization L (hU.primeIdealOf y).asIdeal.primeCompl N,
    relativeFlatAt_iff_base]
  exact Module.Flat.equiv_iff aIso.symm

theorem moduleFlatLocus : Specs.SchemeFoundations.RelativeFlatLocus.moduleFlatLocus.{u} := by
  intro X S f _ _ F hF
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hFinite := (CoherentModules.coherent_iff_finite_affine_sections X F).mp hF
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open
    (show f x ∈ (⊤ : S.Opens) from trivial) isOpen_univ
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hle⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (show x ∈ (f ⁻¹ᵁ U : X.Opens) from hxU) (f ⁻¹ᵁ U).isOpen
  let φ := f.appLE U V hle
  letI : Algebra Γ(S, U) Γ(X, V) := φ.hom.toAlgebra
  letI : Algebra.FiniteType Γ(S, U) Γ(X, V) := f.finiteType_appLE hU hV hle
  letI : IsNoetherianRing Γ(S, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  obtain ⟨hIso, hM⟩ := hFinite V hV
  let T := F.restrict hV.fromSpec
  let M := (moduleSpecΓFunctor (R := Γ(X, V))).obj T
  haveI : IsIso T.fromTildeΓ := hIso
  let e : tilde M ≅ T := asIso T.fromTildeΓ
  haveI : Module.Finite Γ(X, V) M := (finiteSectionsFromSpec F hV).mpr hM
  let P : Set (PrimeSpectrum Γ(X, V)) :=
    {q | SchemeFoundations.Specs.relativeFlatAt (A := Γ(S, U)) M q}
  have hP : IsOpen P := SchemeFoundations.localFlatLocusAffine Γ(S, U) Γ(X, V) M
  refine ⟨hV.fromSpec '' P, ?_, hV.fromSpec.isOpenEmbedding.isOpenMap _ hP, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact (flatAt_on_chart f hU hV hle F M e q).mpr hq
  · obtain ⟨q, rfl⟩ : x ∈ Set.range hV.fromSpec := hV.range_fromSpec.symm ▸ hxV
    exact ⟨q, (flatAt_on_chart f hU hV hle F M e q).mp hx, rfl⟩

private abbrev unitSheaf (X : Scheme.{u}) : X.Modules :=
  SheafOfModules.unit X.ringCatSheaf

private def unitStalkIso (X : Scheme.{u}) (x : X) :
    (unitSheaf X).presheaf.stalk x ≅
      (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat Ab).obj (X.presheaf.stalk x) :=
  colimit.isoColimitCocone
    ⟨_, isColimitOfPreserves (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat Ab)
      (colimit.isColimit ((OpenNhds.inclusion x).op ⋙ X.presheaf))⟩

private theorem unitStalkIso_germ {X : Scheme.{u}} (x : X) (U : X.Opens) (hx : x ∈ U)
    (s : Γ(X, U)) :
    (unitStalkIso X x).hom ((unitSheaf X).presheaf.germ U x hx s) =
      X.presheaf.germ U x hx s := by
  have h : (unitSheaf X).presheaf.germ U x hx ≫ (unitStalkIso X x).hom =
      (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat Ab).map (X.presheaf.germ U x hx) :=
    colimit.isoColimitCocone_ι_hom (j := op (⟨U, hx⟩ : OpenNhds x)) ..
  exact congr($h s)

private theorem unit_flatAt_iff {X S : Scheme.{u}} (f : X ⟶ S) (x : X) :
    flatAt f (unitSheaf X) x ↔ RingHom.Flat (f.stalkMap x).hom := by
  let F := unitSheaf X
  let R := S.presheaf.stalk (f x)
  let T := X.presheaf.stalk x
  letI : Algebra R T := (f.stalkMap x).hom.toAlgebra
  letI : Module R (F.presheaf.stalk x) := Module.compHom _ (f.stalkMap x).hom
  let e := unitStalkIso X x
  let e' : (F.presheaf.stalk x) ≃ₗ[R] T :=
    { e.addCommGroupIsoToAddEquiv with
      map_smul' := fun r m => by
        obtain ⟨U, hx, a, s, ha, rfl⟩ := joint_germs F x (f.stalkMap x r) m
        change e.hom (f.stalkMap x r • F.presheaf.germ U x hx s) =
          f.stalkMap x r * (show T from e.hom (F.presheaf.germ U x hx s))
        rw [← ha, ← germ_smul, unitStalkIso_germ, unitStalkIso_germ]
        exact (X.presheaf.germ U x hx).hom.map_mul a s }
  exact Module.Flat.equiv_iff e'

theorem morphismFlatLocus : Specs.SchemeFoundations.RelativeFlatLocus.morphismFlatLocus.{u} := by
  intro X S f _ _
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have h := moduleFlatLocus f (unitSheaf X) (CoherentModules.coherent_structure_sheaf X)
  simpa only [unit_flatAt_iff] using h

end

end SchemeFoundations.RelativeFlatLocus
