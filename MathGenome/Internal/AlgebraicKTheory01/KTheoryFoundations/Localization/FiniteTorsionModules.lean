import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.FiniteModuleCategory
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Localization.FiniteTorsionModules
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.ObjectProperty.FiniteLimits
import Mathlib.RingTheory.Localization.Submodule

/-!
# The Serre kernel of localization on finite modules (D05)
-/

open CategoryTheory CategoryTheory.Limits

universe u v

namespace KTheoryFoundations

instance commRingOpposite_isNoetherianRing (R : Type u) [CommRing R] [IsNoetherianRing R] :
    IsNoetherianRing Rᵐᵒᵖ :=
  isNoetherianRing_of_ringEquiv R (RingEquiv.toOpposite R)

variable {R : Type u} [CommRing R]

/-- The property that each element is killed by some element of the multiplicative set. -/
abbrev finiteTorsionProperty (S : Submonoid R) :
    ObjectProperty (FiniteModuleCategory.{u, v} R) :=
  Specs.D05Torsion.torsionPropertyValue R S

/-- The full subcategory of finitely generated right modules consisting of torsion modules for
the indicated multiplicative set. -/
abbrev FiniteTorsionModules (S : Submonoid R) :=
  (finiteTorsionProperty.{u, v} S).FullSubcategory

namespace FiniteModuleCategory

variable [Small.{v} R] (S : Submonoid R)

/-- Module localization on all right modules, using commutativity to identify right and left
modules for both rings. -/
noncomputable abbrev ambientLocalization :
    ModuleCat.{v} Rᵐᵒᵖ ⥤ ModuleCat.{v} (Localization S)ᵐᵒᵖ :=
  Specs.D05Torsion.ambientLocalizationValue R S

/-- Module localization restricted to finitely generated right modules. -/
noncomputable abbrev localization :
    FiniteModuleCategory.{u, v} R ⥤ FiniteModuleCategory.{u, v} (Localization S) :=
  Specs.D05Torsion.localizationValue R S

instance : (localization.{u, v} S).Additive := inferInstance

private theorem shortExact_map_restrictScalars {A B : Type*} [Ring A] [Ring B]
    (e : A ≃+* B) {K : ShortComplex (ModuleCat.{v} B)} (hK : K.ShortExact) :
    (K.map (ModuleCat.restrictScalars e.toRingHom)).ShortExact := by
  let E : ModuleCat.{v} B ≌ ModuleCat.{v} A :=
    ModuleCat.restrictScalarsEquivalenceOfRingEquiv e
  let : PreservesLimitsOfSize.{0, 0} E.functor :=
    E.symm.toAdjunction.rightAdjoint_preservesLimits
  let : PreservesColimitsOfSize.{0, 0} E.functor :=
    E.toAdjunction.leftAdjoint_preservesColimits
  exact hK.map_of_exact E.functor

variable [IsNoetherianRing R]

theorem localization_map_shortExact {K : ShortComplex (FiniteModuleCategory.{u, v} R)}
    (hK : K.ShortExact) : (K.map (localization S)).ShortExact := by
  apply (shortExact_iff_map (Localization S) _).2
  change (K.map (inclusion R ⋙ ambientLocalization S)).ShortExact
  exact shortExact_map_restrictScalars (RingEquiv.toOpposite (Localization S)).symm
    ((shortExact_map_restrictScalars (RingEquiv.toOpposite R)
      ((shortExact_iff_map R K).1 hK)).map_of_exact (ModuleCat.localizedModuleFunctor S))

theorem localization_exact :
    PreservesFiniteLimits (localization.{u, v} S) ∧
      PreservesFiniteColimits (localization.{u, v} S) :=
  ((Functor.exact_tfae (localization S)).out 1 4).1
    (fun _ hK => localization_map_shortExact S hK)

instance : PreservesFiniteLimits (localization.{u, v} S) := (localization_exact S).1
instance : PreservesFiniteColimits (localization.{u, v} S) := (localization_exact S).2

/-- Localization is exact for the usual exact structures on the two finite-module categories. -/
theorem localization_isExactFunctor :
    (exactStructure R).IsExactFunctor (exactStructure (Localization S)) (localization.{u, v} S) :=
  ⟨inferInstance, fun _ hK => localization_map_shortExact S hK⟩

end FiniteModuleCategory

namespace FiniteTorsionModules

variable (S : Submonoid R)

/-- The full inclusion of the torsion modules into the finite-module category. -/
abbrev inclusion : FiniteTorsionModules.{u, v} S ⥤ FiniteModuleCategory.{u, v} R :=
  (finiteTorsionProperty S).ι

variable [Small.{v} R]

/-- An elementwise torsion module has zero localization, and conversely. -/
theorem localization_kernel :
    finiteTorsionProperty.{u, v} S = (FiniteModuleCategory.localization S).kernel := by
  funext M
  apply propext
  let N := (ModuleCat.restrictScalars (RingEquiv.toOpposite R).toRingHom).obj M.obj
  let f := N.localizedModuleMkLinearMap S
  let F := FiniteModuleCategory.inclusion.{u, v} (Localization S)
  let L := FiniteModuleCategory.localization.{u, v} S
  let Z := L.obj M
  have zero_iff : IsZero Z ↔ Subsingleton (N.localizedModule S) :=
    ⟨fun h => (ModuleCat.isZero_iff_subsingleton (M := F.obj Z)).mp (F.map_isZero h),
      fun h => IsZero.of_full_of_faithful_of_isZero F Z (ModuleCat.isZero_iff_subsingleton.mpr h)⟩
  change (∀ m : M.obj, ∃ s : S, MulOpposite.op (s : R) • m = 0) ↔ IsZero Z
  rw [zero_iff]
  constructor
  · intro h
    have hz (x : N.localizedModule S) : x = 0 := by
      obtain ⟨⟨m, s⟩, rfl⟩ := IsLocalizedModule.mk'_surjective S f x
      exact (IsLocalizedModule.mk'_eq_zero' f s).2 (h m)
    exact ⟨fun x y => (hz x).trans (hz y).symm⟩
  · intro h m
    exact (IsLocalizedModule.eq_zero_iff S f).1 (h.elim (f m) 0)

variable [IsNoetherianRing R]

instance isSerreClass : (finiteTorsionProperty.{u, v} S).IsSerreClass := by
  rw [localization_kernel S]
  infer_instance

theorem torsion_isSerreClass : Specs.D05Torsion.TorsionSerre.{u, v} := by
  intro R _ _ _ S
  exact ⟨FiniteModuleCategory.abelian R, isSerreClass S⟩

private instance zero_closedUnderFiniteLimits {C : Type*} [Category* C] [HasZeroMorphisms C]
    [HasZeroObject C] : ObjectProperty.IsClosedUnderFiniteLimits (IsZero (C := C)) where
  isClosedUnderLimitsOfShape _ := ⟨fun _ ⟨p⟩ => p.isLimit.isZero_pt (p.diag.isZero_iff.2 p.prop_diag_obj)⟩

private instance zero_closedUnderFiniteColimits {C : Type*} [Category* C] [HasZeroMorphisms C]
    [HasZeroObject C] : ObjectProperty.IsClosedUnderFiniteColimits (IsZero (C := C)) where
  isClosedUnderColimitsOfShape _ :=
    ⟨fun _ ⟨p⟩ => p.isColimit.isZero_pt (p.diag.isZero_iff.2 p.prop_diag_obj)⟩

instance closedUnderFiniteLimits :
    (finiteTorsionProperty.{u, v} S).IsClosedUnderFiniteLimits := by
  rw [localization_kernel S]
  exact ⟨fun _ _ _ => inferInstance⟩

instance closedUnderFiniteColimits :
    (finiteTorsionProperty.{u, v} S).IsClosedUnderFiniteColimits := by
  rw [localization_kernel S]
  exact ⟨fun _ _ _ => inferInstance⟩

instance abelian : Abelian (FiniteTorsionModules.{u, v} S) :=
  inferInstanceAs (Abelian (finiteTorsionProperty S).FullSubcategory)

/-- A short complex of torsion modules is short exact exactly when its image in finite modules
is short exact. -/
theorem shortExact_iff_map (K : ShortComplex (FiniteTorsionModules.{u, v} S)) :
    K.ShortExact ↔ (K.map (inclusion S)).ShortExact :=
  (CategoryTheory.ShortExact.shortExact_map_iff (inclusion S)).symm

instance hasFiniteBiproducts : HasFiniteBiproducts (FiniteTorsionModules.{u, v} S) :=
  HasFiniteBiproducts.of_hasFiniteProducts

/-- The inherited exact structure on the abelian category of finite torsion modules. -/
noncomputable def exactStructure : ExactStructure (FiniteTorsionModules.{u, v} S) :=
  ExactStructure.abelianExactStructure _

theorem abelianWithInheritedExactStructure :
    Specs.D05Torsion.TorsionAbelianWithInheritedExactStructure.{u, v} := by
  intro R _ _ _ S
  exact ⟨abelian S, exactStructure S, fun K => ⟨Iff.rfl, shortExact_iff_map S K⟩⟩

end FiniteTorsionModules
end KTheoryFoundations
