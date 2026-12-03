import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.StandardExactStructures
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.FiniteModuleCategory
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.RingTheory.Noetherian.Basic

/-!
# The abelian category of finitely generated right modules (C02)
-/

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe u v

namespace KTheoryFoundations

/-- The finitely generated objects of the category of right modules over `R`. -/
abbrev finiteRightModuleProperty (R : Type u) [Ring R] :
    ObjectProperty (ModuleCat.{v} Rᵐᵒᵖ) :=
  Specs.C02Modules.finiteRightModulePropertyValue R

/-- The full subcategory of finitely generated right modules over a unital ring. -/
abbrev FiniteModuleCategory (R : Type u) [Ring R] :=
  (finiteRightModuleProperty.{u, v} R).FullSubcategory

namespace FiniteModuleCategory

variable (R : Type u) [Ring R]

/-- The full and faithful inclusion into the category of all right modules. -/
abbrev inclusion : FiniteModuleCategory.{u, v} R ⥤ ModuleCat.{v} Rᵐᵒᵖ :=
  (finiteRightModuleProperty.{u, v} R).ι

instance closedUnderQuotients : (finiteRightModuleProperty.{u, v} R).IsClosedUnderQuotients where
  prop_of_epi f hf hX :=
    letI : Module.Finite Rᵐᵒᵖ _ := hX
    Module.Finite.of_surjective f.hom ((ModuleCat.epi_iff_surjective f).mp hf)

instance containsZero : (finiteRightModuleProperty.{u, v} R).ContainsZero where
  exists_zero := by
    let : Subsingleton (0 : ModuleCat.{v} Rᵐᵒᵖ) :=
      ModuleCat.isZero_iff_subsingleton.mp (isZero_zero _)
    exact ⟨0, isZero_zero _, Module.Finite.of_finite⟩

instance closedUnderFiniteSums :
    (finiteRightModuleProperty.{u, v} R).IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape J _ := by
    apply ObjectProperty.IsClosedUnderLimitsOfShape.mk'
    rintro _ ⟨F, hF⟩
    let M : J → ModuleCat.{v} Rᵐᵒᵖ := fun j => F.obj ⟨j⟩
    let (j : J) : Module.Finite Rᵐᵒᵖ (M j) := hF ⟨j⟩
    let e : F ≅ Discrete.functor M := Discrete.natIsoFunctor
    let : HasLimit (Discrete.functor M) := hasLimit_of_iso e
    exact (finiteRightModuleProperty R).prop_of_iso
      ((HasLimit.isoOfNatIso e) ≪≫ ModuleCat.piIsoPi M).symm
      (show Module.Finite Rᵐᵒᵖ (∀ j, M j) from inferInstance)

instance closedUnderExtensions :
    (finiteRightModuleProperty.{u, v} R).IsClosedUnderExtensions where
  prop_X₂_of_shortExact {S} hS h₁ h₃ :=
    letI : Module.Finite Rᵐᵒᵖ S.X₁ := h₁
    letI : Module.Finite Rᵐᵒᵖ S.X₃ := h₃
    Module.Finite.of_exact (f := S.f.hom) (g := S.g.hom)
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS.exact)
      hS.moduleCat_surjective_g

instance hasFiniteBiproducts : HasFiniteBiproducts (FiniteModuleCategory.{u, v} R) :=
  HasFiniteBiproducts.of_hasFiniteProducts

variable [IsNoetherianRing Rᵐᵒᵖ]

instance closedUnderSubobjects :
    (finiteRightModuleProperty.{u, v} R).IsClosedUnderSubobjects where
  prop_of_mono f hf hY :=
    letI : Module.Finite Rᵐᵒᵖ _ := hY
    Module.Finite.of_injective f.hom ((ModuleCat.mono_iff_injective f).mp hf)

instance abelian : Abelian (FiniteModuleCategory.{u, v} R) :=
  inferInstanceAs (Abelian (finiteRightModuleProperty.{u, v} R).FullSubcategory)

/-- The inclusion preserves the ambient kernel and cokernel constructions. -/
theorem inheritsKernelsAndCokernels {X Y : FiniteModuleCategory.{u, v} R} (f : X ⟶ Y) :
    PreservesLimit (parallelPair f 0) (inclusion R) ∧
      PreservesColimit (parallelPair f 0) (inclusion R) :=
  ⟨(finiteRightModuleProperty R).preservesKernels_ι f,
    (finiteRightModuleProperty R).preservesCokernels_ι f⟩

/-- A sequence of finite right modules is short exact exactly when its ambient sequence is. -/
theorem shortExact_iff_map (S : ShortComplex (FiniteModuleCategory.{u, v} R)) :
    S.ShortExact ↔ (S.map (inclusion R)).ShortExact := by
  constructor
  · intro hS
    let := (inheritsKernelsAndCokernels R S.g).1
    let := (inheritsKernelsAndCokernels R S.f).2
    let hk := KernelFork.mapIsLimit _ hS.fIsKernel (inclusion R)
    let hc := CokernelCofork.mapIsColimit _ hS.gIsCokernel (inclusion R)
    exact ShortComplex.ShortExact.mk' ((S.map (inclusion R)).exact_of_f_is_kernel hk)
      (Fork.IsLimit.mono hk) (Cofork.IsColimit.epi hc)
  · intro hS
    let hk := isLimitOfReflects (inclusion R)
      ((KernelFork.isLimitMapConeEquiv (KernelFork.ofι S.f S.zero) (inclusion R)).symm
        hS.fIsKernel)
    let hc := isColimitOfReflects (inclusion R)
      ((CokernelCofork.isColimitMapCoconeEquiv (CokernelCofork.ofπ S.g S.zero)
        (inclusion R)).symm hS.gIsCokernel)
    exact ShortComplex.ShortExact.mk' (S.exact_of_f_is_kernel hk)
      (Fork.IsLimit.mono hk) (Cofork.IsColimit.epi hc)

/-- The usual exact structure on finitely generated right modules over a right Noetherian ring. -/
noncomputable def exactStructure : ExactStructure (FiniteModuleCategory.{u, v} R) :=
  ExactStructure.abelianExactStructure _

theorem isConflation_iff (S : ShortComplex (FiniteModuleCategory.{u, v} R)) :
    (exactStructure R).IsConflation S ↔ (S.map (inclusion R)).ShortExact :=
  shortExact_iff_map R S

theorem abelianWithInheritedExactStructure :
    Specs.C02Modules.AbelianWithInheritedExactStructure.{u, v} := by
  intro R _ _
  exact ⟨abelian R, exactStructure R, fun S => ⟨Iff.rfl, isConflation_iff R S⟩⟩

end FiniteModuleCategory
end KTheoryFoundations
