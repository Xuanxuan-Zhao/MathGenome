import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AmbientProjectiveTwistResolution
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.IntersectionDiagonalTor
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.QCoh
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSheafHomCochains
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ProjectiveSheafExt
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteLocallyFreeDualTensor
import Mathlib.Algebra.Homology.HomologySequence
import Batteries.Tactic.OpenPrivate

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open SchemeFoundations.LineBundleSpecs
open SchemeFoundations.FiniteLocallyFreeDualTensorSpecs
open SchemeFoundations.DerivedSheafHom.Cochains
open Specs.SchemeFoundations.DerivedSheafHomCochains (onOpen)
open private tensorHomAdj from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteLocallyFreeDualTensor

universe u
namespace GeoVolumeTwo.ProjectiveSheafExt
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{u}}

instance rightAdj (F : X.Modules) : (internalHomFunctor F).IsRightAdjoint :=
  (tensorHomAdj F).isRightAdjoint

instance homAdditive (F : X.Modules) : (internalHomFunctor F).Additive :=
  Functor.additive_of_preserves_binary_products _

theorem additive : Specs.GeoVolumeTwo.ProjectiveSheafExt.additive.{u} := fun F => homAdditive F

def zeroIso (F V : X.Modules) : sheafExt F V 0 ≅ internalHom F V :=
  (internalHomFunctor F).rightDerivedZeroIsoSelf.app V

private lemma epiSections {A B : X.Modules} (f : A ⟶ B)
    (h : ∀ U, Function.Surjective (f.app U)) : Epi f where
  left_cancellation g k he := by
    apply Scheme.Modules.hom_ext
    intro U
    have := ConcreteCategory.epi_of_surjective (f.app U) (h U)
    exact (cancel_epi (f.app U)).mp (congrArg (fun a => Scheme.Modules.Hom.app a U) he)

private lemma sectionsExact (S : ShortComplex X.Modules)
    (hi : ∀ U, Function.Injective (S.f.app U))
    (hm : ∀ U x, S.g.app U x = 0 → ∃ y, S.f.app U y = x)
    : S.Exact ∧ Mono S.f := by
  refine ⟨S.exact_iff_epi_kernel_lift.mpr ?_, ?_⟩
  · apply epiSections
    intro U x
    obtain ⟨y, hy⟩ := hm U ((kernel.ι S.g).app U x) (by
      change ((kernel.ι S.g ≫ S.g).app U) x = 0
      rw [kernel.condition]
      rfl)
    refine ⟨y, ?_⟩
    have : Mono ((kernel.ι S.g).app U) :=
      (NatTrans.mono_iff_mono_app ((Scheme.Modules.toPresheaf X).map (kernel.ι S.g))).mp
        ((Scheme.Modules.toPresheaf X).map_mono _) (op U)
    apply (AddCommGrpCat.mono_iff_injective ((kernel.ι S.g).app U)).mp this
    change ((kernel.lift S.g S.f S.zero ≫ kernel.ι S.g).app U) y = _
    rw [kernel.lift_ι]
    exact hy
  · constructor
    intro Z f g h
    apply Scheme.Modules.hom_ext
    intro U
    have := ConcreteCategory.mono_of_injective (S.f.app U) (hi U)
    exact (cancel_mono (S.f.app U)).mp (congrArg (fun a => Scheme.Modules.Hom.app a U) h)

def dualSequence (S : ShortComplex X.Modules) (I : X.Modules) : ShortComplex X.Modules :=
  ShortComplex.mk (homMap S.g (𝟙 I)) (homMap S.f (𝟙 I))
    (by rw [homMap_comp, S.zero, homMap_zero_left])

/-- On each open, a section that kills the relations factors uniquely through the quotient. -/
lemma dualLeftExact {S : ShortComplex X.Modules} (h : S.Exact) [Epi S.g]
    (I : X.Modules) : (dualSequence S I).Exact ∧ Mono (dualSequence S I).f := by
  have act (U : X.Opens) {A B : X.Modules} (a : A ⟶ B) (v : Γ(internalHom B I, U)) :
      homSectionOnOpen A I U ((homMap a (𝟙 I)).app U v) =
        (onOpen U).map a ≫ homSectionOnOpen B I U v := by
    rw [homSectionOnOpen_map, CategoryTheory.Functor.map_id, Category.comp_id]
  apply sectionsExact
  · intro U x y he
    apply (homSectionOnOpen S.X₃ I U).injective
    apply (cancel_epi ((onOpen U).map S.g)).mp
    rw [← act, ← act, show (homMap S.g (𝟙 I)).app U x = _ from he]
    rfl
  · intro U x hx
    have ex := h.map (onOpen U)
    have : Epi (S.map (onOpen U)).g := inferInstanceAs (Epi ((onOpen U).map S.g))
    have hz : (S.map (onOpen U)).f ≫ homSectionOnOpen S.X₂ I U x = 0 := by
      change (onOpen U).map S.f ≫ _ = _
      rw [← act, show (homMap S.f (𝟙 I)).app U x = 0 from hx, map_zero]
    refine ⟨(homSectionOnOpen S.X₃ I U).symm (ex.desc _ hz), ?_⟩
    apply (homSectionOnOpen S.X₂ I U).injective
    dsimp only [dualSequence]
    rw [act, AddEquiv.apply_symm_apply]
    exact ex.g_desc _ hz

/-- Injectivity survives restriction, so the last map is surjective on every open. -/
lemma dualSequence_exact {S : ShortComplex X.Modules} (h : S.ShortExact)
    (I : X.Modules) [Injective I] : (dualSequence S I).ShortExact := by
  have act (U : X.Opens) {A B : X.Modules} (a : A ⟶ B) (v : Γ(internalHom B I, U)) :
      homSectionOnOpen A I U ((homMap a (𝟙 I)).app U v) =
        (onOpen U).map a ≫ homSectionOnOpen B I U v := by
    rw [homSectionOnOpen_map, CategoryTheory.Functor.map_id, Category.comp_id]
  have := h.mono_f
  have := h.epi_g
  obtain ⟨a,b⟩ := dualLeftExact h.exact I
  refine ShortComplex.ShortExact.mk' a b (epiSections _ ?_)
  · intro U x
    have := restrictionPreservesInjectives X U I inferInstance
    refine ⟨(homSectionOnOpen S.X₂ I U).symm
      (Injective.factorThru (homSectionOnOpen S.X₁ I U x) ((onOpen U).map S.f)), ?_⟩
    apply (homSectionOnOpen S.X₁ I U).injective
    dsimp only [dualSequence]
    rw [act, AddEquiv.apply_symm_apply, Injective.comp_factorThru]

variable {V : X.Modules} (J : InjectiveResolution V)

abbrev dualComplex (F : X.Modules) :=
  ((internalHomFunctor F).mapHomologicalComplex (.up ℕ)).obj J.cocomplex

def pre {A B : X.Modules} (f : A ⟶ B) : dualComplex J B ⟶ dualComplex J A where
  f _ := homMap f (𝟙 _)
  comm' i j _ := by
    change homMap f (𝟙 _) ≫ homMap (𝟙 A) _ = homMap (𝟙 B) _ ≫ homMap f (𝟙 _)
    simp only [homMap_comp, Category.id_comp, Category.comp_id]

def dualComplexSeq (S : ShortComplex X.Modules) : ShortComplex (CochainComplex X.Modules ℕ) :=
  ShortComplex.mk (pre J S.g) (pre J S.f) (by
    ext i : 2
    dsimp only [HomologicalComplex.comp_f, pre, HomologicalComplex.zero_f_apply]
    rw [homMap_comp, S.zero, homMap_zero_left])

lemma dualComplexSeq_exact {S : ShortComplex X.Modules} (h : S.ShortExact) :
    (dualComplexSeq J S).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun i =>
    dualSequence_exact h (J.cocomplex.X i)

lemma acyclic (F : X.Modules) (h : IsFiniteLocallyFree F) (n : ℕ) :
    IsZero ((dualComplex J F).homology (n+1)) := by
  obtain ⟨_, hl, hc⟩ := SchemeFoundations.FiniteLocallyFreeDualTensor.internalHom_exact F h
  have e := (exactAt_iff_of_quasiIsoAt J.ι (n+1)).mp
    (CochainComplex.exactAt_succ_single_obj V n)
  rw [← HomologicalComplex.exactAt_iff_isZero_homology, HomologicalComplex.exactAt_iff]
  rw [HomologicalComplex.exactAt_iff] at e
  exact e.map (internalHomFunctor F)

private def connectingIso {C : Type*} [Category* C] [Abelian C]
    {T : ShortComplex (CochainComplex C ℕ)} (h : T.ShortExact) (n : ℕ)
    (a : IsZero (T.X₂.homology n)) (b : IsZero (T.X₂.homology (n+1))) :
    T.X₃.homology n ≅ T.X₁.homology (n+1) := by
  have := h.isIso_δ n (n+1) rfl a b
  exact asIso (h.δ n (n+1) rfl)

private def connectingCokernel {C : Type*} [Category* C] [Abelian C]
    {T : ShortComplex (CochainComplex C ℕ)} (h : T.ShortExact)
    (a : IsZero (T.X₂.homology 1)) :
    cokernel (HomologicalComplex.homologyMap T.g 0) ≅ T.X₁.homology 1 := by
  have := h.epi_δ 0 1 rfl a
  exact IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel _)
    (h.homology_exact₃ 0 1 rfl).gIsCokernel

def compute (F : X.Modules) (q : ℕ) : sheafExt F V q ≅ (dualComplex J F).homology q :=
  J.isoRightDerivedObj (internalHomFunctor F) q

/-- Dimension shifting in the first argument, computed with a common injective resolution. -/
def shiftIso {S : ShortComplex X.Modules} (h : S.ShortExact)
    (hf : IsFiniteLocallyFree S.X₂) (V : X.Modules) (n : ℕ) :
    sheafExt S.X₁ V (n+1) ≅ sheafExt S.X₃ V (n+2) := by
  let I := injectiveResolution V
  have ex := dualComplexSeq_exact I h
  exact compute I S.X₁ (n+1) ≪≫
    connectingIso ex (n+1) (acyclic I _ hf n) (acyclic I _ hf (n+1)) ≪≫
    (compute I S.X₃ (n+2)).symm

def homologyZero (F : X.Modules) : internalHom F V ≅ (dualComplex J F).homology 0 :=
  asIso (J.toRightDerivedZero' (internalHomFunctor F)) ≪≫ CochainComplex.isoHomologyπ₀ _

lemma homologyZero_natural {A B : X.Modules} (f : A ⟶ B) :
    homMap f (𝟙 V) ≫ (homologyZero J A).hom =
      (homologyZero J B).hom ≫ HomologicalComplex.homologyMap (pre J f) 0 := by
  have eq : homMap f (𝟙 V) ≫ J.toRightDerivedZero' (internalHomFunctor A) =
      J.toRightDerivedZero' (internalHomFunctor B) ≫ HomologicalComplex.cyclesMap (pre J f) 0 := by
    apply (cancel_mono ((dualComplex J A).iCycles 0)).mp
    rw [Category.assoc, Category.assoc, HomologicalComplex.cyclesMap_i,
      InjectiveResolution.toRightDerivedZero'_comp_iCycles,
      InjectiveResolution.toRightDerivedZero'_comp_iCycles_assoc]
    change homMap f (𝟙 V) ≫ homMap (𝟙 A) _ = homMap (𝟙 B) _ ≫ homMap f (𝟙 _)
    simp only [homMap_comp, Category.id_comp, Category.comp_id]
  change _ ≫ J.toRightDerivedZero' _ ≫ (dualComplex J A).homologyπ 0 =
    (J.toRightDerivedZero' _ ≫ (dualComplex J B).homologyπ 0) ≫ _
  rw [← Category.assoc, eq, Category.assoc, Category.assoc, HomologicalComplex.homologyπ_naturality]

/-- The first derived sheaf is the cokernel of restriction to the kernel of a bundle presentation. -/
def firstIso {S : ShortComplex X.Modules} (h : S.ShortExact)
    (hf : IsFiniteLocallyFree S.X₂) (V : X.Modules) :
    cokernel (homMap S.f (𝟙 V)) ≅ sheafExt S.X₃ V 1 := by
  let I := injectiveResolution V
  have ex := dualComplexSeq_exact I h
  exact cokernel.mapIso _ (HomologicalComplex.homologyMap (pre I S.f) 0)
    (homologyZero I S.X₂) (homologyZero I S.X₁) (homologyZero_natural I S.f) ≪≫
    connectingCokernel ex (acyclic I _ hf 0) ≪≫ (compute I S.X₃ 1).symm

end GeoVolumeTwo.ProjectiveSheafExt

namespace GeoVolumeTwo.ProjectiveSheafExt
open CategoryTheory.Abelian
section Modules
variable {R : Type u} [CommRing R] {S : ShortComplex (ModuleCat.{u} R)}
  (h : S.ShortExact) [Projective S.X₂] (Y : ModuleCat.{u} R)

include h in
lemma boundarySurjective (n : ℕ) :
    Function.Surjective (h.extClass.precompOfLinear R Y (Nat.add_comm 1 n)) := by
  intro x
  exact Ext.contravariant_sequence_exact₃ h Y x (Ext.eq_zero_of_projective _) (Nat.add_comm 1 n)

def moduleShift (n : ℕ) :
    Ext S.X₁ Y (n+1) ≃ₗ[R] Ext S.X₃ Y (n+2) := by
  refine LinearEquiv.ofBijective (h.extClass.precompOfLinear R Y (Nat.add_comm 1 (n+1)))
    ⟨?_, boundarySurjective h Y (n+1)⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₁ h Y x (Nat.add_comm 1 (n+1)) hx
  rw [Ext.eq_zero_of_projective y, Ext.comp_zero]

open CategoryTheory.Limits

abbrev modulePre {A B : ModuleCat.{u} R} (f : A ⟶ B) :
    ModuleCat.of R (B ⟶ Y) ⟶ ModuleCat.of R (A ⟶ Y) :=
  ModuleCat.ofHom (Linear.leftComp R Y f)

def moduleFirst :
    cokernel (modulePre Y S.f) ≅ ModuleCat.of R (Ext S.X₃ Y 1) := by
  let d := ModuleCat.ofHom ((h.extClass.precompOfLinear R Y (Nat.add_comm 1 0)).comp
    (Ext.linearEquiv₀ (R := R)).symm.toLinearMap)
  have hd (x : S.X₁ ⟶ Y) : d x = h.extClass.comp (Ext.mk₀ x) (Nat.add_comm 1 0) := rfl
  have z : modulePre Y S.f ≫ d = 0 := by
    ext x
    change d (S.f ≫ x) = 0
    rw [hd, ← Ext.mk₀_comp_mk₀, h.extClass_comp_assoc]
  let T := ShortComplex.mk _ _ z
  have e : T.Exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₁ h Y (Ext.mk₀ x) (Nat.add_comm 1 0) hx
    refine ⟨Ext.linearEquiv₀ (R := R) y, ?_⟩
    change S.f ≫ _ = x
    apply (Ext.linearEquiv₀ (R := R)).symm.injective
    rw [Ext.linearEquiv₀_symm_apply, ← Ext.mk₀_comp_mk₀, Ext.mk₀_linearEquiv₀_apply]
    exact hy
  have : Epi T.g := (ModuleCat.epi_iff_surjective _).mpr
    ((boundarySurjective h Y 0).comp (Ext.linearEquiv₀ (R := R)).symm.surjective)
  exact IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel _) e.gIsCokernel

end Modules
end GeoVolumeTwo.ProjectiveSheafExt

open private SchemeFoundations.LineBundles.stalkMap from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open AdvancedHomologicalAlgebra.SheafTheory (stalkFunctor stalkRing stalkForgetIso)
open AdvancedHomologicalAlgebra.SheafInjectivesAndRestriction
  (stalkPreservesFiniteLimits stalkPreservesFiniteColimits)

namespace GeoVolumeTwo.ProjectiveSheafExt
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{u}} (x : X)

abbrev abStalk := Scheme.Modules.toPresheaf X ⋙ TopCat.Presheaf.stalkFunctor Ab.{u} x

/-- Module stalk with its usual action by the structure stalk. -/
def atPoint : X.Modules ⥤ ModuleCat.{u} (StalkRing x) where
  obj F := ModuleCat.of (StalkRing x) (ModuleStalk F x)
  map f := ModuleCat.ofHom (SchemeFoundations.LineBundles.stalkMap f x)
  map_id F := by
    ext t
    exact ConcreteCategory.congr_hom ((abStalk x).map_id F) t
  map_comp f g := by
    ext t
    exact ConcreteCategory.congr_hom ((abStalk x).map_comp f g) t

instance atPointLimits : PreservesFiniteLimits (atPoint x) := by
  let F := stalkFunctor X.ringCatSheaf x
  let E := forget₂ (ModuleCat.{u} (stalkRing X.ringCatSheaf x)) Ab.{u}
  have : PreservesFiniteLimits F := stalkPreservesFiniteLimits _ _
  have h : PreservesFiniteLimits (F ⋙ E) := comp_preservesFiniteLimits F E
  let G := forget₂ (ModuleCat.{u} (StalkRing x)) Ab.{u}
  let e : F ⋙ E ≅ atPoint x ⋙ G := stalkForgetIso X.ringCatSheaf x
  have : PreservesFiniteLimits (atPoint x ⋙ G) :=
    @preservesFiniteLimits_of_natIso _ _ _ _ _ _ e h
  exact preservesFiniteLimits_of_reflects_of_preserves (atPoint x) G

instance atPointColimits : PreservesFiniteColimits (atPoint x) := by
  let F := stalkFunctor X.ringCatSheaf x
  let E := forget₂ (ModuleCat.{u} (stalkRing X.ringCatSheaf x)) Ab.{u}
  have : PreservesFiniteColimits F := stalkPreservesFiniteColimits _ _
  have h : PreservesFiniteColimits (F ⋙ E) := comp_preservesFiniteColimits F E
  let G := forget₂ (ModuleCat.{u} (StalkRing x)) Ab.{u}
  let e : F ⋙ E ≅ atPoint x ⋙ G := stalkForgetIso X.ringCatSheaf x
  have : PreservesFiniteColimits (atPoint x ⋙ G) :=
    @preservesFiniteColimits_of_natIso _ _ _ _ _ _ e h
  exact preservesFiniteColimits_of_reflects_of_preserves (atPoint x) G


end GeoVolumeTwo.ProjectiveSheafExt
namespace GeoVolumeTwo.ProjectiveSheafExt
open private coherent_of_iso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules
open SchemeFoundations.CoherentModules (coherent_kernel_cokernel)
open CategoryTheory.Abelian
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{u}} [IsLocallyNoetherian X] (V : X.Modules)

def PresentableByBundles (X : Scheme.{u}) : Prop :=
  ∀ F : X.Modules, IsCoherent F → ∃ (P : X.Modules) (p : P ⟶ F), Epi p ∧
    IsCoherent P ∧ IsFiniteLocallyFree P ∧ ∀ x : X, Projective ((atPoint x).obj P)

abbrev dualAt (x : X) (F : X.Modules) :=
  ModuleCat.of (StalkRing x) ((atPoint x).obj F ⟶ ModuleCat.of (StalkRing x) (StalkRing x))

structure HomComparison (x : X) where
  iso (F : X.Modules) (h : IsCoherent F) :
    (atPoint x).obj (internalHom F V) ≅ dualAt x F
  natural {A B : X.Modules} (f : A ⟶ B) (ha : IsCoherent A) (hb : IsCoherent B) :
    (atPoint x).map (homMap f (𝟙 V)) ≫ (iso A ha).hom =
      (iso B hb).hom ≫ modulePre (ModuleCat.of (StalkRing x) (StalkRing x)) ((atPoint x).map f)

abbrev target (x : X) (F : X.Modules) (q : ℕ) :=
  Ext ((atPoint x).obj F) (ModuleCat.of (StalkRing x) (StalkRing x)) q

/-- Use the degree-zero comparison on both terms of the cokernel in degree one.
For higher degrees both connecting maps are isomorphisms. -/
theorem reduce (hp : PresentableByBundles X)
    (hc : ∀ F : X.Modules, IsCoherent F → IsCoherent (internalHom F V))
    (e : ∀ x : X, HomComparison V x) (q : ℕ) (F : X.Modules) (hf : IsCoherent F) :
    IsCoherent (sheafExt F V q) ∧ ∀ x : X,
      Nonempty (ModuleStalk (sheafExt F V q) x ≃ₗ[StalkRing x] target x F q) := by
  induction q generalizing F with
  | zero =>
    refine ⟨coherent_of_iso (zeroIso F V).symm (hc F hf), fun x => ?_⟩
    exact ⟨(((atPoint x).mapIso (zeroIso F V) ≪≫ (e x).iso F hf).toLinearEquiv).trans
      Ext.linearEquiv₀.symm⟩
  | succ n ih =>
    obtain ⟨P,p,he,hP,hfree,hproj⟩ := hp F hf
    have hk := (coherent_kernel_cokernel p hP hf).1
    let S := ShortComplex.mk (kernel.ι p) p (kernel.condition p)
    have hs : S.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact p)
      (inferInstanceAs (Mono (kernel.ι p))) he
    cases n with
    | zero =>
      let a := firstIso hs hfree V
      refine ⟨coherent_of_iso a (coherent_kernel_cokernel _ (hc P hP) (hc _ hk)).2, fun x => ?_⟩
      let T := atPoint x
      let Y := ModuleCat.of (StalkRing x) (StalkRing x)
      have : Projective (S.map T).X₂ := hproj x
      exact ⟨(T.mapIso a.symm ≪≫ PreservesCokernel.iso T _ ≪≫
        cokernel.mapIso _ (modulePre Y (T.map S.f)) ((e x).iso P hP) ((e x).iso _ hk)
          ((e x).natural S.f hk hP) ≪≫ moduleFirst (hs.map T) Y).toLinearEquiv⟩
    | succ n =>
      let a := shiftIso hs hfree V n
      obtain ⟨hcoh,hi⟩ := ih _ hk
      refine ⟨coherent_of_iso a hcoh, fun x => ?_⟩
      have : Projective (S.map (atPoint x)).X₂ := hproj x
      obtain ⟨b⟩ := hi x
      exact ⟨(((atPoint x).mapIso a.symm).toLinearEquiv.trans b).trans
        (moduleShift (hs.map (atPoint x)) _ n)⟩

end GeoVolumeTwo.ProjectiveSheafExt
namespace GeoVolumeTwo.ProjectiveSheafExt
open TopologicalSpace
open Specs.SchemeFoundations.ProjectiveTwistSheaves
open Specs.SchemeFoundations.ProjectiveTwistCohomology
open Specs.SchemeFoundations.FiniteTwistPresentations
open SchemeFoundations.FiniteTwistPresentations
open private coordinateFrame finiteTwistSurjection_onModel modelTwist_isLineBundle from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteTwistPresentations
open private twistSum_coherent from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AmbientProjectiveTwistResolution
open private frameStalkEquiv from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{u}}

instance atPointAdd (x : X) : (atPoint x).Additive :=
  Functor.additive_of_preserves_binary_products _

def lineIso {L : X.Modules} (h : IsLineBundle L) (x : X) :
    ModuleCat.of (StalkRing x) (StalkRing x) ≅ (atPoint x).obj L := by
  let U := (h x).choose
  have hx : x ∈ U := (h x).choose_spec.1
  let e := (h x).choose_spec.2.some
  let t := (SchemeFoundations.LineBundles.sectionEquiv L U).symm e.inv
  have ht : IsIso (sectionMap t) := by
    change IsIso ((SchemeFoundations.LineBundles.sectionEquiv L U) t)
    unfold t
    rw [Equiv.apply_symm_apply]
    infer_instance
  exact (frameStalkEquiv t ht x hx).toModuleIso

variable {A : CommRingCat.{u}} {n m : ℕ} (M : ProjectiveComparison A n)

lemma twistFree (a : Fin m → ℤ) : IsFiniteLocallyFree (TwistSum M.p a) := by
  intro x
  have hx : x ∈ ⨆ i, chart M.G {i} := by rw [M.C.cover]; trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
  let U := chart M.G {i}
  let L := fun j => modelTwist M.p (a j)
  let F := onOpen U
  let B := fun _ : ULift.{u} (Fin m) => unit U.toScheme
  have w (j : Fin m) : unit U.toScheme ≅ F.obj (L j) := by
    have := M.T.isFrame i (a j)
    exact asIso (sectionMap (coordinateFrame M i (a j)))
  refine ⟨U, hi, m, ⟨F.mapBiproduct L ≪≫
    biproduct.whiskerEquiv (g := B) Equiv.ulift.symm w ≪≫ ?_⟩⟩
  exact (biproduct.isColimit B).coconePointUniqueUpToIso
    (SheafOfModules.isColimitFreeCofan (ULift.{u} (Fin m)))

lemma twistProjective (a : Fin m → ℤ) (x : P M.p) :
    Projective ((atPoint x).obj (TwistSum M.p a)) := by
  let R := StalkRing x
  let L := fun j => modelTwist M.p (a j)
  let B := fun _ : Fin m => ModuleCat.of R R
  let e := (ModuleCat.biproductIsoPi B).symm ≪≫
    biproduct.mapIso (f := B) (g := (atPoint x).obj ∘ L)
      (fun j => lineIso (modelTwist_isLineBundle M (a j)) x) ≪≫
    ((atPoint x).mapBiproduct L).symm
  exact Projective.of_iso e (inferInstanceAs (Projective (ModuleCat.of R (Fin m → R))))

theorem bundles [IsNoetherianRing A] : PresentableByBundles (P M.p) := by
  intro F hf
  obtain ⟨m,a,q,he,_⟩ := finiteTwistSurjection_onModel M F hf
  exact ⟨_, q, he, twistSum_coherent M a, twistFree M a, twistProjective M a⟩

end GeoVolumeTwo.ProjectiveSheafExt
namespace GeoVolumeTwo.ProjectiveSheafExt
open SchemeFoundations.FiniteTwistPresentations
open SchemeFoundations.LineBundles (commonFrame homRestriction internalHomIso homUnitIso)
open private homPrecompAdd from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSheafHomCochains
open private coherent_of_iso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules
open SchemeFoundations.CoherentModules (coherent_kernel_cokernel)
open Specs.SchemeFoundations.ProjectiveTwistSheaves
open Specs.SchemeFoundations.ProjectiveTwistCohomology
open Specs.SchemeFoundations.FiniteTwistPresentations
open private finiteTwistSurjection_onModel modelTwist_isLineBundle from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteTwistPresentations
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{u}}

def homSum {m : ℕ} (L : Fin m → X.Modules) (V : X.Modules) :
    internalHom (⨁ L) V ≅ ⨁ (fun j => internalHom (L j) V) where
  hom := biproduct.lift (fun j => homMap (biproduct.ι L j) (𝟙 V))
  inv := biproduct.desc (fun j => homMap (biproduct.π L j) (𝟙 V))
  hom_inv_id := by
    rw [biproduct.lift_desc]
    simp only [homMap_comp, Category.id_comp]
    change ∑ j, homPrecompAdd (𝟙 V) (biproduct.π L j ≫ biproduct.ι L j) = _
    rw [← map_sum, biproduct.total]
    exact homMap_id _ _
  inv_hom_id := by
    classical
    apply biproduct.hom_ext
    intro i
    apply biproduct.hom_ext'
    intro j
    simp only [Category.assoc, biproduct.lift_π, biproduct.ι_desc_assoc,
      Category.id_comp, homMap_comp, biproduct.ι_π]
    split
    · subst_vars
      simp
    · rename_i h
      simp [Ne.symm h]

lemma homLine {L V : X.Modules} (hl : IsLineBundle L) (hv : IsLineBundle V) :
    IsLineBundle (internalHom L V) := by
  intro x
  obtain ⟨U,hx,⟨a⟩,⟨b⟩⟩ := commonFrame hl hv x
  obtain ⟨e⟩ := homRestriction U.ι L V
  exact ⟨U,hx,⟨e ≪≫ internalHomIso a b ≪≫ homUnitIso _⟩⟩

variable {A : CommRingCat.{u}} [IsNoetherianRing A] {n m : ℕ} (M : ProjectiveComparison A n)
  {V : (P M.p).Modules}

lemma twistHomCoherent (hv : IsLineBundle V) (a : Fin m → ℤ) :
    IsCoherent (internalHom (TwistSum M.p a) V) := by
  have := locallyNoetherian M
  apply coherent_of_iso (homSum _ V).symm
  exact biproduct_coherent _ fun j =>
    lineBundle_coherent _ (homLine (modelTwist_isLineBundle M (a j)) hv)

lemma homCoherent (hv : IsLineBundle V) (F : (P M.p).Modules) (hf : IsCoherent F) :
    IsCoherent (internalHom F V) := by
  have := locallyNoetherian M
  obtain ⟨m,a,q,hq,hk,_⟩ := finiteTwistSurjection_onModel M F hf
  obtain ⟨l,b,p,hp,_⟩ := finiteTwistSurjection_onModel M _ hk
  let S := ShortComplex.mk (p ≫ kernel.ι q) q (by simp)
  have e : S.Exact := by
    rw [ShortComplex.exact_iff_epi_kernel_lift]
    change Epi (kernel.lift q (p ≫ kernel.ι q) _)
    rw [show kernel.lift q (p ≫ kernel.ι q) (by simp) = p by apply (cancel_mono (kernel.ι q)).mp; rw [kernel.lift_ι]]
    infer_instance
  have : Epi S.g := hq
  obtain ⟨h,hm⟩ := dualLeftExact e V
  let iso := (kernelIsKernel (dualSequence S V).g).conePointUniqueUpToIso h.fIsKernel
  exact coherent_of_iso iso (coherent_kernel_cokernel _ (twistHomCoherent M hv a)
    (twistHomCoherent M hv b)).1

end GeoVolumeTwo.ProjectiveSheafExt

namespace GeoVolumeTwo.ProjectiveSheafExt
open private tensorPairGermLift tensorPairGerm tensorPairGerm_apply tensorToSheafStalk
  tensorSheafificationMap existsTensorPairGerm from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.IntersectionDiagonalTor
open private isEvaluation_eval frameStalkEquiv isIso_sectionMap_iff from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open SchemeFoundations.LineBundles (eval homSections)
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{u}} (x : X) (F V : X.Modules)

/-- Evaluate two germs by passing through the stalk of the tensor product. -/
def pair : ModuleStalk (internalHom F V) x →ₗ[StalkRing x]
    ModuleStalk F x →ₗ[StalkRing x] ModuleStalk V x :=
  TensorProduct.curry (((atPoint x).map (eval F V)).hom.comp
    ((tensorToSheafStalk _ _ x).comp (tensorPairGermLift _ _ x)))

lemma germMap {A B : X.Modules} (f : A ⟶ B) {U : X.Opens} (hx : x ∈ U) (s : Γ(A,U)) :
    (atPoint x).map f (A.presheaf.germ U x hx s) = B.presheaf.germ U x hx (f.app U s) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx f.mapPresheaf s

lemma pair_apply {U : X.Opens} (hx : x ∈ U) (v : HomOn F V U) (s : Γ(F,U)) :
    pair x F V ((internalHom F V).presheaf.germ U x hx ((homToSheaf F V).app (op U) v))
      (F.presheaf.germ U x hx s) =
    V.presheaf.germ U x hx (AdditiveHomOn.apply v.val (Over.mk (𝟙 U)) s) := by
  let H := internalHom F V
  let a : Γ(H,U) := (homToSheaf F V).app (op U) v
  change (atPoint x).map (eval F V) (tensorToSheafStalk H F x
    (tensorPairGerm H F x (H.presheaf.germ U x hx a) (F.presheaf.germ U x hx s))) = _
  rw [tensorPairGerm_apply]
  have e := TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx
    (tensorSheafificationMap H F) (a ⊗ₜ[Γ(X,U)] s)
  erw [e]
  change (atPoint x).map (eval F V)
    ((tensor H F).presheaf.germ U x hx (tensorSection H F U a s)) = _
  rw [germMap, isEvaluation_eval F V U v s]

lemma pair_nat {A B : X.Modules} (f : A ⟶ B)
    (v : ModuleStalk (internalHom B V) x) (s : ModuleStalk A x) :
    pair x A V ((atPoint x).map (homMap f (𝟙 V)) v) s =
      pair x B V v ((atPoint x).map f s) := by
  obtain ⟨U, hx, a, b, rfl, rfl⟩ := existsTensorPairGerm (internalHom B V) A x v s
  have : IsIso (homToSheaf B V) := homSections X B V
  let e := (PresheafOfModules.evaluation X.ringCatSheaf.obj (op U)).mapIso (asIso (homToSheaf B V))
  obtain ⟨w,rfl⟩ : ∃ w : HomOn B V U, (homToSheaf B V).app (op U) w = a := e.toLinearEquiv.surjective a
  rw [germMap, germMap, homMap_app, pair_apply, pair_apply]
  rfl
open private homOnFromSection from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
lemma localHom {U : X.Opens} (s : Γ(F,U)) (hs : IsIso (sectionMap s)) (t : Γ(V,U)) :
    ∃ a : HomOn F V U, AdditiveHomOn.apply a.val (Over.mk (𝟙 U)) s = t := by
  let f := homOnFromSection F U s
  let g := homOnFromSection V U t
  have : IsIso f.val := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro W
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    exact (isIso_sectionMap_iff s).mp hs W.unop.left (leOfHom W.unop.hom)
  have lin (D : Over U) (r : Γ(X,D.left)) (m : Γ(F,D.left)) :
      AdditiveHomOn.apply (inv f.val) D (r • m) =
      r • AdditiveHomOn.apply (inv f.val) D m := by
    have h (y : Γ(F,D.left)) : AdditiveHomOn.apply f.val D
        (AdditiveHomOn.apply (inv f.val) D y) = y :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id f.val) (op D)) y
    apply (ConcreteCategory.isIso_iff_bijective (f.val.app (op D))).mp inferInstance |>.injective
    change AdditiveHomOn.apply f.val D _ = AdditiveHomOn.apply f.val D _
    rw [h, f.map_smul, h]
  refine ⟨⟨inv f.val ≫ g.val, fun D r m => ?_⟩, ?_⟩
  · change AdditiveHomOn.apply g.val D (AdditiveHomOn.apply (inv f.val) D (r • m)) = _
    rw [lin, g.map_smul]
    rfl
  · let D := Over.mk (𝟙 U)
    have he (A : X.Modules) (u : Γ(A,U)) :
        AdditiveHomOn.apply (homOnFromSection A U u).val D (1 : Γ(X,U)) = u := by
      change (1 : Γ(X,U)) • A.presheaf.map (𝟙 (op U)) u = u
      rw [CategoryTheory.Functor.map_id, one_smul]
      rfl
    have h : AdditiveHomOn.apply (inv f.val) D s = (1 : Γ(X,U)) := by
      rw [← show AdditiveHomOn.apply f.val D (1 : Γ(X,U)) = s from he F s]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.hom_inv_id f.val) (op D)) _
    change AdditiveHomOn.apply g.val D (AdditiveHomOn.apply (inv f.val) D s) = _
    rw [h]
    exact he V t

private lemma rankOne {R A B : Type u} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] (a : R ≃ₗ[R] A) (b : R ≃ₗ[R] B) (f : A →ₗ[R] B)
    (v : A) (hv : f v = b 1) : Function.Bijective f := by
  have sur : Function.Surjective f := by
    intro y
    refine ⟨b.symm y • v, ?_⟩
    rw [map_smul, hv, ← map_smul, smul_eq_mul, mul_one, LinearEquiv.apply_symm_apply]
  exact ⟨by
    let d := (b.symm.toLinearMap.comp f).comp a.toLinearMap
    have hd : Function.Surjective d := b.symm.surjective.comp (sur.comp a.surjective)
    obtain ⟨r,hr⟩ := hd 1
    have h (s : R) : d s * r = s :=
      calc
        _ = d (r • s) := (d.map_smul r s).trans (mul_comm _ _) |>.symm
        _ = s := by rw [smul_eq_mul, mul_comm, ← smul_eq_mul, map_smul, hr, smul_eq_mul, mul_one]
    intro x y he
    obtain ⟨x,rfl⟩ := a.surjective x
    obtain ⟨y,rfl⟩ := a.surjective y
    have he' : d x = d y := congrArg b.symm he
    exact congrArg a ((h x).symm.trans (by rw [he', h])), sur⟩

lemma frame {L : X.Modules} {U : X.Opens}
    (a : L.restrict U.ι ≅ unit U.toScheme) :
    ∃ t : Γ(L,U), IsIso (sectionMap t) := by
  let e := SchemeFoundations.LineBundles.sectionEquiv L U
  refine ⟨e.symm a.inv, ?_⟩
  change IsIso (e (e.symm a.inv))
  rw [Equiv.apply_symm_apply]
  infer_instance

lemma pair_line (hf : IsLineBundle F) (hv : IsLineBundle V) :
    Function.Bijective (pair x F V) := by
  obtain ⟨U,hx,⟨a⟩,⟨b⟩⟩ := SchemeFoundations.LineBundles.commonFrame hf hv x
  obtain ⟨s,hs⟩ := frame a
  obtain ⟨t,ht⟩ := frame b
  obtain ⟨w,hw⟩ := localHom F V s hs t
  let z := (internalHom F V).presheaf.germ U x hx ((homToSheaf F V).app (op U) w)
  let i := frameStalkEquiv s hs x hx
  let j := frameStalkEquiv t ht x hx
  let e : (ModuleStalk F x →ₗ[StalkRing x] ModuleStalk V x) ≃ₗ[StalkRing x] ModuleStalk V x :=
    (i.symm.arrowCongr (LinearEquiv.refl _ _)).trans (LinearMap.ringLmapEquivSelf _ _ _)
  have eq : (e.toLinearMap.comp (pair x F V)) z = j 1 := by
    change pair x F V z ((1 : StalkRing x) • F.presheaf.germ U x hx s) =
      (1 : StalkRing x) • V.presheaf.germ U x hx t
    unfold z
    rw [one_smul, one_smul, pair_apply, hw]
  have bij := rankOne (lineIso (homLine hf hv) x).toLinearEquiv j _ z eq
  exact ⟨fun _ _ h => bij.1 (congrArg e h), fun y => by
    obtain ⟨v,h⟩ := bij.2 (e y)
    exact ⟨v,e.injective h⟩⟩

def compare : (atPoint x).obj (internalHom F V) ⟶
    ModuleCat.of (StalkRing x) ((atPoint x).obj F ⟶ (atPoint x).obj V) :=
  ModuleCat.ofHom (ModuleCat.homLinearEquiv.symm.toLinearMap.comp (pair x F V))

lemma compare_line (hf : IsLineBundle F) (hv : IsLineBundle V) : IsIso (compare x F V) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr
    ((ModuleCat.homLinearEquiv (M := (atPoint x).obj F) (N := (atPoint x).obj V)
      (S := StalkRing x)).symm.bijective.comp (pair_line x F V hf hv))

lemma compare_nat {A B : X.Modules} (f : A ⟶ B) (v : (atPoint x).obj (internalHom B V)) :
    compare x A V ((atPoint x).map (homMap f (𝟙 V)) v) =
      (atPoint x).map f ≫ (show (atPoint x).obj B ⟶ (atPoint x).obj V from compare x B V v) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  exact pair_nat x V f v

@[reassoc] lemma compare_natural {A B : X.Modules} (f : A ⟶ B) :
    (atPoint x).map (homMap f (𝟙 V)) ≫ compare x A V =
      compare x B V ≫ modulePre ((atPoint x).obj V) ((atPoint x).map f) := by
  ext v : 2
  exact compare_nat x V f v

open private homPrecompAdd from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSheafHomCochains
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

lemma compare_sum {m : ℕ} (L : Fin m → X.Modules) (hl : ∀ i, IsLineBundle (L i))
    (hv : IsLineBundle V) : IsIso (compare x (⨁ L) V) := by
  classical
  let T := atPoint x
  let Y := T.obj V
  let H := fun i => compare x (L i) V
  have hi (i) : IsIso (H i) := compare_line x _ V (hl i) hv
  let d := ∑ i, modulePre Y (T.map (biproduct.ι L i)) ≫ inv (H i) ≫
    T.map (homMap (biproduct.π L i) (𝟙 V))
  refine ⟨d, ?_, ?_⟩
  · unfold d H Y T
    rw [Preadditive.comp_sum]
    simp only [← compare_natural_assoc, IsIso.hom_inv_id_assoc]
    simp only [← CategoryTheory.Functor.map_comp, homMap_comp, Category.id_comp]
    rw [← CategoryTheory.Functor.map_sum]
    change T.map (∑ i, homPrecompAdd (𝟙 V) (biproduct.π L i ≫ biproduct.ι L i)) = _
    rw [← map_sum, biproduct.total]
    exact (congrArg T.map (homMap_id _ _)).trans (T.map_id _)
  · unfold d H Y T
    rw [Preadditive.sum_comp]
    simp only [Category.assoc, compare_natural, IsIso.inv_hom_id_assoc]
    have total : ∑ i, T.map (biproduct.π L i) ≫ T.map (biproduct.ι L i) = 𝟙 _ := by
      simp only [← T.map_comp, ← T.map_sum, biproduct.total, T.map_id]
    let p : (T.obj (⨁ L) ⟶ T.obj (⨁ L)) →+ (ModuleCat.of (StalkRing x) (T.obj (⨁ L) ⟶ Y) ⟶ ModuleCat.of (StalkRing x) (T.obj (⨁ L) ⟶ Y)) :=
      { toFun := modulePre Y
        map_zero' := by ext z : 2; change (0 : T.obj (⨁ L) ⟶ T.obj (⨁ L)) ≫ z = 0; simp
        map_add' := by intro a b; ext z : 2; exact Preadditive.add_comp _ _ _ a b z }
    have eq (i) : modulePre Y (T.map (biproduct.ι L i)) ≫ modulePre Y (T.map (biproduct.π L i)) =
        p (T.map (biproduct.π L i) ≫ T.map (biproduct.ι L i)) := by
      ext z : 2
      exact (Category.assoc (T.map (biproduct.π L i)) (T.map (biproduct.ι L i)) z).symm
    change ∑ i, modulePre Y (T.map (biproduct.ι L i)) ≫ modulePre Y (T.map (biproduct.π L i)) = _
    simp only [eq, ← map_sum, total]
    ext z : 2
    exact Category.id_comp (show T.obj (⨁ L) ⟶ Y from z)

lemma compare_cokernel {S : ShortComplex X.Modules} (h : S.Exact) [Epi S.g]
    (h₁ : IsIso (compare x S.X₁ V)) (h₂ : IsIso (compare x S.X₂ V)) :
    IsIso (compare x S.X₃ V) := by
  let T := atPoint x
  obtain ⟨he,hm⟩ := dualLeftExact h V
  have m : Mono (T.map (homMap S.g (𝟙 V))) := T.map_mono (dualSequence S V).f
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · intro a b hab
    apply (ModuleCat.mono_iff_injective _).mp m
    apply (ConcreteCategory.isIso_iff_bijective _).mp h₂ |>.injective
    rw [compare_nat, compare_nat, hab]
  · intro y
    change T.obj S.X₃ ⟶ T.obj V at y
    have hs : Function.Surjective (compare x S.X₂ V) := (ConcreteCategory.isIso_iff_bijective _).mp h₂ |>.surjective
    obtain ⟨v,hv⟩ := hs (T.map S.g ≫ y)
    have hz : T.map (homMap S.f (𝟙 V)) v = 0 := by
      apply (ConcreteCategory.isIso_iff_bijective _).mp h₁ |>.injective
      rw [compare_nat, hv, ← Category.assoc, ← T.map_comp, S.zero, T.map_zero, zero_comp]
      exact (map_zero (compare x S.X₁ V).hom).symm
    obtain ⟨u,hu⟩ := (ShortComplex.moduleCat_exact_iff _).mp (he.map T) v hz
    refine ⟨u, ?_⟩
    apply (cancel_epi (T.map S.g)).mp
    rw [← compare_nat]
    exact (congrArg (compare x S.X₂ V) hu).trans hv

open Specs.SchemeFoundations.ProjectiveTwistSheaves
open Specs.SchemeFoundations.ProjectiveTwistCohomology
open Specs.SchemeFoundations.AmbientProjectiveTraceDuality
open SchemeFoundations.FiniteTwistPresentations
open private finiteTwistSurjection_onModel modelTwist_isLineBundle from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteTwistPresentations

variable {A : CommRingCat.{u}} [IsNoetherianRing A] {n : ℕ} (M : ProjectiveComparison A n)

lemma compare_presented {B C : X.Modules} (q : B ⟶ F) [Epi q]
    (p : C ⟶ kernel q) [Epi p]
    (hc : IsIso (compare x C V)) (hb : IsIso (compare x B V)) : IsIso (compare x F V) := by
  let S := ShortComplex.mk (p ≫ kernel.ι q) q (by simp)
  have e : S.Exact := by
    rw [ShortComplex.exact_iff_epi_kernel_lift]
    change Epi (kernel.lift q (p ≫ kernel.ι q) _)
    rw [show kernel.lift q (p ≫ kernel.ι q) (by simp) = p by
      apply (cancel_mono (kernel.ι q)).mp
      rw [kernel.lift_ι]]
    infer_instance
  have : Epi S.g := inferInstanceAs (Epi q)
  have h₁ : IsIso (compare x S.X₁ V) := hc
  have h₂ : IsIso (compare x S.X₂ V) := hb
  change IsIso (compare x S.X₃ V)
  exact @compare_cokernel X x V S e this h₁ h₂

omit [IsNoetherianRing A] in
lemma compare_twist (x : P M.p) (V : (P M.p).Modules) (hv : IsLineBundle V)
    {m : ℕ} (a : Fin m → ℤ) :
    IsIso (compare x (Specs.SchemeFoundations.FiniteTwistPresentations.TwistSum M.p a) V) :=
  compare_sum x V (fun i => modelTwist M.p (a i)) (fun i => modelTwist_isLineBundle M (a i)) hv

/-- Apply left exactness to a presentation by two finite sums of twists. -/
lemma compare_coherent (x : P M.p) (F V : (P M.p).Modules)
    (hf : IsCoherent F) (hv : IsLineBundle V) : IsIso (compare x F V) := by
  obtain ⟨m,a,q,hq,hk,_⟩ := finiteTwistSurjection_onModel M F hf
  obtain ⟨l,b,p,hp,_⟩ := finiteTwistSurjection_onModel M _ hk
  exact compare_presented x F V q p (compare_twist M x V hv b) (compare_twist M x V hv a)

def trivialComparison (x : P M.p) (V : (P M.p).Modules) (hv : IsLineBundle V) :
    HomComparison V x where
  iso F hf := by
    have := compare_coherent M x F V hf hv
    exact asIso (compare x F V) ≪≫ (Linear.homCongr (StalkRing x)
      (Iso.refl ((atPoint x).obj F)) (lineIso hv x).symm).toModuleIso
  natural {B C} f hb hc := by
    ext v : 2
    change 𝟙 _ ≫ compare x B V ((atPoint x).map (homMap f (𝟙 V)) v) ≫ (lineIso hv x).inv =
      (atPoint x).map f ≫ 𝟙 _ ≫ compare x C V v ≫ (lineIso hv x).inv
    rw [compare_nat, Category.id_comp, Category.id_comp, Category.assoc]

theorem result : Specs.GeoVolumeTwo.ProjectiveSheafExt.result.{u} := by
  intro S _ N M F _ hf q
  have := locallyNoetherian M
  have hv : IsLineBundle (CanonicalTwist M) := modelTwist_isLineBundle M _
  exact reduce _ (bundles M) (homCoherent M hv) (fun x => trivialComparison M x _ hv) q F hf

end GeoVolumeTwo.ProjectiveSheafExt
