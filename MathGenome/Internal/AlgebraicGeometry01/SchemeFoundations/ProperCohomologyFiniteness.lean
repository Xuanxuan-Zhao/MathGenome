import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProperCohomologyFiniteness
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProperRankOneTest
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RankOneDevissage
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SeparatedCohomologyLocalization
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineAcyclicity
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AcyclicPushforwardCohomology
import Mathlib.RingTheory.Finiteness.Finsupp

import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperRankOneTest
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry ZeroObject

set_option linter.style.haveILetI false

universe u

noncomputable section

namespace SchemeFoundations.ProperCohomologyFiniteness

open Specs.SchemeFoundations.ProperCohomologyFiniteness
open Specs.SchemeFoundations.DerivedSchemeSections
open Specs.SchemeFoundations.RankOneDevissage (CoherentModule TwoOutOfThree)
open Specs.AdvancedHomologicalAlgebra.UniversalDeltaFunctors (ExactPair IsCohomological)
open SchemeFoundations.DerivedSchemeSections (inverseImageScalars baseScalars baseCohomologySystem
  longExact)
open SchemeFoundations.CoherentModules (IsCoherent)
open Scheme.Modules
open Opposite

open private coherent_isQuasicoherent coherent_restrict pushforwardSquare pushforwardSquare_isIso
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules
open private transportIsCohomological from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSchemeSections

/-- In an exact pair over a Noetherian ring, a module between two finite
modules is finite. -/
private theorem finite_of_exactPair {A : CommRingCat.{u}} [IsNoetherianRing A]
    {L M N : ModuleCat.{u} A} {f : L ⟶ M} {g : M ⟶ N} (h : ExactPair f g)
    [Module.Finite A L] [Module.Finite A N] : Module.Finite A M := by
  let g' := g.hom.rangeRestrict
  have hg' : Function.Exact f.hom g' := by
    rw [LinearMap.exact_iff]
    exact (LinearMap.ker_rangeRestrict g.hom).trans h.exact.moduleCat_range_eq_ker.symm
  letI : Module.Finite A (LinearMap.range g.hom) :=
    Module.Finite.of_injective (LinearMap.range g.hom).subtype Subtype.val_injective
  exact Module.Finite.of_exact hg' g.hom.surjective_rangeRestrict

private theorem baseCohomologyIsCohomological {A : CommRingCat.{u}} {X : Scheme.{u}}
    (p : X ⟶ Spec A) : IsCohomological (baseCohomologySystem p ⊤) :=
  transportIsCohomological _ (longExact.2.2 p ⊤) _ _

private theorem finiteCohomology_twoOutOfThree {A : CommRingCat.{u}} [IsNoetherianRing A]
    {X : Scheme.{u}} (p : X ⟶ Spec A) :
    TwoOutOfThree (fun M : CoherentModule X =>
      ∀ q : ℕ, Module.Finite A ((baseCohomologyValue p ⊤ q).obj M.val)) := by
  let T := baseCohomologySystem p ⊤
  have hT : IsCohomological T := baseCohomologyIsCohomological p
  intro S hS _ _ _
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨h₁, h₂⟩ q
    letI : Module.Finite A ((T.value (q + 1)).obj S.X₁) := h₁ (q + 1)
    letI : Module.Finite A ((T.value q).obj S.X₂) := h₂ q
    exact finite_of_exactPair (hT.exact₃ hS q)
  · rintro ⟨h₁, h₃⟩ q
    letI : Module.Finite A ((T.value q).obj S.X₁) := h₁ q
    letI : Module.Finite A ((T.value q).obj S.X₃) := h₃ q
    exact finite_of_exactPair (hT.exact₂ hS q)
  · rintro ⟨h₂, h₃⟩ q
    cases q with
    | zero =>
      letI : Module.Finite A ((T.value 0).obj S.X₂) := h₂ 0
      haveI := hT.mono_zero hS
      exact Module.Finite.of_injective ((T.value 0).map S.f).hom
        ((ModuleCat.mono_iff_injective _).mp inferInstance)
    | succ q =>
      letI : Module.Finite A ((T.value (q + 1)).obj S.X₂) := h₂ (q + 1)
      letI : Module.Finite A ((T.value q).obj S.X₃) := h₃ q
      exact finite_of_exactPair (hT.exact₁ hS q)

private theorem finiteCohomology_zero {A : CommRingCat.{u}} {X : Scheme.{u}}
    (p : X ⟶ Spec A) (q : ℕ) :
    Module.Finite A ((baseCohomologyValue p ⊤ q).obj (0 : X.Modules)) := by
  let C := (baseCohomologySystem p ⊤).value q
  change Module.Finite A (C.obj (0 : X.Modules))
  letI : C.Additive := (baseCohomologyIsCohomological p).additive q
  have h := C.map_isZero (isZero_zero X.Modules)
  letI := ModuleCat.isZero_iff_subsingleton.mp h
  infer_instance

private theorem appLE_top_eq_appTop {X Y : Scheme.{u}} (f : X ⟶ Y) :
    f.appLE ⊤ (⊤ : X.Opens) le_top = f.appTop := by
  change f.appTop ≫ X.presheaf.map ((𝟙 (⊤ : X.Opens)).op) = f.appTop
  simp

/-- Closed direct image preserves cohomology over the affine base, with its
original base-ring action. -/
private theorem closedCohomologyIso {A : CommRingCat.{u}} {Z X : Scheme.{u}}
    (i : Z ⟶ X) [IsClosedImmersion i] (p : X ⟶ Spec A)
    (G : Z.Modules) (hG : IsCoherent G) (q : ℕ) :
    Nonempty ((baseCohomologyValue p ⊤ q).obj ((pushforward i).obj G) ≅
      (baseCohomologyValue (i ≫ p) ⊤ q).obj G) := by
  obtain ⟨L, _, hrow, _⟩ := SchemeFoundations.AcyclicPushforwardCohomology.leray i ⊤
  letI := coherent_isQuasicoherent hG
  haveI := hrow G (fun n hn =>
    SchemeFoundations.AffineAcyclicity.affinePushforwardAcyclicity i G n hn) q
  let e := asIso ((Specs.SchemeFoundations.AcyclicPushforwardCohomology.rowEdgeValue i ⊤ L q).app G)
  let T := baseScalars p ⊤
  let H := inverseImageScalars i ⊤
  let t : H ⋙ T ≅ baseScalars (i ≫ p) ⊤ := by
    refine (ModuleCat.restrictScalarsComp' _ _ _ ?_).symm
    change ((Scheme.ΓSpecIso A).inv ≫ (i ≫ p).appLE ⊤ ⊤ le_top).hom =
      (((Scheme.ΓSpecIso A).inv ≫ p.appLE ⊤ ⊤ le_top) ≫ i.appTop).hom
    rw [appLE_top_eq_appTop, appLE_top_eq_appTop, Scheme.Hom.comp_appTop, Category.assoc]
  exact ⟨T.mapIso e ≪≫ t.app _⟩

open private moduleStalk moduleStalk_germ_smul moduleStalk_representatives pullbackStalk from
  MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.FlatPullback

private abbrev structureModule (X : Scheme.{u}) : X.Modules :=
  SheafOfModules.unit X.ringCatSheaf

/-- The stalk of the structure module is the stalk ring as a module over itself. -/
private def structureModuleStalkIso {X : Scheme.{u}} (x : X) :
    (moduleStalk x).obj (structureModule X) ≅ ModuleCat.of (X.presheaf.stalk x) (X.presheaf.stalk x) := by
  let R := X.presheaf.stalk x
  let M := (moduleStalk x).obj (structureModule X)
  let F := (OpenNhds.inclusion x).op ⋙ X.presheaf
  let J := forget₂ CommRingCat RingCat ⋙ forget₂ RingCat Ab
  let e : AddCommGrpCat.of R ≅ AddCommGrpCat.of M := preservesColimitIso J F
  let d : M ≃ₗ[R] R :=
    { __ := e.symm.addCommGroupIsoToAddEquiv
      map_smul' := by
        intro r s
        obtain ⟨U, hx, a, b, rfl, rfl⟩ := moduleStalk_representatives x (structureModule X) r s
        have he (c : Γ(X, U)) :
            e.inv ((structureModule X).presheaf.germ U x hx c) = X.presheaf.germ U x hx c :=
          congr($(ι_preservesColimitIso_inv J F (op (⟨U, hx⟩ : OpenNhds x))) c)
        change e.inv _ = X.presheaf.germ U x hx a * e.inv _
        rw [← moduleStalk_germ_smul]
        exact (he (a * (show Γ(X, U) from b))).trans
          ((map_mul (X.presheaf.germ U x hx).hom a b).trans
            (congrArg (fun t => X.presheaf.germ U x hx a * t) (he b).symm)) }
  exact d.toModuleIso

/-- Translate local triviality at the generic point into a rank-one generic stalk. -/
private theorem genericRankOne_of_trivialization {Z : Scheme.{u}} [IsIntegral Z]
    {G : Z.Modules} (h : Specs.SchemeFoundations.ProperRankOneTest.HasGenericRankOne G) :
    Specs.SchemeFoundations.RankOneDevissage.HasGenericRankOne G := by
  obtain ⟨U, hη, ⟨e⟩⟩ := h
  let x : U.toScheme := ⟨genericPoint Z, hη⟩
  let j := U.ι
  let φ := (j.stalkMap x).hom
  let E := ModuleCat.extendScalars.{u,u,u} φ
  let B := moduleStalk x
  let K := moduleStalk (genericPoint Z)
  let M := (K.obj G)
  let eR := (asIso (j.stalkMap x)).commRingCatIsoToRingEquiv
  letI : (ModuleCat.restrictScalars φ : ModuleCat.{u} _ ⥤ ModuleCat.{u} _).IsEquivalence :=
    ModuleCat.restrictScalars_isEquivalence_of_ringEquiv eR
  letI : E.IsEquivalence :=
    (ModuleCat.extendRestrictScalarsAdj φ).isEquivalence_left_of_isEquivalence_right
  let stalkComparison (H : Z.Modules) : B.obj (H.restrict j) ≅ E.obj (K.obj H) :=
    B.mapIso ((restrictFunctorIsoPullback j).app H) ≪≫ (pullbackStalk j x).app H
  let d : E.obj M ≅ E.obj (K.obj (structureModule Z)) :=
    (stalkComparison G).symm ≪≫ B.mapIso (e ≪≫ (restrictUnitIso j).symm) ≪≫ stalkComparison _
  let d' := E.preimageIso d ≪≫ structureModuleStalkIso (genericPoint Z)
  let V : ModuleCat.{u} Z.functionField := ModuleCat.of Z.functionField
    (G.presheaf.stalk (genericPoint Z))
  let hV : M ≃ₗ[Z.functionField] V :=
    { __ := AddEquiv.refl _
      map_smul' := by
        intro r s
        obtain ⟨U, hx, a, b, rfl, rfl⟩ := moduleStalk_representatives (genericPoint Z) G r s
        exact (moduleStalk_germ_smul (genericPoint Z) G U hx a b).symm.trans
          (PresheafOfModules.germ_smul G.val (genericPoint Z) U hx a b) }
  exact ⟨hV.symm.trans d'.toLinearEquiv⟩

/-- Over a Noetherian affine base, proper cohomology is finite and its
associated sheaf is the higher direct image. -/
theorem affineFiniteness_conditional
    (rankOneTest : Specs.SchemeFoundations.ProperRankOneTest.Statement.{u}) :
    affineFinitenessType.{u} := by
  intro A _ X p _ F hF q
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  letI : IsNoetherian X := {}
  let P (M : CoherentModule X) :=
    ∀ n : ℕ, Module.Finite A ((baseCohomologyValue p ⊤ n).obj M.val)
  have hP : ∀ M, P M := SchemeFoundations.RankOneDevissage.rank_one_devissage X P
    (fun _ => finiteCohomology_zero p) (finiteCohomology_twoOutOfThree p) (by
      intro Z _ i _
      obtain ⟨G, hG, hRank, hFin⟩ := rankOneTest A (i ≫ p)
      refine ⟨⟨G, hG⟩, genericRankOne_of_trivialization hRank,
        SchemeFoundations.CoherentModules.closed_pushforward_coherent i G hG, ?_⟩
      intro n
      obtain ⟨e⟩ := closedCohomologyIso i p G hG n
      letI := hFin n
      exact Module.Finite.equiv e.symm.toLinearEquiv)
  exact ⟨hP ⟨F, hF⟩ q,
    SchemeFoundations.SeparatedCohomologyLocalization.associatedHigherDirectImage p F
      (coherent_isQuasicoherent hF) q⟩


open private restrict_preservesFiniteLimits from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RankOneDevissage
open private restrictionValueIso from
  MathGenome.Internal.AdvancedHomologicalAlgebra.AdvancedHomologicalAlgebra.SheafCohomology
open AdvancedHomologicalAlgebra.CechToCohomology (natRightDerivedIso)
open SchemeFoundations.DerivedSchemeSections (openRestrictionPreservesFiniteLimits openRestrictionInjective)

attribute [local instance] HasDerivedCategory.standard

/-- Restriction to an affine open commutes with higher direct images. -/
private def higherDirectImageRestrictIso {X S : Scheme.{u}} (f : X ⟶ S)
    {U : S.Opens} (hU : IsAffineOpen U) (q : ℕ) :
    higherDirectImageValue f q ⋙ restrictFunctor hU.fromSpec ≅
      restrictFunctor (f ⁻¹ᵁ U).ι ⋙ higherDirectImageValue (f ∣_ U ≫ hU.isoSpec.hom) q := by
  let j := hU.fromSpec
  let v := (f ⁻¹ᵁ U).ι
  let g := f ∣_ U ≫ hU.isoSpec.hom
  let P := pushforward f
  let Q := pushforward g
  let J := restrictFunctor j
  let K := restrictFunctor v
  have w : v ≫ f = g ≫ j := by
    dsimp only [j, g, v]
    rw [← hU.isoSpec_inv_ι]
    simp
  have sq : IsPullback g v j f :=
    IsOpenImmersion.isPullback g v j f w (by simp [j, v, hU.opensRange_fromSpec])
  let β := pushforwardSquare sq.w
  letI (M : X.Modules) : IsIso (β.app M) := pushforwardSquare_isIso sq M
  letI : IsIso β := NatIso.isIso_of_isIso_app _
  let e : P ⋙ J ≅ K ⋙ Q :=
    Functor.isoWhiskerLeft P (restrictFunctorIsoPullback j) ≪≫ asIso β ≪≫
      Functor.isoWhiskerRight (restrictFunctorIsoPullback v).symm Q
  letI : PreservesFiniteLimits J := restrict_preservesFiniteLimits j
  letI : PreservesFiniteColimits J := inferInstanceAs (PreservesFiniteColimits (restrictFunctor j))
  letI : PreservesFiniteLimits K := openRestrictionPreservesFiniteLimits (f ⁻¹ᵁ U)
  letI : PreservesFiniteColimits K := inferInstanceAs (PreservesFiniteColimits (restrictFunctor v))
  letI : J.Additive := by
    letI := preservesBinaryBiproducts_of_preservesBinaryProducts J
    exact Functor.additive_of_preservesBinaryBiproducts _
  letI : K.Additive := by
    letI := preservesBinaryBiproducts_of_preservesBinaryProducts K
    exact Functor.additive_of_preservesBinaryBiproducts _
  exact (rightDerivedPostcompose P J q).symm ≪≫ rightDerivedIso e q ≪≫
    (natRightDerivedIso (K ⋙ Q) q).symm ≪≫
    restrictionValueIso K Q (K ⋙ Q) (Iso.refl _) (openRestrictionInjective (f ⁻¹ᵁ U)) q ≪≫
    Functor.isoWhiskerLeft K (natRightDerivedIso Q q)

/-- Higher direct images under proper maps with locally Noetherian base are coherent. -/
theorem coherentHigherDirectImage_conditional
    (rankOneTest : Specs.SchemeFoundations.ProperRankOneTest.Statement.{u}) :
    coherentHigherDirectImageType.{u} := by
  intro X S f _ _ F hF q
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  apply (SchemeFoundations.CoherentModules.coherent_iff_finite_affine_cover S _).2
  refine ⟨S.affineOpens, Subtype.val, ?_, fun U => U.property, ?_⟩
  · rw [IsOpenCover, eq_top_iff]
    intro x _
    obtain ⟨_, ⟨U, hU, rfl⟩, hx, _⟩ :=
      S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    exact Opens.mem_iSup.mpr ⟨⟨U, hU⟩, hx⟩
  · intro U
    let g := f ∣_ U.val ≫ U.property.isoSpec.hom
    let F' := F.restrict (f ⁻¹ᵁ U.val).ι
    letI : IsProper g := inferInstanceAs (IsProper (f ∣_ U.val ≫ U.property.isoSpec.hom))
    letI : IsNoetherianRing Γ(S, U.val) := IsLocallyNoetherian.component_noetherian U
    obtain ⟨h, ⟨e⟩⟩ := affineFiniteness_conditional rankOneTest g F'
      (coherent_restrict _ hF) q
    exact ⟨(baseCohomologyValue g ⊤ q).obj F', h,
      ⟨e ≪≫ ((higherDirectImageRestrictIso f U.property q).app F).symm⟩⟩

end SchemeFoundations.ProperCohomologyFiniteness

universe v8_closure_8127d38db9efa8f2_u0
theorem _root_.«SchemeFoundations».«ProperCohomologyFiniteness».«affineFiniteness» : _root_.«Specs».«SchemeFoundations».«ProperCohomologyFiniteness».«affineFinitenessType».{v8_closure_8127d38db9efa8f2_u0} :=
  @_root_.«SchemeFoundations».«ProperCohomologyFiniteness».«affineFiniteness_conditional».{v8_closure_8127d38db9efa8f2_u0} (@_root_.«SchemeFoundations».«ProperRankOneTest».«exists_rankOneTest».{v8_closure_8127d38db9efa8f2_u0})
theorem _root_.«SchemeFoundations».«ProperCohomologyFiniteness».«coherentHigherDirectImage» : _root_.«Specs».«SchemeFoundations».«ProperCohomologyFiniteness».«coherentHigherDirectImageType».{v8_closure_8127d38db9efa8f2_u0} :=
  @_root_.«SchemeFoundations».«ProperCohomologyFiniteness».«coherentHigherDirectImage_conditional».{v8_closure_8127d38db9efa8f2_u0} (@_root_.«SchemeFoundations».«ProperRankOneTest».«exists_rankOneTest».{v8_closure_8127d38db9efa8f2_u0})
