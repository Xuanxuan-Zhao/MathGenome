import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.OpenDirectImageMate
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSchemeSections
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves

open AlgebraicGeometry CategoryTheory Functor
open CategoryTheory.Limits (PreservesFiniteLimits PreservesFiniteColimits
  preservesFiniteLimits_of_natIso comp_preservesFiniteLimits)
open Scheme.Modules
open Specs.SchemeFoundations.OpenDirectImageMate

universe u

namespace SchemeFoundations.OpenDirectImageMate

noncomputable section

def unadjointed : unadjointedType.{u} := unadjointedValue

def comparison : comparisonType.{u} := comparisonValue

theorem comparisonAdjunction : comparisonAdjunctionType.{u} := by
  intro X X' S T a f b g w M
  exact ((pullbackPushforwardAdjunction g).homEquiv _ _).apply_symm_apply _

theorem leftOpenImmersion : leftOpenImmersionType.{u} := by
  intro X X' S T a f b g h hg
  exact MorphismProperty.of_isPullback h.flip hg

/-- Pullback along an isomorphism of schemes is an equivalence on sheaf modules. -/
private def pullbackEquivalence {X Y : Scheme.{u}} (e : X ≅ Y) : Y.Modules ≌ X.Modules :=
  CategoryTheory.Equivalence.mk (pullback e.hom) (pullback e.inv)
    ((pullbackId Y).symm ≪≫ pullbackCongr e.inv_hom_id.symm ≪≫
      (pullbackComp e.inv e.hom).symm)
    (pullbackComp e.hom e.inv ≪≫ pullbackCongr e.hom_inv_id ≪≫ pullbackId X)

/-- Pullback along an open immersion is restriction to its image followed by
transport to the domain. -/
private def openPullbackIso {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j] :
    restrictFunctor j.opensRange.ι ⋙ (pullbackEquivalence j.isoOpensRange).functor ≅
      pullback j :=
  isoWhiskerRight (restrictFunctorIsoPullback j.opensRange.ι) _ ≪≫
    pullbackComp j.isoOpensRange.hom j.opensRange.ι ≪≫
    pullbackCongr j.isoOpensRange_hom_ι

theorem openPullbackExact : openPullbackExactType.{u} := by
  intro X Y j hj
  let := DerivedSchemeSections.openRestrictionPreservesFiniteLimits j.opensRange
  let E := (pullbackEquivalence j.isoOpensRange).functor
  let : E.IsEquivalence := (pullbackEquivalence j.isoOpensRange).isEquivalence_functor
  let : PreservesFiniteLimits (restrictFunctor j.opensRange.ι ⋙ E) :=
    comp_preservesFiniteLimits _ _
  exact ⟨preservesFiniteLimits_of_natIso (openPullbackIso j), inferInstance⟩

theorem openPullbackInjective : openPullbackInjectiveType.{u} := by
  intro X Y j hj M hM
  let E := (pullbackEquivalence j.isoOpensRange).functor
  let : E.IsEquivalence := (pullbackEquivalence j.isoOpensRange).isEquivalence_functor
  exact Injective.of_iso ((openPullbackIso j).app M)
    (E.injective_obj_of_injective (DerivedSchemeSections.openRestrictionInjective j.opensRange M hM))

theorem openPullbackCounit : openPullbackCounitType.{u} := by
  intro X Y j hj
  have hc : whiskerLeft (pushforward j) (restrictFunctorIsoPullback j).hom ≫
      (pullbackPushforwardAdjunction j).counit = (restrictAdjunction j).counit :=
    Adjunction.leftAdjointUniq_hom_counit _ _
  rw [← isIso_comp_left_iff (whiskerLeft (pushforward j) (restrictFunctorIsoPullback j).hom), hc]
  infer_instance

variable {X X' S T : Scheme.{u}} {a : X' ⟶ X} {f : X ⟶ S} {b : X' ⟶ T} {g : T ⟶ S}

private theorem restrictUnit {Y Z : Scheme.{u}} (j : Y ⟶ Z) [IsOpenImmersion j] (M : Z.Modules) :
    (pullbackPushforwardAdjunction j).unit.app M ≫
        (pushforward j).map ((restrictFunctorIsoPullback j).inv.app M) =
      (restrictAdjunction j).unit.app M :=
  Adjunction.unit_leftAdjointUniq_hom_app
    (pullbackPushforwardAdjunction j) (restrictAdjunction j) M

private theorem restrictionComparison_app (w : a ≫ f = b ≫ g)
    [IsOpenImmersion a] [IsOpenImmersion g] (M : X.Modules) :
    (restrictionComparison w).app M =
      (restrictFunctor g).map
        ((pushforward f).map ((restrictAdjunction a).unit.app M) ≫
          (pushforwardSquare w).hom.app ((restrictFunctor a).obj M)) ≫
        (restrictAdjunction g).counit.app ((restrictFunctor a ⋙ pushforward b).obj M) := by
  simp only [restrictionComparison, comparisonValue, unadjointedValue, NatTrans.comp_app,
    whiskerLeft_app, whiskerRight_app, comp_obj, associator_hom_app, associator_inv_app,
    leftUnitor_inv_app, rightUnitor_hom_app, Category.id_comp, Category.comp_id, Category.assoc]
  rw [← (restrictFunctorIsoPullback g).hom.naturality_assoc]
  have hc (N : T.Modules) :
      (restrictFunctorIsoPullback g).hom.app ((pushforward g).obj N) ≫
        (pullbackPushforwardAdjunction g).counit.app N = (restrictAdjunction g).counit.app N :=
    Adjunction.leftAdjointUniq_hom_app_counit _ _ N
  rw [reassoc_of% hc]
  erw [Category.id_comp]
  have hn {N N' : T.Modules} (m : N ⟶ N') :
      (restrictFunctor g).map ((pushforward g).map m) ≫ (restrictAdjunction g).counit.app N' =
        (restrictAdjunction g).counit.app N ≫ m :=
    (restrictAdjunction g).counit.naturality m
  rw [← hn, ← Category.assoc, ← Functor.map_comp]
  congr 1
  have hs {N N' : X'.Modules} (m : N ⟶ N') :
      (pushforward f).map ((pushforward a).map m) ≫ (pushforwardSquare w).hom.app N' =
        (pushforwardSquare w).hom.app N ≫ (pushforward g).map ((pushforward b).map m) :=
    (pushforwardSquare w).hom.naturality m
  rw [Category.assoc, ← hs, ← Category.assoc, ← Functor.map_comp]
  rw [restrictUnit]

/-- The section comparison of the restriction mate is the reindexing of sections
along equality of the corresponding opens. -/
private theorem restrictionComparison_sections (h : IsPullback a b f g)
    [IsOpenImmersion a] [IsOpenImmersion g] (M : X.Modules) (V : T.Opens)
    (e : a ''ᵁ (b ⁻¹ᵁ V) = f ⁻¹ᵁ (g ''ᵁ V)) :
    ((restrictionComparison h.w).app M).app V = M.presheaf.map (eqToHom e).op := by
  rw [restrictionComparison_app, Hom.comp_app, restrictAdjunction_counit_app_app]
  change
    ((pushforward f).map ((restrictAdjunction a).unit.app M) ≫
      (pushforwardSquare h.w).hom.app ((restrictFunctor a).obj M)).app (g ''ᵁ V) ≫
        M.presheaf.map (a.opensFunctor.op.map
          (((TopologicalSpace.Opens.map b.base).map (eqToHom (g.preimage_image_eq V).symm)).op))
      = _
  simp only [Hom.comp_app, pushforward_map_app, restrictAdjunction_unit_app_app,
    pushforwardSquare, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    pushforwardComp_hom_app_app, pushforwardComp_inv_app_app, pushforwardCongr_hom_app_app]
  let i₁ := (homOfLE (a.image_preimage_le (f ⁻¹ᵁ (g ''ᵁ V)))).op
  let i₂ := a.opensFunctor.op.map
    ((eqToHom (congrArg (fun (j : X' ⟶ S) => j ⁻¹ᵁ (g ''ᵁ V)) h.w.symm)).op)
  let i₃ := a.opensFunctor.op.map
    (((TopologicalSpace.Opens.map b.base).map (eqToHom (g.preimage_image_eq V).symm)).op)
  change (M.presheaf.map i₁ ≫ 𝟙 (M.presheaf.obj _) ≫ M.presheaf.map i₂ ≫
    𝟙 (M.presheaf.obj _)) ≫ M.presheaf.map i₃ = _
  simp only [Category.id_comp, Category.comp_id]
  rw [← M.presheaf.map_comp i₁ i₂, ← M.presheaf.map_comp (i₁ ≫ i₂) i₃]
  exact congrArg M.presheaf.map (Subsingleton.elim _ _)

theorem comparisonSections : comparisonSectionsType.{u} := by
  intro X X' S T a f b g h ha hg V
  let e := IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback h.flip V
  refine ⟨e, fun M => restrictionComparison_sections h M V e, ?_⟩
  ext r
  let M : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let φ := (restrictionComparison h.w).app M
  let one : Γ(X, f ⁻¹ᵁ (g ''ᵁ V)) := 1
  let L := (g.appIso V).inv ≫ f.app (g ''ᵁ V)
  let R := b.app V ≫ (a.appIso (b ⁻¹ᵁ V)).inv
  have hφ : φ.app V (L r * one) = R r * (show Γ(X, a ''ᵁ (b ⁻¹ᵁ V)) from φ.app V one) :=
    φ.app_smul (U := V) r one
  change ((g.appIso V).inv ≫ f.app (g ''ᵁ V) ≫ X.presheaf.map (eqToHom e).op) r =
    (b.app V ≫ (a.appIso (b ⁻¹ᵁ V)).inv) r
  dsimp only [φ] at hφ
  erw [restrictionComparison_sections h M V e] at hφ
  change (X.presheaf.map (eqToHom e).op) (L r * one) =
    R r * (X.presheaf.map (eqToHom e).op) one at hφ
  change (X.presheaf.map (eqToHom e).op) (L r) = R r
  simpa [one] using hφ

theorem comparisonIsIso : comparisonIsIsoType.{u} := by
  intro X X' S T a f b g h hg
  let : IsOpenImmersion a := leftOpenImmersion h
  have hRestriction : IsIso (restrictionComparison h.w) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro M
    rw [Hom.isIso_iff_isIso_app]
    intro V
    obtain ⟨e, hM, _⟩ := comparisonSections h V
    have hi : IsIso (M.presheaf.map (eqToHom e).op) := by
      rw [eqToHom_op]
      infer_instance
    rw [hM M]
    exact hi
  simpa only [restrictionComparison, isIso_comp_left_iff, isIso_comp_right_iff] using hRestriction

end

end SchemeFoundations.OpenDirectImageMate
