import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CoherentTorSheaves
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules
import MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.Intersection.IsolatedTorSupport
import MathGenome.Internal.AdvancedHomologicalAlgebra.AdvancedHomologicalAlgebra.DerivedTorComparison
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Free
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.CategoryTheory.Sites.LeftExact
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.Intersection.EqualCharacteristicIntersection
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian
import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
import Mathlib.Algebra.Category.ModuleCat.LeftResolution
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
import Mathlib.Algebra.Category.ModuleCat.Descent
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Flat.Localization
import Mathlib.Topology.Sheaves.Sheafify
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped AlgebraicGeometry MonoidalCategory TensorProduct
open CategoryTheory.Abelian

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option linter.style.haveILetI false

noncomputable section

namespace SchemeFoundations.CoherentTorSheaves

private abbrev PM (P : Scheme.{u}) := PresheafOfModulesOfCommRing.{u} P.presheaf

variable {P : Scheme.{u}}

private def freeResolution : LeftResolution (𝟭 (PM P)) where
  F := PresheafOfModules.toPresheaf _ ⋙
    (Functor.whiskeringRight _ _ _).obj (forget Ab) ⋙ PresheafOfModules.free _
  π := (Functor.rightUnitor _).hom ≫ (PresheafOfModules.freeAdjunction _).counit
  epi_π_app M := by
    apply PresheafOfModules.epi_of_surjective
    intro U m
    refine ⟨ModuleCat.freeMk m, ?_⟩
    change ModuleCat.freeDesc (↾fun x ↦ x) (ModuleCat.freeMk m) = m
    exact ModuleCat.freeDesc_apply _ _

private abbrev resolution (M : PM P) :=
  ((𝟭 (PM P)).mapHomologicalComplex (ComplexShape.down ℕ)).obj
    ((freeResolution (P := P)).chainComplex M)

private abbrev ev (U : P.Opensᵒᵖ) : PM P ⥤ ModuleCat.{u} (P.presheaf.obj U) :=
  PresheafOfModules.evaluation (P.presheaf ⋙ forget₂ _ RingCat) U

private instance (U : P.Opensᵒᵖ) : (ev U).Additive where
  map_add := by intros; rfl

private instance (U : P.Opensᵒᵖ) : PreservesFiniteLimits (ev U) :=
  PresheafOfModules.evaluation_preservesFiniteLimits _ U

private instance (U : P.Opensᵒᵖ) : PreservesFiniteColimits (ev U) :=
  inferInstanceAs (PreservesFiniteColimits
    (PresheafOfModules.evaluation.{u} (P.presheaf ⋙ forget₂ _ RingCat) U))

private abbrev evaluated (M : PM P) (U : P.Opensᵒᵖ) :=
  ((ev U).mapHomologicalComplex (ComplexShape.down ℕ)).obj (resolution M)

private lemma evaluated_projective (M : PM P) (U : P.Opensᵒᵖ) (n : ℕ) :
    Projective ((evaluated M U).X n) := by
  let L := freeResolution (P := P)
  suffices ∃ A : PM P, Nonempty ((resolution M).X n ≅ L.F.obj A) by
    obtain ⟨A, ⟨e⟩⟩ := this
    apply Projective.of_iso ((ev U).mapIso e).symm
    change Projective ((ModuleCat.free _).obj _)
    infer_instance
  obtain _ | _ | n := n
  · exact ⟨M, ⟨L.chainComplexXZeroIso M⟩⟩
  · exact ⟨_, ⟨L.chainComplexXOneIso M⟩⟩
  · exact ⟨_, ⟨L.chainComplexXIso M n⟩⟩

private def ε (M : PM P) : (resolution M).X 0 ⟶ M :=
  ((freeResolution (P := P)).chainComplexXZeroIso M).hom ≫
    (freeResolution (P := P)).π.app M

private instance (M : PM P) : Epi (ε M) := by unfold ε; infer_instance

private lemma d_one_zero (M : PM P) : (resolution M).d 1 0 ≫ ε M = 0 := by
  have h : (resolution M).d 1 0 = _ :=
    (freeResolution (P := P)).map_chainComplex_d_1_0 M
  rw [h]
  simp [ε]

private lemma exact_augmentation (M : PM P) :
    (ShortComplex.mk ((resolution M).d 1 0) (ε M) (d_one_zero M)).Exact := by
  rw [ShortComplex.exact_iff_epi_kernel_lift]
  change Epi (kernel.lift (ε M) ((resolution M).d 1 0) _)
  let L := freeResolution (P := P)
  have he : (resolution M).d 1 0 =
      (L.chainComplexXOneIso M).hom ≫ L.π.app (kernel (L.π.app M)) ≫
        kernel.ι (L.π.app M) ≫ (L.chainComplexXZeroIso M).inv :=
    L.map_chainComplex_d_1_0 M
  let e : kernel (L.π.app M) ≅ kernel (ε M) :=
    kernel.mapIso (L.π.app M) (ε M) (L.chainComplexXZeroIso M).symm (Iso.refl M)
      (by change L.π.app M ≫ 𝟙 M = (L.chainComplexXZeroIso M).inv ≫
          (L.chainComplexXZeroIso M).hom ≫ L.π.app M
          simp)
  have h : kernel.lift (ε M) ((resolution M).d 1 0) (d_one_zero M) =
      (L.chainComplexXOneIso M).hom ≫ L.π.app _ ≫ e.hom := by
    apply (cancel_mono (kernel.ι _)).1
    rw [kernel.lift_ι, he]
    simp [e, kernel.mapIso]
  rw [h]
  infer_instance

open P103.Specs.Ch10.Comparison (LeftResolution) in
private def evaluatedResolution (M : PM P) (U : P.Opensᵒᵖ) :
    LeftResolution (P.presheaf.obj U) (M.obj U) where
  complex := evaluated M U
  ε := ((ev U).map (ε M)).hom
  surjective := PresheafOfModules.surjective_of_epi (ε M) U
  exact_zero := ((exact_augmentation M).map (ev U)).moduleCat_range_eq_ker
  exact_succ n := by
    let L := freeResolution (P := P)
    have h : (resolution M).ExactAt (n + 1) := by
      exact L.exactAt_map_chainComplex_succ M n
    have h' := (HomologicalComplex.exactAt_iff' _ (n+2) (n+1) n (by simp) (by simp)).1 h
    exact (h'.map (ev U)).moduleCat_range_eq_ker

private lemma evaluatedResolution_projective (M : PM P) (U : P.Opensᵒᵖ) :
    (evaluatedResolution M U).IsProjective :=
  fun n => by
    letI := evaluated_projective M U n
    exact ModuleCat.projective_of_module_projective ((evaluated M U).X n)

private def tensorComplex (F G : PM P) :=
  (((MonoidalCategory.tensoringLeft (PM P)).obj G).mapHomologicalComplex
    (ComplexShape.down ℕ)).obj (resolution F)

/-- Homology of the free resolution tensored with the coefficient presheaf. -/
private def torPresheaf (F G : PM P) (q : ℕ) : PM P :=
  (tensorComplex F G).homology q

open CommutativeAlgebraNotes.Intersection.IsolatedTorSupport (torLeftEquiv)
open CommutativeAlgebraNotes.Intersection.IsolatedTorSupport.Specs (Tor)
open AdvancedHomologicalAlgebra.DerivedTorComparison (quotientHomologyIso)

private def sectionsTorEquiv (F G : PM P) (U : P.Opensᵒᵖ) (q : ℕ) :
    (torPresheaf F G q).obj U ≃ₗ[P.presheaf.obj U] (Tor (F.obj U) (G.obj U) q) :=
  let C := P103.Specs.Ch12.TorBaseChange.coefficientComplex (S := P.presheaf.obj U)
    (evaluated F U) (G.obj U)
  let e : (((ev U).mapHomologicalComplex (ComplexShape.down ℕ)).obj
      (tensorComplex F G)) ≅ C :=
    HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
      intro i j _
      apply ModuleCat.hom_ext
      apply TensorProduct.ext'
      intro a b
      rfl)
  (((tensorComplex F G).sc q).mapHomologyIso (ev U)).symm.toLinearEquiv.trans
    (((HomologicalComplex.homologyFunctor _ _ q).mapIso e).toLinearEquiv.trans
    ((quotientHomologyIso C q).toLinearEquiv.trans
     (torLeftEquiv (F.obj U) (G.obj U) (evaluatedResolution F U)
       (evaluatedResolution_projective F U) q).symm))

section BaseChange

open ModuleCat
open HomologicalComplex
open CategoryTheory.Functor.OplaxMonoidal
open MonoidalCategory
open scoped ChangeOfRings

variable {U V : P.Opensᵒᵖ} (i : U ⟶ V)

private abbrev resRing := (P.presheaf.map i).hom

private abbrev extend := ModuleCat.extendScalars.{u,u,u} (resRing i)

private def changeSections : ev U ⋙ extend i ⟶ ev V where
  app M := ((extendRestrictScalarsAdj (resRing i)).homEquiv _ _).symm (M.map i)
  naturality {M N} f := by
    apply ExtendScalars.hom_ext
    intro m
    have apply_tmul (X : PM P) (x : X.obj U) :
        ((extendRestrictScalarsAdj (resRing i)).homEquiv _ _).symm (X.map i)
          ((1 : P.presheaf.obj V) ⊗ₜ x) = X.map i x := by
      rw [← extendRestrictScalarsAdj_homEquiv_apply, Equiv.apply_symm_apply]
    change ((extendRestrictScalarsAdj (resRing i)).homEquiv _ _).symm (N.map i)
        ((1 : P.presheaf.obj V) ⊗ₜ[P.presheaf.obj U, resRing i] (f.app U m)) =
      f.app V (((extendRestrictScalarsAdj (resRing i)).homEquiv _ _).symm (M.map i)
        ((1 : P.presheaf.obj V) ⊗ₜ[P.presheaf.obj U, resRing i] m))
    rw [apply_tmul, apply_tmul]
    exact (PresheafOfModules.naturality_apply f i m).symm

private lemma changeSections_apply (M : PM P) (m : M.obj U) :
    (changeSections i).app M ((1 : P.presheaf.obj V) ⊗ₜ[P.presheaf.obj U, resRing i] m) = M.map i m := by
  change ((extendRestrictScalarsAdj (resRing i)).homEquiv _ _).symm (M.map i)
    ((1 : P.presheaf.obj V) ⊗ₜ[P.presheaf.obj U, resRing i] m) = M.map i m
  rw [← extendRestrictScalarsAdj_homEquiv_apply, Equiv.apply_symm_apply]

private lemma changeSections_tensor (M N : PM P) :
    (changeSections i).app (M ⊗ N) =
      δ (extend i) (M.obj U) (N.obj U) ≫
        ((changeSections i).app M ⊗ₘ (changeSections i).app N) := by
  apply ExtendScalars.hom_ext
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul m n =>
    change (changeSections i).app (M ⊗ N)
        ((1 : P.presheaf.obj V) ⊗ₜ[P.presheaf.obj U, resRing i] (m ⊗ₜ n)) = _
    rw [changeSections_apply]
    have hl : (M ⊗ N).map i (m ⊗ₜ n) = M.map i m ⊗ₜ[P.presheaf.obj V] N.map i n :=
      PresheafOfModulesOfCommRing.Monoidal.tensorObj_map_tmul (M₁ := M) (M₂ := N) i m n
    rw [hl]
    change _ = (changeSections i).app M
      ((1 : P.presheaf.obj V) ⊗ₜ[P.presheaf.obj U, resRing i] m) ⊗ₜ[P.presheaf.obj V]
      (changeSections i).app N ((1 : P.presheaf.obj V) ⊗ₜ[P.presheaf.obj U, resRing i] n)
    rw [changeSections_apply, changeSections_apply]
  | add x y hx hy => simpa only [TensorProduct.tmul_add, map_add] using congrArg₂ (· + ·) hx hy

open AdvancedHomologicalAlgebra.DerivedTorComparison (categoricalResolution)

private abbrev evaluatedProjectiveResolution (M : PM P) (U : P.Opensᵒᵖ) :=
  categoricalResolution (evaluatedResolution M U) (evaluatedResolution_projective M U)

private instance : (extend i).Additive where
  map_add {M N} f g := by
    apply ExtendScalars.hom_ext
    intro m
    change (1 : P.presheaf.obj V) ⊗ₜ[P.presheaf.obj U, resRing i] ((f + g) m) =
      (1 : P.presheaf.obj V) ⊗ₜ[P.presheaf.obj U, resRing i] (f m) +
        (1 : P.presheaf.obj V) ⊗ₜ[P.presheaf.obj U, resRing i] (g m)
    letI : Module (P.presheaf.obj U) (P.presheaf.obj V) := (resRing i).toModule
    exact TensorProduct.tmul_add _ _ _

private instance : (extend i).PreservesProjectiveObjects where
  projective_obj h := by
    letI : (ModuleCat.restrictScalars (resRing i)).PreservesEpimorphisms :=
      ⟨fun f _ => (ModuleCat.epi_iff_surjective _).mpr
        ((ModuleCat.epi_iff_surjective f).mp inferInstance)⟩
    exact (extendRestrictScalarsAdj (resRing i)).map_projective _ h

private def resolutionComparison (M : PM P) :
    (((extend i).mapHomologicalComplex (ComplexShape.down ℕ)).obj (evaluated M U)) ⟶
      evaluated M V :=
  (NatTrans.mapHomologicalComplex (changeSections i) (ComplexShape.down ℕ)).app (resolution M)

private lemma resolutionComparison_comm (M : PM P)
    [(extend i).PreservesHomology] :
    resolutionComparison i M ≫ (evaluatedProjectiveResolution M V).π =
      ((extend i).mapProjectiveResolution (evaluatedProjectiveResolution M U)).π ≫
        (ChainComplex.single₀ _).map ((changeSections i).app M) := by
  apply HomologicalComplex.Hom.ext
  funext n
  cases n with
  | zero =>
    change (resolutionComparison i M).f 0 ≫ (ε M).app V =
      (extend i).map ((ε M).app U) ≫ (changeSections i).app M
    exact ((changeSections i).naturality (ε M)).symm
  | succ n =>
    exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)).eq_of_tgt _ _

private def homotopyEquivOfLift {C : Type*} [Category C] [Abelian C]
    {A B : C} (K : ProjectiveResolution A) (L : ProjectiveResolution B) (e : A ≅ B)
    (f : K.complex ⟶ L.complex) (hf : f ≫ L.π = K.π ≫ (ChainComplex.single₀ C).map e.hom) :
    HomotopyEquiv K.complex L.complex where
  hom := f
  inv := ProjectiveResolution.lift e.inv L K
  homotopyHomInvId :=
    ProjectiveResolution.liftHomotopy (𝟙 A) _ _ (by
      rw [Category.assoc, ProjectiveResolution.lift_commutes, ← Category.assoc, hf]
      simp [Category.assoc, ← Functor.map_comp]) (by simp)
  homotopyInvHomId :=
    ProjectiveResolution.liftHomotopy (𝟙 B) _ _ (by
      rw [Category.assoc, hf, ProjectiveResolution.lift_commutes_assoc]
      simp [← Functor.map_comp]) (by simp)

/-- For flat base change, the comparison on homology comes from the actual restrictions. -/
private lemma isIso_changeSections_tor (F G : PM P) (q : ℕ)
    (hf : (resRing i).Flat) [IsIso ((changeSections i).app F)] [IsIso ((changeSections i).app G)] :
    IsIso ((changeSections i).app (torPresheaf F G q)) := by
  letI := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  let K := (extend i).mapProjectiveResolution (evaluatedProjectiveResolution F U)
  let L := evaluatedProjectiveResolution F V
  let eqv := homotopyEquivOfLift K L (asIso ((changeSections i).app F))
    (resolutionComparison i F) (resolutionComparison_comm i F)
  let D := ((ev V).mapHomologicalComplex (ComplexShape.down ℕ)).obj (tensorComplex F G)
  let B := (extend i).obj (G.obj U)
  let tensorB := (tensoringLeft (ModuleCat (P.presheaf.obj V))).obj B
  let e : (((ev U ⋙ extend i).mapHomologicalComplex (ComplexShape.down ℕ)).obj
      (tensorComplex F G)) ≅ (tensorB.mapHomologicalComplex (ComplexShape.down ℕ)).obj K.complex :=
    HomologicalComplex.Hom.isoOfComponents (fun n => asIso (δ (extend i) (G.obj U)
      ((evaluated F U).X n))) (by
        intro a b _
        exact Functor.OplaxMonoidal.δ_natural_right (extend i) (G.obj U) ((evaluated F U).d a b))
  let e' : (tensorB.mapHomologicalComplex (ComplexShape.down ℕ)).obj K.complex ⟶ D :=
    (((tensoringLeft _).obj B).mapHomologicalComplex (ComplexShape.down ℕ)).map eqv.hom ≫
      (NatTrans.mapHomologicalComplex ((tensoringLeft _).map ((changeSections i).app G))
        (ComplexShape.down ℕ)).app L.complex
  have he' : QuasiIsoAt e' q := by
    let e₁ := tensorB.mapHomotopyEquiv eqv
    have h₁ : IsIso (HomologicalComplex.homologyMap e₁.hom q) :=
      (e₁.toHomologyIso q).isIso_hom
    let e₂ := (NatIso.mapHomologicalComplex
      ((tensoringLeft _).mapIso (asIso ((changeSections i).app G))) _).app L.complex
    change QuasiIsoAt (e₁.hom ≫ e₂.hom) q
    have : QuasiIsoAt e₁.hom q := (quasiIsoAt_iff_isIso_homologyMap _ _).mpr h₁
    infer_instance
  have heq : e.hom ≫ e' =
      (NatTrans.mapHomologicalComplex (changeSections i) (ComplexShape.down ℕ)).app
        (tensorComplex F G) := by
    ext n : 1
    change δ (extend i) (G.obj U) ((resolution F).X n |>.obj U) ≫
      (B ◁ (changeSections i).app ((resolution F).X n)) ≫
        ((changeSections i).app G ▷ ((resolution F).X n |>.obj V)) =
      (changeSections i).app (G ⊗ (resolution F).X n)
    rw [changeSections_tensor]
    rw [tensorHom_def']
    rfl
  have hη : QuasiIsoAt
      ((NatTrans.mapHomologicalComplex (changeSections i) (ComplexShape.down ℕ)).app
        (tensorComplex F G)) q := by
    rw [← heq]
    infer_instance
  haveI : IsIso (ShortComplex.homologyMap
      (((tensorComplex F G).sc q).mapNatTrans (changeSections i))) :=
    (quasiIsoAt_iff_isIso_homologyMap _ q).mp hη
  change IsIso ((changeSections i).app ((tensorComplex F G).sc q).homology)
  rw [NatTrans.app_homology]
  infer_instance

end BaseChange

section Affine

open ModuleCat

variable {W : P.Opens} (hW : IsAffineOpen W)

private abbrev chartImage (V : (Spec Γ(P, W)).Opens) := hW.fromSpec ''ᵁ V

private lemma chartImage_le (V : (Spec Γ(P, W)).Opens) : chartImage hW V ≤ W := by
  exact (hW.fromSpec.image_mono (show V ≤ ⊤ from le_top)).trans
    (hW.fromSpec.image_top_eq_opensRange.trans hW.opensRange_fromSpec).le

private def chartPresheaf :
    PM P ⥤ (Spec Γ(P, W)).carrier.Presheaf (ModuleCat.{u} Γ(P, W)) :=
  let α : (Spec Γ(P, W)).presheaf ⟶ hW.fromSpec.opensFunctor.op ⋙ P.presheaf :=
    { app U := (hW.fromSpec.appIso U.unop).inv }
  PresheafOfModulesOfCommRing.pushforward α ⋙
    PresheafOfModules.forgetToPresheafModuleCat (.op ⊤)
      (initialOpOfTerminal isTerminalTop) ⋙
    (Functor.whiskeringRight _ _ _).obj
      (ModuleCat.restrictScalars (Scheme.ΓSpecIso Γ(P, W)).inv.hom)

private lemma chartScalar (V : (Spec Γ(P, W)).Opens) :
    (Scheme.ΓSpecIso Γ(P, W)).inv ≫
      (Spec Γ(P, W)).presheaf.map V.leTop.op ≫ (hW.fromSpec.appIso V).inv =
      P.presheaf.map (homOfLE (chartImage_le hW V)).op := by
  have hle : V ≤ hW.fromSpec ⁻¹ᵁ W := by simp
  rw [← hW.fromSpec.appLE_appIso_inv hle]
  simp only [Scheme.Hom.appLE, IsAffineOpen.fromSpec_app_self, Category.assoc,
    ← Functor.map_comp]
  congr 2

private def chartSectionIso (H : PM P) (V : (Spec Γ(P, W)).Opens) :
    ((chartPresheaf hW).obj H).obj (op V) ≅
      (ModuleCat.restrictScalars (P.presheaf.map (homOfLE (chartImage_le hW V)).op).hom).obj
        (H.obj (op (chartImage hW V))) :=
  let e : ((chartPresheaf hW).obj H).obj (op V) ≃ₗ[Γ(P, W)]
      (ModuleCat.restrictScalars (P.presheaf.map (homOfLE (chartImage_le hW V)).op).hom).obj
        (H.obj (op (chartImage hW V))) :=
    { toFun := fun m => m
      invFun := fun m => m
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := by
        intro r m
        let m' : H.obj (op (chartImage hW V)) := m
        change ((Scheme.ΓSpecIso Γ(P, W)).inv ≫
          (Spec Γ(P, W)).presheaf.map V.leTop.op ≫ (hW.fromSpec.appIso V).inv) r •
          m' =
            P.presheaf.map (homOfLE (chartImage_le hW V)).op r •
                m'
        rw [chartScalar] }
  e.toModuleIso

private def chartNumerator (H : PM P) (V : (Spec Γ(P, W)).Opens) :
    H.obj (op W) ⟶ ((chartPresheaf hW).obj H).obj (op V) :=
  H.map (homOfLE (chartImage_le hW V)).op ≫ (chartSectionIso hW H V).inv

private lemma chartNumerator_natural (H : PM P) {V V' : (Spec Γ(P, W)).Opens}
    (i : op V ⟶ op V') :
    chartNumerator hW H V ≫ ((chartPresheaf hW).obj H).map i =
      chartNumerator hW H V' := by
  ext m
  change H.map (hW.fromSpec.opensFunctor.op.map i)
      (H.map (homOfLE (chartImage_le hW V)).op m) =
    H.map (homOfLE (chartImage_le hW V')).op m
  exact (H.map_comp_apply _ _ m).symm.trans (H.congr_map_apply (Subsingleton.elim _ _) m)

private lemma chartNumerator_top_isIso (H : PM P) :
    IsIso (chartNumerator hW H ⊤) := by
  have h : chartImage hW ⊤ = W := hW.fromSpec.image_top_eq_opensRange.trans hW.opensRange_fromSpec
  rw [ConcreteCategory.isIso_iff_bijective]
  change Function.Bijective (H.presheaf.map (homOfLE (chartImage_le hW ⊤)).op)
  have he : (homOfLE (chartImage_le hW ⊤)) = eqToHom h := Subsingleton.elim _ _
  rw [he]
  exact ConcreteCategory.bijective_of_isIso _

private abbrev basicMap (f : Γ(P, W)) : op W ⟶ op (P.basicOpen f) :=
  (homOfLE (P.basicOpen_le f)).op

private lemma localized_chartNumerator_iff (H : PM P) (f : Γ(P, W)) :
    IsLocalizedModule (.powers f) (chartNumerator hW H (PrimeSpectrum.basicOpen f)).hom ↔
    IsLocalizedModule (.powers f) (H.map (basicMap f)).hom := by
  let V : (Spec Γ(P, W)).Opens := PrimeSpectrum.basicOpen f
  let e := (chartSectionIso hW H V).symm.toLinearEquiv
  have he (D : P.Opens) (hD : D = P.basicOpen f) (hd : D ≤ W) :
      IsLocalizedModule (.powers f) (H.map (homOfLE hd).op).hom ↔
        IsLocalizedModule (.powers f) (H.map (basicMap f)).hom := by
    subst D
    rfl
  exact (IsLocalizedModule.comp_iff_of_bijective_left _ e.toLinearMap e.bijective).trans
    (he _ (hW.fromSpec_image_basicOpen f) (chartImage_le hW V))

private abbrev affineLocalizing (H : PM P) (W : P.Opens) : Prop :=
  ∀ f : Γ(P, W), IsLocalizedModule (.powers f) (H.map (basicMap f)).hom

private lemma affineLocalizing_of_assoc (M : P.Modules)
    (hM : IsIso (M.restrict hW.fromSpec).fromTildeΓ) :
    affineLocalizing M.val W := by
  intro f
  rw [← localized_chartNumerator_iff hW]
  have h := (isIso_fromTildeΓ_iff_isLocalizing (M.restrict hW.fromSpec)).mp hM f
  have htop := chartNumerator_top_isIso hW M.val
  have hn := chartNumerator_natural hW M.val (PrimeSpectrum.basicOpen f).leTop.op
  rw [← hn, ModuleCat.hom_comp]
  letI : IsLocalizedModule (.powers f)
      (((chartPresheaf hW).obj M.val).map (PrimeSpectrum.basicOpen f).leTop.op).hom := h
  exact IsLocalizedModule.of_linearEquiv_right _ _
    (asIso (chartNumerator hW M.val ⊤)).toLinearEquiv

open scoped ChangeOfRings

include hW in
private lemma localized_iff_changeSections (H : PM P) (f : Γ(P, W)) :
    IsLocalizedModule (.powers f) (H.map (basicMap f)).hom ↔
      IsIso ((changeSections (basicMap f)).app H) := by
  let R := Γ(P, W)
  let S := Γ(P, P.basicOpen f)
  letI : Algebra R S := (resRing (basicMap f)).toAlgebra
  let V := op (P.basicOpen f)
  let Y := (ModuleCat.restrictScalars (resRing (basicMap f))).obj (H.obj V)
  letI : Module S Y := inferInstanceAs (Module S (H.obj V))
  letI : IsScalarTower R S Y := IsScalarTower.of_compHom R S (H.obj V)
  letI : IsLocalization.Away f S := hW.isLocalization_basicOpen f
  rw [isLocalizedModule_iff_isBaseChange (.powers f) S]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have he : h.equiv.toModuleIso.hom = (changeSections (basicMap f)).app H := by
      apply ModuleCat.ExtendScalars.hom_ext
      intro m
      change h.equiv ((1 : S) ⊗ₜ[R] (m : H.obj (op W))) = _
      rw [IsBaseChange.equiv_tmul, one_smul]
      exact (changeSections_apply (basicMap f) H m).symm
    rw [← he]
    infer_instance
  · let e : S ⊗[R] (H.obj (op W)) ≃ₗ[S] Y :=
      (asIso ((changeSections (basicMap f)).app H)).toLinearEquiv
    exact IsBaseChange.of_equiv e (changeSections_apply (basicMap f) H)

include hW in
private lemma torPresheaf_affineLocalizing (F G : PM P) (q : ℕ)
    (hF : affineLocalizing F W) (hG : affineLocalizing G W) :
    affineLocalizing (torPresheaf F G q) W := by
  intro f
  letI := (localized_iff_changeSections hW F f).mp (hF f)
  letI := (localized_iff_changeSections hW G f).mp (hG f)
  apply (localized_iff_changeSections hW _ f).mpr
  apply isIso_changeSections_tor
  haveI := hW.isLocalization_basicOpen f
  exact IsLocalization.flat Γ(P, P.basicOpen f) (.powers f)

private abbrev associated (H : PM P) : P.Modules :=
  (PresheafOfModules.sheafification (R := P.ringCatSheaf)
    (𝟙 P.ringCatSheaf.obj)).obj H

private abbrev rawUnit (H : PM P) :=
  (PresheafOfModules.sheafificationAdjunction (R := P.ringCatSheaf)
    (𝟙 P.ringCatSheaf.obj)).unit.app H

private abbrev associatedUnit (H : PM P) : H ⟶ (associated H).val := rawUnit H

private lemma associatedUnit_toPresheaf (H : PM P) :
    (PresheafOfModules.toPresheaf _).map (associatedUnit H) =
      CategoryTheory.toSheafify (Opens.grothendieckTopology (P : TopCat)) H.presheaf := by
  rw [← PresheafOfModules.toPresheaf_map_sheafificationAdjunction_unit_app
    (𝟙 P.ringCatSheaf.obj)]
  rfl

open TopCat in
private def chartStalkNatIso (x : Spec Γ(P, W)) :
    chartPresheaf hW ⋙ Presheaf.stalkFunctor (ModuleCat.{u} Γ(P, W)) x ⋙
        forget₂ _ Ab ≅
    PresheafOfModules.toPresheaf _ ⋙ Presheaf.stalkFunctor Ab.{u} (hW.fromSpec x) := by
  letI := Functor.initial_of_adjunction (hW.fromSpec.isOpenEmbedding.adjunctionNhds x)
  let a := (Functor.whiskeringLeft (OpenNhds x)ᵒᵖ (Spec Γ(P, W)).Opensᵒᵖ
    (ModuleCat.{u} Γ(P, W))).obj (OpenNhds.inclusion x).op
  let b := (Functor.whiskeringLeft (OpenNhds (hW.fromSpec x))ᵒᵖ P.Opensᵒᵖ Ab.{u}).obj
    (OpenNhds.inclusion (hW.fromSpec x)).op
  exact (Functor.isoWhiskerLeft (chartPresheaf hW ⋙ a)
    (preservesColimitNatIso (forget₂ (ModuleCat.{u} Γ(P, W)) Ab))) ≪≫
    (Functor.isoWhiskerLeft (PresheafOfModules.toPresheaf _ ⋙ b)
        (Functor.Final.colimIso (hW.fromSpec.isOpenEmbedding.functorNhds x).op))

open TopCat in
private lemma isIso_chartUnit_stalk (H : PM P) (x : Spec Γ(P, W)) :
    IsIso ((Presheaf.stalkFunctor (ModuleCat.{u} Γ(P, W)) x).map
      ((chartPresheaf hW).map (associatedUnit H))) := by
  let e := chartStalkNatIso hW x
  have h := e.hom.naturality (associatedUnit H)
  haveI : IsIso ((PresheafOfModules.toPresheaf (P.presheaf ⋙ forget₂ _ RingCat) ⋙
      Presheaf.stalkFunctor Ab.{u} (hW.fromSpec x)).map (associatedUnit H)) := by
    change IsIso ((Presheaf.stalkFunctor Ab.{u} (hW.fromSpec x)).map
      ((PresheafOfModules.toPresheaf _).map (associatedUnit H)))
    rw [associatedUnit_toPresheaf]
    exact Presheaf.stalkFunctor_map_unit_toSheafify_isIso _ _ _
  haveI : IsIso ((forget₂ (ModuleCat.{u} Γ(P, W)) Ab.{u}).map
      ((Presheaf.stalkFunctor _ x).map ((chartPresheaf hW).map (associatedUnit H)))) :=
    IsIso.of_isIso_fac_right h
  exact isIso_of_reflects_iso _ (forget₂ (ModuleCat.{u} Γ(P, W)) Ab.{u})

private abbrev tildeChart (H : PM P) :
    TopCat.Sheaf (ModuleCat.{u} Γ(P, W)) (Spec Γ(P, W)) :=
  modulesSpecToSheaf.obj (tilde (H.obj (op W)))

private def chartToTildeBasic (H : PM P) (hH : affineLocalizing H W) (f : Γ(P, W)) :
    ((chartPresheaf hW).obj H).obj (op (PrimeSpectrum.basicOpen f)) ≅
      (tildeChart H).obj.obj (op (PrimeSpectrum.basicOpen f)) := by
  letI := (localized_chartNumerator_iff hW H f).mpr (hH f)
  exact (IsLocalizedModule.linearEquiv (.powers f)
    (chartNumerator hW H (PrimeSpectrum.basicOpen f)).hom
    (tilde.toOpen (H.obj (op W)) (PrimeSpectrum.basicOpen f)).hom).toModuleIso

private lemma chartToTildeBasic_numerator (H : PM P) (hH : affineLocalizing H W) (f : Γ(P, W)) :
    chartNumerator hW H (PrimeSpectrum.basicOpen f) ≫ (chartToTildeBasic hW H hH f).hom =
      tilde.toOpen (H.obj (op W)) (PrimeSpectrum.basicOpen f) := by
  letI := (localized_chartNumerator_iff hW H f).mpr (hH f)
  ext x
  exact IsLocalizedModule.linearEquiv_apply (Submonoid.powers f) _ _ x

private def chartToTilde (H : PM P) (hH : affineLocalizing H W) :
    (chartPresheaf hW).obj H ⟶ (tildeChart H).obj :=
  TopCat.Sheaf.restrictHomEquivHom _ _ PrimeSpectrum.isBasis_basic_opens
    { app f := (chartToTildeBasic hW H hH f.unop).hom
      naturality {f g} i := by
        let b : op (PrimeSpectrum.basicOpen f.unop : (Spec Γ(P, W)).Opens) ⟶
            op (PrimeSpectrum.basicOpen g.unop : (Spec Γ(P, W)).Opens) :=
          (inducedFunctor (PrimeSpectrum.basicOpen (R := Γ(P, W)))).op.map i
        change ((chartPresheaf hW).obj H).map b ≫ (chartToTildeBasic hW H hH g.unop).hom =
          (chartToTildeBasic hW H hH f.unop).hom ≫ (tildeChart H).obj.map b
        let f₀ : Γ(P, W) := f.unop
        let g₀ : Γ(P, W) := g.unop
        letI := (localized_chartNumerator_iff hW H f₀).mpr (hH f₀)
        apply ModuleCat.hom_ext
        apply IsLocalizedModule.ext (.powers f₀)
          (chartNumerator hW H (PrimeSpectrum.basicOpen f.unop)).hom
        · rintro ⟨r, n, rfl⟩
          rw [map_pow]
          apply IsUnit.pow
          obtain ⟨m, a, ha⟩ : ∃ m, f₀ ∣ g₀ ^ m := by
            simpa only [Ideal.mem_radical_iff, Ideal.mem_span_singleton] using
              (PrimeSpectrum.basicOpen_le_basicOpen_iff _ _).mp b.unop.le
          refine ((Commute.isUnit_mul_iff (b := algebraMap Γ(P, W) _ a)
            (.map (.all _ _) _)).mp ?_).1
          rw [← map_mul, ← ha, map_pow]
          exact (tilde (H.obj (op W))).isUnit_algebraMap_end_of_le_basicOpen g₀ le_rfl
            |>.pow m
        · simp only [← ModuleCat.hom_comp, ← Category.assoc, chartNumerator_natural,
            chartToTildeBasic_numerator]
          exact congrArg ModuleCat.Hom.hom (tilde.toOpen_res (H.obj (op W)) _ _ b.unop).symm }

private lemma isIso_chartToTilde_basic (H : PM P) (hH : affineLocalizing H W) (f : Γ(P, W)) :
    IsIso ((chartToTilde hW H hH).app (op (PrimeSpectrum.basicOpen f))) := by
  rw [chartToTilde, TopCat.Sheaf.extend_hom_app]
  infer_instance

open TopCat in
private lemma isIso_chartToTilde_stalk (H : PM P) (hH : affineLocalizing H W)
    (x : Spec Γ(P, W)) :
    IsIso ((Presheaf.stalkFunctor _ x).map (chartToTilde hW H hH)) := by
  let hB := PrimeSpectrum.isBasis_basic_opens (R := Γ(P, W))
  have h (V : (Spec Γ(P, W)).Opens) (hV : V ∈ Set.range PrimeSpectrum.basicOpen) :
      Function.Bijective ((chartToTilde hW H hH).app (op V)) := by
    rcases hV with ⟨f, rfl⟩
    letI := isIso_chartToTilde_basic hW H hH f
    exact ConcreteCategory.bijective_of_isIso _
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨Presheaf.stalkFunctor_map_injective_of_isBasis hB (fun V hV => (h V hV).1) x, ?_⟩
  intro t
  obtain ⟨V, hxV, hV, s, rfl⟩ := Presheaf.exists_mem_germ_eq_of_isBasis hB (tildeChart H).obj x t
  obtain ⟨s', rfl⟩ := (h V hV).2 s
  exact ⟨_, Presheaf.stalkFunctor_map_germ_apply V x hxV _ s'⟩

open TopCat in
private lemma isIso_sheafificationLift {R : CommRingCat.{u}}
    {Y : TopCat.{u}} {A : Y.Presheaf (ModuleCat.{u} R)} {B : Y.Sheaf (ModuleCat.{u} R)}
    (f : A ⟶ B.obj) [∀ x : Y, IsIso ((Presheaf.stalkFunctor _ x).map f)] :
    IsIso (((CategoryTheory.sheafificationAdjunction (Opens.grothendieckTopology Y)
      (ModuleCat.{u} R)).homEquiv A B).symm f) := by
  let adj := CategoryTheory.sheafificationAdjunction (Opens.grothendieckTopology Y) (ModuleCat.{u} R)
  let g := (adj.homEquiv A B).symm f
  have hg : (adj.unit.app A) ≫ g.hom = f :=
    (adj.homEquiv_unit A B g).symm.trans ((adj.homEquiv A B).apply_symm_apply f)
  haveI (x : Y) : IsIso ((Presheaf.stalkFunctor _ x).map g.hom) := by
    letI := Presheaf.stalkFunctor_map_unit_toSheafify_isIso x _ A
    rw [← isIso_comp_left_iff ((Presheaf.stalkFunctor _ x).map (adj.unit.app A)),
      ← Functor.map_comp, hg]
    infer_instance
  exact Presheaf.isIso_of_stalkFunctor_map_iso g

private lemma affine_associated (H : PM P) (hH : affineLocalizing H W) :
    IsIso ((associated H).restrict hW.fromSpec).fromTildeΓ ∧
      IsIso ((associatedUnit H).app (op W)) := by
  let Y : TopCat := Spec Γ(P, W)
  let A := (chartPresheaf hW).obj H
  let B := tildeChart (W := W) H
  let C := modulesSpecToSheaf.obj ((associated H).restrict hW.fromSpec)
  let φ : A ⟶ B.obj := chartToTilde hW H hH
  let ψ : A ⟶ C.obj := (chartPresheaf hW).map (associatedUnit H)
  let adj := CategoryTheory.sheafificationAdjunction (Opens.grothendieckTopology Y)
    (ModuleCat.{u} Γ(P, W))
  let a := (adj.homEquiv A B).symm φ
  let b := (adj.homEquiv A C).symm ψ
  haveI (x : Y) := isIso_chartToTilde_stalk hW H hH x
  haveI (x : Y) := isIso_chartUnit_stalk hW H x
  haveI : IsIso a := isIso_sheafificationLift φ
  haveI : IsIso b := isIso_sheafificationLift ψ
  let e : B ≅ C := (asIso a).symm ≪≫ asIso b
  have hψ : φ ≫ e.hom.hom = ψ := by
    have ha : adj.unit.app A ≫ a.hom = φ :=
      (adj.homEquiv_unit A B a).symm.trans ((adj.homEquiv A B).apply_symm_apply φ)
    have hb : adj.unit.app A ≫ b.hom = ψ :=
      (adj.homEquiv_unit A C b).symm.trans ((adj.homEquiv A C).apply_symm_apply ψ)
    rw [← ha, ← hb, Category.assoc]
    change adj.unit.app A ≫ (CategoryTheory.sheafToPresheaf _ _).map
      (a ≫ e.hom) = adj.unit.app A ≫ b.hom
    simp [e]
  have h1 := isIso_chartToTilde_basic hW H hH 1
  have hb1 : (PrimeSpectrum.basicOpen (1 : Γ(P, W)) : (Spec Γ(P, W)).Opens) = ⊤ :=
    PrimeSpectrum.basicOpen_one
  rw [hb1] at h1
  letI : IsIso (φ.app (op ⊤)) := h1
  have hψtop : IsIso (ψ.app (op ⊤)) := by
    rw [← hψ, NatTrans.comp_app]
    infer_instance
  refine ⟨(isIso_fromTildeΓ_iff_isLocalizing _).mpr
    (isLocalizing_of_iso e (isLocalizing_tilde _)), ?_⟩
  have htop : chartImage hW ⊤ = W :=
    hW.fromSpec.image_top_eq_opensRange.trans hW.opensRange_fromSpec
  rw [ConcreteCategory.isIso_iff_bijective] at hψtop ⊢
  change Function.Bijective ((associatedUnit H).app (op (chartImage hW ⊤))) at hψtop
  exact htop ▸ hψtop

end Affine

section Stalks

open TopCat
open ModuleCat

private abbrev abPresheaf (H : PM P) : (P : TopCat).Presheaf Ab.{u} := H.presheaf

private abbrev stalkObj (H : PM P) (x : P) : ModuleCat.{u} (P.presheaf.stalk x) :=
  letI := PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
    (R := P.presheaf) H x
  ModuleCat.of (P.presheaf.stalk x) ((abPresheaf H).stalk x)

variable {W : P.Opens} {x : P} (hx : x ∈ W)

private abbrev germRing := (P.presheaf.germ W x hx).hom

private def germLinear (H : PM P) :
    H.obj (op W) ⟶ (ModuleCat.restrictScalars (germRing hx)).obj (stalkObj H x) :=
  ModuleCat.ofHom (X := H.obj (op W))
    (Y := (ModuleCat.restrictScalars (germRing hx)).obj (stalkObj H x))
    { toFun := fun m => (abPresheaf H).germ W x hx m
      map_add' := fun m n => ((abPresheaf H).germ W x hx).hom.map_add m n
      map_smul' := fun r m => PresheafOfModules.germ_smul (R := P.presheaf) H x W hx r m }

private lemma mem_primeCompl_iff_basicOpen (hW : IsAffineOpen W) (f : Γ(P, W)) :
    f ∈ (hW.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl ↔ x ∈ P.basicOpen f := by
  have hh := hW.fromSpec_primeIdealOf ⟨x, hx⟩
  change hW.primeIdealOf ⟨x, hx⟩ ∈ PrimeSpectrum.basicOpen f ↔ _
  rw [← hW.fromSpec_image_basicOpen]
  have he : hW.fromSpec (hW.primeIdealOf ⟨x, hx⟩) ∈
      hW.fromSpec ''ᵁ (PrimeSpectrum.basicOpen f : (Spec Γ(P, W)).Opens) ↔ _ :=
    hW.fromSpec.isOpenEmbedding.injective.mem_set_image
  exact (hh ▸ he).symm

private lemma localized_germ (hW : IsAffineOpen W) (H : PM P)
    (hH : affineLocalizing H W) :
    IsLocalizedModule (hW.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl (germLinear hx H).hom := by
  let R := Γ(P, W)
  let B := P.presheaf.stalk x
  let S := (hW.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
  letI : Algebra R B := P.presheaf.algebra_section_stalk ⟨x, hx⟩
  letI : IsLocalization S B := hW.isLocalization_stalk ⟨x, hx⟩
  let M := (ModuleCat.restrictScalars (germRing hx)).obj (stalkObj H x)
  letI : Module B M := inferInstanceAs (Module B (stalkObj H x))
  letI : IsScalarTower R B M := IsScalarTower.of_compHom R B (stalkObj H x)
  refine ⟨?_, ?_, ?_⟩
  · intro s
    change IsUnit (algebraMap R (Module.End R M) s)
    rw [← (Algebra.lsmul R (A := B) R M).commutes]
    exact (IsLocalization.map_units B s).map _
  · intro y
    obtain ⟨V, hxV, z, hzy⟩ := (abPresheaf H).exists_germ_eq y
    obtain ⟨f, hfV, hxf⟩ := hW.exists_basicOpen_le ⟨x, hxV⟩ hx
    let z' : H.obj (op (P.basicOpen f)) := H.map (homOfLE hfV).op z
    have hz' : (abPresheaf H).germ (P.basicOpen f) x hxf z' = y :=
      ((abPresheaf H).germ_res_apply (homOfLE hfV) x hxf z).trans hzy
    letI := hH f
    obtain ⟨⟨n, s⟩, hs⟩ := IsLocalizedModule.surj (.powers f) (H.map (basicMap f)).hom z'
    have hsub : Submonoid.powers f ≤ S := Submonoid.powers_le.mpr
      ((mem_primeCompl_iff_basicOpen hx hW f).mpr hxf)
    refine ⟨⟨n, ⟨s, hsub s.property⟩⟩, ?_⟩
    change P.presheaf.germ W x hx (s : R) • (y : stalkObj H x) =
      (abPresheaf H).germ W x hx n
    calc
      _ = (abPresheaf H).germ (P.basicOpen f) x hxf
        (P.presheaf.map (basicMap f) (s : R) • z') := by
          rw [PresheafOfModules.germ_smul (R := P.presheaf) H,
            P.presheaf.germ_res_apply', hz']
      _ = (abPresheaf H).germ W x hx n := by
        let K := (ModuleCat.restrictScalars (resRing (basicMap f))).obj
          (H.obj (op (P.basicOpen f)))
        have hs' := congrArg (fun z : K => (abPresheaf H).germ (P.basicOpen f) x hxf z) hs
        exact hs'.trans ((abPresheaf H).germ_res_apply (homOfLE (P.basicOpen_le f)) x hxf n)
  · intro a b hab
    change (abPresheaf H).germ W x hx a = (abPresheaf H).germ W x hx b at hab
    obtain ⟨V, hxV, i, j, hij⟩ := (abPresheaf H).germ_eq x hx hx _ _ hab
    obtain ⟨f, hfV, hxf⟩ := hW.exists_basicOpen_le ⟨x, hxV⟩ hx
    have heq : (H.map (basicMap f)).hom a = (H.map (basicMap f)).hom b := by
      have he := congrArg (fun z => (abPresheaf H).map (homOfLE hfV).op z) hij
      have ei := (abPresheaf H).map_comp i.op (homOfLE hfV).op
      have ej := (abPresheaf H).map_comp j.op (homOfLE hfV).op
      rw [show i.op ≫ (homOfLE hfV).op = basicMap f from Subsingleton.elim _ _] at ei
      rw [show j.op ≫ (homOfLE hfV).op = basicMap f from Subsingleton.elim _ _] at ej
      exact (ConcreteCategory.congr_hom ei a).trans (he.trans (ConcreteCategory.congr_hom ej b).symm)
    letI := hH f
    obtain ⟨s, hs⟩ := IsLocalizedModule.exists_of_eq (S := .powers f) (f := (H.map (basicMap f)).hom) heq
    have hsub : Submonoid.powers f ≤ S := Submonoid.powers_le.mpr
      ((mem_primeCompl_iff_basicOpen hx hW f).mpr hxf)
    exact ⟨⟨s, hsub s.property⟩, hs⟩

private def stalkBaseChangeEquiv (hW : IsAffineOpen W) (H : PM P)
    (hH : affineLocalizing H W) :
    letI := P.presheaf.algebra_section_stalk ⟨x, hx⟩
    P.presheaf.stalk x ⊗[Γ(P, W)] (H.obj (op W)) ≃ₗ[P.presheaf.stalk x] (stalkObj H x) := by
  let R := Γ(P, W)
  let B := P.presheaf.stalk x
  letI : Algebra R B := P.presheaf.algebra_section_stalk ⟨x, hx⟩
  let I := (hW.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
  letI : IsLocalization I B := hW.isLocalization_stalk ⟨x, hx⟩
  let M := (ModuleCat.restrictScalars (germRing hx)).obj (stalkObj H x)
  letI : Module B M := inferInstanceAs (Module B (stalkObj H x))
  letI : IsScalarTower R B M := IsScalarTower.of_compHom R B (stalkObj H x)
  letI := localized_germ hx hW H hH
  exact (IsLocalizedModule.isBaseChange I B (germLinear hx H).hom).equiv

end Stalks

open Specs.SchemeFoundations.AffineModuleOperations (sectionsOn)
open CommutativeAlgebraNotes.Intersection.IsolatedTorSupport (flatTorBaseChangeEquiv tor_finite)
open private torCongr from MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.Intersection.EqualCharacteristicIntersection

/-- The sheafification of the objectwise Tor presheaf is coherent and computes Tor
over the rings of affine sections and over the local rings of the scheme. -/
theorem existsTorSheaf : Specs.SchemeFoundations.CoherentTorSheaves.ExistsTorSheaf.{u} := by
  intro P hP F G q hF hG
  let H := torPresheaf F.val G.val q
  let T := associated H
  have hF' := (SchemeFoundations.CoherentModules.coherent_iff_finite_affine_sections P F).mp hF
  have hG' := (SchemeFoundations.CoherentModules.coherent_iff_finite_affine_sections P G).mp hG
  have hFl (W : P.Opens) (hW : IsAffineOpen W) : affineLocalizing F.val W :=
    affineLocalizing_of_assoc hW F (hF' W hW).1
  have hGl (W : P.Opens) (hW : IsAffineOpen W) : affineLocalizing G.val W :=
    affineLocalizing_of_assoc hW G (hG' W hW).1
  have hA (W : P.Opens) (hW : IsAffineOpen W) :
      IsIso (T.restrict hW.fromSpec).fromTildeΓ ∧ IsIso ((associatedUnit H).app (op W)) :=
    affine_associated hW H (torPresheaf_affineLocalizing hW _ _ _ (hFl W hW) (hGl W hW))
  have e (W : P.Opens) (hW : IsAffineOpen W) :
      Nonempty (((sectionsOn P W).obj T) ≃ₗ[Γ(P, W)]
        (Tor ((sectionsOn P W).obj F) ((sectionsOn P W).obj G) q)) := by
    letI := (hA W hW).2
    let ew : ((sectionsOn P W).obj T) ≃ₗ[Γ(P, W)] (H.obj (op W)) :=
      (asIso ((associatedUnit H).app (op W))).symm.toLinearEquiv
    exact ⟨ew.trans (sectionsTorEquiv F.val G.val (op W) q)⟩
  refine ⟨T, (SchemeFoundations.CoherentModules.coherent_iff_finite_affine_sections P T).mpr
    (fun W hW => ⟨(hA W hW).1, ?_⟩), e, ?_⟩
  · letI : IsNoetherianRing Γ(P, W) := IsLocallyNoetherian.component_noetherian ⟨W, hW⟩
    letI := (hF' W hW).2
    letI := (hG' W hW).2
    letI := tor_finite ((sectionsOn P W).obj F) ((sectionsOn P W).obj G) q
    exact Module.Finite.equiv (e W hW).some.symm
  · intro x
    let W := (P.affineCover.f (P.affineCover.idx x)).opensRange
    let hW : IsAffineOpen W := isAffineOpen_opensRange _
    have hx : x ∈ W := P.affineCover.covers x
    let B := P.presheaf.stalk x
    letI : Algebra Γ(P, W) B := P.presheaf.algebra_section_stalk ⟨x, hx⟩
    letI := hW.isLocalization_stalk ⟨x, hx⟩
    letI := IsLocalization.flat B (hW.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
    let eF := stalkBaseChangeEquiv hx hW F.val (hFl W hW)
    let eG := stalkBaseChangeEquiv hx hW G.val (hGl W hW)
    let eT := stalkBaseChangeEquiv hx hW T.val (affineLocalizing_of_assoc hW T (hA W hW).1)
    let e₁ := TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl B B) (e W hW).some
    let e₂ := flatTorBaseChangeEquiv (R := Γ(P, W)) (S := B) ((sectionsOn P W).obj F) ((sectionsOn P W).obj G)
      (evaluatedResolution F.val (op W)) (evaluatedResolution_projective F.val (op W)) q
    exact ⟨eT.symm.trans (e₁.trans (e₂.trans (torCongr (A := B) (M' := stalkObj F.val x) (N' := stalkObj G.val x) eF eG q)))⟩

end SchemeFoundations.CoherentTorSheaves
