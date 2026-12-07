import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.LocallyFreeDualTensorHom
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSheafHomResolutions
import Batteries.Tactic.OpenPrivate

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory
open scoped TensorProduct
open CochainComplex.HomComplex
open SchemeFoundations.LineBundleSpecs
open Specs.SchemeFoundations.DerivedSheafHom
open Specs.SchemeFoundations.LocallyFreeDualTensorHom

universe u

namespace SchemeFoundations.LocallyFreeDualTensorHom

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option linter.style.haveILetI false
attribute [local instance] Abelian.hasFiniteBiproducts

variable {X Y : Scheme.{u}}

open private coefficient coefficient_exact hom_zero_source
  hom_map_comp hom_map_zero_left hom_map_id map_on_section
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSheafHomResolutions

private abbrev resolutionMaps (H : InternalMaps.{u}) :
    Specs.SchemeFoundations.DerivedSheafHomResolutions.InternalMaps.{u} :=
  ⟨H.map, H.app⟩

private abbrev singleTermIso (M : X.Modules) :=
  HomologicalComplex.singleObjXSelf (.up ℤ) 0 M

private def precomposeIso (H : InternalMaps.{u}) {M M' : X.Modules} (e : M ≅ M')
    (N : X.Modules) : internalHom M N ≅ internalHom M' N where
  hom := H.map e.inv (𝟙 N)
  inv := H.map e.hom (𝟙 N)
  hom_inv_id := by
    change (resolutionMaps H).map e.inv (𝟙 N) ≫ (resolutionMaps H).map e.hom (𝟙 N) = _
    rw [hom_map_comp, e.hom_inv_id, Category.comp_id, hom_map_id]
  inv_hom_id := by
    change (resolutionMaps H).map e.hom (𝟙 N) ≫ (resolutionMaps H).map e.inv (𝟙 N) = _
    rw [hom_map_comp, e.inv_hom_id, Category.comp_id, hom_map_id]

private def singleProjectionIso {H : InternalMaps.{u}} (S : SignedModel H)
    (M : X.Modules) (K : Complex X) (r : ℤ) :
    (totalObj S (singleComplex M) K).X r ≅ internalHom ((singleComplex M).X 0) (K.X r) := by
  classical
  let P (t : Triplet r) := internalHom ((singleComplex M).X t.p) (K.X t.q)
  let t₀ : Triplet r := ⟨0, r, zero_add r⟩
  let k (t : Triplet r) : P t₀ ⟶ P t :=
    if h : t₀ = t then eqToHom (congrArg P h) else 0
  let e : (∏ᶜ P) ≅ P t₀ := {
    hom := Pi.π P t₀
    inv := Pi.lift k
    hom_inv_id := by
      apply Pi.hom_ext
      intro t
      by_cases ht : t₀ = t
      · subst t
        simp [k]
      · have hp : t.p ≠ 0 := by
          obtain ⟨p, q, hq⟩ := t
          intro hp
          change p = 0 at hp
          subst p
          have hqr : q = r := hq.symm.trans (zero_add r)
          exact ht (by cases hqr; rfl)
        exact (hom_zero_source (resolutionMaps H)
          (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 M t.p hp) (K.X t.q)).eq_of_tgt _ _
    inv_hom_id := by simp [k] }
  exact S.degreeIso (singleComplex M) K r ≪≫ e

private def rowIso {H : InternalMaps.{u}} (S : SignedModel H) (M : X.Modules)
    {F : X.Modules ⥤ X.Modules} (C : HomFunctorComparison H M F) (K : Complex X)
    (r : ℤ) : (totalObj S (singleComplex M) K).X r ≅ F.obj (K.X r) :=
  singleProjectionIso S M K r ≪≫ precomposeIso H (singleTermIso M) (K.X r) ≪≫
    (C.objIso (K.X r)).symm

private lemma rowIso_hom {H : InternalMaps.{u}} (S : SignedModel H) (M : X.Modules)
    {F : X.Modules ⥤ X.Modules} (C : HomFunctorComparison H M F) (K : Complex X)
    (r : ℤ) : (rowIso S M C K r).hom =
    (S.degreeIso (singleComplex M) K r).hom ≫ Pi.π _ ⟨0, r, zero_add r⟩ ≫
      H.map (singleTermIso M).inv (𝟙 (K.X r)) ≫ (C.objIso (K.X r)).inv := by
  simp only [rowIso, singleProjectionIso, precomposeIso, Iso.trans_hom, Category.assoc, Iso.symm_hom]

private lemma internalMap_zero_left (H : InternalMaps.{u})
    {A A' B B' : X.Modules} (b : B ⟶ B') : H.map (0 : A' ⟶ A) b = 0 :=
  hom_map_zero_left (resolutionMaps H) b

/-- Internal Hom out of a complex in degree zero is the termwise coefficient functor. -/
def singleHomModel : SingleHomModelType.{u} := by
  intro H S X M F _ C K
  let A := singleComplex M
  let e := singleTermIso M
  have hd (s : ℤ) : A.d 0 s = 0 := HomologicalComplex.single_obj_d _ _ _ _ _
  have differential (r s : ℤ) (h : r + 1 = s) :
      (totalObj S A K).d r s ≫ ((S.degreeIso A K s).hom ≫ Pi.π _ ⟨0, s, zero_add s⟩) =
        ((S.degreeIso A K r).hom ≫ Pi.π _ ⟨0, r, zero_add r⟩) ≫ H.map (𝟙 _) (K.d r s) := by
    have hh := S.differential A K r s h 0 s (zero_add s)
    dsimp only at hh
    let term (q : ℤ) (hq : 0 + r = q) :=
      ((S.degreeIso A K r).hom ≫ Pi.π _ ⟨0, q, hq⟩) ≫ H.map (𝟙 (A.X 0)) (K.d q s)
    have hterm (q : ℤ) (hq : 0 + r = q) : term (0 + r) rfl = term q hq := by
      subst q
      rfl
    refine Eq.trans ?_ (hterm r (zero_add r))
    simpa only [hd, internalMap_zero_left, comp_zero, smul_zero, add_zero, term] using hh
  let E : totalObj S A K ≅ (F.mapHomologicalComplex (.up ℤ)).obj K :=
    HomologicalComplex.Hom.isoOfComponents (rowIso S M C K) (by
      intro r s hrs
      have h : r + 1 = s := hrs
      change (rowIso S M C K r).hom ≫ F.map (K.d r s) =
        (totalObj S A K).d r s ≫ (rowIso S M C K s).hom
      apply (cancel_mono (C.objIso (K.X s)).hom).mp
      simp only [rowIso_hom, Category.assoc, C.homMap, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
        Category.comp_id]
      rw [reassoc_of% (differential r s h)]
      have he :
          (resolutionMaps H).map e.inv (𝟙 (K.X r)) ≫
              (resolutionMaps H).map (𝟙 M) (K.d r s) =
            (resolutionMaps H).map (𝟙 (A.X 0)) (K.d r s) ≫
              (resolutionMaps H).map e.inv (𝟙 (K.X s)) := by
        have hl := hom_map_comp (resolutionMaps H) e.inv (𝟙 M)
          (𝟙 (K.X r)) (K.d r s)
        have hr := hom_map_comp (resolutionMaps H) (𝟙 (A.X 0)) e.inv
          (K.d r s) (𝟙 (K.X s))
        exact (by simpa only [Category.id_comp] using hl :
          _ = (resolutionMaps H).map e.inv (K.d r s)).trans
          (by simpa only [Category.comp_id] using hr.symm)
      let π := (S.degreeIso A K r).hom ≫ Pi.π _ ⟨0, r, zero_add r⟩
      simpa only [π, Category.assoc] using congrArg (π ≫ ·) he)
  refine ⟨E, fun r => ?_⟩
  change (rowIso S M C K r).hom ≫ (C.objIso (K.X r)).hom = _
  simp only [rowIso_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]

open private tensorPresheafDesc homOn_ext homOnFromSection
  homPresheafUnitIso homPresheafMap homPresheafCongr homPresheafIso extendPresheaf extendPresheaf_fac
  sheafify sheafifyAdj sheafifyCounitIso isIso_of_locally_app restrictPresheaf restrictPresheafTensorIso
  restrictHomPresheafIso restrict_associated_map_isIso
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

local instance {T : Scheme.{u}} : MonoidalCategory T.PresheafOfModules :=
  PresheafOfModulesOfCommRing.monoidalCategory (R := T.presheaf)

/-- A dual section acts by multiplying a section of the coefficient sheaf by its values. -/
private def pairOn {M N : X.Modules} {U : X.Opens}
    (a : HomOn M (unit X) U) (t : Γ(N, U)) : HomOn M N U :=
  ⟨a.val ≫ (homOnFromSection N U t).val, fun V r s => by
    change (homOnFromSection N U t).val.apply V (a.val.apply V (r • s)) = _
    rw [a.map_smul, HomOn.map_smul]
    rfl⟩

private lemma pairOn_apply {M N : X.Modules} {U : X.Opens}
    (a : HomOn M (unit X) U) (t : Γ(N, U)) (V : Over U) (s : Γ(M, V.left)) :
    (pairOn a t).val.apply V s = (show Γ(X, V.left) from a.val.apply V s) •
      N.presheaf.map V.hom.op t := rfl

private def dualTensorPresheaf (M N : X.Modules) :
    homPresheaf M (unit X) ⊗ N.val ⟶ homPresheaf M N :=
  tensorPresheafDesc (fun U => {
    toFun := fun a => {
      toFun := pairOn (U := U.unop) a
      map_add' := fun t₁ t₂ => homOn_ext fun V s => by
        simp only [pairOn_apply, map_add, smul_add]
        rfl
      map_smul' := fun r t => homOn_ext fun V s => by
        change (_ : Γ(X, V.left)) • N.presheaf.map V.hom.op (r • t) =
          (X.presheaf.map V.hom.op r : Γ(X, V.left)) • (pairOn a t).val.apply V s
        rw [N.map_smul, pairOn_apply, smul_comm]
        rfl }
    map_add' := fun a b => LinearMap.ext fun t => homOn_ext fun V s => by
      change ((show Γ(X, V.left) from a.val.apply V s) +
        (show Γ(X, V.left) from b.val.apply V s)) • N.presheaf.map V.hom.op t = _
      rw [add_smul]
      rfl
    map_smul' := fun r a => LinearMap.ext fun t => homOn_ext fun V s => by
      change ((X.presheaf.map V.hom.op r : Γ(X, V.left)) *
        (show Γ(X, V.left) from a.val.apply V s)) • N.presheaf.map V.hom.op t = _
      rw [mul_smul]
      rfl }) (by
    intro U V i a t
    apply homOn_ext
    intro W s
    change (show Γ(X, W.left) from a.val.apply ((Over.map i.unop).obj W) s) •
        N.presheaf.map (W.hom ≫ i.unop).op t =
      (show Γ(X, W.left) from a.val.apply ((Over.map i.unop).obj W) s) •
        N.presheaf.map W.hom.op (N.presheaf.map i t)
    rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
    rfl)

private lemma dualTensorPresheaf_app (M N : X.Modules) (U : X.Opens)
    (a : HomOn M (unit X) U) (t : Γ(N, U)) :
    (dualTensorPresheaf M N).app (op U) (a ⊗ₜ[Γ(X, U)] t) = pairOn a t := rfl

private def evaluationHom (M N : X.Modules) : tensor (dual M) N ⟶ internalHom M N :=
  extendPresheaf (((homPresheafIso M (unit X)).inv ⊗ₘ 𝟙 N.val) ≫
    dualTensorPresheaf M N ≫ homToSheaf M N)

private lemma evaluationHom_section (M N : X.Modules) (U : X.Opens)
    (a : HomOn M (unit X) U) (t : Γ(N, U)) :
    (evaluationHom M N).app U
      (tensorSection (dual M) N U ((homToSheaf M (unit X)).app (op U) a) t) =
      (homToSheaf M N).app (op U) (pairOn a t) := by
  let f := ((homPresheafIso M (unit X)).inv ⊗ₘ 𝟙 N.val) ≫
    dualTensorPresheaf M N ≫ homToSheaf M N
  have h := extendPresheaf_fac f
  let z := (homToSheaf M (unit X)).app (op U) a
  have hh : (homPresheafIso M (unit X)).inv.app (op U) z = a :=
    congr($((homPresheafIso M (unit X)).hom_inv_id).app (op U) a)
  have ht := congr($(h).app (op U) (z ⊗ₜ[Γ(X, U)] t))
  refine ht.trans ?_
  change (homToSheaf M N).app (op U)
    ((dualTensorPresheaf M N).app (op U)
      ((homPresheafIso M (unit X)).inv.app (op U) z ⊗ₜ[Γ(X, U)] t)) = _
  rw [hh, dualTensorPresheaf_app]

private def homPresheafFunctor (N : X.Modules) : X.Modulesᵒᵖ ⥤ X.PresheafOfModules where
  obj M := homPresheaf M.unop N
  map f := homPresheafMap f.unop (𝟙 N)
  map_id _ := by
    ext U a
    apply homOn_ext
    intro V s
    rfl
  map_comp _ _ := by
    ext U a
    apply homOn_ext
    intro V s
    rfl

private instance (N : X.Modules) : (homPresheafFunctor N).Additive where
  map_add := by
    intro A B f g
    ext U a
    apply homOn_ext
    intro V s
    change a.val.apply V (f.unop.app V.left s + g.unop.app V.left s) = _
    exact map_add (ConcreteCategory.hom (C := Ab.{u}) (a.val.app (op V))) _ _

private abbrev presheafTensorRight (P : X.PresheafOfModules) : X.PresheafOfModules ⥤
    X.PresheafOfModules := (tensoringRight X.PresheafOfModules).obj P

private instance (P : X.PresheafOfModules) : (presheafTensorRight P).Additive where
  map_add := by
    intro A B f g
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro a b
    change (f.app U a + g.app U a) ⊗ₜ[Γ(X, U.unop)] b =
      f.app U a ⊗ₜ[Γ(X, U.unop)] b + g.app U a ⊗ₜ[Γ(X, U.unop)] b
    exact TensorProduct.add_tmul _ _ _

private def presheafEvaluation (N : X.Modules) :
    homPresheafFunctor (unit X) ⋙ presheafTensorRight N.val ⟶ homPresheafFunctor N where
  app A := dualTensorPresheaf A.unop N
  naturality := by
    intro A B f
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro a t
    apply homOn_ext
    intro V s
    rfl

private lemma dualTensorPresheaf_unit (N : X.Modules) :
    IsIso (dualTensorPresheaf (unit X) N) := by
  let e := MonoidalCategory.tensorIso (homPresheafUnitIso (unit X)) (Iso.refl N.val) ≪≫
    (λ_ (show X.PresheafOfModules from N.val))
  have h : dualTensorPresheaf (unit X) N ≫ (homPresheafUnitIso N).hom = e.hom := by
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro a t
    change (show Γ(X, U.unop) from a.val.apply (Over.mk (𝟙 U.unop)) (1 : Γ(X, U.unop))) •
      N.presheaf.map (𝟙 U.unop).op t =
        (show Γ(X, U.unop) from a.val.apply (Over.mk (𝟙 U.unop)) (1 : Γ(X, U.unop))) • t
    simp
  rw [← isIso_comp_right_iff _ (homPresheafUnitIso N).hom, h]
  infer_instance

open private freeBiproduct from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSheafHomResolutions

private lemma dualTensorPresheaf_free (N : X.Modules) (ι : Type u) [Fintype ι] :
    IsIso (dualTensorPresheaf (SheafOfModules.free (R := X.ringCatSheaf) ι) N) := by
  classical
  let F := homPresheafFunctor (unit X) ⋙ presheafTensorRight N.val
  let G := homPresheafFunctor N
  let η : F ⟶ G := presheafEvaluation N
  let B := ⨁ (fun _ : ι => unit X)
  let j (i : ι) : unit X ⟶ B := biproduct.ι (fun _ : ι => unit X) i
  let p (i : ι) : B ⟶ unit X := biproduct.π (fun _ : ι => unit X) i
  letI : IsIso (η.app (op (unit X))) := dualTensorPresheaf_unit N
  let g := ∑ i, G.map (j i).op ≫ inv (η.app (op (unit X))) ≫ F.map (p i).op
  have h (i : ι) : η.app (op B) ≫ G.map (j i).op =
      F.map (j i).op ≫ η.app (op (unit X)) :=
    (η.naturality (j i).op).symm
  have h' (i : ι) : F.map (p i).op ≫ η.app (op B) =
      η.app (op (unit X)) ≫ G.map (p i).op := η.naturality (p i).op
  have hb : (∑ i, (p i ≫ j i).op) = 𝟙 (op B) := by
    rw [← CategoryTheory.op_sum, biproduct.total]
    rfl
  letI : IsIso (η.app (op B)) := ⟨⟨g, by
    simp only [g, Preadditive.comp_sum, reassoc_of% (h _), IsIso.hom_inv_id_assoc,
      ← F.map_comp, ← op_comp, ← F.map_sum, hb, F.map_id], by
    simp only [g, Preadditive.sum_comp, Category.assoc, h', IsIso.inv_hom_id_assoc,
      ← G.map_comp, ← op_comp, ← G.map_sum, hb, G.map_id]⟩⟩
  let e := freeBiproduct X ι
  change IsIso (η.app (op (SheafOfModules.free ι)))
  rw [← isIso_comp_left_iff (F.map e.hom.op), η.naturality]
  infer_instance

private lemma dualTensorPresheaf_restrict (f : X ⟶ Y) [IsOpenImmersion f]
    (M N : Y.Modules) (ι : Type u) [Fintype ι]
    (frame : M.restrict f ≅ SheafOfModules.free (R := X.ringCatSheaf) ι) :
    IsIso ((restrictPresheaf f).map (dualTensorPresheaf M N)) := by
  let R := restrictPresheaf f
  let E := restrictPresheafTensorIso f (homPresheaf M (unit Y)) N.val
  let J := restrictHomPresheafIso f M N
  let e := restrictHomPresheafIso f M (unit Y) ≪≫
    homPresheafCongr (Iso.refl (M.restrict f)) (Scheme.Modules.restrictUnitIso f)
  let D := MonoidalCategory.tensorIso e (Iso.refl (N.restrict f).val)
  have h : E.hom ≫ R.map (dualTensorPresheaf M N) ≫ J.hom =
      D.hom ≫ dualTensorPresheaf (M.restrict f) (N.restrict f) := by
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro a t
    apply homOn_ext
    intro V s
    let W := (Over.post (X := U.unop) f.opensFunctor).obj V
    let r : Γ(Y, f ''ᵁ V.left) := (show HomOn M (unit Y) (f ''ᵁ U.unop) from a).val.apply W s
    let z : Γ(N, f ''ᵁ V.left) := N.presheaf.map W.hom.op t
    change r • z = (f.appIso V.left).inv ((f.appIso V.left).hom r) • z
    rw [show (f.appIso V.left).inv ((f.appIso V.left).hom r) = r from
      congr($((f.appIso V.left).hom_inv_id) r)]
  let η := presheafEvaluation (N.restrict f)
  haveI : IsIso (η.app (op (SheafOfModules.free (R := X.ringCatSheaf) ι))) :=
    dualTensorPresheaf_free _ ι
  haveI : IsIso (dualTensorPresheaf (M.restrict f) (N.restrict f)) := by
    change IsIso (η.app (op (M.restrict f)))
    rw [← isIso_comp_right_iff _ ((homPresheafFunctor (N.restrict f)).map frame.inv.op),
      ← η.naturality]
    infer_instance
  rw [← isIso_comp_right_iff _ J.hom, ← isIso_comp_left_iff E.hom, h]
  infer_instance

private lemma evaluationHom_isIso (M N : X.Modules) (hM : IsFiniteLocallyFree M) :
    IsIso (evaluationHom M N) := by
  apply isIso_of_locally_app
  intro x
  obtain ⟨U, hx, n, ⟨frame⟩⟩ := hM x
  let f := U.ι
  let R := restrictPresheaf f
  let J := Scheme.Modules.restrictFunctor f
  let a := (homPresheafIso M (unit X)).inv ⊗ₘ 𝟙 N.val
  let b := dualTensorPresheaf M N
  let c := homToSheaf M N
  letI : IsIso a := inferInstanceAs
    (IsIso (MonoidalCategory.tensorIso (homPresheafIso M (unit X)).symm (Iso.refl N.val)).hom)
  letI : IsIso c := LineBundles.homSections X M N
  letI : IsIso (R.map b) := dualTensorPresheaf_restrict f M N (ULift.{u} (Fin n)) frame
  letI : IsIso (R.map (a ≫ b ≫ c)) := by
    simp only [Functor.map_comp]
    infer_instance
  haveI : IsIso (J.map ((sheafify X).map (a ≫ b ≫ c))) :=
    restrict_associated_map_isIso f _
  have he : evaluationHom M N =
      (sheafify X).map (a ≫ b ≫ c) ≫ (sheafifyAdj X).counit.app (internalHom M N) :=
    Adjunction.homEquiv_counit _ _ _ _
  letI : IsIso ((sheafifyAdj X).counit.app (internalHom M N)) :=
    (sheafifyCounitIso (internalHom M N)).isIso_hom
  have hJ : IsIso (J.map (evaluationHom M N)) := by
    rw [he, Functor.map_comp]
    infer_instance
  refine ⟨U, hx, fun V hV => ?_⟩
  let W := U.ι ⁻¹ᵁ V
  have hW : U.ι ''ᵁ W = V := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, U.opensRange_ι, inf_eq_right.mpr hV]
  rw [← hW]
  exact (Scheme.Modules.Hom.isIso_iff_isIso_app (φ := J.map (evaluationHom M N))).mp hJ W

private lemma evaluationHom_naturality (H : InternalMaps.{u}) (M : X.Modules)
    {N N' : X.Modules} (f : N ⟶ N') :
    (tensorLeft (dual M)).map f ≫ evaluationHom M N' =
      evaluationHom M N ≫ H.map (𝟙 M) f := by
  apply LineBundles.tensor_hom_ext
  intro U a t
  letI : IsIso (homToSheaf M (unit X)) := LineBundles.homSections X M (unit X)
  let E := (PresheafOfModules.evaluation X.ringCatSheaf.obj (op U)).mapIso
    (asIso (homToSheaf M (unit X)))
  obtain ⟨v, rfl⟩ : ∃ v : HomOn M (unit X) U, (homToSheaf M (unit X)).app (op U) v = a :=
    E.toLinearEquiv.surjective a
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  change (evaluationHom M N').app U
      ((LineBundles.tensorMap (𝟙 (dual M)) f).app U
        (tensorSection _ _ U ((homToSheaf M (unit X)).app (op U) v) t)) =
    ((resolutionMaps H).map (𝟙 M) f).app U
      ((evaluationHom M N).app U (tensorSection _ _ U ((homToSheaf M (unit X)).app (op U) v) t))
  rw [LineBundles.tensorMap_section]
  change (evaluationHom M N').app U
      (tensorSection _ _ U ((homToSheaf M (unit X)).app (op U) v) (f.app U t)) = _
  rw [evaluationHom_section, evaluationHom_section, map_on_section]
  congr 1
  apply homOn_ext
  intro V s
  change (show Γ(X, V.left) from v.val.apply V s) •
      N'.presheaf.map V.hom.op (f.app U t) =
    f.app V.left ((show Γ(X, V.left) from v.val.apply V s) • N.presheaf.map V.hom.op t)
  rw [Scheme.Modules.Hom.app_smul]
  exact congrArg (_ • ·) (PresheafOfModules.naturality_apply f.val V.hom.op t).symm

/-- Exact internal Hom from a finite locally free module is its dual tensor functor. -/
def dualTensor : DualTensorType.{u} := by
  intro H X M hM
  let F := coefficient (resolutionMaps H) M
  letI : F.Additive := inferInstance
  have hex : PreservesFiniteLimits F ∧ PreservesFiniteColimits F :=
    (F.exact_tfae.out 3 4).mp (coefficient_exact (resolutionMaps H) M hM)
  let e (N : X.Modules) : tensor (dual M) N ≅ F.obj N :=
    @asIso _ _ _ _ (evaluationHom M N) (evaluationHom_isIso M N hM)
  refine {
    homFunctor := F
    additive := inferInstance
    comparison := ⟨fun _ => Iso.refl _, fun f => by
      change F.map f ≫ 𝟙 _ = 𝟙 _ ≫ F.map f
      simp⟩
    exactLimits := hex.1
    exactColimits := hex.2
    tensorIso := NatIso.ofComponents e (fun f => evaluationHom_naturality H M f)
    evaluates := ?_ }
  intro N U a t
  refine ⟨pairOn a t, ?_, fun V s => pairOn_apply a t V s⟩
  change ((evaluationHom M N ≫ 𝟙 _).app U)
    (tensorSection _ _ U ((homToSheaf M (unit X)).app (op U) a) t) = _
  rw [Category.comp_id, evaluationHom_section]


open private hom_ext_sections from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSheafHomResolutions

private lemma homUnitIso_section (N : X.Modules) (U : X.Opens)
    (a : HomOn (unit X) N U) :
    (LineBundles.homUnitIso N).hom.app U ((homToSheaf (unit X) N).app (op U) a) =
      a.val.apply (Over.mk (𝟙 U)) (1 : Γ(X, U)) := by
  let f := (homPresheafUnitIso N).hom
  have h : (LineBundles.homUnitIso N).hom = extendPresheaf f :=
    (Adjunction.homEquiv_counit (sheafifyAdj X) _ _ f).symm
  rw [h]
  exact congr($(extendPresheaf_fac f).app (op U) a)

/-- The identification of internal Hom out of the structure module by evaluation at one. -/
def unitHomComparison (H : InternalMaps.{u}) (X : Scheme.{u}) :
    HomFunctorComparison H (unit X) (𝟭 X.Modules) where
  objIso N := (LineBundles.homUnitIso N).symm
  homMap {N N'} f := by
    let e := LineBundles.homUnitIso N
    let e' := LineBundles.homUnitIso N'
    apply (cancel_epi e.hom).mp
    apply (cancel_mono e'.hom).mp
    change (e.hom ≫ f ≫ e'.inv) ≫ e'.hom =
      (e.hom ≫ e.inv ≫ H.map (𝟙 (unit X)) f) ≫ e'.hom
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.hom_inv_id_assoc]
    apply hom_ext_sections
    intro U a
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    change f.app U (e.hom.app U ((homToSheaf _ _).app (op U) a)) =
      e'.hom.app U (((resolutionMaps H).map (𝟙 (unit X)) f).app U ((homToSheaf _ _).app (op U) a))
    dsimp only [e, e']
    have ha := map_on_section (resolutionMaps H) (𝟙 (unit X)) f U a
    erw [homUnitIso_section, ha, homUnitIso_section]
    rfl

/-- The single-row comparison for the structure module is evaluation at one. -/
def unitSingleHomModel {H : InternalMaps.{u}} (S : SignedModel H) (K : Complex X) :
    SingleRow S (unitHomComparison H X) K :=
  singleHomModel S (unit X) (𝟭 X.Modules) (unitHomComparison H X) K

end SchemeFoundations.LocallyFreeDualTensorHom
