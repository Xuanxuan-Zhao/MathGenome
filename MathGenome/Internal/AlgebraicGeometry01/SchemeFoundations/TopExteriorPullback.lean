import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.TopExteriorPullback
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeDifferentialSheaf
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.QuasiCoherentDifferentials
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProjectiveSpace
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Batteries.Tactic.OpenPrivate

/-! # Pullback of top exterior powers

The comparison is defined by the sheafification and pullback adjunctions.
On an open with a frame, the structure module maps indexed by the frame give a
finite coproduct presentation. Pullback preserves this presentation, and the
ordered wedges give the two determinant frames.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Specs.SchemeFoundations.RelativeDifferentialSheaf
open Specs.SchemeFoundations.ConormalDifferentialSequence (pullSection)

universe u

namespace SchemeFoundations.TopExteriorPullback

noncomputable section

variable {X Y : Scheme.{u}}

private abbrev exteriorPresheaf (M : X.Modules) (n : ℕ) :=
  exteriorPowerPresheaf (R := X.presheaf) M.val n

private abbrev wedgeUnit (M : X.Modules) (n : ℕ) :
    exteriorPresheaf M n ⟶ (exteriorPower M n).val :=
  (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app _

private lemma exteriorPresheaf_map (M : X.Modules) (n : ℕ) {U V : X.Opensᵒᵖ} (i : U ⟶ V)
    (v : Fin n → M.val.obj U) :
    (exteriorPresheaf M n).map i (ModuleCat.exteriorPower.mk (M := PresheafOfModulesOfCommRing.obj (R := X.presheaf) M.val U) v) =
      ModuleCat.exteriorPower.mk (M := PresheafOfModulesOfCommRing.obj (R := X.presheaf) M.val V) (M.val.map i ∘ v) :=
  exteriorPowerMap_apply_mk (M := PresheafOfModulesOfCommRing.obj (R := X.presheaf) M.val U)
    (N := PresheafOfModulesOfCommRing.obj (R := X.presheaf) M.val V) (X.presheaf.map i) n (M.val.map i) v

private lemma exteriorProduct_restrict (M : X.Modules) (n : ℕ)
    {U V : X.Opens} (i : V ⟶ U) (v : Fin n → Γ(M, U)) :
    (exteriorPower M n).val.map i.op (exteriorProduct M n U v) =
      exteriorProduct M n V (M.val.map i.op ∘ v) := by
  let x := ModuleCat.exteriorPower.mk
    (M := PresheafOfModulesOfCommRing.obj (R := X.presheaf) M.val (op U)) v
  exact (PresheafOfModules.naturality_apply (wedgeUnit M n) i.op x).symm.trans
    (congrArg (fun z ↦ (wedgeUnit M n).app (op V) z) (exteriorPresheaf_map M n i.op v))

private lemma pullSection_restrict (f : X ⟶ Y) (M : Y.Modules)
    {U V : Y.Opens} (i : V ⟶ U) (v : Γ(M, U)) :
    ((Scheme.Modules.pullback f).obj M).val.map ((Opens.map f.base).map i).op
        (pullSection f M U v) = pullSection f M V (M.val.map i.op v) :=
  (PresheafOfModules.naturality_apply
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val i.op v).symm

set_option backward.isDefEq.respectTransparency false in
private def exteriorPullbackPresheafMap (f : X ⟶ Y) (M : Y.Modules) (n : ℕ) :
    exteriorPresheaf M n ⟶
      ((Scheme.Modules.pushforward f).obj
        (exteriorPower ((Scheme.Modules.pullback f).obj M) n)).val := by
  let N := (Scheme.Modules.pullback f).obj M
  let η := (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M
  let t (U : Y.Opensᵒᵖ) := exteriorPowerMap (f.app U.unop) n
    (show PresheafOfModulesOfCommRing.obj (R := Y.presheaf) M.val U ⟶
      (ModuleCat.restrictScalars (f.app U.unop).hom).obj
        (PresheafOfModulesOfCommRing.obj (R := X.presheaf) N.val (op (f ⁻¹ᵁ U.unop)))
      from η.val.app U)
  let a (U : Y.Opensᵒᵖ) := t U ≫
    (ModuleCat.restrictScalars (f.app U.unop).hom).map ((wedgeUnit N n).app (op (f ⁻¹ᵁ U.unop)))
  refine { app := a, naturality := fun {U V} i ↦ ?_ }
  refine ModuleCat.exteriorPower.hom_ext
    (M := PresheafOfModulesOfCommRing.obj (R := Y.presheaf) M.val U)
    (N := (ModuleCat.restrictScalars (Y.presheaf.map i).hom).obj
      ((ModuleCat.restrictScalars (f.app V.unop).hom).obj
        (PresheafOfModulesOfCommRing.obj (R := X.presheaf) (exteriorPower N n).val (op (f ⁻¹ᵁ V.unop))))) ?_
  apply ModuleCat.AlternatingMap.ext
  intro v
  change a V ((exteriorPresheaf M n).map i (ModuleCat.exteriorPower.mk (M := PresheafOfModulesOfCommRing.obj (R := Y.presheaf) M.val U) v)) =
    (exteriorPower N n).val.map ((Opens.map f.base).map i.unop).op
      (a U (ModuleCat.exteriorPower.mk (M := PresheafOfModulesOfCommRing.obj (R := Y.presheaf) M.val U) v))
  rw [exteriorPresheaf_map M n i]
  have ha (W : Y.Opensᵒᵖ) (w : Fin n → M.val.obj W) :
      a W (ModuleCat.exteriorPower.mk (M := PresheafOfModulesOfCommRing.obj (R := Y.presheaf) M.val W) w) =
        exteriorProduct N n (f ⁻¹ᵁ W.unop) (pullSection f M W.unop ∘ w) := by
    change (wedgeUnit N n).app (op (f ⁻¹ᵁ W.unop)) (t W (ModuleCat.exteriorPower.mk (M := PresheafOfModulesOfCommRing.obj (R := Y.presheaf) M.val W) w)) = _
    rw [show t W (ModuleCat.exteriorPower.mk (M := PresheafOfModulesOfCommRing.obj (R := Y.presheaf) M.val W) w) =
        ModuleCat.exteriorPower.mk (M := PresheafOfModulesOfCommRing.obj (R := X.presheaf)
          N.val (op (f ⁻¹ᵁ W.unop))) (pullSection f M W.unop ∘ w) from
      exteriorPowerMap_apply_mk _ _ _ _]
    rfl
  rw [ha, ha, exteriorProduct_restrict]
  exact congrArg (exteriorProduct N n (f ⁻¹ᵁ V.unop))
    (funext fun j ↦ (pullSection_restrict f M i.unop (v j)).symm)

private def exteriorPullbackAdjoint (f : X ⟶ Y) (M : Y.Modules) (n : ℕ) :
    exteriorPower M n ⟶ (Scheme.Modules.pushforward f).obj
      (exteriorPower ((Scheme.Modules.pullback f).obj M) n) :=
  ((PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).homEquiv _ _).symm
    (exteriorPullbackPresheafMap f M n)

/-- The canonical comparison from the pullback of an exterior power to the exterior power
of the pullback. -/
def exteriorPullbackHom (f : X ⟶ Y) (M : Y.Modules) (n : ℕ) :
    (Scheme.Modules.pullback f).obj (exteriorPower M n) ⟶
      exteriorPower ((Scheme.Modules.pullback f).obj M) n :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).symm (exteriorPullbackAdjoint f M n)

set_option backward.isDefEq.respectTransparency false in
theorem exteriorPullbackHom_section (f : X ⟶ Y) (M : Y.Modules) (n : ℕ)
    (U : Y.Opens) (v : Fin n → Γ(M, U)) :
    (exteriorPullbackHom f M n).app (f ⁻¹ᵁ U)
        (pullSection f (exteriorPower M n) U (exteriorProduct M n U v)) =
      exteriorProduct ((Scheme.Modules.pullback f).obj M) n (f ⁻¹ᵁ U)
        (fun j ↦ pullSection f M U (v j)) := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f
  have h : adj.unit.app (exteriorPower M n) ≫
      (Scheme.Modules.pushforward f).map (exteriorPullbackHom f M n) =
        exteriorPullbackAdjoint f M n := by
    exact (Adjunction.homEquiv_unit adj _ _ _).symm.trans
      ((adj.homEquiv _ _).apply_symm_apply _)
  let adj' := PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)
  have h' : wedgeUnit M n ≫ (exteriorPullbackAdjoint f M n).val =
      exteriorPullbackPresheafMap f M n := by
    exact (Adjunction.homEquiv_unit adj' _ _ _).symm.trans
      ((adj'.homEquiv _ _).apply_symm_apply _)
  change (adj.unit.app (exteriorPower M n) ≫
    (Scheme.Modules.pushforward f).map (exteriorPullbackHom f M n)).app U
      ((wedgeUnit M n).app (op U) (ModuleCat.exteriorPower.mk (M := PresheafOfModulesOfCommRing.obj (R := Y.presheaf) M.val (op U)) v)) = _
  rw [h]
  change (wedgeUnit M n ≫ (exteriorPullbackAdjoint f M n).val).app (op U)
    (ModuleCat.exteriorPower.mk (M := PresheafOfModulesOfCommRing.obj (R := Y.presheaf) M.val (op U)) v) = _
  rw [h']
  exact congrArg
    (fun z ↦ (wedgeUnit ((Scheme.Modules.pullback f).obj M) n).app (op (f ⁻¹ᵁ U)) z)
    (exteriorPowerMap_apply_mk (f.app U) n
      (show PresheafOfModulesOfCommRing.obj (R := Y.presheaf) M.val (op U) ⟶
        (ModuleCat.restrictScalars (f.app U).hom).obj
          (PresheafOfModulesOfCommRing.obj (R := X.presheaf)
            ((Scheme.Modules.pullback f).obj M).val (op (f ⁻¹ᵁ U)))
        from (adj.unit.app M).val.app (op U)) v)

section Bases

variable {R : Type u} [CommRing R] {N : ModuleCat.{u} R} {n : ℕ}

private def coordinateCofan (R : Type u) [CommRing R] (n : ℕ) :
    Cofan (fun _ : Fin n ↦ ModuleCat.of R R) :=
  Cofan.mk (ModuleCat.of R (Fin n →₀ R)) (fun j ↦ ModuleCat.ofHom (Finsupp.lsingle j))

private def coordinateCofanIsColimit (R : Type u) [CommRing R] (n : ℕ) :
    IsColimit (coordinateCofan R n) :=
  Cofan.IsColimit.mk _ (fun s ↦ ModuleCat.ofHom (Finsupp.lsum R (fun j ↦ (s.inj j).hom)))
    (by intro s j; apply ModuleCat.hom_ext; exact LinearMap.ext fun r ↦ by simp [coordinateCofan])
    (by
      intro s m hm
      apply ModuleCat.hom_ext
      apply Finsupp.lhom_ext'
      intro j
      exact LinearMap.ext fun r ↦ by
        have he := congr($(hm j) (r : R))
        change m (Finsupp.single j r) = (s.inj j) r at he
        change m (Finsupp.single j r) = Finsupp.lsum R (fun i ↦ (s.inj i).hom) (Finsupp.single j r)
        rw [Finsupp.lsum_single]
        exact he)

private def basisCofan (b : Module.Basis (Fin n) R N) :
    Cofan (fun _ : Fin n ↦ ModuleCat.of R R) :=
  Cofan.mk N (fun j ↦ ModuleCat.ofHom (LinearMap.toSpanSingleton R N (b j)))

private def basisCofanIsColimit (b : Module.Basis (Fin n) R N) :
    IsColimit (basisCofan b) := by
  apply IsColimit.ofIsoColimit (coordinateCofanIsColimit R n)
  refine Cofan.ext b.repr.symm.toModuleIso (fun j ↦ ?_)
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  change b.repr.symm (Finsupp.single j 1) = (1 : R) • b j
  rw [Module.Basis.repr_symm_single, one_smul]

private def basisOfCofan (a : Fin n → (ModuleCat.of R R ⟶ N))
    (h : IsColimit (Cofan.mk N a)) : Module.Basis (Fin n) R N :=
  Module.Basis.ofRepr
    ((coordinateCofanIsColimit R n).coconePointUniqueUpToIso h).toLinearEquiv.symm

private lemma basisOfCofan_apply (a : Fin n → (ModuleCat.of R R ⟶ N))
    (h : IsColimit (Cofan.mk N a)) (j : Fin n) :
    basisOfCofan a h j = a j 1 := by
  have H := (coordinateCofanIsColimit R n).comp_coconePointUniqueUpToIso_hom
    h (Discrete.mk j)
  exact congr($(H) (1 : R))

private def sumLinearMap (s : Fin n → N) : (Fin n → R) →ₗ[R] N :=
  ∑ j, (LinearMap.toSpanSingleton R N (s j)).comp (LinearMap.proj j)

private lemma sumLinearMap_apply (s : Fin n → N) (r : Fin n → R) :
    sumLinearMap s r = ∑ j, r j • s j := by
  simp [sumLinearMap, LinearMap.toSpanSingleton_apply]

private def basisOfSum (s : Fin n → N)
    (h : Function.Bijective (fun r : Fin n → R ↦ ∑ j, r j • s j)) :
    Module.Basis (Fin n) R N :=
  (Pi.basisFun R (Fin n)).map (LinearEquiv.ofBijective (sumLinearMap s)
    (by convert h using 1; exact funext (sumLinearMap_apply s)))

private lemma basisOfSum_apply (s : Fin n → N)
    (h : Function.Bijective (fun r : Fin n → R ↦ ∑ j, r j • s j)) (j : Fin n) :
    basisOfSum s h j = s j := by
  classical
  change sumLinearMap s (Pi.basisFun R (Fin n) j) = _
  rw [sumLinearMap_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Pi.basisFun_apply, Pi.single_eq_of_ne hij]
  · simp

end Bases

open SchemeFoundations.LineBundles (unit sectionMap restrictSection pullbackUnitIso)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open private sectionMap_app isIso_of_locally_app pullbackSection_map pullbackSection_comp pullbackSection_comp_hom
  restrictPullbackSection pullbackUnitIso_section unitHom_ext_top
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

private abbrev eval (X : Scheme.{u}) (V : X.Opens) :=
  SheafOfModules.evaluation X.ringCatSheaf (op V)

private instance eval_additive (X : Scheme.{u}) (V : X.Opens) : (eval X V).Additive :=
  { map_add := by intros; rfl }

private abbrev atOpen (M : X.Modules) (V : X.Opens) :=
  PresheafOfModulesOfCommRing.obj (R := X.presheaf) M.val (op V)

private def evalCofanIsColimit {N : X.Modules} {n : ℕ}
    (a : Fin n → (unit X ⟶ N)) (h : IsColimit (Cofan.mk N a)) (V : X.Opens) :
    IsColimit (Cofan.mk (f := fun _ : Fin n ↦ ModuleCat.of Γ(X, V) Γ(X, V))
      (atOpen N V) (fun j ↦ (a j).val.app (op V))) := by
  exact isColimitCofanMkObjOfIsColimit (eval X V) _ a h

set_option backward.isDefEq.respectTransparency false in
/-- A sectionwise basis presents the restricted sheaf as a coproduct of units. -/
private def sectionCofanIsColimit {M : X.Modules} {U : X.Opens} {n : ℕ}
    (s : Fin n → Γ(M, U))
    (h : ∀ (V : X.Opens) (hV : V ≤ U),
      Function.Bijective (fun r : Fin n → Γ(X, V) ↦
        ∑ j, r j • restrictSection (homOfLE hV) (s j))) :
    IsColimit (Cofan.mk (M.restrict U.ι) (fun j ↦ sectionMap (s j))) := by
  let T := U.toScheme
  let N := M.restrict U.ι
  let a (j : Fin n) := sectionMap (s j)
  let c := Cofan.mk N a
  let c₀ := Cofan.mk (∐ (fun _ : Fin n ↦ unit T)) (Sigma.ι (fun _ : Fin n ↦ unit T))
  let h₀ : IsColimit c₀ := coproductIsCoproduct _
  let m : c₀.pt ⟶ N := h₀.desc c
  have hm (j : Fin n) : c₀.inj j ≫ m = a j := h₀.fac c (Discrete.mk j)
  have hv (V : T.Opens) : IsIso (m.app V) := by
    let W := U.ι ''ᵁ V
    let e := M.restrictAppIso U.ι V
    let b (j : Fin n) : atOpen N V := (a j).app V (1 : Γ(T, V))
    have hb (r : Fin n → Γ(T, V)) :
        e.hom (∑ j, r j • b j) =
          ∑ j, (U.ι.appIso V).inv (r j) • restrictSection (homOfLE (U.ι_image_le V)) (s j) := by
      rw [map_sum]
      exact Finset.sum_congr rfl (fun j _ ↦ by
        have hh := (a j).app_smul (U := V) (r j) (1 : Γ(T, V))
        change (a j).app V ((r j) • (1 : Γ(T, V))) = r j • b j at hh
        rw [← hh, smul_eq_mul, mul_one, sectionMap_app])
    have hb' : Function.Bijective (fun r : Fin n → Γ(T, V) ↦ ∑ j, r j • b j) := by
      apply ((ConcreteCategory.bijective_of_isIso e.hom).of_comp_iff' _).mp
      change Function.Bijective (fun r : Fin n → Γ(T, V) ↦ e.hom (∑ j, r j • b j))
      simp only [hb]
      exact (h W (U.ι_image_le V)).comp
        (Equiv.piCongrRight (fun _ : Fin n ↦ (U.ι.appIso V).symm.commRingCatIsoToRingEquiv.toEquiv)).bijective
    let B := basisOfSum (R := Γ(T, V)) b hb'
    have hbasis (j : Fin n) :
        (basisCofan B).inj j = (a j).val.app (op V) := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext_ring
      change (1 : Γ(T, V)) • B j = b j
      rw [basisOfSum_apply, one_smul]
    have H : IsColimit (Cofan.mk (f := fun _ : Fin n ↦ ModuleCat.of Γ(T, V) Γ(T, V))
      (atOpen N V) (fun j ↦ (a j).val.app (op V))) :=
      IsColimit.ofIsoColimit (basisCofanIsColimit B) (Cofan.ext (Iso.refl _) (by simpa using hbasis))
    let E := (evalCofanIsColimit (fun j : Fin n ↦ c₀.inj j) h₀ V).coconePointUniqueUpToIso H
    have he : E.hom = m.val.app (op V) := by
      apply Cofan.IsColimit.hom_ext (evalCofanIsColimit (fun j : Fin n ↦ c₀.inj j) h₀ V)
      intro j
      trans (a j).val.app (op V)
      · exact IsColimit.comp_coconePointUniqueUpToIso_hom _ _ (Discrete.mk j)
      · have hₘ := congrArg ((eval T V).map) (hm j)
        exact hₘ.symm
    let : IsIso (m.val.app (op V)) := he ▸ E.isIso_hom
    exact Functor.map_isIso (forget₂ _ AddCommGrpCat) (m.val.app (op V))
  letI : IsIso m := Scheme.Modules.Hom.isIso_iff_isIso_app.mpr hv
  exact IsColimit.ofIsoColimit h₀ (Cofan.ext (asIso m) hm)


private def changeCofan {C : Type*} [Category C] {I : Type*}
    {A B P Q : C} (a : I → (A ⟶ P)) (b : I → (B ⟶ Q))
    (e : B ≅ A) (d : P ≅ Q) (h : ∀ j, e.hom ≫ a j ≫ d.hom = b j)
    (ha : IsColimit (Cofan.mk P a)) : IsColimit (Cofan.mk Q b) := by
  let E : Discrete.functor (fun _ : I ↦ B) ≅ Discrete.functor (fun _ : I ↦ A) :=
    Discrete.natIso (fun _ ↦ e)
  apply IsColimit.ofIsoColimit ((IsColimit.precomposeHomEquiv E _).symm ha)
  refine Cocone.ext d (fun ⟨j⟩ ↦ ?_)
  exact (Category.assoc _ _ _).trans (h j)

private def imageBasis {T : Scheme.{u}} (g : T ⟶ X) [IsOpenImmersion g]
    {M : X.Modules} {n : ℕ} (a : Fin n → (unit T ⟶ M.restrict g))
    (ha : IsColimit (Cofan.mk (M.restrict g) a)) (V : T.Opens) :
    Module.Basis (Fin n) Γ(X, g ''ᵁ V) (PresheafOfModulesOfCommRing.obj (R := X.presheaf) M.val (op (g ''ᵁ V))) := by
  let e := M.restrictAppIso g V
  let b := basisOfCofan (R := Γ(T, V)) (N := atOpen (M.restrict g) V) (fun j ↦ (a j).val.app (op V)) (evalCofanIsColimit a ha V)
  let s (j : Fin n) := e.hom ((a j).app V (1 : Γ(T, V)))
  refine basisOfSum s ?_
  have h (r : Fin n → Γ(X, g ''ᵁ V)) :
      ∑ j, r j • s j = e.hom (b.equivFun.symm (fun j ↦ (g.appIso V).hom (r j))) := by
    rw [Module.Basis.equivFun_symm_apply, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    change r j • s j = e.hom (((g.appIso V).hom (r j)) • b j)
    rw [show e.hom (((g.appIso V).hom (r j)) • b j) =
      (g.appIso V).inv ((g.appIso V).hom (r j)) • e.hom (b j) from
        Scheme.Modules.smul_restrictAppIso_hom_apply g M V _ _,
      Iso.hom_inv_id_apply, basisOfCofan_apply]
    rfl
  simp only [h]
  exact (ConcreteCategory.bijective_of_isIso e.hom).comp (b.equivFun.symm.bijective.comp
    (Equiv.piCongrRight (fun _ : Fin n ↦ (g.appIso V).commRingCatIsoToRingEquiv.toEquiv)).bijective)

set_option maxHeartbeats 800000 in
private lemma imageBasis_apply {T : Scheme.{u}} (g : T ⟶ X) [IsOpenImmersion g]
    {M : X.Modules} {n : ℕ} (a : Fin n → (unit T ⟶ M.restrict g))
    (ha : IsColimit (Cofan.mk (M.restrict g) a)) (V : T.Opens) (j : Fin n) :
    imageBasis g a ha V j = (M.restrictAppIso g V).hom ((a j).app V (1 : Γ(T, V))) := by
  unfold imageBasis
  exact basisOfSum_apply (R := Γ(X, g ''ᵁ V)) _ _ _

private lemma image_preimage_of_le {T : Scheme.{u}} (g : T ⟶ X)
    [IsOpenImmersion g] {V : X.Opens} (hV : V ≤ g.opensRange) :
    g ''ᵁ (g ⁻¹ᵁ V) = V := by
  rw [g.image_preimage_eq_opensRange_inf, inf_eq_right.mpr hV]

private lemma basis_transfer {M : X.Modules} {V W : X.Opens} {n : ℕ} (e : V = W)
    (b : Module.Basis (Fin n) Γ(X, V) (atOpen M V)) :
    ∃ c : Module.Basis (Fin n) Γ(X, W) (atOpen M W), ∀ j,
      c j = M.presheaf.map (eqToHom e.symm).op (b j) := by
  subst W
  exact ⟨b, fun j ↦ by simp⟩

private def frameOfCofan {T : Scheme.{u}} (g : T ⟶ X) [IsOpenImmersion g]
    {M : X.Modules} {U : X.Opens} (hU : g.opensRange = U)
    {n : ℕ} (a : Fin n → (unit T ⟶ M.restrict g))
    (ha : IsColimit (Cofan.mk (M.restrict g) a)) : LocalFrame M U n := by
  let e (V : Over U) : g ''ᵁ (g ⁻¹ᵁ V.left) = V.left :=
    image_preimage_of_le g (hU ▸ V.hom.le : V.left ≤ g.opensRange)
  let B (V : Over U) := imageBasis g a ha (g ⁻¹ᵁ V.left)
  let hh (V : Over U) := basis_transfer (M := M) (e V) (B V)
  refine ⟨fun V ↦ (hh V).choose, ?_⟩
  intro V W i j
  rw [(hh W).choose_spec, (hh V).choose_spec, imageBasis_apply, imageBasis_apply]
  let k := (Opens.map g.base).map i.left
  have hk := (PresheafOfModules.naturality_apply (a j).val k.op (1 : Γ(T, g ⁻¹ᵁ W.left))).symm
  change (M.restrict g).presheaf.map k.op ((a j).app _ (1 : Γ(T, g ⁻¹ᵁ W.left))) =
    (a j).app _ ((T.presheaf.map k.op) (1 : Γ(T, g ⁻¹ᵁ W.left))) at hk
  rw [map_one (T.presheaf.map k.op).hom] at hk
  rw [← hk, Scheme.Modules.map_restrictAppIso_hom_apply]
  let resW := (eqToHom (e W).symm).op
  let resV := (eqToHom (e V).symm).op
  let resImg := (homOfLE (g.image_mono (leOfHom k))).op
  let y := (M.restrictAppIso g (g ⁻¹ᵁ W.left)).hom
    ((a j).app (g ⁻¹ᵁ W.left) (1 : Γ(T, g ⁻¹ᵁ W.left)))
  change M.presheaf.map i.left.op (M.presheaf.map resW y) =
    M.presheaf.map resV (M.presheaf.map resImg y)
  have he : resW ≫ i.left.op = resImg ≫ resV := Subsingleton.elim _ _
  simpa only [Functor.map_comp, ConcreteCategory.comp_apply] using
    congrArg (fun l ↦ M.presheaf.map l y) he

private lemma frameOfCofan_apply {T : Scheme.{u}} (g : T ⟶ X) [IsOpenImmersion g]
    {M : X.Modules} {U : X.Opens} (hU : g.opensRange = U)
    {n : ℕ} (a : Fin n → (unit T ⟶ M.restrict g))
    (ha : IsColimit (Cofan.mk (M.restrict g) a)) (V : Over U) (j : Fin n) :
    (frameOfCofan g hU a ha).basis V j =
      M.presheaf.map (eqToHom (image_preimage_of_le g (hU ▸ V.hom.le : V.left ≤ g.opensRange)).symm).op
        ((M.restrictAppIso g (g ⁻¹ᵁ V.left)).hom ((a j).app (g ⁻¹ᵁ V.left) (1 : Γ(T, g ⁻¹ᵁ V.left)))) := by
  let e := image_preimage_of_le g (hU ▸ V.hom.le : V.left ≤ g.opensRange)
  let b := imageBasis g a ha (g ⁻¹ᵁ V.left)
  exact ((basis_transfer (M := M) e b).choose_spec j).trans
    (congrArg (M.presheaf.map (eqToHom e.symm).op)
      (imageBasis_apply g a ha (g ⁻¹ᵁ V.left) j))

private lemma frameOfSectionCofan_apply {M : X.Modules} {U : X.Opens} {n : ℕ}
    (s : Fin n → Γ(M, U))
    (h : IsColimit (Cofan.mk (M.restrict U.ι) (fun j ↦ sectionMap (s j))))
    (V : Over U) (j : Fin n) :
    (frameOfCofan U.ι U.opensRange_ι (fun j ↦ sectionMap (s j)) h).basis V j =
      restrictSection V.hom (s j) := by
  rw [frameOfCofan_apply, sectionMap_app]
  simp only [map_one, one_smul, SchemeFoundations.LineBundleSpecs.restrictSection]
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

private lemma sectionMap_on_preimage {M : X.Modules} {U : X.Opens} (s : Γ(M, U)) :
    (sectionMap s).app (U.ι ⁻¹ᵁ U) (1 : Γ(U.toScheme, U.ι ⁻¹ᵁ U)) =
      ((Scheme.Modules.restrictFunctorIsoPullback U.ι).inv.app M).app (U.ι ⁻¹ᵁ U)
        (pullSection U.ι M U s) := by
  apply (ConcreteCategory.bijective_of_isIso (M.restrictAppIso U.ι (U.ι ⁻¹ᵁ U)).hom).injective
  rw [sectionMap_app]
  change _ = (M.restrictAppIso U.ι (U.ι ⁻¹ᵁ U)).hom
    (((Scheme.Modules.restrictFunctorIsoPullback U.ι).inv.app M).app (U.ι ⁻¹ᵁ U)
      (SchemeFoundations.LineBundles.pullbackSection U.ι s))
  rw [restrictPullbackSection]
  simp only [map_one, one_smul]
  rfl

private lemma unitHom_ext_preimage {M : X.Modules} {U : X.Opens}
    {a b : unit U.toScheme ⟶ M.restrict U.ι}
    (h : a.app (U.ι ⁻¹ᵁ U) (1 : Γ(U.toScheme, U.ι ⁻¹ᵁ U)) =
      b.app (U.ι ⁻¹ᵁ U) (1 : Γ(U.toScheme, U.ι ⁻¹ᵁ U))) : a = b := by
  apply unitHom_ext_top
  generalize e : U.ι ⁻¹ᵁ U = V at h
  rw [← U.ι_preimage_self, e]
  exact h

private lemma pullSection_congr {T : Scheme.{u}} {a b : T ⟶ Y} (e : a = b) (M : Y.Modules)
    (U : Y.Opens) (s : Γ(M, U)) :
    ((eqToIso (congrArg (fun f : T ⟶ Y ↦ (Scheme.Modules.pullback f).obj M) e)).hom).app (b ⁻¹ᵁ U)
      (((Scheme.Modules.pullback a).obj M).val.map
        (eqToHom (congrArg (fun f : T ⟶ Y ↦ f ⁻¹ᵁ U) e).symm).op (pullSection a M U s)) =
      pullSection b M U s := by
  cases e
  simp

private abbrev restrictPullbackIso (f : X ⟶ Y) (U : Y.Opens) (M : Y.Modules) :=
  let W := f ⁻¹ᵁ U
  let g := f ∣_ U
  (Scheme.Modules.pullback g).mapIso ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app M) ≪≫
    (Scheme.Modules.pullbackComp g U.ι).app M ≪≫
    eqToIso (congrArg (fun q ↦ (Scheme.Modules.pullback q).obj M) (morphismRestrict_ι f U)) ≪≫
    ((Scheme.Modules.pullbackComp W.ι f).app M).symm ≪≫
    ((Scheme.Modules.restrictFunctorIsoPullback W.ι).app ((Scheme.Modules.pullback f).obj M)).symm

private lemma pullSection_restrictSquare (f : X ⟶ Y) (U : Y.Opens) (M : Y.Modules) (s : Γ(M, U)) :
    (pullbackUnitIso (f ∣_ U)).inv ≫
      (Scheme.Modules.pullback (f ∣_ U)).map (sectionMap s) ≫ (restrictPullbackIso f U M).hom =
        sectionMap (pullSection f M U s) := by
  let W := f ⁻¹ᵁ U
  let g := f ∣_ U
  let N := (Scheme.Modules.pullback f).obj M
  let V : W.toScheme.Opens := W.ι ⁻¹ᵁ W
  let V' : W.toScheme.Opens := g ⁻¹ᵁ (U.ι ⁻¹ᵁ U)
  let e : g ≫ U.ι = W.ι ≫ f := morphismRestrict_ι f U
  let k := (Scheme.Modules.restrictFunctorIsoPullback U.ι).app M
  let l := (Scheme.Modules.restrictFunctorIsoPullback W.ι).app N
  let A := (pullbackUnitIso g).inv ≫ (Scheme.Modules.pullback g).map (sectionMap s) ≫
    (Scheme.Modules.pullback g).map k.hom ≫ (Scheme.Modules.pullbackComp g U.ι).hom.app M
  have hu : (pullbackUnitIso g).inv.app V' (1 : Γ(W.toScheme, V')) =
      pullSection g (unit U.toScheme) (U.ι ⁻¹ᵁ U) (1 : Γ(U.toScheme, U.ι ⁻¹ᵁ U)) := by
    apply (ConcreteCategory.bijective_of_isIso ((pullbackUnitIso g).hom.app V')).injective
    have h₁ := pullbackUnitIso_section g (U.ι ⁻¹ᵁ U) 1
    change (pullbackUnitIso g).hom.app V'
      (pullSection g (unit U.toScheme) (U.ι ⁻¹ᵁ U) (1 : Γ(U.toScheme, U.ι ⁻¹ᵁ U))) = _ at h₁
    have hm₁ : g.app (U.ι ⁻¹ᵁ U) (1 : Γ(U.toScheme, U.ι ⁻¹ᵁ U)) = (1 : Γ(W.toScheme, V')) :=
      map_one (g.app (U.ι ⁻¹ᵁ U)).hom
    exact (congrArg (fun m : (unit W ⟶ unit W) ↦ m.app V' (1 : Γ(W.toScheme, V')))
      (pullbackUnitIso g).inv_hom_id).trans (h₁.trans hm₁).symm
  have hA : A.app V' (1 : Γ(W.toScheme, V')) = pullSection (g ≫ U.ι) M U s := by
    dsimp only [A]
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    rw [hu]
    have hmap := pullbackSection_map g (sectionMap s) (U.ι ⁻¹ᵁ U)
      (1 : Γ(U.toScheme, U.ι ⁻¹ᵁ U))
    change ((Scheme.Modules.pullback g).map (sectionMap s)).app V'
      (pullSection g (unit U.toScheme) (U.ι ⁻¹ᵁ U) (1 : Γ(U.toScheme, U.ι ⁻¹ᵁ U))) = _ at hmap
    rw [hmap]
    change ((Scheme.Modules.pullbackComp g U.ι).hom.app M).app V'
      (((Scheme.Modules.pullback g).map k.hom).app V'
        (pullSection g (M.restrict U.ι) (U.ι ⁻¹ᵁ U)
          ((sectionMap s).app (U.ι ⁻¹ᵁ U) (1 : Γ(U.toScheme, U.ι ⁻¹ᵁ U))))) = _
    rw [sectionMap_on_preimage]
    have hj := pullbackSection_map g k.hom (U.ι ⁻¹ᵁ U)
      (k.inv.app (U.ι ⁻¹ᵁ U) (pullSection U.ι M U s))
    have hc := congr($(k.inv_hom_id).app (U.ι ⁻¹ᵁ U) (pullSection U.ι M U s))
    erw [hj, hc]
    exact pullbackSection_comp_hom g U.ι U s
  let t : V ⟶ V' := eqToHom (congrArg (fun q : W.toScheme ⟶ Y ↦ q ⁻¹ᵁ U) e).symm
  have hn := PresheafOfModules.naturality_apply A.val t.op (1 : Γ(W.toScheme, V'))
  change A.app V (W.toScheme.presheaf.map t.op (1 : Γ(W.toScheme, V'))) =
    ((Scheme.Modules.pullback (g ≫ U.ι)).obj M).val.map t.op (A.app V' (1 : Γ(W.toScheme, V'))) at hn
  rw [map_one (W.toScheme.presheaf.map t.op).hom, hA] at hn
  apply unitHom_ext_preimage
  change (((pullbackUnitIso g).inv ≫ (Scheme.Modules.pullback g).map (sectionMap s) ≫
    (restrictPullbackIso f U M).hom).app V (1 : Γ(W.toScheme, V))) = _
  change ((A ≫ (eqToIso (congrArg (fun q ↦ (Scheme.Modules.pullback q).obj M) e)).hom ≫
    (Scheme.Modules.pullbackComp W.ι f).inv.app M ≫ l.inv).app V (1 : Γ(W.toScheme, V))) = _
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  rw [hn]
  have ht :
      ((eqToIso (congrArg (fun q ↦ (Scheme.Modules.pullback q).obj M) e)).hom).app V
        (((Scheme.Modules.pullback (g ≫ U.ι)).obj M).val.map t.op (pullSection (g ≫ U.ι) M U s)) =
      pullSection (W.ι ≫ f) M U s :=
    pullSection_congr e M U s
  rw [ht]
  exact (congrArg (l.inv.app V) (pullbackSection_comp W.ι f U s)).trans
    (sectionMap_on_preimage (pullSection f M U s)).symm

private def pullSectionCofanIsColimit (f : X ⟶ Y) {M : Y.Modules} {U : Y.Opens} {n : ℕ}
    (s : Fin n → Γ(M, U))
    (h : IsColimit (Cofan.mk (M.restrict U.ι) (fun j ↦ sectionMap (s j)))) :
    IsColimit (Cofan.mk (((Scheme.Modules.pullback f).obj M).restrict (f ⁻¹ᵁ U).ι)
      (fun j ↦ sectionMap (pullSection f M U (s j)))) := by
  let W := f ⁻¹ᵁ U
  let g := f ∣_ U
  exact changeCofan _ _ (pullbackUnitIso g).symm (restrictPullbackIso f U M)
    (fun j ↦ pullSection_restrictSquare f U M (s j))
    (isColimitCofanMkObjOfIsColimit (Scheme.Modules.pullback g) _ _ h)

/-- A compatible local basis pulls back to the basis obtained by pulling its sections. -/
theorem pullbackLocalFrame (f : X ⟶ Y) {M : Y.Modules} {U : Y.Opens} {n : ℕ}
    (b : LocalFrame M U n) :
    ∃ c : LocalFrame ((Scheme.Modules.pullback f).obj M) (f ⁻¹ᵁ U) n,
      ∀ j, c.basis (Over.mk (𝟙 (f ⁻¹ᵁ U))) j = pullSection f M U (b.basis (Over.mk (𝟙 U)) j) := by
  let s : Fin n → Γ(M, U) := b.basis (Over.mk (𝟙 U))
  have h : ∀ (V : Y.Opens) (hV : V ≤ U),
      Function.Bijective (fun r : Fin n → Γ(Y, V) ↦
        ∑ j, r j • restrictSection (homOfLE hV) (s j)) := by
    intro V hV
    let a : Over.mk (homOfLE hV : V ⟶ U) ⟶ Over.mk (𝟙 U) := Over.homMk (homOfLE hV)
    have ha (j : Fin n) : restrictSection (homOfLE hV) (s j) = b.basis (Over.mk (homOfLE hV)) j :=
      b.map_basis a j
    rw [show (fun r : Fin n → Γ(Y, V) ↦ ∑ j, r j • restrictSection (homOfLE hV) (s j)) =
        (b.basis (Over.mk (homOfLE hV))).equivFun.symm from
      funext (fun r ↦ by simp only [ha, Module.Basis.equivFun_symm_apply])]
    exact (b.basis (Over.mk (homOfLE hV))).equivFun.symm.bijective
  let a := pullSectionCofanIsColimit f s (sectionCofanIsColimit s h)
  refine ⟨frameOfCofan (f ⁻¹ᵁ U).ι (by simp) _ a, fun j ↦ ?_⟩
  rw [frameOfSectionCofan_apply]
  change ((Scheme.Modules.pullback f).obj M).presheaf.map (𝟙 _) _ = _
  simp [s]

private theorem exteriorPullbackHom_isIso (f : X ⟶ Y) {M : Y.Modules} {n : ℕ}
    (h : IsLocallyFreeOfRank M n) : IsIso (exteriorPullbackHom f M n) := by
  let N := (Scheme.Modules.pullback f).obj M
  let m := exteriorPullbackHom f M n
  apply isIso_of_locally_app m
  intro x
  obtain ⟨U, hU, ⟨b⟩⟩ := h (f x)
  obtain ⟨b', hb'⟩ := pullbackLocalFrame f b
  obtain ⟨d, hd⟩ := SchemeFoundations.exteriorPower_hasDeterminantFrame M U n b
  obtain ⟨d', hd'⟩ := SchemeFoundations.exteriorPower_hasDeterminantFrame N
    (f ⁻¹ᵁ U) n b'
  obtain ⟨c, hc⟩ := pullbackLocalFrame f d
  let W := f ⁻¹ᵁ U
  have hw : m.app W (c.basis (Over.mk (𝟙 W)) 0) = d'.basis (Over.mk (𝟙 W)) 0 := by
    rw [hc, hd, hd']
    exact (exteriorPullbackHom_section f M n U (b.basis (Over.mk (𝟙 U)))).trans
      (congrArg (exteriorProduct N n W) (funext fun j ↦ (hb' j).symm))
  refine ⟨W, hU, fun V hV ↦ ?_⟩
  let i : Over.mk (homOfLE hV : V ⟶ W) ⟶ Over.mk (𝟙 W) := Over.homMk (homOfLE hV)
  let a := c.basis (Over.mk (homOfLE hV : V ⟶ W))
  let b := d'.basis (Over.mk (homOfLE hV : V ⟶ W))
  have hf : m.app V (a 0) = b 0 := by
    calc
      _ = m.app V (((Scheme.Modules.pullback f).obj (exteriorPower M n)).val.map
          i.left.op (c.basis (Over.mk (𝟙 W)) 0)) :=
        congrArg (m.app V) (c.map_basis i 0).symm
      _ = (exteriorPower N n).val.map i.left.op (m.app W (c.basis (Over.mk (𝟙 W)) 0)) :=
        PresheafOfModules.naturality_apply m.val i.left.op _
      _ = b 0 := (congrArg ((exteriorPower N n).val.map i.left.op) hw).trans (d'.map_basis i 0)
  let e := a.equiv b (Equiv.refl _)
  have he : m.val.app (op V) = e.toModuleIso.hom := by
    apply ModuleCat.hom_ext
    apply a.ext
    intro j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact hf.trans (a.equiv_apply (0 : Fin 1) b (Equiv.refl _)).symm
  let : IsIso (m.val.app (op V)) := he ▸ inferInstance
  exact Functor.map_isIso (forget₂ _ AddCommGrpCat) (m.val.app (op V))

/-- Pullback commutes with the top exterior power, with its canonical wedge formula. -/
theorem topExteriorPullback : Specs.SchemeFoundations.TopExteriorPullback.Comparison.{u} := by
  intro X Y f M n h
  let := exteriorPullbackHom_isIso f h
  exact ⟨asIso (exteriorPullbackHom f M n), exteriorPullbackHom_section f M n⟩

section Projective

open CommRingCat.KaehlerDifferential (d)
open AlgebraicGeometry.Scheme.Modules

private lemma kaehlerMap_bijective {A B A' B' : CommRingCat.{u}} {f : A ⟶ B} {f' : A' ⟶ B'}
    (a : A ≅ A') (b : B ≅ B') (h : a.hom ≫ f' = f ≫ b.hom) :
    Function.Bijective (CommRingCat.KaehlerDifferential.map h) := by
  have h' : a.inv ≫ f = f' ≫ b.inv := by
    rw [← cancel_epi a.hom, ← Category.assoc, a.hom_inv_id, Category.id_comp, ← Category.assoc a.hom f', h,
      Category.assoc, b.hom_inv_id, Category.comp_id]
  let F := CommRingCat.KaehlerDifferential.map h
  let G := CommRingCat.KaehlerDifferential.map h'
  have hf (r : B) (x : CommRingCat.KaehlerDifferential f) :
      F (r • x) = b.hom r • F x := F.hom.map_smul r x
  have hg (r : B') (x : CommRingCat.KaehlerDifferential f') :
      G (r • x) = b.inv r • G x := G.hom.map_smul r x
  let GF : CommRingCat.KaehlerDifferential f ⟶ CommRingCat.KaehlerDifferential f :=
    ModuleCat.ofHom { toFun := fun x ↦ G (F x)
                      map_add' := fun x y ↦ (congrArg G (F.hom.map_add x y)).trans (G.hom.map_add _ _)
                      map_smul' := fun r x ↦ by rw [hf, hg, Iso.hom_inv_id_apply]; rfl }
  let FG : CommRingCat.KaehlerDifferential f' ⟶ CommRingCat.KaehlerDifferential f' :=
    ModuleCat.ofHom { toFun := fun x ↦ F (G x)
                      map_add' := fun x y ↦ (congrArg F (G.hom.map_add x y)).trans (F.hom.map_add _ _)
                      map_smul' := fun r x ↦ by rw [hg, hf, Iso.inv_hom_id_apply]; rfl }
  have e : GF = 𝟙 _ := by
    apply CommRingCat.KaehlerDifferential.ext
    intro x
    change G (F (d x)) = d x
    rw [CommRingCat.KaehlerDifferential.map_d, CommRingCat.KaehlerDifferential.map_d,
      Iso.hom_inv_id_apply]
  have e' : FG = 𝟙 _ := by
    apply CommRingCat.KaehlerDifferential.ext
    intro x
    change F (G (d x)) = d x
    rw [CommRingCat.KaehlerDifferential.map_d, CommRingCat.KaehlerDifferential.map_d,
      Iso.inv_hom_id_apply]
  exact ⟨(show Function.LeftInverse G F from fun x ↦ congr($(e) x)).injective,
    (show Function.RightInverse G F from fun x ↦ congr($(e') x)).surjective⟩

private def transportKaehlerBasis {A B A' B' : CommRingCat.{u}} {f : A ⟶ B} {f' : A' ⟶ B'}
    (a : A ≅ A') (b : B ≅ B') (h : a.hom ≫ f' = f ≫ b.hom)
    {n : ℕ} (c : Module.Basis (Fin n) B (CommRingCat.KaehlerDifferential f)) :
    Module.Basis (Fin n) B' (CommRingCat.KaehlerDifferential f') := by
  classical
  let m := CommRingCat.KaehlerDifferential.map h
  refine basisOfSum (fun j ↦ m (c j)) ?_
  have hs (r : Fin n → B') :
      ∑ j, r j • m (c j) = m (c.equivFun.symm (fun j ↦ b.inv (r j))) := by
    rw [Module.Basis.equivFun_symm_apply, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hj : m (b.inv (r j) • c j) = b.hom (b.inv (r j)) • m (c j) :=
      m.hom.map_smul _ _
    rw [hj, Iso.inv_hom_id_apply]
  simp only [hs]
  exact (kaehlerMap_bijective a b h).comp (c.equivFun.symm.bijective.comp
    (Equiv.piCongrRight (fun _ : Fin n ↦ b.symm.commRingCatIsoToRingEquiv.toEquiv)).bijective)

private lemma kaehlerFrameOfBasis {S : Scheme.{u}} (p : X ⟶ S)
    {U : X.Opens} {V : S.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (i : U ≤ p ⁻¹ᵁ V) {n : ℕ}
    (b : Module.Basis (Fin n) Γ(X, U) (CommRingCat.KaehlerDifferential (p.appLE V U i))) :
    Nonempty (LocalFrame (relativeDifferentials p) U n) := by
  obtain ⟨e, _he⟩ := SchemeFoundations.QuasiCoherentDifferentials.affine_restriction p U V hU hV i
  let R := Γ(X, U)
  let g := hU.fromSpec
  let K := CommRingCat.KaehlerDifferential (p.appLE V U i)
  let a (j : Fin n) := (basisCofan b).inj j
  let c (j : Fin n) : unit (Spec R) ⟶ (relativeDifferentials p).restrict g :=
    (tildeSelf (R := R)).inv ≫ (tilde.functor R).map (a j) ≫ e.hom
  have h : IsColimit (Cofan.mk ((relativeDifferentials p).restrict g) c) :=
    changeCofan _ _ (tildeSelf (R := R)).symm e (fun _ ↦ rfl)
      (isColimitCofanMkObjOfIsColimit (tilde.functor R) _ _
        (basisCofanIsColimit b))
  exact ⟨frameOfCofan g hU.opensRange_fromSpec c h⟩

/-- The projective-space differentials have rank n on the standard affine charts. -/
theorem projectiveDifferentialsRank :
    Specs.SchemeFoundations.TopExteriorPullback.ProjectiveDifferentialsRank.{u} := by
  intro k _ n
  classical
  let A := CommRingCat.of k
  let S := Spec A
  let P := Specs.SchemeFoundations.RelativeProjectiveSpace.projectiveSpace S n
  obtain ⟨C⟩ := SchemeFoundations.RelativeProjectiveSpace.standardCharts S n
  intro x
  have hx : x ∈ iSup C.opens := by rw [C.cover]; trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
  let U := C.opens i
  let B := CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) k)
  let r : A ⟶ B := CommRingCat.ofHom MvPolynomial.C
  obtain ⟨e₁⟩ := SchemeFoundations.RelativeProjectiveSpace.standardChartDimension C i
  obtain ⟨e₂⟩ := SchemeFoundations.RelativeProjectiveSpace.affineSpecialization A (ULift.{u} (Fin n))
  let E := e₁ ≪≫ e₂
  let e : U.toScheme ≅ Spec B := (Over.forget S).mapIso E
  have hE : e.hom ≫ Spec.map r = U.ι ≫ P.hom := Over.w E.hom
  have hU : IsAffineOpen U := by
    change IsAffine U.toScheme
    exact IsAffine.of_isIso e.hom
  let h : U ≤ P.hom ⁻¹ᵁ (⊤ : S.Opens) := by simp
  let q := P.hom.appLE ⊤ U h
  let a := Scheme.ΓSpecIso A
  let b : Γ(P.left, U) ≅ B := U.topIso.symm ≪≫ asIso e.inv.appTop ≪≫ Scheme.ΓSpecIso B
  have hq : q ≫ U.topIso.inv = (U.ι ≫ P.hom).appTop := by
    have hι : U.ι.appLE U ⊤ U.ι_preimage_self.ge = U.topIso.inv := by
      rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
      congr 1
    rw [← hι]
    exact (Scheme.Hom.appLE_comp_appLE U.ι P.hom (⊤ : S.Opens) U ⊤ h
      U.ι_preimage_self.ge).trans ((U.ι ≫ P.hom).appLE_eq_app (U := (⊤ : S.Opens)))
  have hsq : a.hom ≫ r = q ≫ b.hom := by
    have he : e.inv ≫ (U.ι ≫ P.hom) = Spec.map r := by rw [← hE, Iso.inv_hom_id_assoc]
    calc
      a.hom ≫ r = (Spec.map r).appTop ≫ (Scheme.ΓSpecIso B).hom :=
        (Scheme.ΓSpecIso_naturality r).symm
      _ = ((U.ι ≫ P.hom).appTop ≫ e.inv.appTop) ≫ (Scheme.ΓSpecIso B).hom := by
        rw [← Scheme.Hom.comp_appTop, he]
      _ = q ≫ b.hom := by
        rw [← hq]
        change _ = q ≫ U.topIso.inv ≫ e.inv.appTop ≫ (Scheme.ΓSpecIso B).hom
        simp only [Category.assoc]
  have rb : Module.Basis (Fin n) B (CommRingCat.KaehlerDifferential r) := by
    let R := MvPolynomial (ULift.{u} (Fin n)) k
    let BasisType (α : Algebra k R) := letI := α; Module.Basis (Fin n) R Ω[R⁄k]
    change BasisType (algebraMap k R).toAlgebra
    exact (congrArg BasisType toAlgebra_algebraMap).symm ▸
      (KaehlerDifferential.mvPolynomialBasis k (ULift.{u} (Fin n))).reindex Equiv.ulift
  have hsq' : a.inv ≫ q = r ≫ b.inv := by
    rw [← cancel_epi a.hom, ← Category.assoc, a.hom_inv_id, Category.id_comp,
      ← Category.assoc a.hom r, hsq, Category.assoc, b.hom_inv_id, Category.comp_id]
  exact ⟨U, hi, kaehlerFrameOfBasis P.hom hU (isAffineOpen_top S) h
    (transportKaehlerBasis a.symm b.symm hsq' rb)⟩

end Projective

end
end SchemeFoundations.TopExteriorPullback
