import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaFlatCharts
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaFlatReadBaseChange
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteLocallyFreeDualTensor
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineBaseChangeTensorSections
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveTwistSheaves
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProj
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory Limits
open Scheme.Modules hiding pullback
open scoped TensorProduct
open Specs.SchemeFoundations.AffineModuleOperations (sectionsOn)
open private chartSectionTensor from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineBaseChangeTensorSections
open private isIso_of_locally_app from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
universe u
noncomputable section
namespace GeoVolumeTwo.EtaFlatLift.BC
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- On an affine square the map on the extended module is the pushout ring map
  in the chosen linear coordinates. -/
lemma tensorBij {A B R S : CommRingCat.{u}} {a : A ⟶ R} {b : A ⟶ B}
    {c : R ⟶ S} {d : B ⟶ S} (h : IsPushout a b c d)
    {M : ModuleCat.{u} A} (F : (ModuleCat.extendScalars b.hom).obj M →+ S)
    (e : M ≃ₗ[A] (ModuleCat.restrictScalars a.hom).obj (ModuleCat.of R R))
    (hf : ∀ (v : B) (x : M), F (v • (show (ModuleCat.extendScalars b.hom).obj M from
      (ModuleCat.extendRestrictScalarsAdj b.hom).unit.app M x)) = d v * c (e x)) :
    Function.Bijective F := by
  let : Algebra A B := b.hom.toAlgebra
  let : Algebra A R := a.hom.toAlgebra
  let k : M ≃ₗ[A] R := e
  let p := CommRingCat.isPushout_tensorProduct A B R
  let E : CommRingCat.of (B ⊗[A] R) ≅ S := p.isoIsPushout _ _ h.flip
  have hl (v : B) : E.hom (v ⊗ₜ[A] (1 : R)) = d v :=
    congrArg (fun z : B ⟶ S => z v) (IsPushout.inl_isoIsPushout_hom _ _ p h.flip)
  have hr (r : R) : E.hom ((1 : B) ⊗ₜ[A] r) = c r :=
    congrArg (fun z : R ⟶ S => z r) (IsPushout.inr_isoIsPushout_hom _ _ p h.flip)
  let l := TensorProduct.congr (LinearEquiv.refl A B) k
  have eq : ⇑F = E.hom ∘ l := by
    funext (x : B ⊗[A] M)
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => exact (map_add F x y).trans ((congrArg₂ (· + ·) hx hy).trans (by simp))
    | tmul v x =>
      have H := hf v x
      change F (v • ((1 : B) ⊗ₜ[A] x)) = d v * c (k x) at H
      rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one,← hl,← hr,← map_mul,
        Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul] at H
      exact H
  rw [eq]
  exact (ConcreteCategory.bijective_of_isIso E.hom).comp l.bijective

lemma localIso {X : Scheme.{u}} {M N : X.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent]
    (f : M ⟶ N) {U : X.Opens} (hu : IsAffineOpen U) (hf : Function.Bijective (f.app U))
    (V : X.Opens) (hv : V ≤ U) : IsIso (f.app V) := by
  let i := hu.fromSpec
  let r := (restrictFunctor i).map f
  have hg : IsIso (moduleSpecΓFunctor.map r) := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    change Function.Bijective (f.app (i ''ᵁ ⊤))
    rw [i.image_top_eq_opensRange,hu.opensRange_fromSpec]
    exact hf
  have h : IsIso r := by
    have hn := fromTildeΓNatTrans.naturality r
    change (tilde.functor _).map (moduleSpecΓFunctor.map r) ≫ (N.restrict i).fromTildeΓ =
      (M.restrict i).fromTildeΓ ≫ r at hn
    have : IsIso ((M.restrict i).fromTildeΓ ≫ r) := by rw [← hn]; infer_instance
    exact IsIso.of_isIso_comp_left (M.restrict i).fromTildeΓ r
  have H : IsIso (f.app (i ''ᵁ (i ⁻¹ᵁ V))) := Hom.isIso_iff_isIso_app.mp h _
  rwa [Scheme.Hom.image_preimage_eq_opensRange_inf,hu.opensRange_fromSpec,inf_eq_right.mpr hv] at H

open Specs.SchemeFoundations.ProjTwistingLine (restrictModule)
open private restrictModule_comp restrictModule_smul restrictModule_add restrictModule_refl
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine
open private interCover cover_ext from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveTwistSheaves

section Glue
variable {Y : Scheme.{u}} {M N : Y.Modules} {ι : Type} {U : ι → Y.Opens}

/-- Local linear maps on all subopens of each chart. The gluing below generalizes
  the frame transfer construction in MathGenome ProjectiveTwistSheaves to arbitrary modules. -/
structure LocalMaps (M N : Y.Modules) (U : ι → Y.Opens) where
  act (i : ι) {W : Y.Opens} : W ≤ U i → Γ(M,W) →ₗ[Γ(Y,W)] Γ(N,W)
  res (i : ι) {W V : Y.Opens} (h : W ≤ U i) (k : V ≤ W) (x : Γ(M,W)) :
    restrictModule k (act i h x) = act i (k.trans h) (restrictModule k x)
  agree (i j : ι) {W : Y.Opens} (h : W ≤ U i) (k : W ≤ U j) (x : Γ(M,W)) :
    act i h x = act j k x

variable (L : LocalMaps M N U)
include L
private theorem maps_glue (hU : (⨆ i, U i) = ⊤)
    (W : Y.Opens) (x : Γ(M, W)) :
    ∃! y : Γ(N, W), ∀ i : ι,
      restrictModule (V := W ⊓ U i) inf_le_left y =
        L.act i inf_le_right (restrictModule inf_le_left x) := by
  let Q : TopCat.Sheaf Ab (Y : TopCat.{u}) := ⟨N.presheaf, N.isSheaf⟩
  refine Q.existsUnique_gluing' (fun i => W ⊓ U i) W (fun _ => homOfLE inf_le_left)
    (interCover hU W) _ ?_
  intro i j
  change restrictModule inf_le_left (L.act i inf_le_right (restrictModule inf_le_left x)) =
    restrictModule inf_le_right (L.act j inf_le_right (restrictModule inf_le_left x))
  rw [L.res, L.res, restrictModule_comp, restrictModule_comp]
  exact L.agree i j _ _ _

private def transferSections (hU : (⨆ i, U i) = ⊤)
    (W : Y.Opens) (x : Γ(M, W)) : Γ(N, W) :=
  Classical.choose (maps_glue L hU W x).exists

private theorem transferSections_spec (hU : (⨆ i, U i) = ⊤)
    (W : Y.Opens) (x : Γ(M, W)) (i : ι) :
    restrictModule (V := W ⊓ U i) inf_le_left (transferSections L hU W x) =
      L.act i inf_le_right (restrictModule inf_le_left x) :=
  Classical.choose_spec (maps_glue L hU W x).exists i

def transfer (hU : (⨆ i, U i) = ⊤) : M ⟶ N where
  val :=
    { app := fun W => ModuleCat.ofHom
        { toFun := transferSections L hU W.unop
          map_add' := by
            intro x y
            apply cover_ext hU
            intro i
            rw [restrictModule_add, transferSections_spec, transferSections_spec, transferSections_spec,
              restrictModule_add, map_add]
          map_smul' := by
            intro (r : Γ(Y, W.unop)) (x : Γ(M, W.unop))
            apply cover_ext hU
            intro i
            change restrictModule inf_le_left (transferSections L hU W.unop ((r : Γ(Y, W.unop)) • x)) =
              restrictModule inf_le_left ((r : Γ(Y, W.unop)) • transferSections L hU W.unop x)
            rw [restrictModule_smul, transferSections_spec, transferSections_spec, restrictModule_smul,
              _root_.map_smul] }
      naturality := by
        intro V W k
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro (x : Γ(M, V.unop))
        let e : W.unop ≤ V.unop := k.unop.le
        change transferSections L hU W.unop (restrictModule e x) =
          restrictModule e (transferSections L hU V.unop x)
        apply cover_ext hU
        intro i
        have l := transferSections_spec L hU W.unop (restrictModule e x) i
        have r := congrArg (restrictModule (inf_le_inf_right (U i) e))
          (transferSections_spec L hU V.unop x i)
        rw [restrictModule_comp] at l
        rw [restrictModule_comp, L.res, restrictModule_comp] at r
        rw [restrictModule_comp]
        exact l.trans r.symm }


theorem transfer_local (hU : (⨆ i, U i) = ⊤)
    (i : ι) {W : Y.Opens} (hW : W ≤ U i) (x : Γ(M, W)) :
    (transfer L hU).app W x = L.act i hW x := by
  have aux (V : Y.Opens) (hV : V ≤ W) (hi : V ≤ U i) (heq : V = W)
      (e : restrictModule hV (transferSections L hU W x) =
        L.act i hi (restrictModule hV x)) :
      transferSections L hU W x = L.act i hW x := by
    subst V
    simpa only [restrictModule_refl] using e
  exact aux _ inf_le_left inf_le_right (inf_eq_left.mpr hW)
    (transferSections_spec L hU W x i)
end Glue

section Square
variable {X Y W V : Scheme.{u}} {f : W ⟶ X} {k : V ⟶ Y} {g : V ⟶ W} {p : Y ⟶ X}
  (h : IsPullback g k f p)

abbrev funcs {S T : Scheme.{u}} (a : S ⟶ T) :=
  (pushforward a).obj (SheafOfModules.unit S.ringCatSheaf)
include h
lemma preimageEq (U : X.Opens) : k ⁻¹ᵁ (p ⁻¹ᵁ U) = g ⁻¹ᵁ (f ⁻¹ᵁ U) := by
  rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage,h.w]

def baseApp (U : X.Opens) : Γ(funcs f,U) →ₗ[Γ(X,U)] Γ((pushforward p).obj (funcs k),U) where
  toFun := g.appLE _ _ (preimageEq h U).le
  map_add' := by intros; exact map_add _ _ _
  map_smul' := by
    intro r x
    change g.appLE _ _ (preimageEq h U).le (f.app U r * (show Γ(W,f ⁻¹ᵁ U) from x)) =
      k.app _ (p.app _ r) * g.appLE _ _ (preimageEq h U).le x
    rw [map_mul]
    congr 1
    have a := Scheme.Hom.appLE_comp_appLE g f U _ _ le_rfl (preimageEq h U).le
    have b := Scheme.Hom.appLE_comp_appLE k p U _ _ le_rfl le_rfl
    simp only [Scheme.Hom.appLE_eq_app,h.w] at a b
    exact ConcreteCategory.congr_hom (a.trans b.symm) r

lemma baseRes {U D : X.Opens} (l : D ≤ U) (x : Γ(funcs f,U)) :
    restrictModule l (baseApp h U x) = baseApp h D (restrictModule l x) := by
  have a := Scheme.Hom.appLE_map g (preimageEq h U).le (homOfLE (k.preimage_mono (p.preimage_mono l))).op
  have b := Scheme.Hom.map_appLE g (preimageEq h D).le (homOfLE (f.preimage_mono l)).op
  exact ConcreteCategory.congr_hom (a.trans b.symm) x

lemma basePush [IsAffineHom f] [IsAffineHom p] {U : X.Opens} (hu : IsAffineOpen U) :
    IsPushout (f.app U) (p.app U) (g.appLE _ _ (preimageEq h U).le) (k.app (p ⁻¹ᵁ U)) := by
  have ht : k ⁻¹ᵁ (p ⁻¹ᵁ U) = g ⁻¹ᵁ (f ⁻¹ᵁ U) ⊓ k ⁻¹ᵁ (p ⁻¹ᵁ U) :=
    (inf_eq_right.mpr (preimageEq h U).le).symm
  have H := (isIso_pushoutSection_iff ..).mp (isIso_pushoutSection_of_isAffineOpen
    h le_rfl le_rfl ht hu (hu.preimage p) (hu.preimage f))
  simp only [Scheme.Hom.appLE_eq_app] at H
  exact H

open Specs.SchemeFoundations.RepresentableProjectivePoints (pullSection)
lemma bij [IsAffineHom f] [IsAffineHom p] {U : X.Opens} (hu : IsAffineOpen U)
    {M : X.Modules} {N : Y.Modules} [M.IsQuasicoherent]
    (a : (Scheme.Modules.pullback p).obj M ⟶ N)
    (e : Γ(M,U) ≃ₗ[Γ(X,U)] Γ(funcs f,U))
    (l : Γ(N,p ⁻¹ᵁ U) ≃ₗ[Γ(Y,p ⁻¹ᵁ U)] Γ(funcs k,p ⁻¹ᵁ U))
    (ha : ∀ x : Γ(M,U), l (a.app _ (pullSection p x)) = baseApp h U (e x)) :
    Function.Bijective (a.app (p ⁻¹ᵁ U)) := by
  obtain ⟨d,hd⟩ := chartSectionTensor p hu M inferInstance
  let b := (sectionsOn Y (p ⁻¹ᵁ U)).map a
  let F := l.toLinearMap.comp (d.inv ≫ b).hom
  have H : Function.Bijective F := by
    apply tensorBij (basePush h hu) (M := (sectionsOn X U).obj M) F.toAddMonoidHom e
    intro v x
    erw [← hd x]
    change F (v • d.hom (pullSection p x)) = _
    rw [_root_.map_smul]
    have he : F (d.hom (pullSection p x)) = baseApp h U (e x) := by
      change l (a.app _ (d.inv (d.hom (pullSection p x)))) = _
      rw [Iso.hom_inv_id_apply]
      exact ha x
    rw [he]
    rfl
  exact (Function.Bijective.of_comp_iff' l.bijective _).mp
    ((Function.Bijective.of_comp_iff (⇑l ∘ ⇑(a.app (p ⁻¹ᵁ U))) (ConcreteCategory.bijective_of_isIso d.inv)).mp H)


/-- Glue over the old base, take the adjoint and check it on the inverse images
  of the affine charts by the tensor description of pullback. -/
lemma isoOfLocal [IsAffineHom f] [IsAffineHom p] {M : X.Modules} {N : Y.Modules}
    (hm : IsFiniteLocallyFree M) (hn : IsFiniteLocallyFree N)
    {U : Fin 2 → X.Opens} (hc : iSup U = ⊤) (hu : ∀ i, IsAffineOpen (U i))
    (L : LocalMaps M ((pushforward p).obj N) U)
    (e : ∀ i, Γ(M,U i) ≃ₗ[Γ(X,U i)] Γ(funcs f,U i))
    (l : ∀ i, Γ(N,p ⁻¹ᵁ U i) ≃ₗ[Γ(Y,p ⁻¹ᵁ U i)] Γ(funcs k,p ⁻¹ᵁ U i))
    (ha : ∀ i x, l i (L.act i le_rfl x) = baseApp h (U i) (e i x)) :
    ∃ a : (Scheme.Modules.pullback p).obj M ≅ N,
      ∀ i x, l i (a.hom.app _ (pullSection p (M := M) (V := U i) x)) =
        baseApp h (U i) (e i x) := by
  let adj := pullbackPushforwardAdjunction p
  let a := (adj.homEquiv M N).symm (transfer L hc)
  have eq : adj.unit.app M ≫ (pushforward p).map a = transfer L hc :=
    (adj.homEquiv M N).apply_symm_apply _
  have H (i) (x : Γ(M,U i)) : l i (a.app _ (pullSection p x)) = baseApp h (U i) (e i x) := by
    have E := congrArg (fun z => z.app (U i) x) eq
    have E := E.trans (transfer_local L hc i le_rfl x)
    exact (congrArg (l i) E).trans (ha i x)
  have := SchemeFoundations.FiniteLocallyFreeDualTensor.finiteLocallyFree_isQuasicoherent M hm
  have := SchemeFoundations.FiniteLocallyFreeDualTensor.finiteLocallyFree_isQuasicoherent N hn
  have := SchemeFoundations.RelativeProj.isQuasicoherent_pullback p M ‹M.IsQuasicoherent›
  have : IsIso a := by
    apply isIso_of_locally_app
    intro y
    obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
      (show p y ∈ ⨆ i, U i by rw [hc]; trivial)
    exact ⟨_,hi,localIso a ((hu i).preimage p) (bij h (hu i) a (e i) (l i) (H i))⟩
  exact ⟨asIso a,H⟩
end Square

open Specs.GeoVolumeTwo.EtaTorsorParam
open Chart
open SchemeFoundations.LineBundles (tensorSection)
open private Frame Frame.power Frame.sec Frame.isFrame Frame.power_change Frame.restrict Frame.restrict_power from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveTwistSheaves
open private tensorSection_smul from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
variable {R : Type u} [CommRing R] {C : Charts (.of R)} {Z : Over (P (.of R)).left}
    {A B : Type u} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (G : Geometry C A) (H : Geometry C B) (q : A →ₐ[R] B)
    (W : (total Z (test R A)).Etale) (V : (total Z (test R B)).Etale)

lemma chartsCover : iSup (Chart.chart G) = ⊤ := by
  change (⨆ i, Chart.chart G i) = ⊤
  simp_rw [chart_eq,← Scheme.Hom.preimage_iSup,C.cover]
  rfl

lemma preChart (i : Fin 2) : lineMap G H q ⁻¹ᵁ Chart.chart G i = Chart.chart H i := by
  rw [chart_eq,chart_eq,← Scheme.Hom.comp_preimage,show lineMap G H q ≫ G.p = H.p from G.pb.lift_fst ..]

/-- Division by the frame of exponent -e changes the coefficient by the e-th
  power of the coordinate ratio. -/
lemma changeLocal {i j : Fin 2} {U : (P (.of A)).left.Opens}
    (hi : U ≤ Chart.chart G i) (hj : U ≤ Chart.chart G j) (e : ℤ)
    (u : Γ((P (.of A)).left,U)ˣ)
    (hu : restrictModule (show U ≤ ⊤ from le_top) (G.q.sectionAt i) =
      (u : Γ((P (.of A)).left,U)) • restrictModule (show U ≤ ⊤ from le_top) (G.q.sectionAt j))
    (x : Γ(twisted G W e,U)) :
    localUntwist G W hi e x =
      (↑(u ^ e) : Γ((P (.of A)).left,U)) • localUntwist G W hj e x := by
  let a := Frame.restrict (coord G.q i) hi
  let b := Frame.restrict (coord G.q j) hj
  have res (k : Fin 2) (hk : U ≤ Chart.chart G k) :
      Frame.sec (Frame.restrict (coord G.q k) hk) =
        restrictModule le_top (G.q.sectionAt k) (V := U) := by
    change restrictModule hk (restrictModule le_top (G.q.sectionAt k)) = _
    rw [restrictModule_comp]
  have hab : Frame.sec a = (u : Γ((P (.of A)).left,U)) • Frame.sec b := by rw [res,res,hu]
  have fac (k : Fin 2) (hk : U ≤ Chart.chart G k) :
      tensorSection (pushed G W) _ U (localUntwist G W hk e x)
        (Frame.sec (Frame.power (Frame.restrict (coord G.q k) hk) (-e))) = x := by
    rw [← Frame.restrict_power]
    exact (localUntwist G W hk e).symm_apply_apply _
  apply (Chart.tensorBij (pushed G W) _ (Frame.isFrame (Frame.power a (-e)))).injective
  change tensorSection (pushed G W) _ _ (localUntwist G W hi e x) _ =
    tensorSection (pushed G W) _ _ _ (Frame.sec (Frame.power a (-e)))
  rw [fac,Frame.power_change b a u hab,tensorSection_smul,zpow_neg,
    ← Units.val_mul,mul_inv_cancel,Units.val_one,one_smul,fac]

open Specs.SchemeFoundations.RepresentableProjectivePoints (pullSection)
variable {g : V.left ⟶ W.left}
  (h : IsPullback g V.hom W.hom (changeTotal Z (along q)))
local notation "π" => lineMap G H q
local notation "sq" => toLine_change G H q W V g h

lemma below {i : Fin 2} {U : (P (.of A)).left.Opens} (hi : U ≤ Chart.chart G i) :
    π ⁻¹ᵁ U ≤ Chart.chart H i := ((π).preimage_mono hi).trans (preChart G H q i).le

def send (e : ℤ) {i : Fin 2} {U : (P (.of A)).left.Opens} (hi : U ≤ Chart.chart G i) :
    Γ(twisted G W e,U) →ₗ[Γ((P (.of A)).left,U)]
      Γ((pushforward π).obj (twisted H V e),U) where
  toFun x := (localUntwist H V (below G H q hi) e).symm
    (baseApp sq U (localUntwist G W hi e x))
  map_add' := by intros; simp only [map_add]
  map_smul' := by
    intro r x
    rw [_root_.map_smul,_root_.map_smul]
    exact (localUntwist H V (below G H q hi) e).symm.map_smul ((π).app U r) _

lemma send_eq (e : ℤ) {i : Fin 2} {U : (P (.of A)).left.Opens} (hi : U ≤ Chart.chart G i)
    (x : Γ(twisted G W e,U)) :
    localUntwist H V (below G H q hi) e (send G H q W V h e hi x) =
      baseApp sq U (localUntwist G W hi e x) :=
  (localUntwist H V (below G H q hi) e).apply_symm_apply _

/-- Transport the functions in the coordinate frames. Both ratios come from
  the same base chart, so the maps agree on overlaps. -/
def twistMaps (e : ℤ) :
    LocalMaps (twisted G W e) ((pushforward π).obj (twisted H V e)) (Chart.chart G) where
  act _ := send G H q W V h e
  res := by
    intro i U D hi k x
    apply (localUntwist H V (below G H q (k.trans hi)) e).injective
    change localUntwist H V (((π).preimage_mono k).trans (below G H q hi)) e
      (restrictModule ((π).preimage_mono k) (M := twisted H V e) _) = _
    rw [untwist_res H V (below G H q hi),send_eq,send_eq,untwist_res G W hi]
    exact baseRes sq k _
  agree := by
    intro i j U hi hj x
    obtain ⟨u,hu,eu⟩ := ratio G i j U hi hj
    obtain ⟨v,hv,ev⟩ := ratio H i j _ (below G H q hi) (below G H q hj)
    have hvu : v = Units.map ((π).app U).hom.toMonoidHom u := by
      apply Units.ext
      change (v : Γ((P (.of B)).left,π ⁻¹ᵁ U)) = (π).app U (u : Γ((P (.of A)).left,U))
      rw [hu,hv]
      have E := Scheme.Hom.appLE_comp_appLE π G.p (C.opens j) U _ (hj.trans (chart_eq G j).le) le_rfl
      simp only [Scheme.Hom.appLE_eq_app,show π ≫ G.p = H.p from G.pb.lift_fst ..] at E
      exact (ConcreteCategory.congr_hom E _).symm
    apply (localUntwist H V (below G H q hi) e).injective
    rw [send_eq,changeLocal H V (below G H q hi) (below G H q hj) e v ev,send_eq,changeLocal G W hi hj e u eu,
      _root_.map_smul,hvu,← map_zpow]
    rfl

open private moduleHom_naturality from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine

lemma read_formula (e : ℤ) (i : (Scheme.Modules.pullback π).obj (twisted G W e) ≅ twisted H V e)
    (hi : ∀ j x, localUntwist H V (below G H q (le_refl (Chart.chart G j))) e
      (i.hom.app _ (pullSection π (M := twisted G W e) (V := Chart.chart G j) x)) =
        baseApp sq _ (localUntwist G W (le_refl (Chart.chart G j)) e x))
    (D : Probe C) (t : D.overBase ⟶ test R B) (x : Γ(twisted G W e,⊤)) :
    Chart.read H V t e (i.hom.app ⊤ (pullSection π x)) =
      (localChange q g h t).appTop (Chart.read G W (t ≫ along q) e x) := by
  let U := Chart.chart G D.i
  let K := π ⁻¹ᵁ U
  have l : ⊤ ≤ point H t ⁻¹ᵁ K := by
    unfold K U
    rw [preChart]
    exact inside_point H t
  have lk : ⊤ ≤ Chart.fst V t ⁻¹ᵁ (toLine H V ⁻¹ᵁ K) := by
    rw [← Scheme.Hom.comp_preimage,(cartesian H V t).w,Scheme.Hom.comp_preimage]
    exact (show ⊤ ≤ snd V t ⁻¹ᵁ ⊤ from le_rfl).trans ((snd V t).preimage_mono l)
  let y := i.hom.app ⊤ (pullSection π x)
  have he : restrictModule (show K ≤ ⊤ from le_top) y =
      i.hom.app K (pullSection π (restrictModule (show U ≤ ⊤ from le_top) x)) := by
    exact moduleHom_naturality ((pullbackPushforwardAdjunction π).unit.app (twisted G W e) ≫
      (pushforward π).map i.hom) (show U ≤ ⊤ from le_top) x
  have E := hi D.i (restrictModule le_top x)
  rw [← he,localUntwist_global,localUntwist_global,restrictModule_refl] at E
  rw [read_eq H V t e y (below G H q (le_refl U)) l,E]
  have ht : localChange q g h t ≫ Chart.fst W (t ≫ along q) = Chart.fst V t ≫ g := by
    simp [localChange,Chart.fst]
  have a := Scheme.Hom.appLE_comp_appLE (Chart.fst V t) g _ _ _ (preimageEq sq U).le lk
  have b := Scheme.Hom.appLE_comp_appLE (localChange q g h t) (Chart.fst W (t ≫ along q))
    _ ⊤ ⊤ (inside G W (t ≫ along q)) le_rfl
  simp only [ht] at b
  rw [Scheme.Hom.appTop,(localChange q g h t).app_eq_appLE]
  exact ConcreteCategory.congr_hom (a.trans b.symm) (localValue (pushed G W) G.q D.i e x)

variable [IsFinite Z.hom] [Flat Z.hom] [LocallyOfFinitePresentation Z.hom]
    [IsFinite W.hom] [IsFinite V.hom]
include h

/-- The concrete comparison for direct use in Atlas.compare. The independent
  specification records the graph of Chart.read via its defining frame equation. -/
theorem compare :
    ∃ p : (P (.of B)).left ⟶ (P (.of A)).left,
      IsPullback p (P (.of B)).hom (P (.of A)).hom (along q).left ∧
      p ≫ G.p = H.p ∧ Specs.SchemeFoundations.RepresentableProjectivePoints.IsPulledBack p G.q H.q ∧
      IsPullback g (toLine H V) (toLine G W) p ∧
      Nonempty ((Scheme.Modules.pullback p).obj (pushed G W) ≅ pushed H V) ∧
      ∀ e : ℤ, ∃ i : (Scheme.Modules.pullback p).obj (twisted G W e) ≅ twisted H V e,
        ∀ (D : Probe C) (t : D.overBase ⟶ test R B) x,
          Chart.read H V t e (i.hom.app ⊤ (pullSection p x)) =
            (localChange q g h t).appTop (Chart.read G W (t ≫ along q) e x) := by
  refine ⟨π,lineMap_pb G H q,G.pb.lift_fst ..,lineMap_tuple G H q,sq,?_,?_⟩
  · have : IsFinite (toLine G W) := (toLine_properties G W).1
    have : IsAffineHom π := MorphismProperty.of_isPullback (P := @IsAffineHom)
      (lineMap_pb G H q).flip (inferInstanceAs (IsAffineHom (Spec.map (CommRingCat.ofHom q.toRingHom))))
    let L : LocalMaps (pushed G W) ((pushforward π).obj (pushed H V)) (Chart.chart G) :=
      { act := fun _ {_} _ => baseApp sq _
        res := fun _ {_ _} _ k x => baseRes sq k x
        agree := fun _ _ {_} _ _ _ => rfl }
    obtain ⟨a,_⟩ := isoOfLocal sq (finitePushed G W) (finitePushed H V)
      (chartsCover G) (chart_affine G) L (fun _ => .refl _ _) (fun _ => .refl _ _) (fun _ _ => rfl)
    exact ⟨a⟩
  · intro e
    have : IsFinite (toLine G W) := (toLine_properties G W).1
    have : IsAffineHom π := MorphismProperty.of_isPullback (P := @IsAffineHom)
      (lineMap_pb G H q).flip (inferInstanceAs (IsAffineHom (Spec.map (CommRingCat.ofHom q.toRingHom))))
    obtain ⟨a,ha⟩ := isoOfLocal sq (finiteTwisted G W e) (finiteTwisted H V e)
      (chartsCover G) (chart_affine G) (twistMaps G H q W V h e)
      (fun j => localUntwist G W (le_refl (Chart.chart G j)) e)
      (fun j => localUntwist H V (below G H q (le_refl (Chart.chart G j))) e)
      (fun j => send_eq G H q W V h e (le_refl (Chart.chart G j)))
    exact ⟨a,read_formula G H q W V h e a ha⟩

omit h [IsFinite Z.hom] [Flat Z.hom] [LocallyOfFinitePresentation Z.hom] [IsFinite W.hom] in
lemma readValue {D : Probe C} (t : D.overBase ⟶ test R A) (e : ℤ)
    (x : Γ(twisted G W e,⊤)) :
    Specs.GeoVolumeTwo.EtaFlatReadBaseChange.value G W t e x (Chart.read G W t e x) :=
  ⟨localValue (pushed G W) G.q D.i e x,inside G W t,
    (untwist (pushed G W) G.q D.i e).symm_apply_apply _,rfl⟩
end GeoVolumeTwo.EtaFlatLift.BC

namespace GeoVolumeTwo.EtaFlatLift
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem readBaseChange : Specs.GeoVolumeTwo.EtaFlatReadBaseChange.comparison.{u} := by
  intro R _ _ _ C Z _ _ _ A B _ _ _ _ G H q W _ V _ g h
  obtain ⟨p,hp,he,ht,hg,hw,hi⟩ := BC.compare G H q W V h
  refine ⟨p,hp,he,ht,hg,hw,fun e => ?_⟩
  obtain ⟨a,ha⟩ := hi e
  refine ⟨a,fun D t x => ⟨_,BC.readValue G W (t ≫ along q) e x,?_⟩⟩
  rw [← ha]
  exact BC.readValue H V t e _
end GeoVolumeTwo.EtaFlatLift
