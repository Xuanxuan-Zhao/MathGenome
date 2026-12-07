import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.IntersectionDiagonalTor
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AssociatedAffineSheaves
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.Intersection.FieldDiagonalTor
import MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.Intersection.DVRExteriorTensorResolution
import Mathlib.RingTheory.Flat.CategoryTheory
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.Topology.Sheaves.Sheafify
import MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.Intersection.IsolatedTorSupport

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry MonoidalCategory TensorProduct

universe u

namespace SchemeFoundations.IntersectionDiagonalTor

open _root_.SchemeFoundations.LineBundleSpecs (ModuleStalk tensor)
open _root_.AdvCommAlg.Koszul (homology listIdeal)
open CommutativeAlgebraNotes.Intersection.IsolatedTorSupport (koszulHomologyTorEquiv)
open CommutativeAlgebraNotes.Intersection.IsolatedTorSupport.Specs (Tor)
open P103.Specs.Ch11.TorBalance (commRightFunctor)
open P103.Ch11.ExtTorDefinitions (resolutionFamily torMaps)
open P103.Ch11.ExtTorDefinitions (torMapLinear)

noncomputable section

private def torCongr {R : Type u} [CommRing R] {M M' N N' : ModuleCat.{u} R}
    (a : M ≅ M') (b : N ≅ N') (q : ℕ) : Tor M N q ≃ₗ[R] Tor M' N' q := by
  let F := commRightFunctor R
  let P := resolutionFamily Rᵐᵒᵖ (F.obj M)
  let P' := resolutionFamily Rᵐᵒᵖ (F.obj M')
  let T := torMaps.{u,u,u} (R := R) q
  let f := torMapLinear R q (F.map a.hom) b.hom
  let g := torMapLinear R q (F.map a.inv) b.inv
  have h₁ : ∀ x : Tor M' N' q, f (g x) = x := by
    intro x
    change T.map P P' (F.map a.hom) b.hom (T.map P' P (F.map a.inv) b.inv x) = x
    have h := T.comp P' P P' (F.map a.inv) (F.map a.hom) b.inv b.hom
    rw [← F.map_comp, a.inv_hom_id, F.map_id, b.inv_hom_id, T.id] at h
    exact (LinearMap.congr_fun h x).symm
  have h₂ : ∀ x : Tor M N q, g (f x) = x := by
    intro x
    change T.map P' P (F.map a.inv) b.inv (T.map P P' (F.map a.hom) b.hom x) = x
    have h := T.comp P P' P (F.map a.hom) (F.map a.inv) b.hom b.inv
    rw [← F.map_comp, a.hom_inv_id, F.map_id, b.hom_inv_id, T.id] at h
    exact (LinearMap.congr_fun h x).symm
  exact { f with invFun := g, left_inv := h₂, right_inv := h₁ }

private def quotientDiagonalIso {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) (hs : Function.Surjective φ)
    (I : Ideal A) (hI : I = RingHom.ker φ) :
    letI : Module A B := Module.compHom B φ
    ModuleCat.of A (A ⧸ I) ≅ ModuleCat.of A B := by
  letI : Module A B := Module.compHom B φ
  let e := (Ideal.quotEquivOfEq hI).trans (RingHom.quotientKerEquivOfSurjective hs)
  have h (a : A) : e (Ideal.Quotient.mk I a) = φ a := rfl
  let e' : (A ⧸ I) ≃ₗ[A] B :=
    { e.toAddEquiv with
      map_smul' := fun a t => by
        change e (Ideal.Quotient.mk I a * t) = φ a * e t
        rw [map_mul, h] }
  exact e'.toModuleIso

/-- The diagonal Koszul complex computes Tor over the product stalk against the
original stalk, viewed via the actual diagonal map. -/
private def koszulStalkTorEquiv {k : Type u} [Field k] {P : Scheme.{u}}
    (p : P ⟶ Spec (.of k)) [IsSeparated p] (x : P) (F G : P.Modules) :
    let δ := pullback.diagonal p
    let A := (pullback p p).presheaf.stalk (δ x)
    let B := P.presheaf.stalk x
    let E := tensor ((Scheme.Modules.pullback (pullback.fst p p)).obj F)
      ((Scheme.Modules.pullback (pullback.snd p p)).obj G)
    ∀ z : List A, RingTheory.Sequence.IsRegular A z →
      listIdeal z = RingHom.ker (δ.stalkMap x).hom →
      ∀ q : ℕ,
        letI : Module A B := Module.compHom B (δ.stalkMap x).hom
        homology (ModuleStalk E (δ x)) z q ≃ₗ[A]
          Tor (ModuleCat.of A B) (ModuleCat.of A (ModuleStalk E (δ x))) q := by
  dsimp only
  intro z hz hI q
  let δ := pullback.diagonal p
  let A := (pullback p p).presheaf.stalk (δ x)
  let B := P.presheaf.stalk x
  let E := tensor ((Scheme.Modules.pullback (pullback.fst p p)).obj F)
    ((Scheme.Modules.pullback (pullback.snd p p)).obj G)
  letI : Module A B := Module.compHom B (δ.stalkMap x).hom
  exact (koszulHomologyTorEquiv (ModuleCat.of A (ModuleStalk E (δ x))) z hz q).trans
    (torCongr (quotientDiagonalIso (δ.stalkMap x).hom (δ.stalkMap_surjective x) _ hI)
      (Iso.refl _) q)


section ProductChart

variable {k : Type u} [Field k] {P : Scheme.{u}} (p : P ⟶ Spec (.of k))
variable (C : CommRingCat.{u}) [Algebra k C]

private abbrev chartBaseMap : Spec C ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k C))

private abbrev chartMultiplication : CommRingCat.of (C ⊗[k] C) ⟶ C :=
  CommRingCat.ofHom (Algebra.TensorProduct.lmul' k).toRingHom

variable (i : Spec C ⟶ P) (h : chartBaseMap (k := k) C = i ≫ p)

private abbrev chartProductMapAux :
    pullback (chartBaseMap (k := k) C) (chartBaseMap (k := k) C) ⟶ pullback p p :=
  pullback.map _ _ p p i i (𝟙 _) (by simpa only [Category.comp_id] using h)
    (by simpa only [Category.comp_id] using h)

private def chartProductMap : Spec (.of (C ⊗[k] C)) ⟶ pullback p p :=
  (pullbackSpecIso k C C).inv ≫ chartProductMapAux p C i h

private instance chartProductMap_isOpenImmersion [IsOpenImmersion i] :
    IsOpenImmersion (chartProductMap p C i h) := by
  have : IsOpenImmersion (chartProductMapAux p C i h) :=
    Scheme.pullback_map_isOpenImmersion _ _ p p i i (𝟙 _)
      (by simpa only [Category.comp_id] using h) (by simpa only [Category.comp_id] using h)
  unfold chartProductMap
  infer_instance

private theorem chartProductMap_fst :
    chartProductMap p C i h ≫ pullback.fst p p =
      Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) ≫ i := by
  rw [chartProductMap, Category.assoc, pullback.lift_fst, ← Category.assoc]
  exact congrArg (· ≫ i) (pullbackSpecIso_inv_fst k C C)

private theorem chartProductMap_snd :
    chartProductMap p C i h ≫ pullback.snd p p =
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : C →ₐ[k] C ⊗[k] C).toRingHom) ≫ i := by
  rw [chartProductMap, Category.assoc, pullback.lift_snd, ← Category.assoc]
  exact congrArg (· ≫ i) (pullbackSpecIso_inv_snd k C C)

private theorem chartProductMap_diagonal :
    Spec.map (chartMultiplication (k := k) C) ≫ chartProductMap p C i h =
      i ≫ pullback.diagonal p := by
  rw [chartProductMap, ← Category.assoc, ← diagonal_SpecMap]
  apply pullback.hom_ext
  · simp only [Category.assoc, pullback.lift_fst, pullback.diagonal_fst, Category.comp_id]
    rw [← Category.assoc]
    change (pullback.diagonal (chartBaseMap (k := k) C) ≫ pullback.fst _ _) ≫ i = i
    rw [pullback.diagonal_fst, Category.id_comp]
  · simp only [Category.assoc, pullback.lift_snd, pullback.diagonal_snd, Category.comp_id]
    rw [← Category.assoc]
    change (pullback.diagonal (chartBaseMap (k := k) C) ≫ pullback.snd _ _) ≫ i = i
    rw [pullback.diagonal_snd, Category.id_comp]

end ProductChart

/-- Choose an affine chart containing the point and equip its coordinate ring
with the algebra structure from the given map to the field. -/
private theorem existsAffineChartOverField {k : Type u} [Field k] {P : Scheme.{u}}
    (p : P ⟶ Spec (.of k)) (x : P) :
    ∃ (C : CommRingCat.{u}) (a : Algebra k C),
      letI := a
      ∃ (i : Spec C ⟶ P) (y : Spec C),
        IsOpenImmersion i ∧ i y = x ∧ chartBaseMap (k := k) C = i ≫ p := by
  obtain ⟨C, i, hi, ⟨y, hy⟩, _⟩ :=
    Scheme.exists_affine_mem_range_and_range_subset (U := ⊤) (show x ∈ (⊤ : P.Opens) from trivial)
  let a : CommRingCat.of k ⟶ C := (Scheme.Spec.preimage (i ≫ p)).unop
  let : Algebra k C := a.hom.toAlgebra
  refine ⟨C, ‹Algebra k C›, i, y, hi, hy, ?_⟩
  exact Scheme.Spec.map_preimage (i ≫ p)

section AffineModules

open Scheme.Modules (restrictFunctorIsoPullback pullbackComp pullbackCongr)
open _root_.Specs.SchemeFoundations.AssociatedAffineSheaves (moduleSheaf moduleBaseChangeIsoType)
open _root_.SchemeFoundations.LineBundles (tensorRestrictIso tensorIso)

/-- Comparison on an affine chart for an individual factor of the external product. -/
private def restrictPullbackToAffine {P X : Scheme.{u}} {C D : CommRingCat.{u}}
    (i : Spec C ⟶ P) [IsOpenImmersion i] (j : Spec D ⟶ X) [IsOpenImmersion j]
    (f : X ⟶ P) (r : C ⟶ D) (h : j ≫ f = Spec.map r ≫ i)
    (F : P.Modules) (M : ModuleCat.{u} C) (e : F.restrict i ≅ moduleSheaf M)
    (c : moduleBaseChangeIsoType.{u}) :
    ((Scheme.Modules.pullback f).obj F).restrict j ≅ moduleSheaf ((ModuleCat.extendScalars r.hom).obj M) :=
  (restrictFunctorIsoPullback j).app _ ≪≫
    (pullbackComp j f).app F ≪≫
    (pullbackCongr h).app F ≪≫
    (pullbackComp (Spec.map r) i).symm.app F ≪≫
    (Scheme.Modules.pullback (Spec.map r)).mapIso ((restrictFunctorIsoPullback i).symm.app F ≪≫ e) ≪≫
    (c C D r).app M

/-- On the product chart, the actual sheaf external product is the sheaf tensor
of the two affine scalar extensions. -/
private theorem restrictExternalProduct {P S : Scheme.{u}} (p : P ⟶ S)
    {C D : CommRingCat.{u}} (i : Spec C ⟶ P) [IsOpenImmersion i]
    (j : Spec D ⟶ Limits.pullback p p) [IsOpenImmersion j]
    (l r : C ⟶ D)
    (hl : j ≫ Limits.pullback.fst p p = Spec.map l ≫ i)
    (hr : j ≫ Limits.pullback.snd p p = Spec.map r ≫ i)
    (F G : P.Modules) (M N : ModuleCat.{u} C)
    (e : F.restrict i ≅ moduleSheaf M) (d : G.restrict i ≅ moduleSheaf N) :
    Nonempty ((tensor
        ((Scheme.Modules.pullback (Limits.pullback.fst p p)).obj F)
        ((Scheme.Modules.pullback (Limits.pullback.snd p p)).obj G)).restrict j ≅
      tensor (moduleSheaf ((ModuleCat.extendScalars l.hom).obj M))
        (moduleSheaf ((ModuleCat.extendScalars r.hom).obj N))) := by
  obtain ⟨c, _⟩ := _root_.SchemeFoundations.AssociatedAffineSheaves.module_pullback_stalk.{u}
  exact ⟨tensorRestrictIso j _ _ ≪≫ tensorIso
    (restrictPullbackToAffine i j _ l hl F M e c)
    (restrictPullbackToAffine i j _ r hr G N d c)⟩

end AffineModules

section TensorStalk

open Opposite TopologicalSpace
open _root_.SchemeFoundations.LineBundleSpecs (tensorPresheaf)

variable {X : Scheme.{u}} (M N : X.Modules) (x : X)

local notation "A" => X.presheaf.stalk x
local notation "T" => tensorPresheaf M N
private abbrev tensorAbPresheaf : TopCat.Presheaf Ab.{u} (X : TopCat) :=
  (tensorPresheaf M N).presheaf

local notation "Ta" => tensorAbPresheaf M N
local notation "W" => ModuleStalk M x ⊗[A] ModuleStalk N x

set_option backward.isDefEq.respectTransparency false in
private def tensorGermLinear (U : X.Opens) (hx : x ∈ U) :
    ModuleCat.of Γ(X,U) (Γ(M,U) ⊗[Γ(X,U)] Γ(N,U)) ⟶
      (ModuleCat.restrictScalars (X.presheaf.germ U x hx).hom).obj (ModuleCat.of A W) := by
  let m := M.presheaf.germ U x hx
  let n := N.presheaf.germ U x hx
  exact ModuleCat.MonoidalCategory.tensorLift
      (fun s t => m s ⊗ₜ[A] n t)
      (fun s s' t => by rw [map_add, TensorProduct.add_tmul])
      (fun a s t => by
        change m (a • s) ⊗ₜ[A] n t = (X.presheaf.germ U x hx a) • (m s ⊗ₜ[A] n t)
        have hs : m (a • s) = X.presheaf.germ U x hx a • m s :=
          PresheafOfModules.germ_smul (R := X.presheaf) M.val x U hx a s
        rw [hs, TensorProduct.smul_tmul'])
      (fun s t t' => by rw [map_add, TensorProduct.tmul_add])
      (fun a s t => by
        change m s ⊗ₜ[A] n (a • t) = (X.presheaf.germ U x hx a) • (m s ⊗ₜ[A] n t)
        have ht : n (a • t) = X.presheaf.germ U x hx a • n t :=
          PresheafOfModules.germ_smul (R := X.presheaf) N.val x U hx a t
        rw [ht, TensorProduct.tmul_smul])


private def tensorGerm (U : X.Opens) (hx : x ∈ U) :
    (Ta).obj (op U) ⟶ AddCommGrpCat.of W :=
  AddCommGrpCat.ofHom (tensorGermLinear M N x U hx).hom.toAddMonoidHom

private theorem tensorGerm_tmul (U : X.Opens) (hx : x ∈ U)
    (s : Γ(M, U)) (t : Γ(N, U)) :
    tensorGerm M N x U hx (s ⊗ₜ[Γ(X, U)] t) =
      M.presheaf.germ U x hx s ⊗ₜ[A] N.presheaf.germ U x hx t := rfl

set_option backward.isDefEq.respectTransparency false in
private theorem tensorGerm_res {U V : X.Opens} (i : U ⟶ V) (hx : x ∈ U) :
    (Ta).map i.op ≫ tensorGerm M N x U hx = tensorGerm M N x V (i.le hx) := by
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro a
  change Γ(M, V) ⊗[Γ(X, V)] Γ(N, V) at a
  induction a using TensorProduct.inductionOn with
  | tmul m n =>
    change tensorGerm M N x U hx (M.presheaf.map i.op m ⊗ₜ[Γ(X, U)] N.presheaf.map i.op n) =
      tensorGerm M N x V (i.le hx) (m ⊗ₜ[Γ(X, V)] n)
    rw [tensorGerm_tmul M N x U hx, tensorGerm_tmul M N x V (i.le hx),
      TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply]
  | add a b ha hb =>
    exact (map_add _ a b).trans ((congrArg₂ (· + ·) ha hb).trans (map_add _ a b).symm)

set_option backward.isDefEq.respectTransparency false in
private def tensorGermCocone :
    Cocone ((OpenNhds.inclusion x).op ⋙ (Ta)) where
  pt := AddCommGrpCat.of W
  ι :=
    { app := fun U => tensorGerm M N x U.unop.1 U.unop.2
      naturality := fun _i j f => tensorGerm_res M N x f.unop j.unop.2 }

private def tensorPresheafStalkMap : (Ta).stalk x ⟶ AddCommGrpCat.of W :=
  colimit.desc _ (tensorGermCocone M N x)

private theorem tensorPresheafStalkMap_germ (U : X.Opens) (hx : x ∈ U)
    (a : (Ta).obj (op U)) :
    tensorPresheafStalkMap M N x ((Ta).germ U x hx a) =
      tensorGerm M N x U hx a := by
  exact congrArg (fun f => f a)
    (colimit.ι_desc (tensorGermCocone M N x) (op ⟨U, hx⟩))

set_option backward.isDefEq.respectTransparency false in
private def tensorPresheafStalkLinearMap : (Ta).stalk x →ₗ[A] W where
  toAddHom := (tensorPresheafStalkMap M N x).hom
  map_smul' := by
    intro a t
    obtain ⟨U, hxU, a, rfl⟩ := X.presheaf.exists_germ_eq a
    obtain ⟨V, hVU, hxV, s, rfl⟩ := (Ta).exists_le_germ_eq t hxU
    let i := homOfLE hVU
    rw [← X.presheaf.germ_res_apply i x hxV a]
    change tensorPresheafStalkMap M N x (X.presheaf.germ V x hxV (X.presheaf.map i.op a) •
        (Ta).germ V x hxV s) =
      X.presheaf.germ V x hxV (X.presheaf.map i.op a) •
        tensorPresheafStalkMap M N x ((Ta).germ V x hxV s)
    rw [← PresheafOfModules.germ_smul (R := X.presheaf) T, tensorPresheafStalkMap_germ, tensorPresheafStalkMap_germ]
    exact (tensorGermLinear M N x V hxV).hom.map_smul _ _

set_option backward.isDefEq.respectTransparency false in
private theorem tensorPairGerm_eq {U V : X.Opens} (hu : x ∈ U) (hv : x ∈ V)
    (s : Γ(M,U)) (t : Γ(N,U)) (s' : Γ(M,V)) (t' : Γ(N,V))
    (hs : M.presheaf.germ U x hu s = M.presheaf.germ V x hv s')
    (ht : N.presheaf.germ U x hu t = N.presheaf.germ V x hv t') :
    (Ta).germ U x hu (s ⊗ₜ[Γ(X,U)] t) =
      (Ta).germ V x hv (s' ⊗ₜ[Γ(X,V)] t') := by
  obtain ⟨U₁, h₁, a₁, b₁, e₁⟩ := M.presheaf.germ_eq x hu hv s s' hs
  obtain ⟨U₂, h₂, a₂, b₂, e₂⟩ := N.presheaf.germ_eq x hu hv t t' ht
  let L := U₁ ⊓ U₂
  have hL : x ∈ L := ⟨h₁, h₂⟩
  let j₁ : L ⟶ U₁ := homOfLE inf_le_left
  let j₂ : L ⟶ U₂ := homOfLE inf_le_right
  have h₁' : M.presheaf.map (j₁ ≫ a₁).op s = M.presheaf.map (j₁ ≫ b₁).op s' := by
    simpa only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply] using
      congrArg (M.presheaf.map j₁.op) e₁
  have h₂' : N.presheaf.map (j₁ ≫ a₁).op t = N.presheaf.map (j₁ ≫ b₁).op t' := by
    have eq₁ : j₁ ≫ a₁ = j₂ ≫ a₂ := Subsingleton.elim _ _
    have eq₂ : j₁ ≫ b₁ = j₂ ≫ b₂ := Subsingleton.elim _ _
    rw [eq₁, eq₂]
    simpa only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply] using
      congrArg (N.presheaf.map j₂.op) e₂
  erw [← (Ta).germ_res_apply (j₁ ≫ a₁) x hL, ← (Ta).germ_res_apply (j₁ ≫ b₁) x hL]
  change (Ta).germ L x hL
      (M.presheaf.map (j₁ ≫ a₁).op s ⊗ₜ[Γ(X,L)] N.presheaf.map (j₁ ≫ a₁).op t) =
    (Ta).germ L x hL
      (M.presheaf.map (j₁ ≫ b₁).op s' ⊗ₜ[Γ(X,L)] N.presheaf.map (j₁ ≫ b₁).op t')
  rw [h₁', h₂']

private theorem existsTensorPairGerm (a : ModuleStalk M x) (b : ModuleStalk N x) :
    ∃ (U : X.Opens) (hx : x ∈ U) (s : Γ(M,U)) (t : Γ(N,U)),
      M.presheaf.germ U x hx s = a ∧ N.presheaf.germ U x hx t = b := by
  obtain ⟨U, hxU, s, h⟩ := M.presheaf.exists_germ_eq a
  obtain ⟨V, hVU, hxV, t, ht⟩ := N.presheaf.exists_le_germ_eq b hxU
  let i := homOfLE hVU
  exact ⟨V, hxV, M.presheaf.map i.op s, t, (M.presheaf.germ_res_apply i x hxV s).trans h, ht⟩

private def tensorPairGerm (a : ModuleStalk M x) (b : ModuleStalk N x) : (Ta).stalk x :=
  let h := existsTensorPairGerm M N x a b
  (Ta).germ h.choose x h.choose_spec.choose
    (h.choose_spec.choose_spec.choose ⊗ₜ[Γ(X,h.choose)]
      h.choose_spec.choose_spec.choose_spec.choose)

private theorem tensorPairGerm_apply (U : X.Opens) (hx : x ∈ U) (s : Γ(M,U)) (t : Γ(N,U)) :
    tensorPairGerm M N x (M.presheaf.germ U x hx s) (N.presheaf.germ U x hx t) =
      (Ta).germ U x hx (s ⊗ₜ[Γ(X,U)] t) := by
  unfold tensorPairGerm
  exact tensorPairGerm_eq M N x _ hx _ _ s t
    (existsTensorPairGerm M N x _ _).choose_spec.choose_spec.choose_spec.choose_spec.1
    (existsTensorPairGerm M N x _ _).choose_spec.choose_spec.choose_spec.choose_spec.2

set_option backward.isDefEq.respectTransparency false in
private def tensorPairGermLift : W →ₗ[A] (Ta).stalk x := TensorProduct.lift
  (LinearMap.mk₂ A (tensorPairGerm M N x)
    (fun a b c => by
      obtain ⟨U, hU, s, t, rfl, rfl⟩ := existsTensorPairGerm M N x a c
      obtain ⟨V, hVU, hV, u, rfl⟩ := M.presheaf.exists_le_germ_eq b hU
      let i := homOfLE hVU
      rw [← M.presheaf.germ_res_apply i x hV s, ← N.presheaf.germ_res_apply i x hV t]
      rw [← map_add, tensorPairGerm_apply, tensorPairGerm_apply, tensorPairGerm_apply]
      erw [TensorProduct.add_tmul, map_add])
    (fun r a b => by
      obtain ⟨U, hU, s, t, rfl, rfl⟩ := existsTensorPairGerm M N x a b
      obtain ⟨V, hVU, hV, u, rfl⟩ := X.presheaf.exists_le_germ_eq r hU
      let i := homOfLE hVU
      rw [← M.presheaf.germ_res_apply i x hV s, ← N.presheaf.germ_res_apply i x hV t]
      erw [← PresheafOfModules.germ_smul (R := X.presheaf) M.val x V hV u
        (M.presheaf.map i.op s)]
      erw [tensorPairGerm_apply, tensorPairGerm_apply]
      change Γ(X,V) at u
      have h := TensorProduct.smul_tmul' (R := Γ(X,V)) (R' := Γ(X,V)) u (M.presheaf.map i.op s : Γ(M,V))
        (N.presheaf.map i.op t : Γ(N,V))
      erw [← h, PresheafOfModules.germ_smul (R := X.presheaf) T])
    (fun a b c => by
      obtain ⟨U, hU, s, t, rfl, rfl⟩ := existsTensorPairGerm M N x a b
      obtain ⟨V, hVU, hV, u, rfl⟩ := N.presheaf.exists_le_germ_eq c hU
      let i := homOfLE hVU
      rw [← M.presheaf.germ_res_apply i x hV s, ← N.presheaf.germ_res_apply i x hV t]
      rw [← map_add, tensorPairGerm_apply, tensorPairGerm_apply, tensorPairGerm_apply]
      erw [TensorProduct.tmul_add, map_add])
    (fun r a b => by
      obtain ⟨U, hU, s, t, rfl, rfl⟩ := existsTensorPairGerm M N x a b
      obtain ⟨V, hVU, hV, u, rfl⟩ := X.presheaf.exists_le_germ_eq r hU
      let i := homOfLE hVU
      rw [← M.presheaf.germ_res_apply i x hV s, ← N.presheaf.germ_res_apply i x hV t]
      erw [← PresheafOfModules.germ_smul (R := X.presheaf) N.val x V hV u
        (N.presheaf.map i.op t)]
      erw [tensorPairGerm_apply, tensorPairGerm_apply]
      erw [TensorProduct.tmul_smul, PresheafOfModules.germ_smul (R := X.presheaf) T]))

set_option backward.isDefEq.respectTransparency false in
private def tensorPresheafStalkEquiv : (Ta).stalk x ≃ₗ[A] W := by
  refine LinearEquiv.ofLinearMap (tensorPresheafStalkLinearMap M N x) (tensorPairGermLift M N x) ?_ ?_
  · apply TensorProduct.ext'
    intro a b
    obtain ⟨U, hU, s, t, rfl, rfl⟩ := existsTensorPairGerm M N x a b
    change tensorPresheafStalkMap M N x
        (tensorPairGerm M N x (M.presheaf.germ U x hU s) (N.presheaf.germ U x hU t)) =
      M.presheaf.germ U x hU s ⊗ₜ[A] N.presheaf.germ U x hU t
    erw [tensorPairGerm_apply, tensorPresheafStalkMap_germ, tensorGerm_tmul]
  · ext a
    obtain ⟨U, hU, s, rfl⟩ := (Ta).exists_germ_eq a
    change Γ(M,U) ⊗[Γ(X,U)] Γ(N,U) at s
    induction s using TensorProduct.inductionOn with
    | tmul m n =>
      change tensorPairGermLift M N x
        (tensorPresheafStalkMap M N x ((Ta).germ U x hU (m ⊗ₜ[Γ(X,U)] n))) = _
      erw [tensorPresheafStalkMap_germ, tensorGerm_tmul]
      exact tensorPairGerm_apply M N x U hU m n
    | add a b ha hb =>
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at ha hb ⊢
      erw [map_add, map_add, map_add, ha, hb]

open _root_.SchemeFoundations.LineBundleSpecs (tensorToSheaf)

private abbrev tensorSheafificationMap : (Ta) ⟶ (tensor M N).presheaf :=
  (PresheafOfModules.toPresheaf _).map (tensorToSheaf M N)

set_option backward.isDefEq.respectTransparency false in
private def tensorToSheafAbStalk :
    (Ta).stalk x ⟶ (tensor M N).presheaf.stalk x :=
  (TopCat.Presheaf.stalkFunctor Ab.{u} (X := (X : TopCat)) x).map (tensorSheafificationMap M N)

set_option backward.isDefEq.respectTransparency false in
private def tensorToSheafStalk :
    (Ta).stalk x →ₗ[A] ModuleStalk (tensor M N) x where
  toAddHom := (tensorToSheafAbStalk M N x).hom
  map_smul' := by
    intro r m
    obtain ⟨U, hU, a, rfl⟩ := X.presheaf.exists_germ_eq r
    obtain ⟨V, hVU, hV, b, rfl⟩ := (Ta).exists_le_germ_eq m hU
    let i := homOfLE hVU
    rw [← X.presheaf.germ_res_apply i x hV a]
    let a' := X.presheaf.map i.op a
    change tensorToSheafAbStalk M N x (X.presheaf.germ V x hV a' • (Ta).germ V x hV b) =
      X.presheaf.germ V x hV a' • tensorToSheafAbStalk M N x ((Ta).germ V x hV b)
    have hg (t : (Ta).obj (.op V)) :
        tensorToSheafAbStalk M N x ((Ta).germ V x hV t) =
          (tensor M N).presheaf.germ V x hV ((tensorToSheaf M N).app (.op V) t) :=
      TopCat.Presheaf.stalkFunctor_map_germ_apply V x hV (tensorSheafificationMap M N) t
    erw [← PresheafOfModules.germ_smul (R := X.presheaf) T, hg, hg]
    have hs := ((tensorToSheaf M N).app (.op V)).hom.map_smul a' b
    erw [hs, PresheafOfModules.germ_smul (R := X.presheaf) (tensor M N).val]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- Sheafification preserves the module stalk of the pointwise tensor product. -/
private theorem tensorStalkEquiv :
    Nonempty (ModuleStalk (tensor M N) x ≃ₗ[A] W) := by
  have h : IsIso ((TopCat.Presheaf.stalkFunctor Ab.{u} (X := (X : TopCat)) x).map
      (tensorSheafificationMap M N)) := by
    have hm : (tensorSheafificationMap M N) =
        CategoryTheory.toSheafify (Opens.grothendieckTopology (X : TopCat)) (Ta) := by
      have h := PresheafOfModules.toPresheaf_map_sheafificationHomEquiv_def
        (𝟙 X.ringCatSheaf.obj) (𝟙 (tensor M N))
      exact h.trans (by
        change _ ≫ (PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map (𝟙 (tensor M N).val) = _
        erw [(PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map_id, Category.comp_id])
    rw [hm]
    exact TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso _ _ _
  let : IsIso (tensorToSheafAbStalk M N x) := h
  have he : Function.Bijective (tensorToSheafStalk M N x) :=
    ConcreteCategory.bijective_of_isIso (tensorToSheafAbStalk M N x)
  exact ⟨(LinearEquiv.ofBijective (tensorToSheafStalk M N x) he).symm.trans
    (tensorPresheafStalkEquiv M N x)⟩

end TensorStalk


open MonoidalCategory

private def extensionAlongSection {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) (l : B →+* A) (hl : φ.comp l = RingHom.id B) :
    ModuleCat.extendScalars.{u,u,u} l ⋙ ModuleCat.extendScalars φ ≅ 𝟭 _ :=
  (ModuleCat.extendScalarsComp l φ).symm ≪≫ (hl.symm ▸ ModuleCat.extendScalarsId B)

/-- Extending an external tensor along a split diagonal quotient gives the
ordinary tensor product. The two extensions use the respective sections of
the quotient, so they also describe the two projections in the affine case. -/
private def diagonalExtensionTensor {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) (l r : B →+* A)
    (hl : φ.comp l = RingHom.id B) (hr : φ.comp r = RingHom.id B)
    (M N : ModuleCat.{u} B) :
    (ModuleCat.extendScalars φ).obj
      (((ModuleCat.extendScalars l).obj M) ⊗ ((ModuleCat.extendScalars r).obj N)) ≅ M ⊗ N :=
  (Functor.Monoidal.μIso (ModuleCat.extendScalars φ) _ _).symm ≪≫
    tensorIso
      ((extensionAlongSection φ l hl).app M)
      ((extensionAlongSection φ r hr).app N)

private theorem diagonalExtensionTensor_naturality {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) (l r : B →+* A)
    (hl : φ.comp l = RingHom.id B) (hr : φ.comp r = RingHom.id B)
    {M M' N N' : ModuleCat.{u} B} (f : M ⟶ M') (g : N ⟶ N') :
    (ModuleCat.extendScalars φ).map
        ((ModuleCat.extendScalars l).map f ⊗ₘ (ModuleCat.extendScalars r).map g) ≫
      (diagonalExtensionTensor φ l r hl hr M' N').hom =
      (diagonalExtensionTensor φ l r hl hr M N).hom ≫ (f ⊗ₘ g) := by
  simp only [diagonalExtensionTensor, Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.μIso_inv,
    tensorIso_hom, Category.assoc]
  rw [← Functor.OplaxMonoidal.δ_natural_assoc, tensorHom_comp_tensorHom,
    tensorHom_comp_tensorHom]
  exact congrArg₂ (fun a b => Functor.OplaxMonoidal.δ (ModuleCat.extendScalars φ) _ _ ≫
      (a ⊗ₘ b)) ((extensionAlongSection φ l hl).hom.naturality f)
      ((extensionAlongSection φ r hr).hom.naturality g)

section Resolution

open P103.Specs.Ch10.Comparison (LeftResolution)
open P103.Specs.Ch12.TorBaseChange (coefficientComplex coefficientTensorFunctor)
open CommutativeAlgebraNotes.Intersection.IsolatedTorSupport (torRightEquiv)
open private categoricalHomologyEquiv from
  MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.Intersection.IsolatedTorSupport

set_option backward.isDefEq.respectTransparency false in
private def coefficientExtensionIso {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) :
    letI : Module A B := Module.compHom B φ
    coefficientTensorFunctor A A B ≅ ModuleCat.extendScalars φ ⋙ ModuleCat.restrictScalars φ := by
  letI : Algebra A B := φ.toAlgebra
  change coefficientTensorFunctor A A B ≅ _
  refine NatIso.ofComponents (fun M => ?_) ?_
  · let e : (B ⊗[A] M) ≃ₗ[A]
        (ModuleCat.restrictScalars φ).obj ((ModuleCat.extendScalars φ).obj M) :=
      { AddEquiv.refl (B ⊗[A] M) with
        map_smul' := by
          intro a x
          let W := (ModuleCat.restrictScalars φ).obj ((ModuleCat.extendScalars φ).obj M)
          change (show W from a • x) = a • (show W from x)
          induction x using TensorProduct.inductionOn with
          | tmul b m => rfl
          | add x y hx hy =>
            simp only [smul_add, hx, hy] }
    exact e.toModuleIso
  · intro M N f
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro b m
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- Compute Tor with the diagonal quotient by extending a resolution of
the other factor and restricting the scalar action on its homology. -/
private def torAsExtensionHomology {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) (M : ModuleCat.{u} A) (P : LeftResolution A M)
    (hP : P.IsProjective) (q : ℕ) :
    letI : Module A B := Module.compHom B φ
    Tor (ModuleCat.of A B) M q ≃ₗ[A]
      (ModuleCat.restrictScalars φ).obj
        ((((ModuleCat.extendScalars φ).mapHomologicalComplex (.down ℕ)).obj P.complex).homology q) := by
  letI : Module A B := Module.compHom B φ
  let J := ModuleCat.extendScalars φ
  let R := ModuleCat.restrictScalars φ
  let c := ComplexShape.down ℕ
  let K := (J.mapHomologicalComplex c).obj P.complex
  let e : coefficientComplex (S := A) P.complex B ≅
      (R.mapHomologicalComplex c).obj K :=
    HomologicalComplex.Hom.isoOfComponents (fun j => (coefficientExtensionIso φ).app
      (P.complex.X j)) (fun i j _ => ((coefficientExtensionIso φ).hom.naturality (P.complex.d i j)).symm)
  have hR : R.PreservesHomology := ⟨fun _ => inferInstance, fun _ => inferInstance⟩
  exact (torRightEquiv (ModuleCat.of A B) M P hP q).trans
    ((categoricalHomologyEquiv (coefficientComplex (S := A) P.complex B) q).symm.trans
      (((HomologicalComplex.homologyFunctor _ c q).mapIso e ≪≫
        ShortComplex.mapHomologyIso (K.sc q) R).toLinearEquiv))

open HomologicalComplex in
private def categoricalResolution {A : Type u} [CommRing A] {M : ModuleCat.{u} A}
    (P : LeftResolution A M) (hP : P.IsProjective) : ProjectiveResolution M := by
  let ε : P.complex.X 0 ⟶ M := ModuleCat.ofHom P.ε
  have hε : P.complex.d 1 0 ≫ ε = 0 := by
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun t => (LinearMap.exact_iff.mpr P.exact_zero.symm).apply_apply_eq_zero t
  let π := (ChainComplex.toSingle₀Equiv P.complex M).symm ⟨ε, hε⟩
  have hπ : π.f 0 = ε := ChainComplex.toSingle₀Equiv_symm_apply_f_zero ε hε
  refine { complex := P.complex, π := π, projective := fun j => ?_, quasiIso := ?_ }
  · have : Module.Projective A (P.complex.X j) := hP j
    infer_instance
  · constructor
    intro n
    cases n with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
      · have hExact : (ShortComplex.mk _ _ hε).Exact := by
          rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
          exact P.exact_zero
        exact (ShortComplex.exact_and_epi_g_iff_of_iso
          (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
            (by rfl) (by simpa only [hπ, Category.comp_id, Category.id_comp]))).2
          ⟨hExact, (ModuleCat.epi_iff_surjective _).mpr P.surjective⟩
      · change P.complex.d 0 0 = 0
        simp
      · change ((ChainComplex.single₀ (ModuleCat A)).obj M).d 1 0 = 0
        simp only [HomologicalComplex.single_obj_d]
      · change ((ChainComplex.single₀ (ModuleCat A)).obj M).d 0 0 = 0
        simp only [HomologicalComplex.single_obj_d]
    | succ n =>
      rw [quasiIsoAt_iff_exactAt' _ _ (ChainComplex.exactAt_succ_single_obj _ n)]
      apply (exactAt_iff' (K := P.complex) (j := n + 1) (i := n + 2) (k := n)
        (ChainComplex.prev ℕ (n + 1)) (ChainComplex.next_nat_succ n)).mpr
      rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
      exact P.exact_succ n

end Resolution

section ExteriorTensor

open Algebra.TensorProduct (includeLeftRingHom includeRight)
open TensorProduct.AlgebraTensorModule (cancelBaseChange)

set_option backward.isDefEq.respectTransparency false in
private def restrictTensorExtensionIso {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (V : ModuleCat.{u} B) :
    (ModuleCat.extendScalars f ⋙ tensorLeft V) ⋙ ModuleCat.restrictScalars f ≅
      tensorLeft ((ModuleCat.restrictScalars f).obj V) := by
  letI : Algebra A B := f.toAlgebra
  letI : Module A V := Module.compHom V f
  haveI : IsScalarTower A B V := ⟨fun a b v => (mul_smul (f a) b v)⟩
  refine NatIso.ofComponents (fun M => ?_) ?_
  · let e := cancelBaseChange A B B V M
    let e' : ((ModuleCat.extendScalars f ⋙ tensorLeft V) ⋙
        ModuleCat.restrictScalars f).obj M ≃ₗ[A]
        (tensorLeft ((ModuleCat.restrictScalars f).obj V)).obj M :=
      { e.toAddEquiv with
        map_smul' := fun a x => e.map_smul (f a) x }
    exact e'.toModuleIso
  · intro M N g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact LinearMap.congr_fun
      (TensorProduct.AlgebraTensorModule.lTensor_comp_cancelBaseChange
        (R := A) (A := B) (B := B) (M := V) g.hom).symm x

private instance extendScalars_additive {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) : (ModuleCat.extendScalars.{u,u,u} f).Additive where
  map_add := by
    intro M N g h
    apply ModuleCat.ExtendScalars.hom_ext
    intro m
    let : Algebra A B := f.toAlgebra
    change (1 : B) ⊗ₜ[A] (g m + h m) = (1 : B) ⊗ₜ[A] g m + (1 : B) ⊗ₜ[A] h m
    exact TensorProduct.tmul_add _ _ _

private theorem tensorExtensionPreservesHomology {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (V : ModuleCat.{u} B)
    [Module.Flat A ((ModuleCat.restrictScalars f).obj V)] :
    (ModuleCat.extendScalars f ⋙ tensorLeft V).PreservesHomology := by
  let G := ModuleCat.extendScalars f ⋙ tensorLeft V
  let R := ModuleCat.restrictScalars f
  have : PreservesFiniteLimits (G ⋙ R) :=
    preservesFiniteLimits_of_natIso (restrictTensorExtensionIso f V).symm
  have : PreservesFiniteLimits G := preservesFiniteLimits_of_reflects_of_preserves G R
  have hG : PreservesFiniteLimits G ∧ PreservesFiniteColimits G :=
    ⟨inferInstance, inferInstance⟩
  exact ((Functor.exact_tfae G).out 4 3).mp hG


set_option backward.isDefEq.respectTransparency false in
private def restrictExtensionAlgebraEquiv {A B C : Type u}
    [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra C B]
    [SMulCommClass A C B] (M : ModuleCat.{u} A) :
    (B ⊗[A] M) ≃ₗ[C] (ModuleCat.restrictScalars (algebraMap C B)).obj
      ((ModuleCat.extendScalars (algebraMap A B)).obj M) := by
  let B' := (ModuleCat.restrictScalars (algebraMap A B)).obj (ModuleCat.of B B)
  let W := (ModuleCat.restrictScalars (algebraMap C B)).obj
      ((ModuleCat.extendScalars (algebraMap A B)).obj M)
  let e₀ : B ≃ₗ[A] B' :=
    { AddEquiv.refl B with map_smul' := fun a b => Algebra.smul_def a b }
  let e := TensorProduct.congr e₀ (LinearEquiv.refl A M)
  refine { e.toAddEquiv with map_smul' := ?_ }
  intro c t
  change (show W from e (c • t)) = c • (show W from e t)
  induction t using TensorProduct.inductionOn with
  | tmul b m =>
    change e₀ (c • b) ⊗ₜ[A] m = (show B' from algebraMap C B c * (show B from e₀ b)) ⊗ₜ[A] m
    congr 1
    exact Algebra.smul_def c b
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]

section

variable {k C₁ C₂ : Type u} [Field k] [CommRing C₁] [CommRing C₂]
  [Algebra k C₁] [Algebra k C₂]

local notation "D" => C₁ ⊗[k] C₂
local notation "ι₁" => (includeLeftRingHom : C₁ →+* D)
local notation "ι₂" => (AlgHom.toRingHom (includeRight : C₂ →ₐ[k] D))

attribute [local instance] Algebra.TensorProduct.rightAlgebra

private theorem exteriorExtensionRightFree (N : ModuleCat.{u} C₂) :
    Module.Free C₁ ((ModuleCat.restrictScalars ι₁).obj
      ((ModuleCat.extendScalars ι₂).obj N)) := by
  let : Module k N := Module.compHom N (algebraMap k C₂)
  have : IsScalarTower k C₂ N := ⟨fun a b n => by
    rw [Algebra.smul_def a b]
    change (algebraMap k C₂ a * b) • n = algebraMap k C₂ a • b • n
    exact mul_smul _ _ _⟩
  let e := Algebra.IsPushout.cancelBaseChange k C₁ C₂ D N
  exact Module.Free.of_equiv (e.symm.trans (restrictExtensionAlgebraEquiv N))

private theorem exteriorExtensionLeftFree (M : ModuleCat.{u} C₁) :
    Module.Free C₂ ((ModuleCat.restrictScalars ι₂).obj
      ((ModuleCat.extendScalars ι₁).obj M)) := by
  let : Module k M := Module.compHom M (algebraMap k C₁)
  have : IsScalarTower k C₁ M := ⟨fun a b m => by
    rw [Algebra.smul_def a b]
    change (algebraMap k C₁ a * b) • m = algebraMap k C₁ a • b • m
    exact mul_smul _ _ _⟩
  let e := Algebra.IsPushout.cancelBaseChange k C₂ C₁ D M
  exact Module.Free.of_equiv (e.symm.trans (restrictExtensionAlgebraEquiv M))


/-- The ordinary exterior product over the tensor-product algebra is exact
in each variable over a field. -/
private def exteriorTensorBifunctor :
    ModuleCat.{u} C₁ ⥤ ModuleCat.{u} C₂ ⥤ ModuleCat.{u} D :=
  ModuleCat.extendScalars ι₁ ⋙ tensoringLeft (ModuleCat.{u} D) ⋙
    (Functor.whiskeringLeft _ _ _).obj (ModuleCat.extendScalars ι₂)

private instance exteriorTensor_rightAdditive (M : ModuleCat.{u} C₁) :
    ((exteriorTensorBifunctor (k := k) (C₂ := C₂)).obj M).Additive :=
  inferInstanceAs ((ModuleCat.extendScalars ι₂ ⋙
    tensorLeft ((ModuleCat.extendScalars ι₁).obj M)).Additive)

private instance exteriorTensor_leftAdditive (N : ModuleCat.{u} C₂) :
    ((exteriorTensorBifunctor (k := k) (C₁ := C₁)).flip.obj N).Additive :=
  inferInstanceAs ((ModuleCat.extendScalars ι₁ ⋙
    tensorRight ((ModuleCat.extendScalars ι₂).obj N)).Additive)

private instance exteriorTensor_preservesZero :
    (exteriorTensorBifunctor (k := k) (C₁ := C₁) (C₂ := C₂)).PreservesZeroMorphisms where
  map_zero M M' := by
    ext1
    funext N
    exact ((exteriorTensorBifunctor (k := k)).flip.obj N).map_zero M M'

private theorem exteriorTensor_rightPreservesHomology (M : ModuleCat.{u} C₁) :
    ((exteriorTensorBifunctor (k := k) (C₂ := C₂)).obj M).PreservesHomology := by
  let V := (ModuleCat.extendScalars ι₁).obj M
  let : Module.Free C₂ ((ModuleCat.restrictScalars ι₂).obj V) :=
    exteriorExtensionLeftFree (k := k) (C₂ := C₂) M
  exact tensorExtensionPreservesHomology ι₂ V

private theorem exteriorTensor_leftPreservesHomology (N : ModuleCat.{u} C₂) :
    ((exteriorTensorBifunctor (k := k) (C₁ := C₁)).flip.obj N).PreservesHomology := by
  let V := (ModuleCat.extendScalars ι₂).obj N
  let : Module.Free C₁ ((ModuleCat.restrictScalars ι₁).obj V) :=
    exteriorExtensionRightFree (k := k) (C₁ := C₁) N
  let G := ModuleCat.extendScalars ι₁ ⋙ tensorLeft V
  let H := ModuleCat.extendScalars ι₁ ⋙ tensorRight V
  let : G.PreservesHomology := tensorExtensionPreservesHomology ι₁ V
  let e : G ≅ H := Functor.isoWhiskerLeft _ (BraidedCategory.tensorLeftIsoTensorRight V)
  have hG := ((Functor.exact_tfae G).out 3 4).mp (show G.PreservesHomology by infer_instance)
  let : PreservesFiniteLimits G := hG.1
  let : PreservesFiniteColimits G := hG.2
  have hH : PreservesFiniteLimits H ∧ PreservesFiniteColimits H :=
    ⟨preservesFiniteLimits_of_natIso e, preservesFiniteColimits_of_natIso e⟩
  exact ((Functor.exact_tfae H).out 4 3).mp hH

private theorem extensionFree {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (M : ModuleCat.{u} R) [Module.Free R M] : Module.Free S ((ModuleCat.extendScalars f).obj M) := by
  let : Algebra R S := f.toAlgebra
  exact Module.Free.of_basis ((Module.Free.chooseBasis R M).baseChange S)

private theorem exteriorTensor_free (M : ModuleCat.{u} C₁) (N : ModuleCat.{u} C₂)
    [Module.Free C₁ M] [Module.Free C₂ N] :
    Module.Free D (((exteriorTensorBifunctor (k := k)).obj M).obj N) := by
  have h₁ : Module.Free D ((ModuleCat.extendScalars ι₁).obj M) :=
    extensionFree ι₁ M
  have h₂ : Module.Free D ((ModuleCat.extendScalars ι₂).obj N) :=
    extensionFree ι₂ N
  exact inferInstanceAs (Module.Free D (((ModuleCat.extendScalars ι₁).obj M) ⊗[D]
    ((ModuleCat.extendScalars ι₂).obj N)))


open CommutativeAlgebraNotes.Intersection.FieldDiagonalTor
  (chainShape extendChain nonnegativeEmbedding)
open HomologicalComplex
open P103.Specs.Ch10.Comparison (LeftResolution)
open private categoricalHomologyEquiv from
  MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.Intersection.IsolatedTorSupport

open private total_column pair_quadrant extendAugmentation extendChain_free extendChain_isZero
  restrictResolution moduleResolution nonnegativeHomologyIso restrictExtendIso from
  MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.Intersection.FieldDiagonalTor
open private totalFree totalIsZero from
  MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.Intersection.DVRExteriorTensorResolution
open private mapTotalIso from
  MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.Intersection.PowerSeriesDiagonal

private abbrev tensorBicomplex {A B E : Type u} [CommRing A] [CommRing B] [CommRing E]
    (F : ModuleCat.{u} A ⥤ ModuleCat.{u} B ⥤ ModuleCat.{u} E)
    [F.PreservesZeroMorphisms] [∀ M, (F.obj M).PreservesZeroMorphisms]
    [∀ N, (F.flip.obj N).PreservesZeroMorphisms]
    (P : ChainComplex (ModuleCat.{u} A) ℕ) (Q : ChainComplex (ModuleCat.{u} B) ℕ) :=
  ((F.mapBifunctorHomologicalComplex chainShape chainShape).obj (extendChain P)).obj (extendChain Q)

set_option backward.isDefEq.respectTransparency false in
private theorem exteriorTotalAugmentation (M : ModuleCat.{u} C₁) (N : ModuleCat.{u} C₁)
    (P : ProjectiveResolution M) (Q : ProjectiveResolution N) :
    let F := exteriorTensorBifunctor (k := k) (C₁ := C₁) (C₂ := C₁)
    ∃ ε : (tensorBicomplex F P.complex Q.complex).total chainShape ⟶
        (single _ chainShape 0).obj ((F.obj M).obj N), QuasiIso ε := by
  let F := exteriorTensorBifunctor (k := k) (C₁ := C₁) (C₂ := C₁)
  obtain ⟨a, ha⟩ := total_column F P.complex Q.complex (extendAugmentation Q) (fun j => by
    let : (F.obj ((extendChain P.complex).X j)).PreservesHomology :=
      exteriorTensor_rightPreservesHomology _
    exact quasiIso_map_of_preservesHomology (extendAugmentation Q) _)
  let G := F.flip.obj N
  let : G.PreservesHomology := exteriorTensor_leftPreservesHomology _
  have hG := quasiIso_map_of_preservesHomology (extendAugmentation P) G
  exact ⟨a ≫ (G.mapHomologicalComplex chainShape).map (extendAugmentation P) ≫
    (singleMapHomologicalComplex G chainShape 0).hom.app M, inferInstance⟩

private theorem exteriorTotalFree (M : ModuleCat.{u} C₁) (N : ModuleCat.{u} C₂)
    (P : ProjectiveResolution M) (Q : ProjectiveResolution N)
    (hP : ∀ j, Module.Free C₁ (P.complex.X j))
    (hQ : ∀ j, Module.Free C₂ (Q.complex.X j)) (n : ℤ) :
    Module.Free D ((tensorBicomplex (exteriorTensorBifunctor (k := k))
      P.complex Q.complex).total chainShape |>.X n) := by
  apply totalFree
  intro i j
  let : Module.Free C₁ ((extendChain P.complex).X i) := extendChain_free P.complex hP i
  let : Module.Free C₂ ((extendChain Q.complex).X j) := extendChain_free Q.complex hQ j
  exact exteriorTensor_free (k := k) ((extendChain P.complex).X i) ((extendChain Q.complex).X j)


set_option backward.isDefEq.respectTransparency false in
private theorem ordinaryTensorTotalHomology (M N : ModuleCat.{u} C₁)
    (P : ProjectiveResolution M) (Q : ProjectiveResolution N)
    (hP : ∀ j, Module.Free C₁ (P.complex.X j)) (q : ℕ) :
    Nonempty (((tensorBicomplex (tensoringLeft (ModuleCat.{u} C₁))
        P.complex Q.complex).total chainShape).homology (q : ℤ) ≃ₗ[C₁] Tor M N q) := by
  let F := tensorRight N
  let L := (F.mapHomologicalComplex chainShape).obj (extendChain P.complex)
  obtain ⟨e, he⟩ := total_column (tensoringLeft (ModuleCat.{u} C₁)) P.complex Q.complex
    (extendAugmentation Q) (fun i => by
      let : Module.Free C₁ ((extendChain P.complex).X i) :=
        extendChain_free P.complex hP i
      let G := tensorLeft ((extendChain P.complex).X i)
      have hG : PreservesFiniteLimits G ∧ PreservesFiniteColimits G := ⟨inferInstance, inferInstance⟩
      let : G.PreservesHomology := ((Functor.exact_tfae G).out 4 3).mp hG
      exact quasiIso_map_of_preservesHomology (extendAugmentation Q) G)
  have hL (i : ℤ) (hi : i < 0) : IsZero (L.X i) :=
    F.map_isZero (extendChain_isZero P.complex i hi)
  let e₀ := isoOfQuasiIsoAt e (q : ℤ) ≪≫ nonnegativeHomologyIso L hL q
  let e₁ : L.restriction nonnegativeEmbedding ≅
      (F.mapHomologicalComplex (.down ℕ)).obj P.complex :=
    (F.mapHomologicalComplex _).mapIso (restrictExtendIso P.complex)
  let e₂ : (F.mapHomologicalComplex (.down ℕ)).obj P.complex ≅
      P103.Specs.Ch12.TorBaseChange.coefficientComplex (S := C₁) P.complex N :=
    HomologicalComplex.Hom.isoOfComponents
      (fun j => (TensorProduct.comm C₁ (P.complex.X j) N).toModuleIso)
      (fun j l _ => ModuleCat.hom_ext (TensorProduct.ext' (fun _ _ => rfl)))
  let e₃ := (homologyFunctor _ _ q).mapIso (e₁ ≪≫ e₂)
  let e₄ := categoricalHomologyEquiv (P103.Specs.Ch12.TorBaseChange.coefficientComplex (S := C₁) P.complex N) q
  exact ⟨(e₀ ≪≫ e₃).toLinearEquiv.trans
    (e₄.trans ((CommutativeAlgebraNotes.Intersection.IsolatedTorSupport.torLeftEquiv M N
      (moduleResolution P) (fun j => ModuleCat.projective_of_module_projective (P.complex.X j)) q).symm))⟩

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
private theorem affineDiagonalTor (M N : ModuleCat.{u} C₁) (q : ℕ) :
    let μ : (C₁ ⊗[k] C₁) →+* C₁ := (Algebra.TensorProduct.lmul' k).toRingHom
    let E := ((exteriorTensorBifunctor (k := k)).obj M).obj N
    Nonempty (Tor ((ModuleCat.restrictScalars μ).obj (ModuleCat.of C₁ C₁)) E q ≃ₗ[C₁ ⊗[k] C₁]
      (ModuleCat.restrictScalars μ).obj (ModuleCat.of C₁ (Tor M N q))) := by
  let S := C₁ ⊗[k] C₁
  let μ : S →+* C₁ := (Algebra.TensorProduct.lmul' k).toRingHom
  let l : C₁ →+* S := includeLeftRingHom
  let r : C₁ →+* S := (includeRight : C₁ →ₐ[k] S).toRingHom
  have hl : μ.comp l = RingHom.id C₁ := by
    ext a
    change (Algebra.TensorProduct.lmul' k) (a ⊗ₜ[k] (1 : C₁)) = a
    rw [Algebra.TensorProduct.lmul'_apply_tmul, mul_one]
  have hr : μ.comp r = RingHom.id C₁ := by
    ext a
    change (Algebra.TensorProduct.lmul' k) ((1 : C₁) ⊗ₜ[k] a) = a
    rw [Algebra.TensorProduct.lmul'_apply_tmul, one_mul]
  obtain ⟨P₀, hP⟩ := P103.Ch10.ProjectiveResolutions.exists_free_resolution C₁ M
  obtain ⟨Q₀, hQ⟩ := P103.Ch10.ProjectiveResolutions.exists_free_resolution C₁ N
  let P := categoricalResolution P₀ (fun j => by let := hP j; infer_instance)
  let Q := categoricalResolution Q₀ (fun j => by let := hQ j; infer_instance)
  let F := exteriorTensorBifunctor (k := k) (C₁ := C₁) (C₂ := C₁)
  let J := ModuleCat.extendScalars μ
  let K := tensorBicomplex F P.complex Q.complex
  let L := tensorBicomplex (tensoringLeft (ModuleCat.{u} C₁)) P.complex Q.complex
  let T := K.total chainShape
  let U := (J.mapHomologicalComplex chainShape).obj T
  obtain ⟨ε, hε⟩ := exteriorTotalAugmentation (k := k) M N P Q
  have hT (n : ℤ) (hn : n < 0) : IsZero (T.X n) :=
    totalIsZero K n (fun i j hij => pair_quadrant F P.complex Q.complex i j (by omega))
  have hU (n : ℤ) (hn : n < 0) : IsZero (U.X n) := J.map_isZero (hT n hn)
  let V := restrictResolution T ε hT (fun j => exteriorTotalFree (k := k) M N P Q hP hQ j)
  let diag (i j : ℤ) : J.obj ((K.X i).X j) ≅ (L.X i).X j :=
    diagonalExtensionTensor μ l r hl hr ((extendChain P.complex).X i) ((extendChain Q.complex).X j)
  let totalIso : U ≅ L.total chainShape :=
    mapTotalIso chainShape J K L diag
      (fun i i' j => by
        have h := diagonalExtensionTensor_naturality μ l r hl hr ((extendChain P.complex).d i i')
          (𝟙 ((extendChain Q.complex).X j))
        rw [(ModuleCat.extendScalars r).map_id, tensorHom_id, tensorHom_id] at h
        exact h)
      (fun i j j' => by
        have h := diagonalExtensionTensor_naturality μ l r hl hr (𝟙 ((extendChain P.complex).X i))
          ((extendChain Q.complex).d j j')
        rw [(ModuleCat.extendScalars l).map_id, id_tensorHom, id_tensorHom] at h
        exact h)
  let t : Tor ((ModuleCat.restrictScalars μ).obj (ModuleCat.of C₁ C₁)) ((F.obj M).obj N) q ≃ₗ[S]
      (ModuleCat.restrictScalars μ).obj ((U.restriction nonnegativeEmbedding).homology q) :=
    torAsExtensionHomology μ _ (moduleResolution V)
      (fun j => by
        change Module.Projective S (V.complex.X j)
        exact ModuleCat.projective_of_module_projective (V.complex.X j)) q
  obtain ⟨e⟩ := ordinaryTensorTotalHomology M N P Q hP q
  exact ⟨t.trans ((ModuleCat.restrictScalars μ).mapIso
    ((nonnegativeHomologyIso U hU q).symm ≪≫ (homologyFunctor _ _ (q : ℤ)).mapIso totalIso ≪≫
      e.toModuleIso)).toLinearEquiv⟩

end

end ExteriorTensor

section BaseChangeComparison

open CommutativeAlgebraNotes.Intersection.IsolatedTorSupport (flatTorBaseChangeEquiv)
open P103.Ch11.ExtTorDefinitions (resolutionFamily)

private def extensionAlgebraEquiv {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (M : ModuleCat.{u} R) :
    (S ⊗[R] M) ≃ₗ[S] (ModuleCat.extendScalars (algebraMap R S)).obj M :=
  (restrictExtensionAlgebraEquiv (C := S) M).trans
    ((ModuleCat.restrictScalarsId S).app _).toLinearEquiv

private def pushoutTensorComparison {R S A B : Type u}
    [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    [Algebra R S] [Algebra R A] [Algebra R B] [Algebra S B] [Algebra A B]
    [IsScalarTower R S B] [IsScalarTower R A B] [Algebra.IsPushout R A S B]
    (M : ModuleCat.{u} S) :
    (ModuleCat.extendScalars (algebraMap R A)).obj
        ((ModuleCat.restrictScalars (algebraMap R S)).obj M) ≅
      (ModuleCat.restrictScalars (algebraMap A B)).obj
        ((ModuleCat.extendScalars (algebraMap S B)).obj M) := by
  letI : Module R M := Module.compHom M (algebraMap R S)
  letI : IsScalarTower R S M := IsScalarTower.of_compHom R S M
  exact ((extensionAlgebraEquiv ((ModuleCat.restrictScalars (algebraMap R S)).obj M)).symm.trans
    ((Algebra.IsPushout.cancelBaseChange R A S B M).symm.trans
      (restrictExtensionAlgebraEquiv (C := A) M))).toModuleIso

private def flatTorExtensionEquiv {R S : Type u}
    [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
    (M N : ModuleCat.{u} R) (q : ℕ) :
    (ModuleCat.extendScalars (algebraMap R S)).obj (ModuleCat.of R (Tor M N q)) ≃ₗ[S]
      Tor ((ModuleCat.extendScalars (algebraMap R S)).obj M)
        ((ModuleCat.extendScalars (algebraMap R S)).obj N) q := by
  let P := resolutionFamily R M
  exact (extensionAlgebraEquiv (ModuleCat.of R (Tor M N q))).symm.trans
    ((flatTorBaseChangeEquiv M N P.val P.property q).trans
      (torCongr (extensionAlgebraEquiv M).toModuleIso (extensionAlgebraEquiv N).toModuleIso q))

/-- The affine diagonal comparison is preserved under compatible flat
extensions of the ambient product ring and the diagonal ring. -/
private theorem affineDiagonalTorBaseChange {k C A B : Type u}
    [Field k] [CommRing C] [CommRing A] [CommRing B] [Algebra k C]
    [Algebra (C ⊗[k] C) A] [Algebra C B] [Algebra A B]
    [Module.Flat (C ⊗[k] C) A] [Module.Flat C B]
    (M N : ModuleCat.{u} C) (q : ℕ) :
    let D := C ⊗[k] C
    let μ : D →+* C := (Algebra.TensorProduct.lmul' k).toRingHom
    letI : Algebra D C := μ.toAlgebra
    letI : Algebra D B := ((algebraMap A B).comp (algebraMap D A)).toAlgebra
    ∀ tower : IsScalarTower D C B,
    letI := tower
    letI : IsScalarTower D A B := IsScalarTower.of_algebraMap_eq' rfl
    ∀ square : Algebra.IsPushout D A C B,
    letI := square
    let E := ((exteriorTensorBifunctor (k := k)).obj M).obj N
    let EA := (ModuleCat.extendScalars (algebraMap D A)).obj E
    let RB := ModuleCat.restrictScalars (algebraMap A B)
    let J := ModuleCat.extendScalars (algebraMap C B)
    Nonempty (Tor (RB.obj (ModuleCat.of B B)) EA q ≃ₗ[A]
      RB.obj (ModuleCat.of B (Tor (J.obj M) (J.obj N) q))) := by
  dsimp only
  intro hTower hPushout
  let D := C ⊗[k] C
  let μ : D →+* C := (Algebra.TensorProduct.lmul' k).toRingHom
  let : Algebra D C := μ.toAlgebra
  let : Algebra D B := ((algebraMap A B).comp (algebraMap D A)).toAlgebra
  let : IsScalarTower D A B := IsScalarTower.of_algebraMap_eq' rfl
  let J := ModuleCat.extendScalars (algebraMap D A)
  let R := ModuleCat.restrictScalars (algebraMap A B)
  let E := ((exteriorTensorBifunctor (k := k)).obj M).obj N
  let Z := (ModuleCat.restrictScalars μ).obj (ModuleCat.of C C)
  let b : (ModuleCat.extendScalars (algebraMap C B)).obj (ModuleCat.of C C) ≅
      ModuleCat.of B B := (extensionAlgebraEquiv _).symm.toModuleIso ≪≫
    (TensorProduct.AlgebraTensorModule.rid C B B).toModuleIso
  let jz : J.obj Z ≅ R.obj (ModuleCat.of B B) :=
    pushoutTensorComparison (ModuleCat.of C C) ≪≫ R.mapIso b
  obtain ⟨e⟩ := affineDiagonalTor (k := k) M N q
  exact ⟨(torCongr jz.symm (Iso.refl _) q).trans
    ((flatTorExtensionEquiv Z E q).symm.trans
      ((J.mapIso e.toModuleIso).toLinearEquiv.trans
        ((pushoutTensorComparison (ModuleCat.of C (Tor M N q))).toLinearEquiv.trans
          ((R.mapIso (flatTorExtensionEquiv M N q).toModuleIso).toLinearEquiv))))⟩

end BaseChangeComparison

section OpenImmersionStalk

open Opposite TopologicalSpace
open Scheme.Modules (restrictStalkNatIso germ_restrictStalkNatIso_hom_app)

private theorem stalkMap_germ_appIso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    (x : X) (U : X.Opens) (hx : x ∈ U) (r : Γ(Y, f ''ᵁ U)) :
    f.stalkMap x (Y.presheaf.germ (f ''ᵁ U) (f x) (by simpa) r) =
      X.presheaf.germ U x hx ((f.appIso U).hom r) := by
  rw [f.germ_stalkMap_apply, f.appIso_hom]
  rw [ConcreteCategory.comp_apply, X.presheaf.germ_res_apply]

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
private def restrictStalkEquiv {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    (M : Y.Modules) (x : X) :
    let e := (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv
    letI : RingHomInvPair e.toRingHom e.symm.toRingHom := RingHomInvPair.of_ringEquiv e
    letI : RingHomInvPair e.symm.toRingHom e.toRingHom := RingHomInvPair.of_ringEquiv e.symm
    ModuleStalk (M.restrict f) x ≃ₛₗ[e.symm.toRingHom] ModuleStalk M (f x) := by
  let e := (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv
  letI : RingHomInvPair e.toRingHom e.symm.toRingHom := RingHomInvPair.of_ringEquiv e
  letI : RingHomInvPair e.symm.toRingHom e.toRingHom := RingHomInvPair.of_ringEquiv e.symm
  let v : ModuleStalk (M.restrict f) x ≃+ ModuleStalk M (f x) :=
    ((restrictStalkNatIso f x).app M).addCommGroupIsoToAddEquiv
  refine { v with map_smul' := ?_ }
  intro a b
  obtain ⟨U, hU, r, rfl⟩ := X.presheaf.exists_germ_eq a
  obtain ⟨V, hVU, hV, s, rfl⟩ := (M.restrict f).presheaf.exists_le_germ_eq b hU
  let i := homOfLE hVU
  rw [← X.presheaf.germ_res_apply i x hV r]
  let a' := X.presheaf.map i.op r
  have hgerm (t : Γ(M.restrict f, V)) :
      v ((M.restrict f).presheaf.germ V x hV t) =
        M.presheaf.germ (f ''ᵁ V) (f x) (by simpa) ((M.restrictAppIso f V).hom t) :=
    congrArg (fun z => z t) (germ_restrictStalkNatIso_hom_app f x M hV)
  have ha : e.symm (X.presheaf.germ V x hV a') =
      Y.presheaf.germ (f ''ᵁ V) (f x) (by simpa) ((f.appIso V).inv a') := by
    apply e.injective
    rw [e.apply_symm_apply]
    change X.presheaf.germ V x hV a' = f.stalkMap x _
    rw [stalkMap_germ_appIso f x V hV]
    congr 1
    exact (ConcreteCategory.congr_hom ((f.appIso V).inv_hom_id) a').symm
  change v (X.presheaf.germ V x hV a' • (M.restrict f).presheaf.germ V x hV s) =
    e.symm (X.presheaf.germ V x hV a') • v ((M.restrict f).presheaf.germ V x hV s)
  erw [← PresheafOfModules.germ_smul (R := X.presheaf) (M.restrict f).val, hgerm, hgerm, ha,
    Scheme.Modules.smul_restrictAppIso_hom_apply f M V a' s,
    PresheafOfModules.germ_smul (R := Y.presheaf) M.val]
  rfl

end OpenImmersionStalk

section AffineStalkComparison

open _root_.Specs.SchemeFoundations.AssociatedAffineSheaves (moduleSheaf)
open private SchemeFoundations.LineBundles.stalkMap from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

private def tildeStalkExtension {C : CommRingCat.{u}} (M : ModuleCat.{u} C)
    (x : Spec C) :
    let S := (Spec C).presheaf.stalk x
    letI : Algebra C S := (StructureSheaf.toStalk C x).hom.toAlgebra
    S ⊗[C] M ≃ₗ[S] ModuleStalk (moduleSheaf M) x := by
  let S := (Spec C).presheaf.stalk x
  letI : Algebra C S := (StructureSheaf.toStalk C x).hom.toAlgebra
  let L := ModuleStalk (moduleSheaf M) x
  letI : Module C L := Module.compHom L (algebraMap C S)
  haveI : IsScalarTower C S L := IsScalarTower.of_compHom C S L
  haveI : IsLocalization.AtPrime S (show PrimeSpectrum C from x).asIdeal := StructureSheaf.IsLocalization.to_stalk C x
  let f : M →ₗ[C] L := (tilde.toStalk M x).hom
  haveI : IsLocalizedModule (show PrimeSpectrum C from x).asIdeal.primeCompl f :=
    (SchemeFoundations.AssociatedAffineSheaves.module_coordinates C M).2.2 x
  exact (IsLocalizedModule.isBaseChange (show PrimeSpectrum C from x).asIdeal.primeCompl S f).equiv

private theorem tildeTensorStalkExtension {C : CommRingCat.{u}} (M N : ModuleCat.{u} C)
    (x : Spec C) :
    let S := (Spec C).presheaf.stalk x
    letI : Algebra C S := (StructureSheaf.toStalk C x).hom.toAlgebra
    Nonempty (S ⊗[C] (M ⊗[C] N) ≃ₗ[S]
      ModuleStalk (tensor (moduleSheaf M) (moduleSheaf N)) x) := by
  let S := (Spec C).presheaf.stalk x
  let : Algebra C S := (StructureSheaf.toStalk C x).hom.toAlgebra
  obtain ⟨e⟩ := tensorStalkEquiv (moduleSheaf M) (moduleSheaf N) x
  exact ⟨(TensorProduct.AlgebraTensorModule.distribBaseChange C S M N).trans
    ((TensorProduct.congr (tildeStalkExtension M x) (tildeStalkExtension N x)).trans e.symm)⟩

private def openImmersionStalkIso {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] (y : X) : Y.presheaf.stalk (f y) ≅ X.presheaf.stalk y :=
  asIso (f.stalkMap y)

private abbrev chartStalkAlgebra {C : CommRingCat.{u}} {P : Scheme.{u}}
    (i : Spec C ⟶ P) [IsOpenImmersion i] (x : Spec C) :
    Algebra C (P.presheaf.stalk (i x)) :=
  (StructureSheaf.toStalk C x ≫ (openImmersionStalkIso i x).inv).hom.toAlgebra

private theorem chartStalkLocalization {C : CommRingCat.{u}} {P : Scheme.{u}}
    (i : Spec C ⟶ P) [IsOpenImmersion i] (x : Spec C) :
    letI := chartStalkAlgebra i x
    IsLocalization.AtPrime (P.presheaf.stalk (i x)) (show PrimeSpectrum C from x).asIdeal := by
  let : Algebra C ((Spec C).presheaf.stalk x) := (StructureSheaf.toStalk C x).hom.toAlgebra
  let : Algebra C (P.presheaf.stalk (i x)) := chartStalkAlgebra i x
  let e := (openImmersionStalkIso i x).symm.commRingCatIsoToRingEquiv
  have h : IsLocalization.AtPrime ((Spec C).presheaf.stalk x) (show PrimeSpectrum C from x).asIdeal :=
    StructureSheaf.IsLocalization.to_stalk C x
  exact IsLocalization.isLocalization_of_algEquiv (show PrimeSpectrum C from x).asIdeal.primeCompl
    ({ e with commutes' := fun _ => rfl } :
      (Spec C).presheaf.stalk x ≃ₐ[C] P.presheaf.stalk (i x))

set_option backward.isDefEq.respectTransparency false in
private def chartModuleStalk {C : CommRingCat.{u}} {P : Scheme.{u}} (i : Spec C ⟶ P)
    [IsOpenImmersion i] (x : Spec C) (M : ModuleCat.{u} C) (F : P.Modules)
    (V : (Spec C).Modules) (j : F.restrict i ≅ V)
    (σ : let S := (Spec C).presheaf.stalk x
      letI : Algebra C S := (StructureSheaf.toStalk C x).hom.toAlgebra
      S ⊗[C] M ≃ₗ[S] ModuleStalk V x) :
    let S := P.presheaf.stalk (i x)
    letI := chartStalkAlgebra i x
    S ⊗[C] M ≃ₗ[S] ModuleStalk F (i x) := by
  let S := (Spec C).presheaf.stalk x
  let A := P.presheaf.stalk (i x)
  letI : Algebra C S := (StructureSheaf.toStalk C x).hom.toAlgebra
  letI : Algebra C A := chartStalkAlgebra i x
  let e := (asIso (i.stalkMap x)).commRingCatIsoToRingEquiv
  let e₀ : A ≃ₗ[C] S := { e.toAddEquiv with
    map_smul' := fun c a => by
      change e (algebraMap C A c * a) = algebraMap C S c * e a
      rw [map_mul]
      congr 1
      change i.stalkMap x ((openImmersionStalkIso i x).inv (StructureSheaf.toStalk C x c)) = _
      exact ConcreteCategory.congr_hom (openImmersionStalkIso i x).inv_hom_id
        (StructureSheaf.toStalk C x c) }
  let E := TensorProduct.congr e₀ (LinearEquiv.refl C M)
  have hE (a : A) (t : A ⊗[C] M) : E (a • t) = e a • E t := by
    induction t using TensorProduct.inductionOn with
    | tmul b m =>
      change e (a * b) ⊗ₜ[C] m = (e a * e b) ⊗ₜ[C] m
      rw [map_mul]
    | add t u ht hu => simp only [smul_add, map_add, ht, hu]
  let g := SchemeFoundations.LineBundles.stalkMap j.inv x
  have hg : Function.Bijective g := ConcreteCategory.bijective_of_isIso
    ((Scheme.Modules.toPresheaf _ ⋙ TopCat.Presheaf.stalkFunctor Ab.{u} x).map j.inv)
  let Q := σ.trans (LinearEquiv.ofBijective g hg)
  letI : RingHomInvPair e.toRingHom e.symm.toRingHom := RingHomInvPair.of_ringEquiv e
  letI : RingHomInvPair e.symm.toRingHom e.toRingHom := RingHomInvPair.of_ringEquiv e.symm
  let R : ModuleStalk (F.restrict i) x ≃ₛₗ[e.symm.toRingHom] ModuleStalk F (i x) :=
    restrictStalkEquiv i F x
  refine { ((E.toAddEquiv.trans Q.toAddEquiv).trans R.toAddEquiv) with map_smul' := ?_ }
  intro a t
  change R (Q (E (a • t))) = a • R (Q (E t))
  rw [hE, Q.map_smul, R.map_smulₛₗ]
  change e.symm (e a) • R (Q (E t)) = a • R (Q (E t))
  rw [e.symm_apply_apply]

end AffineStalkComparison

section DiagonalChartStalks

open Opposite TopologicalSpace
open Specs.SchemeFoundations.CoherentModules (IsCoherent)
open _root_.Specs.SchemeFoundations.AssociatedAffineSheaves (moduleSheaf)
open private coherent_isQuasicoherent from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules

private theorem coherentAffineModel {C : CommRingCat.{u}} {P : Scheme.{u}}
    (i : Spec C ⟶ P) [IsOpenImmersion i] (F : P.Modules) (hF : IsCoherent F) :
    ∃ M : ModuleCat.{u} C, Nonempty (F.restrict i ≅ moduleSheaf M) := by
  have : F.IsQuasicoherent := coherent_isQuasicoherent hF
  exact ⟨moduleSpecΓFunctor.obj (F.restrict i), ⟨(asIso (F.restrict i).fromTildeΓ).symm⟩⟩

set_option backward.isDefEq.respectTransparency false in
private theorem toStalk_naturality {C D : CommRingCat.{u}} (μ : D ⟶ C) (x : Spec C) :
    StructureSheaf.toStalk D (Spec.map μ x) ≫ (Spec.map μ).stalkMap x =
      μ ≫ StructureSheaf.toStalk C x := by
  change ((Scheme.ΓSpecIso D).inv ≫ (Spec D).presheaf.Γgerm (Spec.map μ x)) ≫
      (Spec.map μ).stalkMap x =
    μ ≫ (Scheme.ΓSpecIso C).inv ≫ (Spec C).presheaf.Γgerm x
  rw [Category.assoc]
  erw [Scheme.Hom.germ_stalkMap (Spec.map μ) ⊤ x (by trivial)]
  rw [Scheme.ΓSpecIso_inv_naturality_assoc]
  rfl

variable {k : Type u} [Field k] {P : Scheme.{u}} (p : P ⟶ Spec (.of k))
  (C : CommRingCat.{u}) [Algebra k C] (i : Spec C ⟶ P) [IsOpenImmersion i]
  (h : chartBaseMap (k := k) C = i ≫ p) (x : Spec C)

local notation "D" => CommRingCat.of (C ⊗[k] C)
local notation "μ" => (chartMultiplication (k := k) C)
local notation "ζ" => (Spec.map μ x)
local notation "j" => (chartProductMap p C i h)
local notation "δ" => (pullback.diagonal p)
private abbrev schemeStalk (Y : Scheme.{u}) (y : Y) : CommRingCat.{u} :=
  Y.presheaf.stalk y

local notation "ARing" => schemeStalk (pullback p p) (δ (i x))
local notation "BRing" => schemeStalk P (i x)

omit [IsOpenImmersion i] in
private theorem chart_diagonal_point : j ζ = δ (i x) := by
  exact congrArg (fun (g : Spec C ⟶ pullback p p) => g x) (chartProductMap_diagonal p C i h)

private abbrev chartStalkAlgebraAt {R : CommRingCat.{u}} {Y : Scheme.{u}}
    (f : Spec R ⟶ Y) [IsOpenImmersion f] (z : Spec R) (w : Y) (e : f z = w) :
    Algebra R (Y.presheaf.stalk w) :=
  e ▸ chartStalkAlgebra f z

private theorem chartStalkAlgebraAt_map {R : CommRingCat.{u}} {Y : Scheme.{u}}
    (f : Spec R ⟶ Y) [IsOpenImmersion f] (z : Spec R) (w : Y) (e : f z = w) :
    letI := chartStalkAlgebraAt f z w e
    algebraMap R (Y.presheaf.stalk w) =
      ((StructureSheaf.toStalk R z ≫ (openImmersionStalkIso f z).inv) ≫
        (Y.presheaf.stalkCongr (Inseparable.of_eq e)).hom).hom := by
  subst w
  have h : (Y.presheaf.stalkCongr (Inseparable.of_eq (rfl : f z = f z))).hom = 𝟙 _ := by
    simp [TopCat.Presheaf.stalkCongr]
  change _ = (_ ≫ (Y.presheaf.stalkCongr (Inseparable.of_eq (rfl : f z = f z))).hom).hom
  rw [h, Category.comp_id]
  rfl

private abbrev productStalkAlgebra : Algebra D ARing :=
  chartStalkAlgebraAt j ζ (δ (i x)) (chart_diagonal_point p C i h x)

private theorem chartStalkLocalizationAt {R : CommRingCat.{u}} {Y : Scheme.{u}}
    (f : Spec R ⟶ Y) [IsOpenImmersion f] (z : Spec R) (w : Y) (e : f z = w) :
    letI := chartStalkAlgebraAt f z w e
    IsLocalization.AtPrime (Y.presheaf.stalk w) (show PrimeSpectrum R from z).asIdeal := by
  subst w
  exact chartStalkLocalization f z

set_option backward.isDefEq.respectTransparency false in
private theorem diagonalStalkSquare :
    letI := productStalkAlgebra p C i h x
    letI := chartStalkAlgebra i x
    ((δ).stalkMap (i x)).hom.comp (algebraMap D ARing) = (algebraMap C BRing).comp (μ).hom := by
  dsimp only
  erw [chartStalkAlgebraAt_map j ζ (δ (i x)) (chart_diagonal_point p C i h x)]
  let r := (pullback p p).presheaf.stalkCongr (Inseparable.of_eq (chart_diagonal_point p C i h x))
  have hh := Scheme.Hom.stalkMap_congr_hom
    (Spec.map μ ≫ j) (i ≫ δ) (chartProductMap_diagonal p C i h) x
  rw [Scheme.Hom.stalkMap_comp, Scheme.Hom.stalkMap_comp] at hh
  let a := openImmersionStalkIso j ζ
  let b := openImmersionStalkIso i x
  have eq : a.hom ≫ (Spec.map μ).stalkMap x = r.hom ≫ (δ).stalkMap (i x) ≫ b.hom := hh
  have h' := congrArg (fun t => a.inv ≫ t ≫ b.inv) eq
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id] at h'
  have hs := congrArg (fun t => StructureSheaf.toStalk D ζ ≫ t) h'
  rw [← Category.assoc (StructureSheaf.toStalk D ζ), toStalk_naturality] at hs
  exact congrArg CommRingCat.Hom.hom (by simpa only [Category.assoc] using hs.symm)

private def chartModuleStalkAt {R : CommRingCat.{u}} {Y : Scheme.{u}}
    (f : Spec R ⟶ Y) [IsOpenImmersion f] (z : Spec R) (w : Y) (h : f z = w)
    (M : ModuleCat.{u} R) (F : Y.Modules) (V : (Spec R).Modules) (e : F.restrict f ≅ V)
    (σ : let S := (Spec R).presheaf.stalk z
      letI : Algebra R S := (StructureSheaf.toStalk R z).hom.toAlgebra
      S ⊗[R] M ≃ₗ[S] ModuleStalk V z) :
    letI := chartStalkAlgebraAt f z w h
    (Y.presheaf.stalk w) ⊗[R] M ≃ₗ[Y.presheaf.stalk w] ModuleStalk F w := by
  subst w
  exact chartModuleStalk f z M F V e σ

include h in
set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
private theorem diagonalComparisonOnChart (F G : P.Modules) (hF : IsCoherent F) (hG : IsCoherent G)
    (q : ℕ) :
    let E := tensor ((Scheme.Modules.pullback (pullback.fst p p)).obj F)
      ((Scheme.Modules.pullback (pullback.snd p p)).obj G)
    let φ := ((δ).stalkMap (i x)).hom
    let R := ModuleCat.restrictScalars φ
    Nonempty (Tor (R.obj (ModuleCat.of BRing BRing)) (ModuleCat.of ARing (ModuleStalk E (δ (i x)))) q ≃ₗ[ARing]
      R.obj (ModuleCat.of BRing (Tor (ModuleCat.of BRing (ModuleStalk F (i x)))
        (ModuleCat.of BRing (ModuleStalk G (i x))) q))) := by
  let E := tensor ((Scheme.Modules.pullback (pullback.fst p p)).obj F)
      ((Scheme.Modules.pullback (pullback.snd p p)).obj G)
  let : Algebra D ARing := productStalkAlgebra p C i h x
  let : Algebra C BRing := chartStalkAlgebra i x
  let φ := ((δ).stalkMap (i x)).hom
  let : Algebra ARing BRing := φ.toAlgebra
  let : Algebra D C := (μ).hom.toAlgebra
  let : Algebra D BRing := (φ.comp (algebraMap D ARing)).toAlgebra
  let : IsScalarTower D ARing BRing := IsScalarTower.of_algebraMap_eq' rfl
  have hTower : IsScalarTower D C BRing := IsScalarTower.of_algebraMap_eq' (diagonalStalkSquare p C i h x)
  let : IsLocalization.AtPrime ARing (show PrimeSpectrum D from ζ).asIdeal :=
    chartStalkLocalizationAt j ζ _ (chart_diagonal_point p C i h x)
  let : IsLocalization.AtPrime BRing (show PrimeSpectrum C from x).asIdeal := chartStalkLocalization i x
  have : Module.Flat D ARing := IsLocalization.flat ARing (show PrimeSpectrum D from ζ).asIdeal.primeCompl
  have : Module.Flat C BRing := IsLocalization.flat BRing (show PrimeSpectrum C from x).asIdeal.primeCompl
  have hm : Function.Surjective (μ).hom := fun a => ⟨a ⊗ₜ[k] 1, by
    change Algebra.TensorProduct.lmul' k (a ⊗ₜ[k] 1) = a
    rw [Algebra.TensorProduct.lmul'_apply_tmul, mul_one]⟩
  have hsub : Algebra.algebraMapSubmonoid C (show PrimeSpectrum D from ζ).asIdeal.primeCompl = (show PrimeSpectrum C from x).asIdeal.primeCompl :=
    Ideal.map_primeCompl_comap_of_surjective (μ).hom hm (show PrimeSpectrum C from x).asIdeal
  have hPushout : Algebra.IsPushout D ARing C BRing := Algebra.IsPushout.symm
    ((Algebra.isLocalization_iff_isPushout (T := C) (B := BRing)
      (show PrimeSpectrum D from ζ).asIdeal.primeCompl ARing).mp
      (hsub.symm ▸ (show IsLocalization (show PrimeSpectrum C from x).asIdeal.primeCompl BRing from inferInstance)))
  obtain ⟨M, ⟨eM⟩⟩ := coherentAffineModel i F hF
  obtain ⟨N, ⟨eN⟩⟩ := coherentAffineModel i G hG
  let l : C ⟶ D := CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom
  let r : C ⟶ D := CommRingCat.ofHom (Algebra.TensorProduct.includeRight : C →ₐ[k] D).toRingHom
  let M' := (ModuleCat.extendScalars l.hom).obj M
  let N' := (ModuleCat.extendScalars r.hom).obj N
  let M'' := ModuleCat.of D (M' ⊗[D] N')
  obtain ⟨eE⟩ := restrictExternalProduct p i j l r
    (chartProductMap_fst p C i h) (chartProductMap_snd p C i h) F G M N eM eN
  obtain ⟨eT⟩ := tildeTensorStalkExtension M' N' ζ
  let fE := chartModuleStalkAt j ζ _ (chart_diagonal_point p C i h x) M'' E _ eE eT
  let fM := chartModuleStalk i x M F _ eM (tildeStalkExtension M x)
  let fN := chartModuleStalk i x N G _ eN (tildeStalkExtension N x)
  let eEA := (extensionAlgebraEquiv M'').symm.trans fE
  let eMB := (extensionAlgebraEquiv M).symm.trans fM
  let eNB := (extensionAlgebraEquiv N).symm.trans fN
  obtain ⟨cmp⟩ := affineDiagonalTorBaseChange (k := k) (A := ARing) (B := BRing) M N q hTower hPushout
  exact ⟨(torCongr (Iso.refl _) eEA.symm.toModuleIso q).trans (cmp.trans
    (((ModuleCat.restrictScalars φ).mapIso
      (torCongr eMB.toModuleIso eNB.toModuleIso q).toModuleIso).toLinearEquiv))⟩

end DiagonalChartStalks

/-- The regular diagonal Koszul homology is ordinary Tor on the original
scheme stalk, linear over the product stalk through the diagonal map. -/
theorem diagonalHomologyEquiv :
    Specs.SchemeFoundations.IntersectionDiagonalTor.diagonalHomologyEquivType.{u} := by
  intro k _ P p _ _ F G hF hG x
  obtain ⟨C, a, i, y, hi, hy, h⟩ := existsAffineChartOverField p x
  let : Algebra k C := a
  subst x
  dsimp only
  intro zs hz hI q
  obtain ⟨e⟩ := diagonalComparisonOnChart p C i h y F G hF hG q
  exact ⟨(koszulStalkTorEquiv p (i y) F G zs hz hI q).trans e⟩

end

end SchemeFoundations.IntersectionDiagonalTor
