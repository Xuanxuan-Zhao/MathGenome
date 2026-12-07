import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.FormalFunctions
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CohomologyAdicFiltration
noncomputable section

set_option linter.style.haveILetI false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace SchemeFoundations.FormalFunctions

open Specs.SchemeFoundations.FormalFunctions
open Specs.SchemeFoundations.CohomologyAdicFiltration

private theorem completionEquivOfFiltration
    {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    (I : Ideal R) {N : ℕ → Type u} [∀ m, AddCommGroup (N m)] [∀ m, Module R (N m)]
    (T : ∀ {m l : ℕ}, m ≤ l → N l →ₗ[R] N m)
    (q : ∀ m, M →ₗ[R] N m)
    (comm : ∀ m l (h : m ≤ l) x, T h (q l x) = q m x)
    (L : Submodule R (∀ m, N m))
    (mem_L : ∀ z, z ∈ L ↔ ∀ m l (h : m ≤ l), T h (z l) = z m)
    (c : ℕ)
    (lower : ∀ m, (I ^ m : Ideal R) • (⊤ : Submodule R M) ≤ (q m).ker)
    (upper : ∀ m, c ≤ m → (q m).ker ≤ (I ^ (m - c) : Ideal R) • (⊤ : Submodule R M))
    (stable : ∀ m l (h : m ≤ l), m + c ≤ l → (T h).range = (q m).range) :
    ∃ e : AdicCompletion I M ≃ₗ[R] L,
      ∀ z m x, AdicCompletion.eval I M m z = Submodule.mkQ (I ^ m • ⊤) x →
        (e z).1 m = q m x := by
  let P : ℕ → Submodule R M := fun m => I ^ m • ⊤
  let lift (m : ℕ) := (P m).liftQ (q m) (lower m)
  let map : AdicCompletion I M →ₗ[R] (∀ m, N m) :=
    LinearMap.pi fun m => (lift m).comp (AdicCompletion.eval I M m)
  have coord (z : AdicCompletion I M) (m : ℕ) (x : M)
      (hx : AdicCompletion.eval I M m z = (P m).mkQ x) : map z m = q m x := by
    change lift m (AdicCompletion.eval I M m z) = q m x
    rw [hx]
    rfl
  have eval_of_repr (z : AdicCompletion I M) {m l : ℕ} (h : m ≤ l) (x : M)
      (hx : AdicCompletion.eval I M l z = (P l).mkQ x) :
      AdicCompletion.eval I M m z = (P m).mkQ x := by
    calc
      AdicCompletion.eval I M m z =
          AdicCompletion.transitionMap I M h (AdicCompletion.eval I M l z) :=
        (AdicCompletion.transitionMap_comp_eval_apply I M h z).symm
      _ = _ := by rw [hx]; rfl
  let compare := map.codRestrict L fun z => (mem_L _).2 (by
    intro m l h
    obtain ⟨x, hx⟩ := (P l).mkQ_surjective (AdicCompletion.eval I M l z)
    rw [coord z l x hx.symm, coord z m x (eval_of_repr z h x hx.symm), comm])
  have comparison_injective : Function.Injective compare := by
    intro z w he
    apply AdicCompletion.ext
    intro m
    let l := m + c
    have hm : m ≤ l := Nat.le_add_right _ _
    have hc : c ≤ l := Nat.le_add_left _ _
    obtain ⟨x, hx⟩ := (P l).mkQ_surjective (AdicCompletion.eval I M l z)
    obtain ⟨y, hy⟩ := (P l).mkQ_surjective (AdicCompletion.eval I M l w)
    have hxy : q l x = q l y := by
      have hz : map z l = map w l := congrArg (fun v : L => v.1 l) he
      simpa only [coord z l x hx.symm, coord w l y hy.symm] using hz
    have hsub : x - y ∈ (q l).ker := by
      rw [LinearMap.mem_ker, map_sub, hxy, sub_self]
    have hP : x - y ∈ P m := by
      simpa only [l, Nat.add_sub_cancel] using upper l hc hsub
    change AdicCompletion.eval I M m z = AdicCompletion.eval I M m w
    rw [eval_of_repr z hm x hx.symm, eval_of_repr w hm y hy.symm]
    exact (Submodule.Quotient.eq _).2 hP
  have comparison_surjective : Function.Surjective compare := by
    intro z
    have hz (m : ℕ) : z.1 m ∈ (q m).range := by
      let l := m + c
      have hm : m ≤ l := Nat.le_add_right _ _
      rw [← stable m l hm le_rfl]
      exact ⟨z.1 l, (mem_L z.1).1 z.2 m l hm⟩
    choose x hx using hz
    have x_compat {m l : ℕ} (h : m ≤ l) : x l - x m ∈ (q m).ker := by
      rw [LinearMap.mem_ker, map_sub, ← comm m l h (x l), hx, hx,
        (mem_L z.1).1 z.2 m l h, sub_self]
    have x_close {m l : ℕ} (h : m ≤ l) : x (l + c) - x (m + c) ∈ P m := by
      simpa only [Nat.add_sub_cancel] using
        upper (m + c) (Nat.le_add_left _ _) (x_compat (Nat.add_le_add_right h c))
    let w : AdicCompletion I M := ⟨fun m => (P m).mkQ (x (m + c)), by
      intro m l h
      change AdicCompletion.transitionMap I M h ((P l).mkQ (x (l + c))) = _
      rw [show AdicCompletion.transitionMap I M h ((P l).mkQ (x (l + c))) =
        (P m).mkQ (x (l + c)) from rfl]
      exact (Submodule.Quotient.eq _).2 (x_close h)⟩
    refine ⟨w, Subtype.ext (funext fun m => ?_)⟩
    change map w m = z.1 m
    rw [coord w m (x (m + c)) rfl, ← comm m (m + c) (Nat.le_add_right _ _) (x (m + c)), hx]
    exact (mem_L z.1).1 z.2 m (m + c) (Nat.le_add_right _ _)
  exact ⟨LinearEquiv.ofBijective compare ⟨comparison_injective, comparison_surjective⟩, coord⟩

theorem formalFunctions_conditional (filtration : adicFiltrationType.{u}) :
    formalFunctionsType.{u} := by
  intro A _ X f _ I F hF j
  obtain ⟨c, lower, upper, stable⟩ := filtration f I F hF j
  let q (m : ℕ) := ((H f j).map (quotientπ f I F m)).hom
  let T {m l : ℕ} (h : m ≤ l) := ((H f j).map (quotientTransition f I F h)).hom
  have comm (m l : ℕ) (h : m ≤ l) (x : (H f j).obj F) : T h (q l x) = q m x := by
    have eq := (H f j).congr_map (quotientπ_transition f I F h)
    rw [Functor.map_comp] at eq
    exact congrArg (fun k : (H f j).obj F ⟶ _ => k.hom x) eq
  exact completionEquivOfFiltration I (@T) q comm (cohomologyLimit f I F j)
    (fun _ => Iff.rfl) c lower upper stable

section Thickenings

open Specs.SchemeFoundations.ReesCohomologyFiniteness (baseSection baseMul powerAction powerι)

private theorem ker_of_quotient_pushout {A B D : CommRingCat.{u}} (K : Ideal A)
    {a : A ⟶ B} {b : B ⟶ D} {d : CommRingCat.of (A ⧸ K) ⟶ D}
    (sq : IsPushout a (CommRingCat.ofHom (Ideal.Quotient.mk K)) b d) :
    RingHom.ker b.hom = K.map a.hom := by
  refine le_antisymm ?_ (Ideal.map_le_iff_le_comap.mpr ?_)
  · let k := Ideal.Quotient.mk (K.map a.hom)
    let l := Ideal.Quotient.lift K (k.comp a.hom) fun x hx =>
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem a.hom hx)
    have eq : a ≫ CommRingCat.ofHom k =
        CommRingCat.ofHom (Ideal.Quotient.mk K) ≫ CommRingCat.ofHom l := by
      ext x
      rfl
    let g := sq.desc (CommRingCat.ofHom k) (CommRingCat.ofHom l) eq
    have hg := sq.inl_desc (CommRingCat.ofHom k) (CommRingCat.ofHom l) eq
    intro x hx
    have h := congrArg (fun t : B ⟶ CommRingCat.of (B ⧸ K.map a.hom) => t x) hg
    change g (b x) = k x at h
    change b x = 0 at hx
    rw [hx, map_zero] at h
    exact Ideal.Quotient.eq_zero_iff_mem.mp h.symm
  · intro x hx
    have h := congrArg (fun t : A ⟶ D => t x) sq.w
    change b (a x) = d (Ideal.Quotient.mk K x) at h
    change b (a x) = 0
    simpa only [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero] using h

open private chart_isPullback from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineModuleOperations

variable {A : CommRingCat.{u}} {X : Scheme.{u}} (f : X ⟶ Spec A) (I : Ideal A)

private instance thickeningIsClosedImmersion (m : ℕ) :
    IsClosedImmersion (thickeningι f I m) := by
  change IsClosedImmersion (pullback.fst f
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ m)))))
  infer_instance

set_option backward.isDefEq.respectTransparency false in
private theorem thickening_ker_affine (m : ℕ) {U : X.Opens} (hU : IsAffineOpen U) :
    RingHom.ker ((thickeningι f I m).app U).hom = (I ^ m).map (baseSection f U).hom := by
  let K : Ideal A := I ^ m
  let g := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk K))
  let i := thickeningι f I m
  let hV := hU.preimage i
  let W := Γ(X, U)
  let V := Γ(thickening f I m, i ⁻¹ᵁ U)
  have pb : IsPullback (Spec.map (i.app U)) (hV.fromSpec ≫ pullback.snd f g)
      (hU.fromSpec ≫ f) g :=
    (chart_isPullback i hU).paste_vert (IsPullback.of_hasPullback f g)
  let po := isPushout_appTop_of_isPullback pb
  have hbase : (hU.fromSpec ≫ f).appTop ≫ (Scheme.ΓSpecIso W).hom =
      (Scheme.ΓSpecIso A).hom ≫ baseSection f U := by
    rw [← cancel_epi (Scheme.ΓSpecIso A).inv, Iso.inv_hom_id_assoc]
    rw [Scheme.Hom.comp_appTop, baseSection]
    have he : hU.fromSpec.appTop ≫ (Scheme.ΓSpecIso W).hom =
        X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op := by
      have hcomp := hU.fromSpec_app_of_le ⊤ (show U ≤ ⊤ from le_top)
      change hU.fromSpec.appTop = _ at hcomp
      rw [hcomp]
      have hid : (Spec W).presheaf.map (homOfLE (show
          hU.fromSpec ⁻¹ᵁ (⊤ : X.Opens) ≤ ⊤ from le_top)).op = 𝟙 Γ(Spec W, ⊤) := by
        change (Spec W).presheaf.map (𝟙 (op (⊤ : (Spec W).Opens))) = _
        exact (Spec W).presheaf.map_id _
      rw [hid, Category.comp_id, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [Category.assoc, he]
    unfold Scheme.Hom.appLE
    rfl
  have push : IsPushout (baseSection f U) (CommRingCat.ofHom (Ideal.Quotient.mk K))
      (i.app U) ((Scheme.ΓSpecIso (CommRingCat.of (A ⧸ K))).inv ≫
        (hV.fromSpec ≫ pullback.snd f g).appTop ≫ (Scheme.ΓSpecIso V).hom) := by
    refine po.of_iso (Scheme.ΓSpecIso A) (Scheme.ΓSpecIso W)
      (Scheme.ΓSpecIso (CommRingCat.of (A ⧸ K))) (Scheme.ΓSpecIso V) hbase ?_ ?_ ?_
    · exact Scheme.ΓSpecIso_naturality _
    · exact Scheme.ΓSpecIso_naturality _
    · simp only [Iso.hom_inv_id_assoc]
  exact ker_of_quotient_pushout K push

private abbrev structureModule (Y : Scheme.{u}) : Y.Modules :=
  SheafOfModules.unit Y.ringCatSheaf

private abbrev pushedUnit {Y Z : Scheme.{u}} (i : Z ⟶ Y) : Y.Modules :=
  (Scheme.Modules.pushforward i).obj (structureModule Z)

private def unitMap {Y Z : Scheme.{u}} (i : Z ⟶ Y) :
    structureModule Y ⟶ pushedUnit i :=
  SheafOfModules.unitToPushforwardObjUnit i.toRingCatSheafHom

private theorem unitMap_app {Y Z : Scheme.{u}} (i : Z ⟶ Y) (U : Y.Opens) (x : Γ(Y, U)) :
    (unitMap i).app U x = i.app U x := rfl

private theorem moduleHom_ext_affine {Y : Scheme.{u}} {M N : Y.Modules} {g k : M ⟶ N}
    (h : ∀ (U : Y.Opens), IsAffineOpen U → g.app U = k.app U) : g = k := by
  apply Scheme.Modules.hom_ext
  intro U
  ext x
  apply N.isSheaf.section_ext
  intro y hy
  obtain ⟨V, hV, hyV, hVU⟩ := Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens hy
  refine ⟨V, hVU, hyV, ?_⟩
  let a := (homOfLE hVU).op
  exact (PresheafOfModules.naturality_apply g.val a x).symm.trans <|
    (congrArg (fun t : Γ(M,V) ⟶ Γ(N,V) => t (M.val.map a x)) (h V hV)).trans <|
    PresheafOfModules.naturality_apply k.val a x

private instance unitMap_epi {Y Z : Scheme.{u}} (i : Z ⟶ Y) [IsClosedImmersion i] :
    Epi (unitMap i) where
  left_cancellation g k h := by
    apply moduleHom_ext_affine
    intro U hU
    ext x
    obtain ⟨y, hy⟩ := i.app_surjective U hU x
    have h' := congrArg (fun t : structureModule Y ⟶ _ => (Scheme.Modules.Hom.app t U) y) h
    change g.app U ((unitMap i).app U y) = k.app U ((unitMap i).app U y) at h'
    simpa only [unitMap_app, hy] using h'

set_option backward.isDefEq.respectTransparency false in
private theorem baseMul_unit_app (a : A) (U : X.Opens) (x : Γ(X, U)) :
    (baseMul f (structureModule X) a).app U x = baseSection f U a * x := rfl

private theorem power_action_unitMap (m : ℕ) :
    powerAction f I (structureModule X) m ≫ unitMap (thickeningι f I m) = 0 := by
  apply Sigma.hom_ext
  intro a
  rw [powerAction, Sigma.ι_comp_desc_assoc, comp_zero]
  apply moduleHom_ext_affine
  intro U hU
  ext x
  have ha : baseSection f U a.1 ∈ RingHom.ker ((thickeningι f I m).app U).hom := by
    rw [thickening_ker_affine f I m hU]
    exact Ideal.mem_map_of_mem _ a.2
  let y : Γ(X, U) := x
  have hmul := baseMul_unit_app f a.1 U y
  change (thickeningι f I m).app U ((baseMul f (structureModule X) a.1).app U y) = 0
  calc
    _ = (thickeningι f I m).app U (baseSection f U a.1 * y) :=
      congrArg (fun t : Γ(X, U) => (thickeningι f I m).app U t) hmul
    _ = 0 := by
      have hz : (thickeningι f I m).app U (baseSection f U a.1) = 0 := ha
      rw [map_mul ((thickeningι f I m).app U).hom, hz, zero_mul]

private theorem powerι_unitMap (m : ℕ) :
    powerι f I (structureModule X) m ≫ unitMap (thickeningι f I m) = 0 := by
  apply (cancel_epi (factorThruImage (powerAction f I (structureModule X) m))).mp
  simpa only [comp_zero, image.fac_assoc] using power_action_unitMap f I m

private theorem kernel_unitMap_comp (m : ℕ) {N : X.Modules} (g : structureModule X ⟶ N)
    (hg : powerι f I (structureModule X) m ≫ g = 0) :
    kernel.ι (unitMap (thickeningι f I m)) ≫ g = 0 := by
  have haction : powerAction f I (structureModule X) m ≫ g = 0 := by
    rw [← image.fac (powerAction f I (structureModule X) m), Category.assoc, hg, comp_zero]
  apply moduleHom_ext_affine
  intro U hU
  let k := kernel.ι (unitMap (thickeningι f I m))
  have coeff (a : A) (ha : a ∈ (I ^ m : Ideal A)) : (g.val.app (op U)).hom (baseSection f U a) = 0 := by
    let a' : (I ^ m : Ideal A) := ⟨a, ha⟩
    have e : baseMul f (structureModule X) a ≫ g = 0 := by
      have v := congrArg (fun t => Sigma.ι (fun _ : (I ^ m : Ideal A) => structureModule X) a' ≫ t)
        haction
      simpa only [powerAction, Sigma.ι_comp_desc_assoc, comp_zero] using v
    have ev := congrArg (fun t : structureModule X ⟶ N =>
      t.app U (1 : Γ(X, U))) e
    change g.app U ((baseMul f (structureModule X) a).app U (1 : Γ(X, U))) = 0 at ev
    rw [baseMul_unit_app, mul_one] at ev
    exact ev
  have kill : (I ^ m : Ideal A).map (baseSection f U).hom ≤ (g.val.app (op U)).hom.ker :=
    Ideal.map_le_iff_le_comap.mpr coeff
  ext x
  have hx : (k.app U).hom x ∈ RingHom.ker ((thickeningι f I m).app U).hom := by
    have eq := congrArg (fun t => (Scheme.Modules.Hom.app t U).hom x)
      (kernel.condition (unitMap (thickeningι f I m)))
    exact eq
  rw [thickening_ker_affine f I m hU] at hx
  exact kill hx

/-- For the structure sheaf, the cokernel quotient is the pushforward of
the structure sheaf on the closed thickening. -/
private def quotientUnitIso (m : ℕ) :
    quotient f I (structureModule X) m ≅ pushedUnit (thickeningι f I m) := by
  let q := unitMap (thickeningι f I m)
  have cq : IsColimit (CokernelCofork.ofπ q (powerι_unitMap f I m)) := by
    refine CokernelCofork.IsColimit.ofπ' q _ (fun g hg => ?_)
    let k := cokernel.desc (kernel.ι q) g (kernel_unitMap_comp f I m g hg)
    refine ⟨inv (Abelian.factorThruCoimage q) ≫ k, ?_⟩
    calc
      q ≫ inv (Abelian.factorThruCoimage q) ≫ k =
          (Abelian.coimage.π q ≫ Abelian.factorThruCoimage q) ≫
            inv (Abelian.factorThruCoimage q) ≫ k :=
        congrArg (fun a => a ≫ inv (Abelian.factorThruCoimage q) ≫ k) (Abelian.coimage.fac q).symm
      _ = g := by
        rw [Category.assoc, IsIso.hom_inv_id_assoc]
        exact cokernel.π_desc _ _ _
  exact IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel _) cq

private theorem quotientUnitIso_π (m : ℕ) :
    quotientπ f I (structureModule X) m ≫ (quotientUnitIso f I m).hom =
      unitMap (thickeningι f I m) :=
  by
    unfold quotientUnitIso
    exact IsColimit.comp_coconePointUniqueUpToIso_hom
      (cokernelIsCokernel (powerι f I (structureModule X) m)) _ WalkingParallelPair.one

end Thickenings


section DegreeZero

open Scheme.Modules
open SchemeFoundations.DerivedSchemeSections (sections baseScalars)

variable {A : CommRingCat.{u}} {X : Scheme.{u}} (f : X ⟶ Spec A) (I : Ideal A)

private abbrev globalSections := sections (⊤ : X.Opens) ⋙ baseScalars f ⊤

private def degreeZeroIso : H f 0 ≅ globalSections f :=
  Functor.isoWhiskerRight (sections (⊤ : X.Opens)).rightDerivedZeroIsoSelf (baseScalars f ⊤)

private def cohomologyUnitEquiv :=
  ((degreeZeroIso f).app (structureModule X)).toLinearEquiv

private def cohomologyThickeningEquiv (m : ℕ) :=
  ((degreeZeroIso f).app (quotient f I (structureModule X) m) ≪≫
    (globalSections f).mapIso (quotientUnitIso f I m)).toLinearEquiv

private def pushedTransition {m l : ℕ} (h : m ≤ l) :
    pushedUnit (thickeningι f I l) ⟶ pushedUnit (thickeningι f I m) :=
  (pushforward (thickeningι f I l)).map (unitMap (thickeningTransition f I h)) ≫
    ((pushforwardComp (thickeningTransition f I h) (thickeningι f I l)).hom.app _) ≫
    ((pushforwardCongr (thickeningTransition_ι f I h)).hom.app _)

private theorem unitMap_pushforwardComp {Y Z W : Scheme.{u}} (i : Z ⟶ Y) (a : W ⟶ Z)
    {k : W ⟶ Y} (e : a ≫ i = k) :
    unitMap i ≫ (pushforward i).map (unitMap a) ≫ ((pushforwardComp a i).hom.app _) ≫
      ((pushforwardCongr e).hom.app _) = unitMap k := by
  subst k
  apply hom_ext
  intro U
  ext x
  simp only [Hom.comp_app, pushforward_map_app, pushforwardComp_hom_app_app,
    pushforwardCongr_hom_app_app, eqToHom_refl, op_id]
  let y := (unitMap a).app (i ⁻¹ᵁ U) ((unitMap i).app U x)
  change (structureModule W).presheaf.map (𝟙 (op (a ⁻¹ᵁ (i ⁻¹ᵁ U)))) y = y
  exact congrArg (fun t => t y) ((structureModule W).presheaf.map_id _ )

private theorem unitMap_pushedTransition {m l : ℕ} (h : m ≤ l) :
    unitMap (thickeningι f I l) ≫ pushedTransition f I h =
      unitMap (thickeningι f I m) :=
  unitMap_pushforwardComp _ _ (thickeningTransition_ι f I h)

private theorem quotientUnitIso_transition {m l : ℕ} (h : m ≤ l) :
    quotientTransition f I (structureModule X) h ≫ (quotientUnitIso f I m).hom =
      (quotientUnitIso f I l).hom ≫ pushedTransition f I h := by
  apply (cancel_epi (quotientπ f I (structureModule X) l)).mp
  rw [quotientπ_transition_assoc, quotientUnitIso_π, ← Category.assoc,
    quotientUnitIso_π, unitMap_pushedTransition]

set_option backward.isDefEq.respectTransparency false in
private theorem cohomologyThickeningEquiv_π (m : ℕ) (x : (H f 0).obj (structureModule X)) :
    cohomologyThickeningEquiv f I m
      (((H f 0).map (quotientπ f I (structureModule X) m)).hom x) =
      (thickeningι f I m).appTop (cohomologyUnitEquiv f x) := by
  have eq := (degreeZeroIso f).hom.naturality_assoc
    (quotientπ f I (structureModule X) m) ((globalSections f).map (quotientUnitIso f I m).hom)
  rw [← Functor.map_comp, quotientUnitIso_π] at eq
  exact congrArg (fun t => (ModuleCat.Hom.hom t) x) eq

set_option backward.isDefEq.respectTransparency false in
private theorem cohomologyThickeningEquiv_transition {m l : ℕ} (h : m ≤ l)
    (x : (H f 0).obj (quotient f I (structureModule X) l)) :
    cohomologyThickeningEquiv f I m
      (((H f 0).map (quotientTransition f I (structureModule X) h)).hom x) =
      (thickeningTransition f I h).appTop (cohomologyThickeningEquiv f I l x) := by
  have eq := (degreeZeroIso f).hom.naturality_assoc
    (quotientTransition f I (structureModule X) h) ((globalSections f).map (quotientUnitIso f I m).hom)
  rw [← Functor.map_comp, quotientUnitIso_transition, Functor.map_comp] at eq
  have he := congrArg (fun t => (ModuleCat.Hom.hom t) x) eq
  have ht (y : Γ(pushedUnit (thickeningι f I l), (⊤ : X.Opens))) :
      (pushedTransition f I h).app ⊤ y = (thickeningTransition f I h).appTop y := by
    simp only [pushedTransition, Hom.comp_app, AddCommGrpCat.comp_apply, pushforward_map_app,
      pushforwardComp_hom_app_app, pushforwardCongr_hom_app_app]
    change (structureModule (thickening f I m)).presheaf.map
      (𝟙 (op (⊤ : (thickening f I m).Opens)))
      ((unitMap (thickeningTransition f I h)).app ⊤ y) = _
    have hmap := (structureModule (thickening f I m)).presheaf.map_id
      (op (⊤ : (thickening f I m).Opens))
    exact congrArg (fun t => t ((unitMap (thickeningTransition f I h)).app ⊤ y)) hmap
  exact he.trans (ht _)

end DegreeZero


private theorem ringCompletionOfFiltration
    {R : Type u} [CommRing R] (J : Ideal R)
    {N : ℕ → Type u} [∀ m, CommRing (N m)]
    (q : ∀ m, R →+* N m)
    (T : ∀ {m l : ℕ}, m ≤ l → N l →+* N m)
    (comm : ∀ m l (h : m ≤ l) x, T h (q l x) = q m x)
    (L : Subring (∀ m, N m))
    (mem_L : ∀ z, z ∈ L ↔ ∀ m l (h : m ≤ l), T h (z l) = z m)
    (c : ℕ)
    (lower : ∀ m, J ^ m ≤ RingHom.ker (q m))
    (upper : ∀ m, c ≤ m → RingHom.ker (q m) ≤ J ^ (m - c))
    (stable : ∀ m l (h : m ≤ l), m + c ≤ l → Set.range (T h) = Set.range (q m)) :
    ∃ e : AdicCompletion J R ≃+* L,
      ∀ z m x, AdicCompletion.evalₐ J m z = Ideal.Quotient.mk (J ^ m) x →
        (e z).1 m = q m x := by
  letI (m : ℕ) : Algebra R (N m) := (q m).toAlgebra
  let q' (m : ℕ) : R →ₗ[R] N m := Algebra.linearMap R (N m)
  let T' {m l : ℕ} (h : m ≤ l) : N l →ₗ[R] N m :=
    { toFun := T h
      map_add' := map_add _
      map_smul' := fun a x => by
        change T h (q l a * x) = q m a * T h x
        rw [map_mul, comm] }
  let L' : Submodule R (∀ m, N m) :=
    { L.toAddSubgroup with
      smul_mem' := fun {a z} hz => (mem_L _).2 (by
        intro m l h
        change T h (q l a * z l) = q m a * z m
        rw [map_mul, comm, (mem_L z).1 hz m l h]) }
  have low (m : ℕ) : (J ^ m : Ideal R) • (⊤ : Submodule R R) ≤ (q' m).ker := by
    change (J ^ m : Ideal R) • (⊤ : Ideal R) ≤ RingHom.ker (q m)
    simpa only [Ideal.smul_eq_mul, Ideal.mul_top] using lower m
  have up (m : ℕ) (h : c ≤ m) : (q' m).ker ≤ (J ^ (m - c) : Ideal R) • (⊤ : Submodule R R) := by
    change RingHom.ker (q m) ≤ (J ^ (m - c) : Ideal R) • (⊤ : Ideal R)
    simpa only [Ideal.smul_eq_mul, Ideal.mul_top] using upper m h
  obtain ⟨e, he⟩ := completionEquivOfFiltration J (@T') q' comm L' mem_L c low up
    (fun m l h hc => SetLike.coe_injective (stable m l h hc))
  have coord (z : AdicCompletion J R) (m : ℕ) (x : R)
      (h : AdicCompletion.evalₐ J m z = Ideal.Quotient.mk (J ^ m) x) :
      (e z).1 m = q m x := by
    apply he z m x
    rw [← AdicCompletion.factor_evalₐ_eq_eval J z (by simp), h]
    rfl
  let e' : AdicCompletion J R ≃+* L :=
    { toEquiv := e.toEquiv
      map_add' := e.map_add
      map_mul' := fun z w => Subtype.ext (funext fun m => by
        obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ J m z)
        obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ J m w)
        have hxy : AdicCompletion.evalₐ J m (z * w) = Ideal.Quotient.mk (J ^ m) (x * y) := by
          rw [map_mul, ← hx, ← hy, map_mul]
        change (e (z * w)).1 m = (e z).1 m * (e w).1 m
        rw [coord _ m _ hxy, coord _ m _ hx.symm, coord _ m _ hy.symm, map_mul]) }
  exact ⟨e', coord⟩

set_option backward.isDefEq.respectTransparency false in
theorem formalFunctionsRing_conditional (filtration : adicFiltrationType.{u}) :
    formalFunctionsRingType.{u} := by
  intro A _ X f _ I
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  let F := structureModule X
  have hF : Specs.SchemeFoundations.CoherentModules.IsCoherent F :=
    SchemeFoundations.CoherentModules.coherent_structure_sheaf X
  obtain ⟨c, lower, upper, stable⟩ := filtration f I F hF 0
  let B := Γ(X, ⊤)
  let J := I.map (globalBaseMap f).hom
  let q (m : ℕ) := ((thickeningι f I m).appTop).hom
  let T {m l : ℕ} (h : m ≤ l) := ((thickeningTransition f I h).appTop).hom
  have comm (m l : ℕ) (h : m ≤ l) (x : B) : T h (q l x) = q m x :=
    congrArg (fun a : thickening f I m ⟶ X => a.appTop x) (thickeningTransition_ι f I h)
  letI : Algebra A B := (globalBaseMap f).hom.toAlgebra
  let e₀ : (H f 0).obj F ≃ₗ[A] B := cohomologyUnitEquiv f
  let qH (m : ℕ) := ((H f 0).map (quotientπ f I F m)).hom
  let TH {m l : ℕ} (h : m ≤ l) := ((H f 0).map (quotientTransition f I F h)).hom
  have pow_mem (m : ℕ) (x : (H f 0).obj F) :
      e₀ x ∈ J ^ m ↔ x ∈ (I ^ m : Ideal A) • (⊤ : Submodule A ((H f 0).obj F)) := by
    have eq : Submodule.map e₀.toLinearMap (I ^ m • (⊤ : Submodule A ((H f 0).obj F))) =
        (J ^ m : Ideal B).restrictScalars A := by
      rw [Submodule.map_smul'', Submodule.map_top, e₀.range, Ideal.smul_top_eq_map,
        Ideal.map_pow]
      rfl
    change e₀ x ∈ (J ^ m : Ideal B).restrictScalars A ↔ _
    rw [← eq]
    constructor
    · rintro ⟨y, hy, hxy⟩
      exact e₀.injective hxy ▸ hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  have zero_iff (m : ℕ) (x : (H f 0).obj F) :
      q m (e₀ x) = 0 ↔ qH m x = 0 := by
    have hcomp : cohomologyThickeningEquiv f I m (qH m x) = q m (e₀ x) :=
      cohomologyThickeningEquiv_π f I m x
    rw [← hcomp]
    exact (cohomologyThickeningEquiv f I m).map_eq_zero_iff
  have low (m : ℕ) : J ^ m ≤ RingHom.ker (q m) := by
    intro y hy
    obtain ⟨x, rfl⟩ := e₀.surjective y
    exact (zero_iff m x).2 (lower m ((pow_mem m x).1 hy))
  have up (m : ℕ) (h : c ≤ m) : RingHom.ker (q m) ≤ J ^ (m - c) := by
    intro y hy
    obtain ⟨x, rfl⟩ := e₀.surjective y
    exact (pow_mem (m - c) x).2 (upper m h ((zero_iff m x).1 hy))
  have stab (m l : ℕ) (h : m ≤ l) (hc : m + c ≤ l) :
      Set.range (T h) = Set.range (q m) := by
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨y', rfl⟩ := (cohomologyThickeningEquiv f I l).surjective y
      have hy : TH h y' ∈ (qH m).range :=
        (stable m l h hc) ▸ ⟨y', rfl⟩
      obtain ⟨x, hx⟩ := hy
      exact ⟨e₀ x, (cohomologyThickeningEquiv_π f I m x).symm.trans
        ((congrArg (cohomologyThickeningEquiv f I m) hx).trans
          (cohomologyThickeningEquiv_transition f I h y'))⟩
    · rintro ⟨x, rfl⟩
      exact ⟨q l x, comm m l h x⟩
  exact ringCompletionOfFiltration J q (@T) comm (structureLimit f I)
    (fun _ => Iff.rfl) c low up stab

end SchemeFoundations.FormalFunctions

universe v8_closure_b6c8e95b7e2899e9_u0
theorem _root_.«SchemeFoundations».«FormalFunctions».«formalFunctions» : _root_.«Specs».«SchemeFoundations».«FormalFunctions».«formalFunctionsType».{v8_closure_b6c8e95b7e2899e9_u0} :=
  @_root_.«SchemeFoundations».«FormalFunctions».«formalFunctions_conditional».{v8_closure_b6c8e95b7e2899e9_u0} (@_root_.«SchemeFoundations».«CohomologyAdicFiltration».«adicFiltration».{v8_closure_b6c8e95b7e2899e9_u0})
theorem _root_.«SchemeFoundations».«FormalFunctions».«formalFunctionsRing» : _root_.«Specs».«SchemeFoundations».«FormalFunctions».«formalFunctionsRingType».{v8_closure_b6c8e95b7e2899e9_u0} :=
  @_root_.«SchemeFoundations».«FormalFunctions».«formalFunctionsRing_conditional».{v8_closure_b6c8e95b7e2899e9_u0} (@_root_.«SchemeFoundations».«CohomologyAdicFiltration».«adicFiltration».{v8_closure_b6c8e95b7e2899e9_u0})
