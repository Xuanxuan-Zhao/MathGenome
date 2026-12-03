import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Localization.FiniteTorsionModules
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Localization.SerreQuotient
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Localization.ModuleSerreQuotient
import Mathlib.LinearAlgebra.Prod
import Batteries.Tactic.OpenPrivate

/-!
# Localization as the Serre quotient of finite modules
-/

open CategoryTheory CategoryTheory.Limits

universe u v

namespace KTheoryFoundations.ModuleSerreQuotient

section Quotient

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  (P : ObjectProperty C) [P.IsSerreClass] (L : C ⥤ D)
  [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  (hP : P = L.kernel)

include hP

omit [L.Additive] in
private theorem inverts : P.isoModSerre.IsInvertedBy L :=
  (P.isoModSerre_isInvertedBy_iff L).2 hP.le

private noncomputable abbrev lift : SerreQuotient.Quotient P ⥤ D :=
  Localization.lift L (inverts P L hP) (SerreQuotient.s P)

private noncomputable abbrev factorization : SerreQuotient.s P ⋙ lift P L hP ≅ L :=
  Localization.fac L (inverts P L hP) (SerreQuotient.s P)

private theorem isIso_map_iff {X Y : C} (f : X ⟶ Y) :
    IsIso (L.map f) ↔ P.isoModSerre f := by
  constructor
  · intro hf
    apply (P.isoModSerre_iff f).2
    change P (kernel f) ∧ P (cokernel f)
    rw [hP]
    exact ⟨(PreservesKernel.iso L f).isZero_iff.mpr (isZero_kernel_of_mono (L.map f)),
      (PreservesCokernel.iso L f).isZero_iff.mpr (isZero_cokernel_of_epi (L.map f))⟩
  · exact inverts P L hP f

private theorem quotient_map_eq_zero {X Y : C} (f : X ⟶ Y) (hf : L.map f = 0) :
    (SerreQuotient.s P).map f = 0 := by
  apply (SerreQuotient.map_eq_zero_iff P f).2
  rw [hP]
  change IsZero (L.obj (Abelian.image f))
  have h := L.congr_map (Abelian.image.fac f)
  rw [L.map_comp, hf] at h
  rw [IsZero.iff_id_eq_zero]
  rw [← cancel_epi (L.map (Abelian.factorThruImage f)), ← cancel_mono (L.map (Abelian.image.ι f))]
  simpa using h

private theorem lift_faithful : (lift P L hP).Faithful := by
  let Q := SerreQuotient.s P
  let F := lift P L hP
  let e := factorization P L hP
  have : F.Additive :=
    (Localization.functor_additive_iff Q P.isoModSerre F).2
      (Functor.additive_of_iso e.symm)
  apply F.faithful_of_comp_essSurj Q
  intro X Y a b hab
  suffices h : ∀ d : Q.obj X ⟶ Q.obj Y, F.map d = 0 → d = 0 by
    exact sub_eq_zero.mp (h (a - b) (by rw [F.map_sub, hab, sub_self]))
  intro d hd
  obtain ⟨φ, hφ⟩ := Localization.exists_rightFraction Q P.isoModSerre d
  have hrep : Q.map φ.s ≫ d = Q.map φ.f := by
    rw [hφ, φ.map_s_comp_map]
  have := F.congr_map hrep
  rw [F.map_comp, hd, comp_zero] at this
  have hz : L.map φ.f = 0 := by
    have he := e.hom.naturality φ.f
    change F.map (Q.map φ.f) ≫ e.hom.app Y = e.hom.app φ.X' ≫ L.map φ.f at he
    rw [← this, zero_comp] at he
    exact (cancel_epi (e.hom.app _)).mp (he.symm.trans comp_zero.symm)
  have : IsIso (Q.map φ.s) := Localization.inverts Q P.isoModSerre _ φ.hs
  apply (cancel_epi (Q.map φ.s)).mp
  rw [hrep, comp_zero, quotient_map_eq_zero P L hP φ.f hz]

private theorem lift_full
    (h : ∀ ⦃X Y : C⦄ (f : L.obj X ⟶ L.obj Y),
      ∃ (Z : C) (p : Z ⟶ X) (q : Z ⟶ Y),
        IsIso (L.map p) ∧ L.map p ≫ f = L.map q) :
    (lift P L hP).Full := by
  let Q := SerreQuotient.s P
  let F := lift P L hP
  let e := factorization P L hP
  apply F.full_of_comp_essSurj Q
  intro X Y g
  obtain ⟨Z, p, q, hp, hq⟩ := h (e.inv.app X ≫ g ≫ e.hom.app Y)
  have : IsIso (Q.map p) := Localization.inverts Q P.isoModSerre _
    ((isIso_map_iff P L hP p).1 hp)
  refine ⟨inv (Q.map p) ≫ Q.map q, ?_⟩
  have ep := e.hom.naturality p
  have eq := e.hom.naturality q
  change F.map (Q.map p) ≫ e.hom.app X = e.hom.app Z ≫ L.map p at ep
  change F.map (Q.map q) ≫ e.hom.app Y = e.hom.app Z ≫ L.map q at eq
  apply (cancel_epi (F.map (Q.map p))).mp
  apply (cancel_mono (e.hom.app Y)).mp
  simp only [Category.assoc]
  calc
    F.map (Q.map p) ≫ F.map (inv (Q.map p) ≫ Q.map q) ≫ e.hom.app Y =
        F.map (Q.map q) ≫ e.hom.app Y := by simp
    _ = e.hom.app Z ≫ L.map q := eq
    _ = (e.hom.app Z ≫ L.map p) ≫ e.inv.app X ≫ g ≫ e.hom.app Y := by
      rw [← hq, Category.assoc]
    _ = F.map (Q.map p) ≫ g ≫ e.hom.app Y := by rw [← ep]; simp

omit [L.Additive] in
private theorem lift_essSurj (hL : L.EssSurj) : (lift P L hP).EssSurj where
  mem_essImage Y := by
    obtain ⟨X, ⟨i⟩⟩ := hL.mem_essImage Y
    exact ⟨(SerreQuotient.s P).obj X, ⟨(factorization P L hP).app X ≪≫ i⟩⟩

end Quotient

section Modules

variable {R : Type u} [CommRing R] [IsNoetherianRing R] [Small.{v} R] (S : Submonoid R)

private noncomputable abbrev leftRight (A : Type u) [CommRing A] :
    ModuleCat.{v} Aᵐᵒᵖ ≌ ModuleCat.{v} A :=
  ModuleCat.restrictScalarsEquivalenceOfRingEquiv (RingEquiv.toOpposite A)

open private finite_restrictScalars from MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Localization.FiniteTorsionModules

private noncomputable abbrev ofLeft (M : ModuleCat.{v} R) [Module.Finite R M] :
    FiniteModuleCategory.{u, v} R :=
  ⟨(leftRight R).inverse.obj M, finite_restrictScalars (RingEquiv.toOpposite R).symm M⟩

private noncomputable abbrev asLeft {A : Type u} [CommRing A] (M : FiniteModuleCategory.{u, v} A) :=
  (leftRight A).functor.obj M.obj

private noncomputable abbrev loc := FiniteModuleCategory.localization.{u, v} S

/-- The inverse image of the graph of a localized map is a finite module. Its first
projection becomes invertible after localization. -/
private theorem localization_rightFraction {X Y : FiniteModuleCategory.{u, v} R}
    (g : (loc S).obj X ⟶ (loc S).obj Y) :
    ∃ (Z : FiniteModuleCategory.{u, v} R) (p : Z ⟶ X) (q : Z ⟶ Y),
      IsIso ((loc S).map p) ∧ (loc S).map p ≫ g = (loc S).map q := by
  let M := asLeft X
  let N := asLeft Y
  let iM := M.localizedModuleMkLinearMap S
  let iN := N.localizedModuleMkLinearMap S
  let T := Localization S
  let U := (leftRight T).inverse
  let g' : M.localizedModule S ⟶ N.localizedModule S := U.preimage g.hom
  let G := g'.hom.restrictScalars R
  let P : Submodule R (M × N) :=
    (G.comp (iM.comp (LinearMap.fst R M N)) -
      iN.comp (LinearMap.snd R M N)).ker
  have hP (x : P) : G (iM x.1.1) = iN x.1.2 := sub_eq_zero.mp x.2
  let : Module.Finite R M :=
    let : Module.Finite Rᵐᵒᵖ X.obj := X.property
    finite_restrictScalars (RingEquiv.toOpposite R) X.obj
  let : Module.Finite R N :=
    let : Module.Finite Rᵐᵒᵖ Y.obj := Y.property
    finite_restrictScalars (RingEquiv.toOpposite R) Y.obj
  let Z := ofLeft (ModuleCat.of R P)
  let V := (leftRight R).inverse
  let p : Z ⟶ X := ObjectProperty.homMk
    (V.map (ModuleCat.ofHom ((LinearMap.fst R M N).comp P.subtype)) ≫
      (leftRight R).unitIso.inv.app X.obj)
  let q : Z ⟶ Y := ObjectProperty.homMk
    (V.map (ModuleCat.ofHom ((LinearMap.snd R M N).comp P.subtype)) ≫
      (leftRight R).unitIso.inv.app Y.obj)
  let W := asLeft Z
  let iW := W.localizedModuleMkLinearMap S
  let p₀ := ((leftRight R).functor.map p.hom).hom
  let q₀ := ((leftRight R).functor.map q.hom).hom
  let pₛ := IsLocalizedModule.mapExtendScalars S iW iM T p₀
  let qₛ := IsLocalizedModule.mapExtendScalars S iW iN T q₀
  have hp : IsLocalizedModule S (iM.comp p₀) := by
    refine ⟨IsLocalizedModule.map_units iM, ?_, ?_⟩
    · intro x
      obtain ⟨⟨m, s⟩, (hs : s • x = iM m)⟩ := IsLocalizedModule.surj S iM x
      obtain ⟨⟨n, t⟩, (ht : t • G (iM m) = iN n)⟩ :=
        IsLocalizedModule.surj S iN (G (iM m))
      let w : W := ⟨(t • m, n), by
        change G (iM (t • m)) - iN n = 0
        simpa only [Submonoid.smul_def, map_smul, sub_eq_zero] using ht⟩
      refine ⟨(w, t * s), ?_⟩
      change (t * s) • x = iM (t • m)
      rw [mul_smul, hs]
      simp only [Submonoid.smul_def, map_smul]
    · intro x y hxy
      change iM x.1.1 = iM y.1.1 at hxy
      obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_iff_exists S iM).1 hxy
      obtain ⟨t, ht⟩ := (IsLocalizedModule.eq_iff_exists S iN).1
        ((hP x).symm.trans ((congrArg G hxy).trans (hP y)))
      refine ⟨t * s, Subtype.ext (Prod.ext ?_ ?_)⟩
      · change (t * s) • x.1.1 = (t * s) • y.1.1
        rw [mul_smul, mul_smul, hs]
      · change (t * s) • x.1.2 = (t * s) • y.1.2
        rw [mul_comm t s, mul_smul, mul_smul, ht]
  have hcomp : (pₛ.restrictScalars R).comp iW = iM.comp p₀ :=
    IsLocalizedModule.map_comp S iW iM p₀
  let : IsLocalizedModule S ((pₛ.restrictScalars R).comp iW) := hcomp.symm ▸ hp
  have hbij : Function.Bijective pₛ := by
    change Function.Bijective (pₛ.restrictScalars R)
    rw [← IsLocalizedModule.linearEquiv_of_isLocalizedModule_comp S iW
      (pₛ.restrictScalars R)]
    exact (IsLocalizedModule.linearEquiv S iW _).bijective
  have hpIso : IsIso (ModuleCat.ofHom pₛ) :=
    (ConcreteCategory.isIso_iff_bijective _).2 hbij
  have hg : (ModuleCat.ofHom pₛ) ≫ g' = ModuleCat.ofHom qₛ := by
    apply ModuleCat.hom_ext
    apply LinearMap.restrictScalars_injective R
    apply IsLocalizedModule.linearMap_ext S iW iN
    ext x
    change G (pₛ (iW x)) = qₛ (iW x)
    exact ((congrArg G (IsLocalizedModule.map_apply S iW iM p₀ x)).trans
      (hP x)).trans (IsLocalizedModule.map_apply S iW iN q₀ x).symm
  refine ⟨Z, p, q, ?_, ?_⟩
  · have : IsIso ((FiniteModuleCategory.inclusion T).map ((loc S).map p)) := by
      change IsIso (U.map (ModuleCat.ofHom pₛ))
      infer_instance
    exact isIso_of_reflects_iso _ (FiniteModuleCategory.inclusion T)
  · apply ObjectProperty.hom_ext
    change U.map (ModuleCat.ofHom pₛ) ≫ g.hom = U.map (ModuleCat.ofHom qₛ)
    have hg' : U.map g' = g.hom := U.map_preimage g.hom
    rw [← hg']
    exact (U.map_comp _ _).symm.trans (U.congr_map hg)

omit [IsNoetherianRing R] in
/-- A finite generating set over the localized ring spans a finite module over the
original ring, and the inclusion of this span becomes an isomorphism after localization. -/
private theorem localization_essSurj : (loc S).EssSurj := by
  classical
  constructor
  intro Y
  let T := Localization S
  let N := asLeft Y
  let : Module.Finite T N :=
    let : Module.Finite Tᵐᵒᵖ Y.obj := Y.property
    finite_restrictScalars (RingEquiv.toOpposite T) Y.obj
  let : Module R N := Module.compHom N (algebraMap R T)
  let : IsScalarTower R T N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  obtain ⟨generators, hg⟩ := Module.Finite.fg_top (R := T) (M := N)
  let P := Submodule.span R (generators : Set N)
  let Z := ofLeft (ModuleCat.of R P)
  let W := asLeft Z
  let i := W.localizedModuleMkLinearMap S
  let f : W →ₗ[R] N := P.subtype
  let : IsLocalizedModule S (LinearMap.id : N →ₗ[R] N) := isLocalizedModule_id S N T
  let units := IsLocalizedModule.map_units (S := S) (LinearMap.id : N →ₗ[R] N)
  let j₀ := IsLocalizedModule.lift S i f units
  let j := j₀.extendScalarsOfIsLocalization S T
  have hj (x : W) : j (i x) = f x := IsLocalizedModule.lift_apply S i f units x
  have hinj : Function.Injective j :=
    IsLocalizedModule.injective_of_map_eq S i (g := j₀) (by
      intro x y h
      rw [show j₀ (i x) = f x from hj x, show j₀ (i y) = f y from hj y] at h
      exact congrArg i (Subtype.ext h))
  have hsurj : Function.Surjective j := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← hg]
    apply Submodule.span_le.2
    intro y hy
    let x : W := ⟨y, Submodule.subset_span hy⟩
    exact ⟨i x, hj x⟩
  let e : W.localizedModule S ≅ N :=
    LinearEquiv.toModuleIso (LinearEquiv.ofBijective j ⟨hinj, hsurj⟩)
  exact ⟨Z, ⟨ObjectProperty.isoMk (finiteRightModuleProperty T)
    (((leftRight T).inverse.mapIso e) ≪≫ ((leftRight T).unitIso.app Y.obj).symm)⟩⟩

/-- Module localization induces an exact equivalence from the Serre quotient by the
finite torsion modules, compatibly with the quotient functor. -/
theorem exactEquivalence (S : Submonoid R) :
    ∃ e : SerreQuotient.Quotient (finiteTorsionProperty.{u, v} S) ≌
        FiniteModuleCategory.{u, v} (Localization S),
      Nonempty (SerreQuotient.s (finiteTorsionProperty S) ⋙ e.functor ≅ loc S) := by
  let P := finiteTorsionProperty.{u, v} S
  let hP := FiniteTorsionModules.localization_kernel.{u, v} S
  let F := lift P (loc S) hP
  let : F.Faithful := lift_faithful P (loc S) hP
  let : F.Full := lift_full P (loc S) hP (fun {_ _} g => localization_rightFraction S g)
  let : F.EssSurj := lift_essSurj P (loc S) hP (localization_essSurj S)
  let : F.IsEquivalence := {}
  exact ⟨F.asEquivalence, ⟨factorization P (loc S) hP⟩⟩

end Modules

theorem exactEquivalence_exists : Specs.D05ModuleQuotient.ExactEquivalence.{u, v} := by
  intro R _ _ _ S
  obtain ⟨e, he⟩ := exactEquivalence.{u, v} S
  exact ⟨FiniteModuleCategory.abelian R, FiniteTorsionModules.isSerreClass S, e, he,
    inferInstance, inferInstance, inferInstance, inferInstance⟩

end KTheoryFoundations.ModuleSerreQuotient
