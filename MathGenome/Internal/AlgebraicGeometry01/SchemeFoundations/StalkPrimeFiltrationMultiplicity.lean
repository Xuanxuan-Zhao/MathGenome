import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.StalkPrimeFiltrationMultiplicity
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCycleGroups
import MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.FinitePrimeFiltration
import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.Algebra.Module.LocalizedModule.Submodule
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite TopCat.Presheaf
open SchemeFoundations.ChowCycleSpecs
open Specs.SchemeFoundations.StalkPrimeFiltrationMultiplicity (generizes)
open scoped BigOperators AlgebraicGeometry

universe u

namespace SchemeFoundations.StalkPrimeFiltrationMultiplicity

noncomputable section

set_option linter.style.haveILetI false

set_option backward.isDefEq.respectTransparency false in
private def specializeModule {P : Scheme.{u}} (F : P.Modules) {x y : P} (h : y ⤳ x) :
    ModuleStalk F x →ₛₗ[(P.presheaf.stalkSpecializes h).hom] ModuleStalk F y where
  toFun m := F.presheaf.stalkSpecializes h m
  map_add' := map_add (ConcreteCategory.hom (F.presheaf.stalkSpecializes h))
  map_smul' a m := by
    obtain ⟨U, hxU, b, rfl⟩ := P.presheaf.exists_germ_eq a
    obtain ⟨V, hVU, hxV, t, rfl⟩ := F.presheaf.exists_le_germ_eq m hxU
    let c := P.presheaf.map (homOfLE hVU).op b
    have hc : P.presheaf.germ V x hxV c = P.presheaf.germ U x hxU b :=
      P.presheaf.germ_res_apply _ _ _ _
    rw [← hc]
    have hterm (s : Γ(F, V)) :
        F.presheaf.stalkSpecializes h (F.presheaf.germ V x hxV s) =
          F.presheaf.germ V y (h.mem_open V.isOpen hxV) s :=
      ConcreteCategory.congr_hom (F.presheaf.germ_stalkSpecializes hxV h) s
    have hscalar : P.presheaf.stalkSpecializes h (P.presheaf.germ V x hxV c) =
        P.presheaf.germ V y (h.mem_open V.isOpen hxV) c :=
      ConcreteCategory.congr_hom (P.presheaf.germ_stalkSpecializes hxV h) c
    have hmulx :
        F.presheaf.germ V x hxV (c • t) =
          (P.presheaf.germ V x hxV c : P.presheaf.stalk x) •
            (F.presheaf.germ V x hxV t : ModuleStalk F x) :=
      PresheafOfModules.germ_smul F.val x V hxV c t
    let hyV := h.mem_open V.isOpen hxV
    have hmuly :
        F.presheaf.germ V y hyV (c • t) =
          (P.presheaf.germ V y hyV c : P.presheaf.stalk y) •
            (F.presheaf.germ V y hyV t : ModuleStalk F y) :=
      PresheafOfModules.germ_smul F.val y V hyV c t
    change F.presheaf.stalkSpecializes h (_ • _) =
      (P.presheaf.stalkSpecializes h (P.presheaf.germ V x hxV c) : P.presheaf.stalk y) •
        (F.presheaf.stalkSpecializes h (F.presheaf.germ V x hxV t) : ModuleStalk F y)
    rw [← hmulx, hterm, hterm, hscalar]
    exact hmuly

/-- Localizing the two endpoints over a common affine ring gives the relative
localization at the corresponding prime of the first endpoint. -/
private lemma localizationAtPrimeOfTower {A R S : Type*} [CommRing A] [CommRing R] [CommRing S]
    [Algebra A R] [Algebra A S] [Algebra R S] [IsScalarTower A R S]
    (p : Ideal A) [p.IsPrime] (q : Ideal R) [q.IsPrime]
    (hle : q.comap (algebraMap A R) ≤ p)
    [IsLocalization.AtPrime R p] [IsLocalization.AtPrime S (q.comap (algebraMap A R))] :
    IsLocalization.AtPrime S q := by
  let T := (q.comap (algebraMap A R)).primeCompl.map (algebraMap A R)
  have hT : T ≤ q.primeCompl := by
    rintro _ ⟨a, ha, rfl⟩
    exact ha
  haveI : IsLocalization T S := IsLocalization.isLocalization_of_submonoid_le R S
    p.primeCompl (q.comap (algebraMap A R)).primeCompl (fun _ hs hq => hs (hle hq))
  apply IsLocalization.isLocalization_of_is_exists_mul_mem S T q.primeCompl hT
  intro r
  obtain ⟨⟨a, b⟩, he⟩ := IsLocalization.surj p.primeCompl (r : R)
  change r.val * algebraMap A R b = algebraMap A R a at he
  refine ⟨algebraMap A R b, a, ?_, by simpa [mul_comm] using he.symm⟩
  change algebraMap A R a ∉ q
  rw [← he]
  intro h
  rcases (show q.IsPrime from inferInstance).mem_or_mem h with hr | hb
  · exact r.prop hr
  · exact Ideal.notMem_of_isUnit q (IsLocalization.map_units R b) hb

private lemma localizedIdeal_eq_map {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (T : Submonoid R) [IsLocalization T S] (I : Ideal R) :
    I.localized' S T (Algebra.linearMap R S) = I.map (algebraMap R S) := by
  rw [Submodule.localized'_eq_span]
  rfl

local instance localizedModuleScalarAction {R S M : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [AddCommGroup M] [Module R M] (T : Submonoid R) [IsLocalization T S] :
    Module S (LocalizedModule T M) :=
  IsLocalizedModule.module T (LocalizedModule.mkLinearMap T M)

local instance localizedModuleScalarTower {R S M : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [AddCommGroup M] [Module R M] (T : Submonoid R) [IsLocalization T S] :
    IsScalarTower R S (LocalizedModule T M) :=
  IsLocalizedModule.isScalarTower_module T (LocalizedModule.mkLinearMap T M)

private lemma localizedFactorLength {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [IsLocalRing S] (q p : PrimeSpectrum R) [IsLocalization.AtPrime S q.asIdeal]
    (h : p ≤ q → p = q) :
    Module.length S (LocalizedModule q.asIdeal.primeCompl (R ⧸ p.asIdeal)) =
      (by classical exact if p = q then 1 else (0 : ℕ∞)) := by
  classical
  let T := q.asIdeal.primeCompl
  let f := Submodule.toLocalizedQuotient' S T (Algebra.linearMap R S) p.asIdeal
  let e := IsLocalizedModule.linearEquiv T (LocalizedModule.mkLinearMap T (R ⧸ p.asIdeal)) f
  let e' := e.extendScalarsOfIsLocalization T S
  rw [e'.length_eq]
  change Module.length S (S ⧸ p.asIdeal.localized' S T (Algebra.linearMap R S)) = _
  rw [localizedIdeal_eq_map]
  split_ifs with hp
  · subst p
    rw [IsLocalization.AtPrime.map_eq_maximalIdeal q.asIdeal]
    exact (Module.length_eq_one_iff).2 (isSimpleModule_iff_isCoatom.2
      (Ideal.isMaximal_def.mp (IsLocalRing.maximalIdeal.isMaximal S)))
  · rw [IsLocalization.AtPrime.map_eq_top_of_not_le (p := q.asIdeal) (S := S) (fun hpq => hp (h hpq))]
    exact Module.length_eq_zero_iff.mpr (Submodule.Quotient.subsingleton_iff.mpr rfl)

private lemma sum_of_length_steps {n : ℕ} (a : Fin (n + 1) → ℕ∞) (b : Fin n → ℕ∞)
    (h0 : a 0 = 0) (hstep : ∀ i, a i.succ = a i.castSucc + b i) :
    a (Fin.last n) = ∑ i, b i := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have he := ih (fun i => a i.castSucc) (fun j => b j.castSucc) h0 (fun i => hstep i.castSucc)
    exact (hstep (Fin.last n)).trans (congrArg (· + b (Fin.last n)) he)

private lemma localizedFiltrationLength {R S M N : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [IsLocalRing S] [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] [Module S N] [IsScalarTower R S N]
    (U : CommutativeAlgebraNotes.PrimeFiltration R M) (q : PrimeSpectrum R)
    [IsLocalization.AtPrime S q.asIdeal] (g : M →ₗ[R] N)
    [IsLocalizedModule q.asIdeal.primeCompl g]
    (hmin : ∀ q' ∈ Module.support R M, q' ≤ q → q' = q) :
    Module.length S N = by classical exact ∑ i : Fin U.length, (if U.prime i = q then 1 else 0 : ℕ∞) := by
  classical
  let T := q.asIdeal.primeCompl
  let a (i : Fin (U.length + 1)) := Module.length S (LocalizedModule T (U.stage i))
  let b (i : Fin U.length) := if U.prime i = q then (1 : ℕ∞) else 0
  have h0 : a 0 = 0 := by
    haveI : Subsingleton (U.stage 0) := by rw [U.first_eq_bot]; infer_instance
    exact Module.length_eq_zero
  have hstep (i : Fin U.length) : a i.succ = a i.castSucc + b i := by
    let f₀ := LocalizedModule.mkLinearMap T (U.stage i.castSucc)
    let f₁ := LocalizedModule.mkLinearMap T (U.stage i.succ)
    let f₂ := LocalizedModule.mkLinearMap T (R ⧸ (U.prime i).asIdeal)
    let l := U.inclusion (Fin.castSucc_le_succ i)
    let r := U.projection i
    let L := IsLocalizedModule.mapExtendScalars T f₀ f₁ S l
    let B := IsLocalizedModule.mapExtendScalars T f₁ f₂ S r
    obtain ⟨hinj, hex, hsurj⟩ := U.step_shortExact i
    have hadd := Module.length_eq_add_of_exact L B
      (IsLocalizedModule.map_injective T f₀ f₁ l hinj)
      (IsLocalizedModule.map_surjective T f₁ f₂ r hsurj)
      (IsLocalizedModule.map_exact T f₀ f₁ f₂ l r hex)
    have hp : U.prime i ∈ Module.support R M := by
      rw [U.support_eq]
      exact Set.mem_iUnion.mpr ⟨i, fun _ j => j⟩
    exact hadd.trans (congrArg (a i.castSucc + ·)
      (localizedFactorLength (S := S) q (U.prime i) (hmin _ hp)))
  have htop : a (Fin.last U.length) = Module.length S N := by
    dsimp only [a]
    rw [U.last_eq_top]
    let f := LocalizedModule.mkLinearMap T (⊤ : Submodule R M)
    exact (IsLocalizedModule.mapEquiv T f g S Submodule.topEquiv).length_eq
  exact htop.symm.trans (sum_of_length_steps a b h0 hstep)


private lemma localizedModuleOfTower {A R S V L N : Type*}
    [CommRing A] [CommRing R] [CommRing S] [Algebra A R] [Algebra A S] [Algebra R S]
    [AddCommGroup V] [AddCommGroup L] [AddCommGroup N]
    [Module A V] [Module A L] [Module A N] [Module R L] [Module R N] [Module S N]
    [IsScalarTower A R L] [IsScalarTower A R N] [IsScalarTower R S N]
    (T₀ T₁ : Submonoid A)
    (Q : Submonoid R) (hQ : T₁.map (algebraMap A R) ≤ Q) [IsLocalization Q S]
    (f : V →ₗ[A] L) (k : V →ₗ[A] N) (g : L →ₗ[R] N)
    [IsLocalizedModule T₀ f] [IsLocalizedModule T₁ k] (h : ∀ v, g (f v) = k v) :
    IsLocalizedModule Q g := by
  let lift (a : T₁) : Q := ⟨algebraMap A R a, hQ ⟨a, a.prop, rfl⟩⟩
  have units (a : Q) : IsUnit (algebraMap R (Module.End R N) a) := by
    rw [Module.End.isUnit_iff]
    change Function.Bijective (fun n : N => a.val • n)
    simpa only [algebraMap_smul S] using
      (IsLocalization.map_units S a).smul_bijective (β := N)
  refine ⟨units, ?_, ?_⟩
  · intro n
    obtain ⟨⟨v, a⟩, ha⟩ := IsLocalizedModule.surj T₁ k n
    exact ⟨⟨f v, lift a⟩, by
      change algebraMap A R a • n = g (f v)
      rwa [algebraMap_smul R, h]⟩
  · intro x y he
    obtain ⟨⟨v, a⟩, ha⟩ := IsLocalizedModule.surj T₀ f x
    obtain ⟨⟨w, b⟩, hb⟩ := IsLocalizedModule.surj T₀ f y
    have crossAtN : k (b.val • v) = k (a.val • w) := by
      simp only [← h]
      let gA := g.restrictScalars A
      change gA (f (b.val • v)) = gA (f (a.val • w))
      rw [f.map_smul, f.map_smul, ← ha, ← hb]
      change gA (b.val • (a.val • x)) = gA (a.val • (b.val • y))
      simp only [map_smul]
      rw [show gA x = gA y from he, smul_comm b.val a.val]
    obtain ⟨c, hc⟩ := IsLocalizedModule.exists_of_eq (S := T₁) crossAtN
    have hcross := congrArg f hc
    simp only [Submonoid.smul_def, map_smul, ← ha, ← hb] at hcross
    have hcxy : c.val • x = c.val • y := by
      have hba : b.val • (a.val • (c.val • x)) = b.val • (a.val • (c.val • y)) := by
        simp only [← mul_smul] at hcross ⊢
        calc
          _ = (c.val * (b.val * a.val)) • x := by
            congr 1
            ac_rfl
          _ = (c.val * (a.val * b.val)) • y := hcross
          _ = _ := by
            congr 1
            ac_rfl
      exact (IsLocalizedModule.smul_injective f a) ((IsLocalizedModule.smul_injective f b) hba)
    exact ⟨lift c, by change algebraMap A R c • x = algebraMap A R c • y
                      simpa only [algebraMap_smul R] using hcxy⟩

open private restrictStalkLinearMap from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCycleGroups
open private stalkMap from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

set_option backward.isDefEq.respectTransparency false in
private def modelStalkEquiv {P : Scheme.{u}} {W : P.Opens} (hW : IsAffineOpen W)
    (F : P.Modules) (V : ModuleCat.{u} Γ(P, W)) (e : tilde V ≅ F.restrict hW.fromSpec)
    (p : Spec Γ(P, W)) :
    letI : Algebra Γ(P, W) (P.presheaf.stalk (hW.fromSpec p)) :=
      TopCat.Presheaf.algebra_section_stalk P.presheaf ⟨hW.fromSpec p, by exact hW.range_fromSpec.le ⟨p, rfl⟩⟩
    letI : Module Γ(P, W) (ModuleStalk F (hW.fromSpec p)) :=
      Module.compHom _ (algebraMap Γ(P, W) (P.presheaf.stalk (hW.fromSpec p)))
    ModuleStalk F (hW.fromSpec p) ≃ₗ[Γ(P, W)] ModuleStalk (tilde V) p := by
  let f := hW.fromSpec
  let B := P.presheaf.stalk (f p)
  let A := Γ(P, W)
  let L := ModuleStalk F (f p)
  let M := ModuleStalk (tilde V) p
  let hx : f p ∈ W := hW.range_fromSpec.le ⟨p, rfl⟩
  letI : Algebra A B := TopCat.Presheaf.algebra_section_stalk P.presheaf ⟨f p, hx⟩
  letI : Module A L := Module.compHom _ (algebraMap A B)
  let l := restrictStalkLinearMap f F p
  let t := stalkMap e.inv p
  let E : L →ₗ[A] M :=
    { toFun := fun m => t (l m)
      map_add' := fun x y => by rw [map_add, map_add]
      map_smul' := fun a m => by
        change t (l ((algebraMap A B a) • m)) = a • t (l m)
        rw [l.map_smulₛₗ, t.map_smul]
        congr 1
        change f.stalkMap p (P.presheaf.germ W (f p) hx a) = StructureSheaf.toStalk A p a
        rw [f.germ_stalkMap_apply]
        let G := (Spec Γ(P, W)).presheaf
        have hp : p ∈ hW.fromSpec ⁻¹ᵁ W := hx
        have he : hW.fromSpec.app W ≫ G.germ _ p hp = StructureSheaf.toStalk A p := by
          rw [hW.fromSpec_app_self, Category.assoc, G.germ_res (eqToHom _) p hp]
          rfl
        exact ConcreteCategory.congr_hom he a }
  have hl : Function.Bijective l :=
    ConcreteCategory.bijective_of_isIso ((Scheme.Modules.restrictStalkNatIso f p).inv.app F)
  have ht : Function.Bijective t := by
    change Function.Bijective ((Scheme.Modules.toPresheaf _ ⋙ stalkFunctor Ab.{u} p).map e.inv)
    exact ConcreteCategory.bijective_of_isIso _
  exact LinearEquiv.ofBijective E (ht.comp hl)

set_option backward.isDefEq.respectTransparency false in
private lemma modelStalkEquiv_germ {P : Scheme.{u}} {W : P.Opens} (hW : IsAffineOpen W)
    (F : P.Modules) (V : ModuleCat.{u} Γ(P, W)) (e : tilde V ≅ F.restrict hW.fromSpec)
    (p : Spec Γ(P, W)) (m : V) :
    (modelStalkEquiv hW F V e p).symm (tilde.toStalk V p m) =
      F.presheaf.germ (hW.fromSpec ''ᵁ ⊤) (hW.fromSpec p) (by exact ⟨p, Opens.mem_top p, rfl⟩)
        ((Scheme.Modules.toPresheaf _).map e.hom |>.app (op ⊤)
          (StructureSheaf.toOpenₗ Γ(P, W) V ⊤ m)) := by
  apply (modelStalkEquiv hW F V e p).injective
  rw [LinearEquiv.apply_symm_apply]
  symm
  change (stalkFunctor Ab.{u} p).map e.inv.mapPresheaf
    (((Scheme.Modules.restrictStalkNatIso hW.fromSpec p).inv.app F)
      (F.presheaf.germ _ _ _ _)) = _
  have hg := ConcreteCategory.congr_hom
    (Scheme.Modules.germ_restrictStalkNatIso_inv_app hW.fromSpec (U := ⊤) p F (Opens.mem_top p))
    (((Scheme.Modules.toPresheaf _).map e.hom).app (op ⊤) (StructureSheaf.toOpenₗ Γ(P, W) V ⊤ m))
  simp only [ConcreteCategory.comp_apply] at hg
  erw [hg, stalkFunctor_map_germ_apply]
  change (tilde V).presheaf.germ ⊤ p (Opens.mem_top p)
    (((Scheme.Modules.toPresheaf _).map e.inv).app _
      (((Scheme.Modules.toPresheaf _).map e.hom).app _ _)) = _
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← Functor.map_comp, e.hom_inv_id]
  rfl


private lemma modelGermLocalization {P : Scheme.{u}} {W : P.Opens} (hW : IsAffineOpen W)
    (F : P.Modules) (V : ModuleCat.{u} Γ(P, W)) (e : tilde V ≅ F.restrict hW.fromSpec)
    (p : PrimeSpectrum Γ(P, W)) (z : P) (hz : hW.fromSpec p = z) (hzW : z ∈ W) :
    letI : Algebra Γ(P, W) (P.presheaf.stalk z) :=
      TopCat.Presheaf.algebra_section_stalk P.presheaf ⟨z, hzW⟩
    letI : Module Γ(P, W) (ModuleStalk F z) := Module.compHom _ (algebraMap Γ(P, W) (P.presheaf.stalk z))
    ∃ j : V →ₗ[Γ(P, W)] ModuleStalk F z,
      IsLocalizedModule p.asIdeal.primeCompl j ∧
      ∀ m, j m = F.presheaf.germ (hW.fromSpec ''ᵁ ⊤) z
        (by rwa [Scheme.Hom.image_top_eq_opensRange, hW.opensRange_fromSpec])
        (((Scheme.Modules.toPresheaf _).map e.hom).app (op ⊤)
          (StructureSheaf.toOpenₗ Γ(P, W) V ⊤ m)) := by
  subst z
  letI : Algebra Γ(P, W) (P.presheaf.stalk (hW.fromSpec p)) :=
    TopCat.Presheaf.algebra_section_stalk P.presheaf ⟨hW.fromSpec p, hzW⟩
  letI : Module Γ(P, W) (ModuleStalk F (hW.fromSpec p)) :=
    Module.compHom _ (algebraMap Γ(P, W) (P.presheaf.stalk (hW.fromSpec p)))
  let E : ModuleStalk (tilde V) p ≃ₗ[Γ(P, W)] ModuleStalk F (hW.fromSpec p) := (modelStalkEquiv hW F V e p).symm
  exact ⟨E.toLinearMap.comp (tilde.toStalk V p).hom,
    IsLocalizedModule.of_linearEquiv _ _ E, modelStalkEquiv_germ hW F V e p⟩

private lemma affineStalkLocalization {P : Scheme.{u}} {W : P.Opens} (hW : IsAffineOpen W)
    (p : PrimeSpectrum Γ(P, W)) (z : P) (hz : hW.fromSpec p = z) (hzW : z ∈ W) :
    letI : Algebra Γ(P, W) (P.presheaf.stalk z) :=
      TopCat.Presheaf.algebra_section_stalk P.presheaf ⟨z, hzW⟩
    IsLocalization.AtPrime (P.presheaf.stalk z) p.asIdeal := by
  subst z
  exact hW.isLocalization_stalk' p hzW

set_option backward.isDefEq.respectTransparency false in
theorem stalk_localization : Specs.SchemeFoundations.StalkPrimeFiltrationMultiplicity.stalkLocalizationType := by
  intro P _ F hF x q
  obtain ⟨ι, W, hcover, hW, hmodels⟩ :=
    (SchemeFoundations.CoherentModules.coherent_iff_finite_affine_cover P F).mp hF
  obtain ⟨i, hi⟩ := hcover.exists_mem x
  obtain ⟨V, _, ⟨e⟩⟩ := hmodels i
  let f := (hW i).fromSpec
  obtain ⟨p, rfl⟩ : x ∈ Set.range f := (hW i).range_fromSpec.symm ▸ hi
  let x := f p
  let y := P.fromSpecStalk x q
  let h := generizes P x q
  let A := Γ(P, W i)
  let R := P.presheaf.stalk x
  let S := P.presheaf.stalk y
  let xW : x ∈ W i := hi
  let yW : y ∈ W i := h.mem_open (W i).isOpen xW
  letI : Algebra A R := TopCat.Presheaf.algebra_section_stalk P.presheaf ⟨x, xW⟩
  letI : Algebra A S := TopCat.Presheaf.algebra_section_stalk P.presheaf ⟨y, yW⟩
  let ρ := (P.presheaf.stalkSpecializes h).hom
  letI : Algebra R S := ρ.toAlgebra
  haveI : IsScalarTower A R S := IsScalarTower.of_algebraMap_eq fun a =>
    (ConcreteCategory.congr_hom (P.presheaf.germ_stalkSpecializes xW h) a).symm
  let p' : PrimeSpectrum A := PrimeSpectrum.comap (algebraMap A R) q
  have hy : f p' = y := by
    change f p' = P.fromSpecStalk x q
    rw [← (hW i).fromSpecStalk_eq_fromSpecStalk xW, IsAffineOpen.fromSpecStalk,
      Scheme.Hom.comp_apply]
    rfl
  have hle : p' ≤ p :=
    (PrimeSpectrum.le_iff_specializes _ _).mpr
      (f.isOpenEmbedding.isInducing.specializes_iff.mp (hy.symm ▸ h))
  letI : IsLocalization.AtPrime R p.asIdeal := (hW i).isLocalization_stalk' p xW
  haveI : IsLocalization.AtPrime S (q.asIdeal.comap (algebraMap A R)) :=
    affineStalkLocalization (hW i) p' y hy yW
  haveI : IsLocalization.AtPrime S q.asIdeal :=
    localizationAtPrimeOfTower (A := A) (R := R) (S := S) p.asIdeal q.asIdeal hle
  let L := ModuleStalk F x
  let N := ModuleStalk F y
  letI : Module R N := Module.compHom N ρ
  letI : Module A L := Module.compHom L (algebraMap A R)
  letI : Module A N := Module.compHom N (algebraMap A S)
  haveI : IsScalarTower A R L := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  haveI : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  haveI : IsScalarTower A R N := IsScalarTower.of_algebraMap_smul fun a n => by
    change ρ (algebraMap A R a) • n = algebraMap A S a • n
    rw [IsScalarTower.algebraMap_apply A R S]; rfl
  let g : L →ₗ[R] N :=
    { toFun := specializeModule F h
      map_add' := (specializeModule F h).map_add
      map_smul' := (specializeModule F h).map_smulₛₗ }
  refine ⟨inferInstance, g, fun _ => rfl, ?_⟩
  obtain ⟨jp, hjp, hpFormula⟩ := modelGermLocalization (hW i) F V e p x rfl xW
  obtain ⟨jq, hjq, hqFormula⟩ := modelGermLocalization (hW i) F V e p' y hy yW
  letI : IsLocalizedModule p.asIdeal.primeCompl jp := hjp
  letI : IsLocalizedModule p'.asIdeal.primeCompl jq := hjq
  refine localizedModuleOfTower (S := S) p.asIdeal.primeCompl p'.asIdeal.primeCompl
    q.asIdeal.primeCompl ?_ jp jq g ?_
  · rintro _ ⟨a, ha, rfl⟩
    exact ha
  · intro m
    change F.presheaf.stalkSpecializes h (jp m) = jq m
    rw [hpFormula, hqFormula]
    exact ConcreteCategory.congr_hom (F.presheaf.germ_stalkSpecializes _ h) _

theorem length_eq_count : Specs.SchemeFoundations.StalkPrimeFiltrationMultiplicity.lengthEqCountType := by
  intro P _ F hF x U q hmin
  let y := P.fromSpecStalk x q
  let R := P.presheaf.stalk x
  let S := P.presheaf.stalk y
  let N := ModuleStalk F y
  let ρ := (P.presheaf.stalkSpecializes (generizes P x q)).hom
  letI : Algebra R S := ρ.toAlgebra
  letI : Module R N := Module.compHom N ρ
  haveI : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  obtain ⟨hloc, g, _, hg⟩ := stalk_localization P F hF x q
  letI : IsLocalization.AtPrime S q.asIdeal := hloc
  letI : IsLocalizedModule q.asIdeal.primeCompl g := hg
  exact localizedFiltrationLength U q g hmin

end
end SchemeFoundations.StalkPrimeFiltrationMultiplicity
