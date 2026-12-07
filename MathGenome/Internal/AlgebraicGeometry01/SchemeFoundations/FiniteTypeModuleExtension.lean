import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.FiniteTypeModuleExtension
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.QuasiCoherentAffineTest
import Mathlib.Algebra.Module.LocalizedModule.Away
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Finiteness

import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.QuasiCoherentAffineTest
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped TensorProduct

universe u

namespace SchemeFoundations.FiniteTypeModuleExtension

open Specs.SchemeFoundations.FiniteTypeModuleExtension
open Specs.SchemeFoundations.QuasiCoherentAffineTest (module_affine_test module_tensor_restriction)

noncomputable section

/-- Restriction to a principal open uses the scalar action induced by restriction
of functions. -/
local instance basicOpenScalars {S : Scheme.{u}} (F : S.Modules)
    {V : S.Opens} (f : Γ(S, V)) :
    Module Γ(S, V) Γ(F, S.basicOpen f) :=
  Module.compHom _ (algebraMap Γ(S, V) Γ(S, S.basicOpen f))

local instance basicOpenScalarTower {S : Scheme.{u}} (F : S.Modules)
    {V : S.Opens} (f : Γ(S, V)) :
    IsScalarTower Γ(S, V) Γ(S, S.basicOpen f) Γ(F, S.basicOpen f) :=
  IsScalarTower.of_compHom _ _ _

private def basicOpenRestriction {S : Scheme.{u}} (F : S.Modules)
    {V : S.Opens} (f : Γ(S, V)) :
    Γ(F, V) →ₗ[Γ(S, V)] Γ(F, S.basicOpen f) where
  toFun := F.presheaf.map (homOfLE (S.basicOpen_le f)).op
  map_add' := map_add (F.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom
  map_smul' := F.map_smul (homOfLE (S.basicOpen_le f))

private theorem localized_basicOpen (tensor_restriction : module_tensor_restriction.{u})
    {S : Scheme.{u}} (F : S.Modules) (hF : F.IsQuasicoherent)
    {V : S.Opens} (hV : IsAffineOpen V) (f : Γ(S, V)) :
    IsLocalizedModule.Away f (basicOpenRestriction F f) := by
  let _ := hV.isLocalization_basicOpen f
  obtain ⟨e, he⟩ := tensor_restriction S F hF V (S.basicOpen f) hV
    (hV.basicOpen f) (S.basicOpen_le f)
  apply (isLocalizedModule_iff_isBaseChange (.powers f) Γ(S, S.basicOpen f)
    (basicOpenRestriction F f)).mpr
  apply IsTensorProduct.of_equiv (e.restrictScalars Γ(S, V))
  exact he

private theorem restrict_ι_smul {S : Scheme.{u}} (M : S.Modules)
    (U : S.Opens) (W : U.toScheme.Opens) (r : Γ(U.toScheme, W)) (x : Γ(M.restrict U.ι, W)) :
    (r • x : Γ(M.restrict U.ι, W)) =
      (show Γ(S, U.ι ''ᵁ W) from r) • (show Γ(M, U.ι ''ᵁ W) from x) := by
  have h := Scheme.Modules.smul_restrictAppIso_hom_apply U.ι M W r x
  rw [Scheme.Opens.ι_appIso] at h
  exact h

private def ClearsPowersOn {S : Scheme.{u}} (M : S.Modules) {V : S.Opens}
    (f : Γ(S, V)) (W : {W : S.Opens // W ≤ V}) : Prop :=
  let g := S.presheaf.map (homOfLE W.property).op
  let res := M.presheaf.map (homOfLE W.property).op
  (∀ y : Γ(M, W.val), ∃ (n : ℕ) (x : Γ(M, V)), g (f ^ n) • y = res x) ∧
    (∀ x : Γ(M, V), res x = 0 → ∃ n : ℕ, f ^ n • x = 0)

set_option backward.isDefEq.respectTransparency false in
private theorem localized_basicOpen_of_restrict
    (tensor_restriction : module_tensor_restriction.{u}) {S : Scheme.{u}}
    (M : S.Modules) (U : S.Opens) (hM : (M.restrict U.ι).IsQuasicoherent)
    {V : S.Opens} (hVU : V ≤ U) (hV : IsAffineOpen V) (f : Γ(S, V)) :
    IsLocalizedModule.Away f (basicOpenRestriction M f) := by
  have aux (W : U.toScheme.Opens) (hW : IsAffineOpen (U.ι ''ᵁ W)) (r : Γ(S, U.ι ''ᵁ W)) :
      IsLocalizedModule.Away r (basicOpenRestriction M r) := by
    let r' : Γ(U.toScheme, W) := r
    have e : U.ι ''ᵁ U.toScheme.basicOpen r' = S.basicOpen r := by
      rw [Scheme.image_basicOpen, Scheme.Opens.ι_appIso]
      rfl
    let A : {Z : S.Opens // Z ≤ U.ι ''ᵁ W} :=
      ⟨U.ι ''ᵁ U.toScheme.basicOpen r', U.ι.image_mono (U.toScheme.basicOpen_le r')⟩
    let B : {Z : S.Opens // Z ≤ U.ι ''ᵁ W} := ⟨S.basicOpen r, S.basicOpen_le r⟩
    let a := basicOpenRestriction (M.restrict U.ι) r'
    let _ : IsLocalizedModule.Away r' a :=
      localized_basicOpen tensor_restriction (M.restrict U.ι) hM
        (U.ι.isAffineOpen_iff_of_isOpenImmersion.mp hW) r'
    have hA : ClearsPowersOn M r A := by
      constructor
      · intro y
        let y' : Γ(M.restrict U.ι, U.toScheme.basicOpen r') := y
        obtain ⟨n, x, hx⟩ := IsLocalizedModule.Away.surj a r' y'
        refine ⟨n, x, ?_⟩
        let adj := (U.toScheme.presheaf.map (homOfLE (U.toScheme.basicOpen_le r')).op) (r' ^ n)
        change (adj • y' : Γ(M.restrict U.ι, U.toScheme.basicOpen r')) = a x at hx
        exact (restrict_ι_smul M U _ adj y').symm.trans hx
      · intro x hx
        have h' : a x = a 0 := hx.trans (map_zero a).symm
        obtain ⟨n, hn⟩ := IsLocalizedModule.Away.exists_of_eq r' h'
        exact ⟨n, (restrict_ι_smul M U W _ x).symm.trans (hn.trans (smul_zero _))⟩
    have hAB : A = B := Subtype.ext e
    rcases (hAB ▸ hA : ClearsPowersOn M r B) with ⟨hs, hk⟩
    have _ := hW.isLocalization_basicOpen r
    refine IsLocalizedModule.Away.mk_of_addCommGroup ?_ hs hk
    have hr : IsUnit (algebraMap Γ(S, U.ι ''ᵁ W) Γ(S, S.basicOpen r) r) :=
      IsLocalization.map_units (M := .powers r) Γ(S, S.basicOpen r) ⟨r, 1, pow_one r⟩
    have he := hr.map (algebraMap Γ(S, S.basicOpen r)
      (Module.End Γ(S, S.basicOpen r) Γ(M, S.basicOpen r)))
    rw [Module.End.isUnit_iff] at he ⊢
    exact he
  have e : U.ι ''ᵁ (U.ι ⁻¹ᵁ V) = V := by
    rw [U.ι.image_preimage_eq_opensRange_inf, U.opensRange_ι, inf_eq_right.mpr hVU]
  let P (W : S.Opens) : Prop :=
    IsAffineOpen W → ∀ (r : Γ(S, W)), IsLocalizedModule.Away r (basicOpenRestriction M r)
  have h : P (U.ι ''ᵁ (U.ι ⁻¹ᵁ V)) := aux _
  exact (e ▸ h : P V) hV f

section Algebra

variable {R M N M' N' : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']

/-- Membership in the image of a localized map is detected, on numerators, by
multiplication by a power of the element being inverted. -/
theorem smul_mem_range_of_localized_mem_range
    (r : R) (a : M →ₗ[R] M') (b : N →ₗ[R] N')
    [IsLocalizedModule.Away r a] [IsLocalizedModule.Away r b]
    (i : N →ₗ[R] M) (j : N' →ₗ[R] M')
    (comm : a.comp i = j.comp b) (x : M) (hx : a x ∈ LinearMap.range j) :
    ∃ n : ℕ, r ^ n • x ∈ LinearMap.range i := by
  obtain ⟨y, hy⟩ := hx
  obtain ⟨n, z, hz⟩ := IsLocalizedModule.Away.surj b r y
  have eq : a (r ^ n • x) = a (i z) := by
    rw [map_smul, ← hy, ← map_smul, hz]
    exact (LinearMap.congr_fun comm z).symm
  obtain ⟨k, hk⟩ := IsLocalizedModule.Away.exists_of_eq r eq
  exact ⟨k + n, r ^ k • z, by rw [map_smul, pow_add, mul_smul, hk]⟩

/-- A common power works for finitely many submodule membership conditions. -/
theorem exists_pow_smul_mem_forall {ι : Type*} [Finite ι]
    (r : R) (x : M) (A : ι → Submodule R M)
    (h : ∀ i, ∃ n : ℕ, r ^ n • x ∈ A i) :
    ∃ n : ℕ, ∀ i, r ^ n • x ∈ A i := by
  classical
  let _ := Fintype.ofFinite ι
  choose n hn using h
  refine ⟨Finset.univ.sup n, fun i ↦ ?_⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := n) (Finset.mem_univ i))
  rw [hk, add_comm, pow_add, mul_smul]
  exact (A i).smul_mem _ (hn i)

/-- Under localization the image is generated over the localized ring by the
restrictions of the original image. -/
theorem span_image_range_eq_of_localized
    {B : Type*} [CommRing B] [Algebra R B]
    [Module B M'] [Module B N'] [IsScalarTower R B M'] [IsScalarTower R B N']
    (r : R) [IsLocalization.Away r B]
    (a : M →ₗ[R] M') (b : N →ₗ[R] N') [IsLocalizedModule.Away r b]
    (i : N →ₗ[R] M) (j : N' →ₗ[B] M')
    (comm : a.comp i = (j.restrictScalars R).comp b) :
    Submodule.span B (a '' (LinearMap.range i : Set M)) = LinearMap.range j := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨b t, (LinearMap.congr_fun comm t).symm⟩
  · rintro _ ⟨t, rfl⟩
    obtain ⟨n, z, hz⟩ := IsLocalizedModule.Away.surj b r t
    have hunit : IsUnit (algebraMap R B (r ^ n)) :=
      IsLocalization.map_units (M := .powers r) B ⟨_, n, rfl⟩
    apply (Submodule.smul_mem_iff_of_isUnit _ hunit).mp
    have eq : algebraMap R B (r ^ n) • j t = a (i z) := by
      rw [← j.map_smul, IsScalarTower.algebraMap_smul, hz]
      exact (LinearMap.congr_fun comm z).symm
    rw [eq]
    exact Submodule.subset_span ⟨_, ⟨z, rfl⟩, rfl⟩

end Algebra

section Affine

variable {R M κ : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Finite κ]
  (B L : κ → Type*) [∀ i, CommRing (B i)] [∀ i, Algebra R (B i)]
  [∀ i, AddCommGroup (L i)] [∀ i, Module R (L i)]
  [∀ i, Module (B i) (L i)] [∀ i, IsScalarTower R (B i) (L i)]

/-- Finitely generated modules on finitely many principal opens admit common
generators on the ambient affine when their numerators satisfy the overlap
saturation condition. -/
theorem exists_fg_with_localized_spans
    (f : κ → R) (a : ∀ i, M →ₗ[R] L i)
    (locRing : ∀ i, IsLocalization.Away (f i) (B i))
    (locModule : ∀ i, IsLocalizedModule.Away (f i) (a i))
    (N : ∀ i, Submodule (B i) (L i)) (fg : ∀ i, (N i).FG)
    (compat : ∀ i j m, a i m ∈ N i → ∃ n : ℕ, a j (f i ^ n • m) ∈ N j) :
    ∃ P : Submodule R M, P.FG ∧
      ∀ i, Submodule.span (B i) (a i '' (P : Set M)) = N i := by
  classical
  choose T hT hspan using fun i ↦ Submodule.fg_def.mp (fg i)
  let (i : κ) : Finite (T i) := (hT i).to_subtype
  have lift (i : κ) (y : T i) :
      ∃ (d : ℕ) (x : M), f i ^ d • (y : L i) = a i x :=
    IsLocalizedModule.Away.surj (a i) (f i) y
  choose d x hx using lift
  have hunit (i : κ) (n : ℕ) : IsUnit (algebraMap R (B i) (f i ^ n)) :=
    IsLocalization.map_units (M := .powers (f i)) (B i) ⟨_, n, rfl⟩
  let A (i : κ) : Submodule R M := ((N i).restrictScalars R).comap (a i)
  have hlocal (i : κ) (y : T i) : a i (x i y) ∈ N i := by
    rw [← hx i y, ← IsScalarTower.algebraMap_smul (A := B i)]
    exact (N i).smul_mem _ (hspan i ▸ Submodule.subset_span y.property)
  have corr (i : κ) (y : T i) : ∃ n : ℕ, ∀ j, f i ^ n • x i y ∈ A j :=
    exists_pow_smul_mem_forall (f i) (x i y) A fun j ↦ compat i j _ (hlocal i y)
  choose k hk using corr
  let g : (Σ i, T i) → M := fun z ↦ f z.1 ^ k z.1 z.2 • x z.1 z.2
  let P : Submodule R M := Submodule.span R (Set.range g)
  refine ⟨P, Submodule.fg_span (Set.finite_range g), fun i ↦ le_antisymm ?_ ?_⟩
  · have hP : P ≤ A i := Submodule.span_le.mpr (by rintro _ ⟨⟨j, y⟩, rfl⟩; exact hk j y i)
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨m, hm, rfl⟩
    exact hP hm
  · rw [← hspan i]
    refine Submodule.span_le.mpr fun y hy ↦ ?_
    let Q := Submodule.span (B i) (a i '' (P : Set M))
    have hg : a i (g ⟨i, ⟨y, hy⟩⟩) ∈ Q :=
      Submodule.subset_span ⟨_, Submodule.subset_span (Set.mem_range_self _), rfl⟩
    change a i (f i ^ k i ⟨y, hy⟩ • x i ⟨y, hy⟩) ∈ Q at hg
    rw [map_smul, ← hx i ⟨y, hy⟩, ← mul_smul, ← pow_add,
      ← IsScalarTower.algebraMap_smul (A := B i)] at hg
    exact (Q.smul_mem_iff_of_isUnit (hunit i _)).mp hg

end Affine

section Cover

variable {S : Scheme.{u}}

/-- A quasi-compact open contained in an affine open has a finite cover by
principal opens of that affine. -/
theorem exists_finite_basicOpen_cover {U V : S.Opens} (hUV : U ≤ V)
    (hU : IsCompact (U : Set S)) (hV : IsAffineOpen V) :
    ∃ (κ : Type u) (_ : Finite κ) (f : κ → Γ(S, V)), U = ⨆ i, S.basicOpen (f i) := by
  let T := {f : Γ(S, V) // S.basicOpen f ≤ U}
  have covers : (U : Set S) ⊆ ⋃ f : T, (S.basicOpen f.1 : Set S) := by
    intro x hx
    obtain ⟨f, hf, hxf⟩ := hV.exists_basicOpen_le ⟨x, hx⟩ (hUV hx)
    exact Set.mem_iUnion.mpr ⟨⟨f, hf⟩, hxf⟩
  obtain ⟨t, ht⟩ := hU.elim_finite_subcover
    (fun f : T ↦ (S.basicOpen f.1 : Set S)) (fun f ↦ (S.basicOpen f.1).isOpen) covers
  refine ⟨t, t.finite_toSet, fun i ↦ i.1.1, le_antisymm ?_ (iSup_le fun i ↦ i.1.2)⟩
  intro x hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (ht hx)
  obtain ⟨hit, hxi⟩ := Set.mem_iUnion.mp hi
  exact Opens.mem_iSup.mpr ⟨⟨i, hit⟩, hxi⟩

/-- To extend a property from a quasi-compact open to a quasi-compact scheme,
it suffices to extend it across one affine open at a time. -/
theorem compact_open_extension_induction [CompactSpace S] (P : S.Opens → Prop)
    (step : ∀ U V : S.Opens, IsCompact (U : Set S) → IsAffineOpen V → P U → P (U ⊔ V))
    {U : S.Opens} (hU : IsCompact (U : Set S)) (hP : P U) : P ⊤ := by
  classical
  obtain ⟨A, hA, hf, htop⟩ := S.isBasis_affineOpens.exists_finite_of_isCompact
    (U := ⊤) (by exact isCompact_univ)
  have cover_eq : hf.toFinset.sup id = (⊤ : S.Opens) := by
    rw [Finset.sup_id_eq_sSup, hf.coe_toFinset, ← htop]
  have aux (t : Finset S.Opens) (ht : ∀ V ∈ t, IsAffineOpen V) :
      IsCompact ((U ⊔ t.sup id : S.Opens) : Set S) ∧ P (U ⊔ t.sup id) := by
    induction t using Finset.induction_on with
    | empty => simpa using And.intro hU hP
    | insert V t hV ih =>
      obtain ⟨hc, hp⟩ := ih fun W hW ↦ ht W (Finset.mem_insert_of_mem hW)
      have hv : IsAffineOpen V := ht V (Finset.mem_insert_self _ _)
      have eq : U ⊔ (insert V t).sup id = (U ⊔ t.sup id) ⊔ V := by
        rw [Finset.sup_insert]
        simp only [id_eq]
        ac_rfl
      rw [eq]
      exact ⟨hc.union hv.isCompact, step _ _ hc hv hp⟩
  have hp := (aux hf.toFinset (fun V hV ↦ hA (hf.mem_toFinset.mp hV))).2
  simpa only [cover_eq, sup_top_eq] using hp

end Cover

section FiniteType

open SheafOfModules Limits

private theorem isFiniteType_of_restrict_generators {S : Scheme.{u}} (M : S.Modules)
    {ι : Type u} (U : ι → S.Opens) (hU : IsOpenCover U)
    (g : ∀ i, (M.restrict (U i).ι).GeneratingSections)
    (hg : ∀ i, (g i).IsFiniteType) : M.IsFiniteType := by
  let G (i : ι) := by
    let E := (U i).sheafOfModulesEquivOver S.ringCatSheaf
    let preserve : PreservesColimitsOfSize.{u, u} E.inverse :=
      E.symm.toAdjunction.leftAdjoint_preservesColimits
    let e : E.inverse.obj (M.restrict (U i).ι) ≅ M.over (U i) :=
      (E.inverse.mapIso ((Scheme.Modules.overFunctorEquiv (U i)).app M)).symm ≪≫
        (E.unitIso.app _).symm
    exact (@GeneratingSections.map _ _ _ _ _ _ _ _ _ _ _ _ _ (g i) E.inverse preserve
      ((U i).sheafOfModulesEquivOverInverseUnit S.ringCatSheaf).symm).ofEpi e.hom
  let D : LocalGeneratorsData.{u, u, u, u} M :=
    LocalGeneratorsData.mk.{u, u, u, u} ι U ((Opens.coversTop_iff S U).mpr hU) G
  constructor
  refine Exists.intro D ?_
  constructor
  intro i
  exact ⟨(hg i).finite⟩

private theorem tilde_has_finite_generators {R : CommRingCat.{u}} (M : ModuleCat.{u} R)
    (hM : Module.Finite R M) :
    ∃ g : (tilde M).GeneratingSections, g.IsFiniteType := by
  obtain ⟨T, hT, hSpan⟩ := Submodule.fg_def.mp hM.fg_top
  let _ : Finite T := hT.to_subtype
  let pres := presentationTilde (M := M) T hSpan
    (LinearMap.ker (Finsupp.linearCombination R ((↑) : T → M))) (Submodule.span_eq _)
  exact ⟨pres.generators, ⟨‹Finite T›⟩⟩

set_option backward.isDefEq.respectTransparency false in
private theorem finite_specSections_of_generators {R : CommRingCat.{u}} (M : (Spec R).Modules)
    (hM : M.IsQuasicoherent) (g : M.GeneratingSections) (hg : g.IsFiniteType) :
    Module.Finite R ((moduleSpecΓFunctor (R := R)).obj M) := by
  let _ := hM
  let _ : Finite g.I := hg.finite
  let e := asIso M.fromTildeΓ
  let π : (show (Spec R).Modules from SheafOfModules.free g.I) ⟶ M := g.π
  let _ : Epi π := g.epi
  let f := (tildeFinsupp (R := R) g.I).hom ≫ π ≫ e.inv
  let q := (tilde.functor R).preimage f
  have hq : Epi ((tilde.functor R).map q) := by
    rw [Functor.map_preimage]
    dsimp [f]
    infer_instance
  have : Epi q := (tilde.functor R).epi_of_epi_map hq
  exact Module.Finite.of_surjective q.hom ((ModuleCat.epi_iff_surjective q).mp this)

set_option backward.isDefEq.respectTransparency false in
private theorem exists_openCover_finite_generators {S : Scheme.{u}} (M : S.Modules)
    (hM : M.IsFiniteType) :
    ∃ (ι : Type u) (U : ι → S.Opens), IsOpenCover U ∧
      ∀ i, ∃ g : (M.restrict (U i).ι).GeneratingSections, g.IsFiniteType := by
  obtain ⟨D, hD⟩ := hM.exists_localGeneratorsData
  refine ⟨D.I, D.X, (Opens.coversTop_iff S D.X).mp D.coversTop, ?_⟩
  intro i
  let U := D.X i
  let E := U.sheafOfModulesEquivOver S.ringCatSheaf
  let preserve : PreservesColimitsOfSize.{u, u} E.functor :=
    E.toAdjunction.leftAdjoint_preservesColimits
  let g := (@GeneratingSections.map _ _ _ _ _ _ _ _ _ _ _ _ _ (D.generators i) E.functor
    preserve (U.sheafOfModulesEquivOverUnit S.ringCatSheaf).symm).ofEpi
      ((Scheme.Modules.overFunctorEquiv U).app M).hom
  exact ⟨g, ⟨(hD.isFiniteType i).finite⟩⟩

end FiniteType

section Sections

open Scheme.Modules

variable {S : Scheme.{u}} {G F : S.Modules}

private def sectionLinear (i : G ⟶ F) (V : S.Opens) :
    Γ(G, V) →ₗ[Γ(S, V)] Γ(F, V) :=
  (i.val.app (op V)).hom

/-- The image of the map on the sections of an open set. -/
private def sectionRange (i : G ⟶ F) (V : S.Opens) :
    Submodule Γ(S, V) Γ(F, V) :=
  (sectionLinear i V).range

private theorem restrict_mem_sectionRange (i : G ⟶ F) {U V : S.Opens} (h : V ≤ U)
    {s : Γ(F, U)} (hs : s ∈ sectionRange i U) :
    F.presheaf.map (homOfLE h).op s ∈ sectionRange i V := by
  obtain ⟨t, rfl⟩ := LinearMap.mem_range.mp hs
  refine ⟨G.presheaf.map (homOfLE h).op t, ?_⟩
  exact ConcreteCategory.congr_hom (i.mapPresheaf.naturality (homOfLE h).op) t

private def sectionBasicOpenMap (i : G ⟶ F) {V : S.Opens} (f : Γ(S, V)) :
    Γ(G, S.basicOpen f) →ₗ[Γ(S, V)] Γ(F, S.basicOpen f) :=
  (sectionLinear i (S.basicOpen f)).restrictScalars Γ(S, V)

private theorem sectionRange_of_cover (i : G ⟶ F)
    (hinj : ∀ V : S.Opens, Function.Injective (sectionLinear i V))
    {κ : Type*} (U : κ → S.Opens) (V : S.Opens) (h : ∀ a, U a ≤ V) (hc : V ≤ ⨆ a, U a)
    (s : Γ(F, V))
    (hs : ∀ a, F.presheaf.map (homOfLE (h a)).op s ∈ sectionRange i (U a)) :
    s ∈ sectionRange i V := by
  choose t ht using fun a ↦ LinearMap.mem_range.mp (hs a)
  have hcomp : TopCat.Presheaf.IsCompatible G.presheaf U t := by
    intro a b
    apply hinj
    change (G.presheaf.map (homOfLE inf_le_left).op ≫ i.mapPresheaf.app (op (U a ⊓ U b))) (t a) =
      (G.presheaf.map (homOfLE inf_le_right).op ≫ i.mapPresheaf.app (op (U a ⊓ U b))) (t b)
    rw [i.mapPresheaf.naturality, i.mapPresheaf.naturality]
    change F.presheaf.map (homOfLE inf_le_left).op (sectionLinear i _ (t a)) =
      F.presheaf.map (homOfLE inf_le_right).op (sectionLinear i _ (t b))
    rw [ht, ht]
    simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl
  obtain ⟨w, hw, _⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨G.presheaf, G.isSheaf⟩
    U V (fun a ↦ homOfLE (h a)) hc t hcomp
  refine ⟨w, ?_⟩
  have hh : ∀ a, F.presheaf.map (homOfLE (h a)).op (sectionLinear i V w) =
      F.presheaf.map (homOfLE (h a)).op s := by
    intro a
    have he := ConcreteCategory.congr_hom (i.mapPresheaf.naturality (homOfLE (h a)).op) w
    change sectionLinear i (U a) (G.presheaf.map (homOfLE (h a)).op w) =
      F.presheaf.map (homOfLE (h a)).op (sectionLinear i V w) at he
    rw [← he, hw, ht]
  have eq : V = ⨆ a, U a := le_antisymm hc (iSup_le h)
  subst V
  exact TopCat.Sheaf.eq_of_locally_eq ⟨F.presheaf, F.isSheaf⟩ U _ _ hh

/-- The image of a sectionwise injective morphism as an actual subsheaf. -/
private def rangeSubsheaf (i : G ⟶ F)
    (hinj : ∀ V : S.Opens, Function.Injective (sectionLinear i V)) : ModuleSubsheaf F where
  obj V := sectionRange i V.unop
  map f _ hs := restrict_mem_sectionRange i (leOfHom f.unop) hs
  isSheaf V s hs := by
    let T := {W : S.Opens // ∃ (j : W ⟶ V.unop),
      F.presheaf.map j.op s ∈ sectionRange i W}
    let U : T → S.Opens := Subtype.val
    let h (a : T) : U a ≤ V.unop := leOfHom a.property.choose
    have hc : V.unop ≤ ⨆ a, U a := by
      intro x hx
      obtain ⟨W, f, hW, hxW⟩ := hs x hx
      exact Opens.mem_iSup.mpr ⟨⟨W, f, hW⟩, hxW⟩
    exact sectionRange_of_cover i hinj U V.unop h hc s fun a ↦ a.property.choose_spec

/-- Two sectionwise injective inclusions with the same section images represent
the same subobject of the ambient sheaf. -/
private theorem iso_over_of_sectionRange_eq {H : S.Modules} (i : G ⟶ F) (j : H ⟶ F)
    (hi : ∀ V, Function.Injective (sectionLinear i V))
    (hj : ∀ V, Function.Injective (sectionLinear j V))
    (h : ∀ V, sectionRange i V = sectionRange j V) :
    ∃ e : G ≅ H, e.hom ≫ j = i := by
  let ei (V : S.Opens) : Γ(G, V) ≃ₗ[Γ(S, V)] sectionRange i V :=
    LinearEquiv.ofInjective (sectionLinear i V) (hi V)
  let ej (V : S.Opens) : Γ(H, V) ≃ₗ[Γ(S, V)] sectionRange j V :=
    LinearEquiv.ofInjective (sectionLinear j V) (hj V)
  let er (V : S.Opens) : sectionRange i V ≃ₗ[Γ(S, V)] sectionRange j V :=
    LinearEquiv.ofEq _ _ (h V)
  let e (V : S.Opens) : Γ(G, V) ≃ₗ[Γ(S, V)] Γ(H, V) :=
    (ei V).trans ((er V).trans (ej V).symm)
  have eq (V : S.Opens) (s : Γ(G, V)) : sectionLinear j V (e V s) = sectionLinear i V s := by
    have p := congrArg Subtype.val ((ej V).apply_symm_apply (er V (ei V s)))
    exact p.trans (LinearEquiv.coe_ofEq_apply (h V) (ei V s))
  let E : G.val ≅ H.val :=
    PresheafOfModules.isoMk
      (fun V ↦ (e V.unop).toModuleIso) (by
        intro V W f
        ext s
        apply hj W.unop
        have ni := ConcreteCategory.congr_hom (i.mapPresheaf.naturality f) s
        have nj := ConcreteCategory.congr_hom (j.mapPresheaf.naturality f) (e V.unop s)
        change sectionLinear j W.unop (e W.unop (G.presheaf.map f s)) =
          sectionLinear j W.unop (H.presheaf.map f (e V.unop s))
        change sectionLinear i W.unop (G.presheaf.map f s) =
          F.presheaf.map f (sectionLinear i V.unop s) at ni
        change sectionLinear j W.unop (H.presheaf.map f (e V.unop s)) =
          F.presheaf.map f (sectionLinear j V.unop (e V.unop s)) at nj
        rw [eq, ni, nj]
        exact congrArg (fun t : Γ(F, V.unop) ↦ F.presheaf.map f t) (eq V.unop s).symm)
  let η := (Scheme.Modules.fullyFaithfulToPresheafOfModules (X := S)).preimageIso E
  refine ⟨η, Scheme.Modules.hom_ext _ _ fun V ↦ ?_⟩
  ext s
  exact eq V s

set_option backward.isDefEq.respectTransparency false in
/-- A section is in the cut subsheaf if its restriction to the intersection
belongs to the original subsheaf. -/
private def cutSubsheaf (A : ModuleSubsheaf F) (U : S.Opens) : ModuleSubsheaf F where
  obj W := (A.obj (op (W.unop ⊓ U))).comap
    (F.val.restrictₛₗ (homOfLE inf_le_left).op)
  map {W W'} f s hs := by
    change F.val.map (homOfLE (inf_le_left : W'.unop ⊓ U ≤ W'.unop)).op
      (F.val.map f s) ∈ A.obj (op (W'.unop ⊓ U))
    have H := A.toSubmodule.map_mem (homOfLE (inf_le_inf_right U (leOfHom f.unop))).op hs
    simp only [PresheafOfModules.restrictₛₗ_apply, ← F.val.map_comp_apply] at H ⊢
    exact H
  isSheaf W s hs := by
    change F.val.map (homOfLE inf_le_left).op s ∈ A.obj (op (W.unop ⊓ U))
    apply A.isSheaf
    intro x hx
    obtain ⟨Z, f, hf, hxZ⟩ := hs x hx.1
    refine ⟨Z ⊓ U, homOfLE (inf_le_inf_right U (leOfHom f)), ?_, ⟨hxZ, hx.2⟩⟩
    change F.val.map (homOfLE (inf_le_left : Z ⊓ U ≤ Z)).op (F.val.map f.op s) ∈
      A.obj (op (Z ⊓ U)) at hf
    change F.val.map (homOfLE (inf_le_inf_right U (leOfHom f))).op
      (F.val.map (homOfLE (inf_le_left : W.unop ⊓ U ≤ W.unop)).op s) ∈ A.obj (op (Z ⊓ U))
    rw [← F.val.map_comp_apply] at hf ⊢
    exact hf

set_option backward.isDefEq.respectTransparency false in
/-- The subsheaf glued from compatible ambient subsheaves on two opens
agrees on the first open. -/
private lemma gluedSubsheaf_obj_left (A B : ModuleSubsheaf F) (U V : S.Opens)
    (h : ∀ W : S.Opens, W ≤ U ⊓ V → A.obj (op W) = B.obj (op W))
    {W : S.Opens} (hW : W ≤ U) :
    (cutSubsheaf A U ⊓ cutSubsheaf B V).obj (op W) = A.obj (op W) := by
  ext s
  change ((_ ∈ A.obj (op (W ⊓ U))) ∧ (_ ∈ B.obj (op (W ⊓ V)))) ↔ _
  have mem_eq (Z : S.Opens) (hZW : Z ≤ W) (hZ : Z = W) :
      F.val.map (homOfLE hZW).op s ∈ A.obj (op Z) ↔ s ∈ A.obj (op W) := by
    subst Z
    change F.val.map (𝟙 (op W)) s ∈ A.obj (op W) ↔ _
    simp
  have eq := mem_eq (W ⊓ U) inf_le_left (inf_eq_left.mpr hW)
  refine ⟨fun hs ↦ eq.mp hs.1, fun hs ↦ ⟨eq.mpr hs, ?_⟩⟩
  rw [← h (W ⊓ V) (inf_le_inf_right V hW)]
  exact A.toSubmodule.map_mem (homOfLE inf_le_left).op hs

/-- The finite module on an affine chart obtained from generators on its
principal opens. Quasi-coherence of the smaller sheaf is needed only on the
intersections, through the indicated restriction maps. -/
private theorem exists_fg_submodule_matching_principal_cover
    (tensor_restriction : module_tensor_restriction.{u})
    (i : G ⟶ F) (hF : F.IsQuasicoherent) {V : S.Opens} (hV : IsAffineOpen V)
    {κ : Type u} [Finite κ] (f : κ → Γ(S, V))
    (fg : ∀ a, (sectionRange i (S.basicOpen (f a))).FG)
    (localG : ∀ a b, IsLocalizedModule.Away
      (S.presheaf.map (homOfLE (S.basicOpen_le (f b))).op (f a))
      (basicOpenRestriction G (S.presheaf.map (homOfLE (S.basicOpen_le (f b))).op (f a)))) :
    ∃ P : Submodule Γ(S, V) Γ(F, V), P.FG ∧ ∀ a,
      Submodule.span Γ(S, S.basicOpen (f a))
        (basicOpenRestriction F (f a) '' (P : Set Γ(F, V))) =
          sectionRange i (S.basicOpen (f a)) := by
  refine exists_fg_with_localized_spans (fun a ↦ Γ(S, S.basicOpen (f a)))
    (fun a ↦ Γ(F, S.basicOpen (f a))) f (fun a ↦ basicOpenRestriction F (f a))
    (fun a ↦ hV.isLocalization_basicOpen (f a))
    (fun a ↦ localized_basicOpen tensor_restriction F hF hV (f a))
    (fun a ↦ sectionRange i (S.basicOpen (f a))) fg ?_
  intro a b m hm
  let A := S.basicOpen (f a)
  let B := S.basicOpen (f b)
  let r : Γ(S, B) := S.presheaf.map (homOfLE (S.basicOpen_le (f b))).op (f a)
  have e : S.basicOpen r = B ⊓ A := S.basicOpen_res (f a) _
  have hA : S.basicOpen r ≤ A := e.le.trans inf_le_right
  let _ : IsLocalizedModule.Away r (basicOpenRestriction G r) := localG a b
  let _ := localized_basicOpen tensor_restriction F hF (hV.basicOpen (f b)) r
  have comm : (basicOpenRestriction F r).comp (sectionLinear i B) =
      (sectionBasicOpenMap i r).comp (basicOpenRestriction G r) := by
    ext t
    exact (ConcreteCategory.congr_hom (i.mapPresheaf.naturality (homOfLE (S.basicOpen_le r)).op) t).symm
  have hres :
      basicOpenRestriction F r (basicOpenRestriction F (f b) m) =
        F.presheaf.map (homOfLE hA).op (basicOpenRestriction F (f a) m) := by
    change F.presheaf.map (homOfLE (S.basicOpen_le r)).op
        (F.presheaf.map (homOfLE (S.basicOpen_le (f b))).op m) =
      F.presheaf.map (homOfLE hA).op (F.presheaf.map (homOfLE (S.basicOpen_le (f a))).op m)
    simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl
  have hmem : basicOpenRestriction F r (basicOpenRestriction F (f b) m) ∈
      (sectionBasicOpenMap i r).range := by
    rw [hres]
    exact restrict_mem_sectionRange i hA hm
  obtain ⟨n, hn⟩ := smul_mem_range_of_localized_mem_range r
    (basicOpenRestriction F r) (basicOpenRestriction G r) (sectionLinear i B)
    (sectionBasicOpenMap i r) comm _ hmem
  refine ⟨n, ?_⟩
  rw [LinearMap.map_smul]
  change S.presheaf.map (homOfLE (S.basicOpen_le (f b))).op (f a ^ n) •
    basicOpenRestriction F (f b) m ∈ sectionRange i B
  rw [map_pow]
  exact hn

set_option backward.isDefEq.respectTransparency false in
/-- Pullback of a subsheaf along a module morphism. -/
private def comapSubsheaf (a : G ⟶ F) (B : ModuleSubsheaf F) : ModuleSubsheaf G where
  obj V := (B.obj V).comap (sectionLinear a V.unop)
  map {V W} f s hs := by
    change sectionLinear a V.unop s ∈ B.obj V at hs
    change sectionLinear a W.unop (G.presheaf.map f s) ∈ B.obj W
    have e := ConcreteCategory.congr_hom (a.mapPresheaf.naturality f) s
    change sectionLinear a W.unop (G.presheaf.map f s) =
      F.presheaf.map f (sectionLinear a V.unop s) at e
    rw [e]
    exact B.toSubmodule.map_mem f hs
  isSheaf V s hs := by
    change sectionLinear a V.unop s ∈ B.obj V
    apply B.isSheaf
    intro x hx
    obtain ⟨W, f, hf, hxW⟩ := hs x hx
    refine ⟨W, f, ?_, hxW⟩
    change sectionLinear a W (G.presheaf.map f.op s) ∈ B.obj (op W) at hf
    change F.presheaf.map f.op (sectionLinear a V.unop s) ∈ B.obj (op W)
    have e := ConcreteCategory.congr_hom (a.mapPresheaf.naturality f.op) s
    exact e ▸ hf

private theorem sectionRange_subsheaf (A : ModuleSubsheaf F) (V : S.Opens) :
    sectionRange (G := A.toSheafOfModules) A.ι V = A.obj (op V) := by
  ext s
  exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.property, fun hs ↦ ⟨⟨s, hs⟩, rfl⟩⟩

private theorem sectionInjective_subsheaf (A : ModuleSubsheaf F) (V : S.Opens) :
    Function.Injective (sectionLinear (G := A.toSheafOfModules) A.ι V) :=
  Subtype.val_injective

set_option backward.isDefEq.respectTransparency false in
/-- A subsheaf over an open gives an ambient subsheaf by testing membership
after restriction to that open. -/
private def ambientSubsheaf {X : Scheme.{u}} (f : X ⟶ S) [IsOpenImmersion f] (A : ModuleSubsheaf (F.restrict f)) :
    ModuleSubsheaf F :=
  comapSubsheaf ((restrictAdjunction f).unit.app F) <|
    rangeSubsheaf ((pushforward f).map A.ι) (fun V ↦ sectionInjective_subsheaf A (f ⁻¹ᵁ V))

set_option backward.isDefEq.respectTransparency false in
private theorem ambientSubsheaf_agrees {X : Scheme.{u}} (f : X ⟶ S) [IsOpenImmersion f] (A : ModuleSubsheaf (F.restrict f)) :
    ∃ e : (restrictFunctor f).obj (ambientSubsheaf f A).toSheafOfModules ≅ A.toSheafOfModules,
      e.hom ≫ A.ι = (restrictFunctor f).map (ambientSubsheaf f A).ι := by
  let B := ambientSubsheaf f A
  let k : (restrictFunctor f).obj B.toSheafOfModules ⟶ F.restrict f := (restrictFunctor f).map B.ι
  refine iso_over_of_sectionRange_eq k A.ι
    (fun V ↦ sectionInjective_subsheaf B (f ''ᵁ V))
    (sectionInjective_subsheaf A) (fun V ↦ ?_)
  ext s
  have eq : f ⁻¹ᵁ (f ''ᵁ V) = V := f.preimage_image_eq V
  change (s ∈ sectionRange k V) ↔ s ∈ sectionRange A.ι V
  have eq' : (s ∈ sectionRange k V) ↔
      F.presheaf.map (homOfLE (f.image_preimage_le (f ''ᵁ V))).op s ∈
        sectionRange A.ι (f ⁻¹ᵁ (f ''ᵁ V)) := by
    change (_ ∈ sectionRange B.ι (f ''ᵁ V)) ↔ _
    rw [sectionRange_subsheaf]
    rfl
  refine eq'.trans ?_
  have transport (W : X.Opens) (j : W ⟶ V) (hW : W = V) :
      (F.restrict f).presheaf.map j.op s ∈ sectionRange A.ι W ↔
        s ∈ sectionRange A.ι V := by
    subst W
    have : j = 𝟙 V := Subsingleton.elim _ _
    simp [this]
  exact transport _ (homOfLE eq.le) eq

set_option backward.isDefEq.respectTransparency false in
private theorem tilde_map_sectionwise_injective {R : CommRingCat.{u}}
    {M N : ModuleCat.{u} R} (f : M ⟶ N) (hf : Function.Injective f) :
    ∀ V, Function.Injective (sectionLinear (tilde.map f) V) := by
  intro V
  change Function.Injective ((modulesSpecToSheaf.map (tilde.map f)).hom.app (op V))
  rw [tilde.map, SpecModulesToSheafFullyFaithful.map_preimage]
  intro s t h
  have hn := (ConcreteCategory.bijective_of_isIso ((tilde.modulesSpecToSheafIso N).inv.app (op V))).1
  have hm := (ConcreteCategory.bijective_of_isIso ((tilde.modulesSpecToSheafIso M).hom.app (op V))).1
  apply hm
  apply Subtype.ext
  funext x
  have e := congrFun (congrArg Subtype.val (hn (by exact h))) x
  apply LocalizedModule.map_injective x.1.asIdeal.primeCompl f.hom hf
  exact e

set_option backward.isDefEq.respectTransparency false in
/-- A finitely generated submodule of the global sections on a spectrum
gives a quasi-coherent subsheaf of the ambient sheaf. -/
private theorem exists_subsheaf_on_spectrum {R : CommRingCat.{u}}
    (M : (Spec R).Modules) (hM : M.IsQuasicoherent)
    (P : Submodule R ((moduleSpecΓFunctor (R := R)).obj M)) (hP : P.FG) :
    ∃ A : ModuleSubsheaf M, A.toSheafOfModules.IsQuasicoherent ∧
      (∃ g : A.toSheafOfModules.GeneratingSections, g.IsFiniteType) ∧
      ∀ s : Γ(M, ⊤), s ∈ A.obj (op ⊤) ↔ s ∈ P := by
  let _ := hM
  let N := (moduleSpecΓFunctor (R := R)).obj M
  let f : ModuleCat.of R P ⟶ N := ModuleCat.ofHom (R := R) (X := P) (Y := N) P.subtype
  let i : tilde (ModuleCat.of R P) ⟶ M := tilde.map f ≫ M.fromTildeΓ
  have hi : ∀ V, Function.Injective (sectionLinear i V) := fun V ↦
    (ConcreteCategory.bijective_of_isIso (M.fromTildeΓ.app V)).1.comp
      (tilde_map_sectionwise_injective f (fun _ _ h ↦ Subtype.ext h) V)
  let A := rangeSubsheaf i hi
  have erange (V) : sectionRange A.ι V = sectionRange i V := by
    rw [sectionRange_subsheaf]
    rfl
  obtain ⟨e, -⟩ := iso_over_of_sectionRange_eq i A.ι hi (sectionInjective_subsheaf A)
    (fun V ↦ (erange V).symm)
  let _ : Module.Finite R P := Module.Finite.of_fg hP
  obtain ⟨g, hg⟩ := tilde_has_finite_generators (ModuleCat.of R P) inferInstance
  have hqc : A.toSheafOfModules.IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).prop_of_iso e inferInstance
  refine ⟨A, hqc, ⟨g.ofEpi e.hom, ⟨hg.finite⟩⟩, fun s ↦ ?_⟩
  let a := tilde.toOpen (ModuleCat.of R P) ⊤
  have h (p : P) : sectionLinear i ⊤ (a p) = p.val := by
    have e₁ := ConcreteCategory.congr_hom (tilde.toOpen_map_app f ⊤) p
    have e₂ := ConcreteCategory.congr_hom (M.toOpen_fromTildeΓ_app ⊤) p.val
    change sectionLinear (tilde.map f) ⊤ (a p) = (tilde.toOpen N ⊤) p.val at e₁
    change sectionLinear M.fromTildeΓ ⊤ ((tilde.toOpen N ⊤) p.val) =
      ((modulesSpecToSheaf.obj M).obj.map (homOfLE (le_refl (⊤ : (Spec R).Opens))).op) p.val at e₂
    change sectionLinear M.fromTildeΓ ⊤ (sectionLinear (tilde.map f) ⊤ (a p)) = p.val
    rw [e₁, e₂]
    simp
  change s ∈ sectionRange i ⊤ ↔ s ∈ P
  refine ⟨?_, fun hs ↦ ⟨a ⟨s, hs⟩, h ⟨s, hs⟩⟩⟩
  rintro ⟨t, rfl⟩
  obtain ⟨p, rfl⟩ := (ConcreteCategory.bijective_of_isIso a).2 t
  rw [h]
  exact p.property

/-- Equality of subsheaves on an open can be established on the members of
any cover of that open. -/
private theorem subsheaf_eq_on_of_cover (A B : ModuleSubsheaf F)
    {κ : Type*} (U : κ → S.Opens) {V : S.Opens} (hc : V ≤ ⨆ a, U a)
    (h : ∀ (a : κ) (W : S.Opens), W ≤ U a → A.obj (op W) = B.obj (op W))
    (W : S.Opens) (hW : W ≤ V) : A.obj (op W) = B.obj (op W) := by
  have h' (P Q : ModuleSubsheaf F)
      (eq : ∀ (a : κ) (W : S.Opens), W ≤ U a → P.obj (op W) = Q.obj (op W)) :
      P.obj (op W) ≤ Q.obj (op W) := by
    intro s hs
    apply Q.isSheaf
    intro x hx
    obtain ⟨a, ha⟩ := Opens.mem_iSup.mp (hc (hW hx))
    refine ⟨W ⊓ U a, homOfLE inf_le_left, ?_, ⟨hx, ha⟩⟩
    change F.val.map (homOfLE inf_le_left).op s ∈ Q.obj (op (W ⊓ U a))
    rw [← eq a _ inf_le_right]
    exact P.toSubmodule.map_mem (homOfLE inf_le_left).op hs
  exact le_antisymm (h' A B h) (h' B A fun a W hW ↦ (h a W hW).symm)

set_option backward.isDefEq.respectTransparency false in
/-- Sectionwise agreement of ambient submodules on an open yields an
isomorphism after restriction, commuting with the original inclusion. -/
private theorem iso_restrict_of_subsheaf_eq_on (A B : ModuleSubsheaf F) (U : S.Opens)
    (h : ∀ W ≤ U, A.obj (op W) = B.obj (op W)) :
    ∃ e : (restrictFunctor U.ι).obj A.toSheafOfModules ≅
        (restrictFunctor U.ι).obj B.toSheafOfModules,
      e.hom ≫ (restrictFunctor U.ι).map B.ι = (restrictFunctor U.ι).map A.ι := by
  refine iso_over_of_sectionRange_eq ((restrictFunctor U.ι).map A.ι)
    ((restrictFunctor U.ι).map B.ι) (fun V ↦ sectionInjective_subsheaf A (U.ι ''ᵁ V))
    (fun V ↦ sectionInjective_subsheaf B (U.ι ''ᵁ V)) (fun V ↦ ?_)
  ext s
  change s ∈ sectionRange A.ι (U.ι ''ᵁ V) ↔ s ∈ sectionRange B.ι (U.ι ''ᵁ V)
  rw [sectionRange_subsheaf, sectionRange_subsheaf, h _ (U.ι_image_le V)]

set_option backward.isDefEq.respectTransparency false in
/-- Global sections on the spectrum of an affine open identify linearly with
sections on the original open. -/
private def affine_sections_linearEquiv (M : S.Modules) {V : S.Opens} (hV : IsAffineOpen V) :
    Γ(M, V) ≃ₗ[Γ(S, V)] ((moduleSpecΓFunctor (R := Γ(S, V))).obj (M.restrict hV.fromSpec)) := by
  let f := hV.fromSpec
  have im : f ''ᵁ ⊤ = V := f.image_top_eq_opensRange.trans hV.opensRange_fromSpec
  let t : f ''ᵁ (⊤ : (Spec Γ(S, V)).Opens) ⟶ V := eqToHom im
  let a := M.presheaf.mapIso (eqToIso im).op ≪≫ (M.restrictAppIso f ⊤).symm
  have ha : (S.presheaf.map t.op) ≫ (f.appIso ⊤).hom = (Scheme.ΓSpecIso Γ(S, V)).inv := by
    rw [Scheme.Hom.appIso_hom, Scheme.Hom.naturality_assoc,
      hV.fromSpec_app_self]
    simp only [Category.assoc, ← Functor.map_comp]
    congr 1
  refine { __ := a.addCommGroupIsoToAddEquiv, map_smul' := ?_ }
  intro r m
  change (M.restrictAppIso f ⊤).inv (M.presheaf.map t.op (r • m)) =
      r • (M.restrictAppIso f ⊤).inv (M.presheaf.map t.op m)
  rw [M.map_smul]
  refine (Scheme.Modules.smul_restrictAppIso_inv_apply f M ⊤
    (S.presheaf.map t.op r) (M.presheaf.map t.op m)).trans ?_
  have h := ConcreteCategory.congr_hom ha r
  change (f.appIso ⊤).hom (S.presheaf.map t.op r) = (Scheme.ΓSpecIso Γ(S, V)).inv r at h
  rw [h, Scheme.Modules.smul_Spec_def, show Opens.leTop (⊤ : (Spec Γ(S, V)).Opens) =
    𝟙 _ from Subsingleton.elim _ _]
  simp

set_option backward.isDefEq.respectTransparency false in
/-- Realize a finitely generated submodule on an affine open inside the
specified ambient sheaf. -/
private theorem exists_subsheaf_on_affine (F : S.Modules) (hF : F.IsQuasicoherent)
    {V : S.Opens} (hV : IsAffineOpen V) (P : Submodule Γ(S, V) Γ(F, V)) (hP : P.FG) :
    ∃ B : ModuleSubsheaf F, B.obj (op V) = P ∧
      ((restrictFunctor hV.fromSpec).obj B.toSheafOfModules).IsQuasicoherent ∧
      ∃ g : ((restrictFunctor hV.fromSpec).obj B.toSheafOfModules).GeneratingSections, g.IsFiniteType := by
  let f := hV.fromSpec
  let e := affine_sections_linearEquiv F hV
  let _ := hF
  obtain ⟨A, hA, ⟨g, hg⟩, htop⟩ := exists_subsheaf_on_spectrum
    (F.restrict f) inferInstance (P.map e.toLinearMap) (hP.map e.toLinearMap)
  let B := ambientSubsheaf f A
  obtain ⟨k, -⟩ := ambientSubsheaf_agrees f A
  let G : (Spec Γ(S, V)).Modules := (restrictFunctor f).obj B.toSheafOfModules
  have hqc : G.IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent (Spec Γ(S, V)).ringCatSheaf).prop_of_iso k.symm hA
  refine ⟨B, ?_, hqc, ⟨g.ofEpi k.inv, ⟨hg.finite⟩⟩⟩
  ext s
  change F.presheaf.map (homOfLE (f.image_preimage_le V)).op s ∈
      sectionRange A.ι (f ⁻¹ᵁ V) ↔ s ∈ P
  rw [sectionRange_subsheaf]
  have transport (W : (Spec Γ(S, V)).Opens) (hW : W = ⊤)
      (x : Γ(F.restrict f, W)) :
      x ∈ A.obj (op W) ↔ (F.restrict f).presheaf.map (eqToHom hW.symm).op x ∈ A.obj (op ⊤) := by
    subst W
    simp
  rw [transport _ hV.fromSpec_preimage_self]
  have he : (F.restrict f).presheaf.map (eqToHom hV.fromSpec_preimage_self.symm).op
      (F.presheaf.map (homOfLE (f.image_preimage_le V)).op s) = e s := by
    change F.presheaf.map (f.opensFunctor.map (eqToHom hV.fromSpec_preimage_self.symm)).op
      (F.presheaf.map (homOfLE (f.image_preimage_le V)).op s) = e s
    have im : f ''ᵁ (⊤ : (Spec Γ(S, V)).Opens) = V :=
      f.image_top_eq_opensRange.trans hV.opensRange_fromSpec
    change _ = F.presheaf.map (eqToHom im).op s
    have hm :
        ((homOfLE (f.image_preimage_le V)).op ≫
          (f.opensFunctor.map (eqToHom hV.fromSpec_preimage_self.symm)).op) =
        (eqToHom im).op := Subsingleton.elim _ _
    exact (ConcreteCategory.congr_hom (F.presheaf.map_comp _ _).symm s).trans
      (congrArg (fun i ↦ F.presheaf.map i s) hm)
  rw [he, htop, Submodule.mem_map]
  exact ⟨fun ⟨t, ht, eq⟩ ↦ e.injective eq ▸ ht, fun hs ↦ ⟨s, hs, rfl⟩⟩

set_option backward.isDefEq.respectTransparency false in
private theorem finite_sections_on_affine
    (tensor_restriction : module_tensor_restriction.{u}) (M : S.Modules)
    (hM : M.IsQuasicoherent) (hfin : M.IsFiniteType)
    {V : S.Opens} (hV : IsAffineOpen V) : Module.Finite Γ(S, V) Γ(M, V) := by
  obtain ⟨κ, U, hc, hgen⟩ := exists_openCover_finite_generators M hfin
  let T : Set Γ(S, V) := { f | ∃ a, S.basicOpen f ≤ U a }
  have hT : Ideal.span T = ⊤ := hV.self_le_iSup_basicOpen_iff.mp (by
    intro x hx
    obtain ⟨a, ha⟩ := hc.exists_mem x
    obtain ⟨r, hr, hxr⟩ := hV.exists_basicOpen_le ⟨x, ha⟩ hx
    exact Opens.mem_iSup.mpr ⟨⟨r, a, hr⟩, hxr⟩)
  let _ (f : T) := hV.isLocalization_basicOpen f.val
  let _ (f : T) := localized_basicOpen tensor_restriction M hM hV f.val
  refine Module.Finite.of_localizationSpan' (Rₚ := fun f : T ↦ Γ(S, S.basicOpen f.val)) T hT (fun f ↦ basicOpenRestriction M f.val) ?_
  intro f
  let W := S.basicOpen f.val
  let hw : IsAffineOpen W := hV.basicOpen f.val
  obtain ⟨a, ha⟩ := f.property
  obtain ⟨g, hg⟩ := hgen a
  let t : Spec Γ(S, W) ⟶ (U a).toScheme := hw.isoSpec.inv ≫ S.homOfLE ha
  have eq : t ≫ (U a).ι = hw.fromSpec := by
    rw [show t = hw.isoSpec.inv ≫ S.homOfLE ha from rfl, Category.assoc, Scheme.homOfLE_ι]
    rfl
  let _ := hM
  let preserve : Limits.PreservesColimitsOfSize.{u, u} (restrictFunctor t) :=
    (restrictAdjunction t).leftAdjoint_preservesColimits
  let e := ((restrictFunctorComp t (U a).ι).symm ≪≫ restrictFunctorCongr eq).app M
  let g' := (@SheafOfModules.GeneratingSections.map _ _ _ _ _ _ _ _ _ _ _ _ _ g
    (restrictFunctor t) preserve (restrictUnitIso t).symm).ofEpi e.hom
  have finite := finite_specSections_of_generators (M.restrict hw.fromSpec)
    inferInstance g' ⟨hg.finite⟩
  let _ := finite
  exact Module.Finite.equiv (affine_sections_linearEquiv M hw).symm

set_option backward.isDefEq.respectTransparency false in
private theorem finite_sections_on_affine_below
    (tensor_restriction : module_tensor_restriction.{u}) (M : S.Modules) (U : S.Opens)
    (hM : (M.restrict U.ι).IsQuasicoherent) (hfin : (M.restrict U.ι).IsFiniteType)
    {V : S.Opens} (hVU : V ≤ U) (hV : IsAffineOpen V) : Module.Finite Γ(S, V) Γ(M, V) := by
  have aux (W : U.toScheme.Opens) (hW : IsAffineOpen (U.ι ''ᵁ W)) :
      Module.Finite Γ(S, U.ι ''ᵁ W) Γ(M, U.ι ''ᵁ W) := by
    have finite := finite_sections_on_affine tensor_restriction (M.restrict U.ι) hM hfin
      (U.ι.isAffineOpen_iff_of_isOpenImmersion.mp hW)
    let _ : Module Γ(S, U.ι ''ᵁ W) Γ(M.restrict U.ι, W) :=
      inferInstanceAs (Module Γ(U.toScheme, W) Γ(M.restrict U.ι, W))
    let e : Γ(M.restrict U.ι, W) ≃ₗ[Γ(S, U.ι ''ᵁ W)] Γ(M, U.ι ''ᵁ W) :=
      { __ := (M.restrictAppIso U.ι W).addCommGroupIsoToAddEquiv
        map_smul' := restrict_ι_smul M U W }
    let _ : Module.Finite Γ(S, U.ι ''ᵁ W) Γ(M.restrict U.ι, W) := finite
    exact Module.Finite.equiv e
  have e : U.ι ''ᵁ (U.ι ⁻¹ᵁ V) = V := by
    rw [U.ι.image_preimage_eq_opensRange_inf, U.opensRange_ι, inf_eq_right.mpr hVU]
  let P (W : S.Opens) : Prop := IsAffineOpen W → Module.Finite Γ(S, W) Γ(M, W)
  have h : P (U.ι ''ᵁ (U.ι ⁻¹ᵁ V)) := aux _
  exact (e ▸ h : P V) hV

private theorem sectionRange_basicOpen (i : G ⟶ F)
    {V : S.Opens} (hV : IsAffineOpen V) (r : Γ(S, V))
    (h : IsLocalizedModule.Away r (basicOpenRestriction G r)) :
    Submodule.span Γ(S, S.basicOpen r)
      (basicOpenRestriction F r '' (sectionRange i V : Set Γ(F, V))) =
      sectionRange i (S.basicOpen r) := by
  let _ := hV.isLocalization_basicOpen r
  let _ := h
  refine span_image_range_eq_of_localized r (basicOpenRestriction F r)
    (basicOpenRestriction G r) (sectionLinear i V) (sectionLinear i (S.basicOpen r)) ?_
  ext t
  exact (ConcreteCategory.congr_hom (i.mapPresheaf.naturality (homOfLE (S.basicOpen_le r)).op) t).symm

set_option backward.isDefEq.respectTransparency false in
/-- If two subsheaves agree on the sections of an affine open and their
sections localize there, they agree everywhere on that open. -/
private theorem subsheaf_eq_on_affine_of_sections
    (A B : ModuleSubsheaf F) {V : S.Opens} (hV : IsAffineOpen V)
    (ha : let M : S.Modules := A.toSheafOfModules
      ∀ r : Γ(S, V), IsLocalizedModule.Away r (basicOpenRestriction M r))
    (hb : let M : S.Modules := B.toSheafOfModules
      ∀ r : Γ(S, V), IsLocalizedModule.Away r (basicOpenRestriction M r))
    (eq : A.obj (op V) = B.obj (op V)) (W : S.Opens) (hW : W ≤ V) :
    A.obj (op W) = B.obj (op W) := by
  have onBasic (r : Γ(S, V)) : A.obj (op (S.basicOpen r)) = B.obj (op (S.basicOpen r)) := by
    have eA := sectionRange_basicOpen (G := A.toSheafOfModules) A.ι hV r (ha r)
    have eB := sectionRange_basicOpen (G := B.toSheafOfModules) B.ι hV r (hb r)
    rw [sectionRange_subsheaf, sectionRange_subsheaf] at eA eB
    rw [← eA, ← eB, eq]
  have sub (P Q : ModuleSubsheaf F)
      (e : ∀ r : Γ(S, V), P.obj (op (S.basicOpen r)) = Q.obj (op (S.basicOpen r))) :
      P.obj (op W) ≤ Q.obj (op W) := by
    intro s hs
    apply Q.isSheaf
    intro x hx
    obtain ⟨r, hr, hxr⟩ := hV.exists_basicOpen_le ⟨x, hx⟩ (hW hx)
    refine ⟨S.basicOpen r, homOfLE hr, ?_, hxr⟩
    change F.val.map (homOfLE hr).op s ∈ Q.obj (op (S.basicOpen r))
    rw [← e r]
    exact P.toSubmodule.map_mem (homOfLE hr).op hs
  exact le_antisymm (sub A B onBasic) (sub B A fun r ↦ (onBasic r).symm)

private abbrev HasFiniteGenerators {X : Scheme.{u}} (M : X.Modules) : Prop :=
  ∃ g : M.GeneratingSections, g.IsFiniteType

set_option backward.isDefEq.respectTransparency false in
private theorem finite_generators_restrict {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] {M : Y.Modules} {N : X.Modules} (e : M.restrict f ≅ N)
    (hM : HasFiniteGenerators M) : HasFiniteGenerators N := by
  obtain ⟨g, hg⟩ := hM
  let preserve : Limits.PreservesColimitsOfSize.{u, u} (restrictFunctor f) :=
    (restrictAdjunction f).leftAdjoint_preservesColimits
  let g' := (@SheafOfModules.GeneratingSections.map _ _ _ _ _ _ _ _ _ _ _ _ _ g
    (restrictFunctor f) preserve (restrictUnitIso f).symm).ofEpi e.hom
  exact ⟨g', ⟨hg.finite⟩⟩

set_option backward.isDefEq.respectTransparency false in
private theorem finiteType_of_finite_generators {M : S.Modules} (hM : HasFiniteGenerators M) :
    M.IsFiniteType := by
  obtain ⟨g, hg⟩ := hM
  constructor
  let D : SheafOfModules.LocalGeneratorsData.{u, u, u, u} M := g.localGeneratorsData
  refine Exists.intro D ?_
  constructor
  intro j
  exact ⟨hg.finite⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
private theorem exists_subsheaf_agrees_on_intersection [QuasiSeparatedSpace S]
    (tensor_restriction : module_tensor_restriction.{u})
    (F : S.Modules) (hF : F.IsQuasicoherent) (U V : S.Opens)
    (hU : IsCompact (U : Set S)) (hV : IsAffineOpen V) (A : ModuleSubsheaf F)
    (ha : ((restrictFunctor U.ι).obj A.toSheafOfModules).IsQuasicoherent)
    (hafin : ((restrictFunctor U.ι).obj A.toSheafOfModules).IsFiniteType) :
    ∃ B : ModuleSubsheaf F,
      ((restrictFunctor V.ι).obj B.toSheafOfModules).IsQuasicoherent ∧
      HasFiniteGenerators ((restrictFunctor V.ι).obj B.toSheafOfModules) ∧
      ∀ W ≤ U ⊓ V, A.obj (op W) = B.obj (op W) := by
  have hUV : IsCompact ((U ⊓ V : S.Opens) : Set S) :=
    hU.inter_of_isOpen hV.isCompact U.isOpen V.isOpen
  obtain ⟨κ, finite, f, cover⟩ := exists_finite_basicOpen_cover inf_le_right hUV hV
  let _ : Finite κ := finite
  let aM : S.Modules := A.toSheafOfModules
  let i : aM ⟶ F := A.ι
  have leU (a : κ) : S.basicOpen (f a) ≤ U :=
    (le_iSup (fun b ↦ S.basicOpen (f b)) a).trans (cover.ge.trans inf_le_left)
  have fg (a : κ) : (sectionRange i (S.basicOpen (f a))).FG := by
    let _ := finite_sections_on_affine_below tensor_restriction aM U ha hafin (leU a)
      (hV.basicOpen (f a))
    exact Module.Finite.iff_fg.mp (Module.Finite.range (sectionLinear i (S.basicOpen (f a))))
  have localG (a b : κ) :=
    localized_basicOpen_of_restrict tensor_restriction aM U ha (leU b) (hV.basicOpen (f b))
      (S.presheaf.map (homOfLE (S.basicOpen_le (f b))).op (f a))
  obtain ⟨P, hP, hspan⟩ := exists_fg_submodule_matching_principal_cover
    tensor_restriction i hF hV f fg localG
  obtain ⟨B, hB, hqc, hg⟩ := exists_subsheaf_on_affine F hF hV P hP
  let bM : S.Modules := B.toSheafOfModules
  let E := ((restrictFunctorComp hV.isoSpec.hom hV.fromSpec).symm ≪≫
    restrictFunctorCongr hV.isoSpec_hom_fromSpec).app bM
  let _ := hqc
  have hqc' : ((bM.restrict hV.fromSpec).restrict hV.isoSpec.hom).IsQuasicoherent :=
    isQuasicoherent_restrictFunctor hV.isoSpec.hom (bM.restrict hV.fromSpec)
  have hb : (bM.restrict V.ι).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent V.toScheme.ringCatSheaf).prop_of_iso E hqc'
  have hbgen : HasFiniteGenerators (bM.restrict V.ι) :=
    finite_generators_restrict hV.isoSpec.hom E hg
  refine ⟨B, hb, hbgen, ?_⟩
  refine subsheaf_eq_on_of_cover A B (fun a ↦ S.basicOpen (f a)) cover.le ?_
  intro a
  let W := S.basicOpen (f a)
  have hW := hV.basicOpen (f a)
  have eq : A.obj (op W) = B.obj (op W) := by
    have eB := sectionRange_basicOpen (G := bM) B.ι hV (f a)
      (localized_basicOpen_of_restrict tensor_restriction bM V hb le_rfl hV (f a))
    rw [sectionRange_subsheaf, sectionRange_subsheaf, hB, hspan a] at eB
    exact (sectionRange_subsheaf A W).symm.trans eB
  exact subsheaf_eq_on_affine_of_sections A B hW
    (localized_basicOpen_of_restrict tensor_restriction aM U ha (leU a) hW)
    (localized_basicOpen_of_restrict tensor_restriction bM V hb (S.basicOpen_le (f a)) hW) eq

set_option backward.isDefEq.respectTransparency false in
private theorem qc_of_openCover (affine_test : module_affine_test.{u})
    (M : S.Modules) {κ : Type u} (U : κ → S.Opens) (cov : IsOpenCover U)
    (hqc : ∀ a, (M.restrict (U a).ι).IsQuasicoherent) : M.IsQuasicoherent := by
  let T := { W : S.affineOpens // ∃ a, (W : S.Opens) ≤ U a }
  let V (a : T) : S.Opens := a.1
  have cov' : IsOpenCover V := by
    rw [IsOpenCover, eq_top_iff]
    intro x _
    obtain ⟨j, hj⟩ := cov.exists_mem x
    obtain ⟨W, hW, hx, hle⟩ := (Opens.isBasis_iff_nbhd.mp S.isBasis_affineOpens) hj
    exact Opens.mem_iSup.mpr ⟨⟨⟨W, hW⟩, j, hle⟩, hx⟩
  refine ((affine_test S M).1).mpr ⟨T, V, cov', (fun a ↦ a.1.2), ?_⟩
  intro a
  obtain ⟨j, hj⟩ := a.2
  let W := V a
  let hW : IsAffineOpen W := a.1.2
  let f : Spec Γ(S, W) ⟶ (U j).toScheme := hW.isoSpec.inv ≫ S.homOfLE hj
  have e₀ : f ≫ (U j).ι = hW.fromSpec := by
    rw [show f = hW.isoSpec.inv ≫ S.homOfLE hj from rfl, Category.assoc,
      Scheme.homOfLE_ι, hW.isoSpec_inv_ι]
  let e := ((restrictFunctorComp f (U j).ι).symm ≪≫ restrictFunctorCongr e₀).app M
  let _ := hqc j
  have h := isQuasicoherent_restrictFunctor f (M.restrict (U j).ι)
  have h' : (M.restrict hW.fromSpec).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent (Spec Γ(S, W)).ringCatSheaf).prop_of_iso e h
  exact ⟨_, ⟨asIso (by
    let _ := h'
    exact (M.restrict hW.fromSpec).fromTildeΓ)⟩⟩

set_option backward.isDefEq.respectTransparency false in
private theorem finiteType_of_openCover (M : S.Modules) {κ : Type u} (U : κ → S.Opens)
    (cov : IsOpenCover U) (hf : ∀ a, (M.restrict (U a).ι).IsFiniteType) :
    M.IsFiniteType := by
  classical
  choose τ W covW gen using fun a ↦ exists_openCover_finite_generators (M.restrict (U a).ι) (hf a)
  let V (a : Σ j, τ j) : S.Opens := (U a.1).ι ''ᵁ W a.1 a.2
  have cov' : IsOpenCover V := by
    rw [IsOpenCover, iSup_sigma]
    have H (j) : (⨆ k, V ⟨j, k⟩) = U j := by
      change (⨆ k, (U j).ι ''ᵁ W j k) = _
      rw [← Scheme.Hom.image_iSup, covW j, (U j).ι_image_top]
    change (⨆ j, ⨆ k, V ⟨j, k⟩) = ⊤
    exact (iSup_congr H).trans cov
  have gens (a : Σ j, τ j) : HasFiniteGenerators (M.restrict (V a).ι) := by
    let v := W a.1 a.2
    let t := ((U a.1).ι.isoImage v).inv
    let E := Functor.isoWhiskerRight (restrictFunctorComp v.ι (U a.1).ι).symm
      (restrictFunctor t)
    have h : t ≫ v.ι ≫ (U a.1).ι = (V a).ι := (U a.1).ι.isoImage_inv_ι v
    let iso := (E ≪≫ (restrictFunctorComp t (v.ι ≫ (U a.1).ι)).symm ≪≫
      restrictFunctorCongr h).app M
    exact finite_generators_restrict t iso (gen _ _)
  choose g hg using gens
  exact isFiniteType_of_restrict_generators M V cov' g hg

set_option backward.isDefEq.respectTransparency false in
private theorem finiteType_restrict_iso {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] {M : Y.Modules} {N : X.Modules} (e : M.restrict f ≅ N)
    (hM : M.IsFiniteType) : N.IsFiniteType := by
  classical
  obtain ⟨κ, U, cov, g⟩ := exists_openCover_finite_generators M hM
  let V (a : κ) := f ⁻¹ᵁ U a
  have cov' : IsOpenCover V := cov.comap ⟨f, f.continuous⟩
  have gens (a : κ) : HasFiniteGenerators (N.restrict (V a).ι) := by
    let t := f ∣_ U a
    let η := ((restrictFunctorComp t (U a).ι).symm ≪≫
      restrictFunctorCongr (morphismRestrict_ι f (U a)) ≪≫
      restrictFunctorComp (V a).ι f).app M
    exact finite_generators_restrict t
      (η ≪≫ (restrictFunctor (V a).ι).mapIso e) (g a)
  choose gen hgen using gens
  exact isFiniteType_of_restrict_generators N V cov' gen hgen

set_option backward.isDefEq.respectTransparency false in
private theorem finiteType_of_iso {M N : S.Modules} (e : M ≅ N) (hM : M.IsFiniteType) :
    N.IsFiniteType :=
  finiteType_restrict_iso (𝟙 S) ((restrictFunctorId (X := S)).app M ≪≫ e) hM

set_option backward.isDefEq.respectTransparency false in
private theorem qc_finiteType_on_sup (affine_test : module_affine_test.{u})
    (M : S.Modules) (U V : S.Opens)
    (hU : (M.restrict U.ι).IsQuasicoherent) (hV : (M.restrict V.ι).IsQuasicoherent)
    (hfU : (M.restrict U.ι).IsFiniteType) (hfV : (M.restrict V.ι).IsFiniteType) :
    (M.restrict (U ⊔ V).ι).IsQuasicoherent ∧ (M.restrict (U ⊔ V).ι).IsFiniteType := by
  let W := U ⊔ V
  let P (b : ULift.{u} Bool) : S.Opens := if b.down then U else V
  let Q (b : ULift.{u} Bool) : W.toScheme.Opens := W.ι ⁻¹ᵁ P b
  have cov : IsOpenCover Q := by
    rw [IsOpenCover, iSup_ulift]
    change (⨆ b : Bool, W.ι ⁻¹ᵁ (if b then U else V)) = ⊤
    rw [iSup_bool_eq, ite_eq_left rfl, ite_eq_right Bool.false_ne_true, ← Scheme.Hom.preimage_sup]
    exact W.ι_preimage_self
  have base (b : ULift.{u} Bool) :
      (M.restrict (P b).ι).IsQuasicoherent ∧ (M.restrict (P b).ι).IsFiniteType := by
    rcases b with ⟨b⟩
    cases b
    · exact ⟨hV, hfV⟩
    · exact ⟨hU, hfU⟩
  have step (b : ULift.{u} Bool) :
      ((M.restrict W.ι).restrict (Q b).ι).IsQuasicoherent ∧
        ((M.restrict W.ι).restrict (Q b).ι).IsFiniteType := by
    let t := W.ι ∣_ P b
    let e := ((restrictFunctorComp t (P b).ι).symm ≪≫
      restrictFunctorCongr (morphismRestrict_ι W.ι (P b)) ≪≫
      restrictFunctorComp (Q b).ι W.ι).app M
    let _ := (base b).1
    have hqc := isQuasicoherent_restrictFunctor t (M.restrict (P b).ι)
    exact ⟨(SheafOfModules.isQuasicoherent (Q b).toScheme.ringCatSheaf).prop_of_iso e hqc,
      finiteType_restrict_iso t e (base b).2⟩
  exact ⟨qc_of_openCover affine_test (M.restrict W.ι) Q cov fun b ↦ (step b).1,
    finiteType_of_openCover (M.restrict W.ι) Q cov fun b ↦ (step b).2⟩

set_option backward.isDefEq.respectTransparency false in
private theorem extend_across_affine [QuasiSeparatedSpace S]
    (affine_test : module_affine_test.{u}) (tensor_restriction : module_tensor_restriction.{u})
    (F : S.Modules) (hF : F.IsQuasicoherent) (U V : S.Opens)
    (hU : IsCompact (U : Set S)) (hV : IsAffineOpen V) (A : ModuleSubsheaf F)
    (ha : ((restrictFunctor U.ι).obj A.toSheafOfModules).IsQuasicoherent)
    (hafin : ((restrictFunctor U.ι).obj A.toSheafOfModules).IsFiniteType) :
    ∃ C : ModuleSubsheaf F,
      ((restrictFunctor (U ⊔ V).ι).obj C.toSheafOfModules).IsQuasicoherent ∧
      ((restrictFunctor (U ⊔ V).ι).obj C.toSheafOfModules).IsFiniteType ∧
      ∀ W ≤ U, C.obj (op W) = A.obj (op W) := by
  obtain ⟨B, hb, hbgen, hab⟩ :=
    exists_subsheaf_agrees_on_intersection tensor_restriction F hF U V hU hV A ha hafin
  let C := cutSubsheaf A U ⊓ cutSubsheaf B V
  have hleft (W : S.Opens) (hW : W ≤ U) : C.obj (op W) = A.obj (op W) :=
    gluedSubsheaf_obj_left A B U V hab hW
  have hright (W : S.Opens) (hW : W ≤ V) : C.obj (op W) = B.obj (op W) := by
    change (cutSubsheaf A U ⊓ cutSubsheaf B V).obj (op W) = B.obj (op W)
    rw [inf_comm]
    exact gluedSubsheaf_obj_left B A V U (fun T hT ↦ (hab T (by rwa [inf_comm])).symm) hW
  obtain ⟨el, -⟩ := iso_restrict_of_subsheaf_eq_on C A U hleft
  obtain ⟨er, -⟩ := iso_restrict_of_subsheaf_eq_on C B V hright
  let M : S.Modules := C.toSheafOfModules
  have hcU : (M.restrict U.ι).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent U.toScheme.ringCatSheaf).prop_of_iso el.symm ha
  have hcV : (M.restrict V.ι).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent V.toScheme.ringCatSheaf).prop_of_iso er.symm hb
  have hfU : (M.restrict U.ι).IsFiniteType := finiteType_of_iso el.symm hafin
  have hfV : (M.restrict V.ι).IsFiniteType :=
    finiteType_of_iso er.symm (finiteType_of_finite_generators hbgen)
  obtain ⟨hc, hf⟩ := qc_finiteType_on_sup affine_test M U V hcU hcV hfU hfV
  exact ⟨C, hc, hf, hleft⟩

set_option backward.isDefEq.respectTransparency false in
/-- A finite type quasi-coherent submodule over a quasi-compact open extends
inside the same ambient quasi-coherent module. -/
theorem extend_finite_type_submodule_conditional
    (affine_test : module_affine_test.{u}) (tensor_restriction : module_tensor_restriction.{u}) :
    extend_finite_type_submodule.{u} := by
  intro S _ _ F hF U hU G hqc hft
  let A := ambientSubsheaf U.ι G
  obtain ⟨eA, eAι⟩ := ambientSubsheaf_agrees U.ι G
  let P (T : S.Opens) : Prop :=
    U ≤ T ∧ ∃ B : ModuleSubsheaf F,
      ((restrictFunctor T.ι).obj B.toSheafOfModules).IsQuasicoherent ∧
      ((restrictFunctor T.ι).obj B.toSheafOfModules).IsFiniteType ∧
      ∀ W ≤ U, B.obj (op W) = A.obj (op W)
  have base : P U :=
    ⟨le_rfl, A, (SheafOfModules.isQuasicoherent U.toScheme.ringCatSheaf).prop_of_iso eA.symm hqc,
      finiteType_of_iso eA.symm hft, fun _ _ ↦ rfl⟩
  have step (T V : S.Opens) (hT : IsCompact (T : Set S)) (hV : IsAffineOpen V)
      (h : P T) : P (T ⊔ V) := by
    obtain ⟨hUT, B, hB, hfB, hBA⟩ := h
    obtain ⟨C, hC, hfC, hCB⟩ :=
      extend_across_affine affine_test tensor_restriction F hF T V hT hV B hB hfB
    exact ⟨hUT.trans le_sup_left, C, hC, hfC, fun W hW ↦
      (hCB W (hW.trans hUT)).trans (hBA W hW)⟩
  obtain ⟨-, H, hH, hfH, hHA⟩ := compact_open_extension_induction P step hU base
  let M : S.Modules := H.toSheafOfModules
  let t := S.topIso.inv
  let iso := ((restrictFunctorComp t (⊤ : S.Opens).ι).symm ≪≫
    restrictFunctorCongr (S.toIso_inv_ι) ≪≫ restrictFunctorId).app M
  let _ := hH
  have hM : M.IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent S.ringCatSheaf).prop_of_iso iso
      (isQuasicoherent_restrictFunctor t (M.restrict (⊤ : S.Opens).ι))
  obtain ⟨eH, eHι⟩ := iso_restrict_of_subsheaf_eq_on H A U hHA
  refine ⟨H, hM, finiteType_restrict_iso t iso hfH, eH ≪≫ eA, ?_⟩
  change eH.hom ≫ eA.hom ≫ G.ι = _
  rw [eAι, eHι]

end Sections

end

end SchemeFoundations.FiniteTypeModuleExtension

universe v8_closure_7729b44fb8c4f5d7_u0
theorem _root_.«SchemeFoundations».«FiniteTypeModuleExtension».«extend_finite_type_submodule» : _root_.«Specs».«SchemeFoundations».«FiniteTypeModuleExtension».«extend_finite_type_submodule».{v8_closure_7729b44fb8c4f5d7_u0} :=
  @_root_.«SchemeFoundations».«FiniteTypeModuleExtension».«extend_finite_type_submodule_conditional».{v8_closure_7729b44fb8c4f5d7_u0} (@_root_.«SchemeFoundations».«QuasiCoherentAffineTest».«module_affine_test».{v8_closure_7729b44fb8c4f5d7_u0}) (@_root_.«SchemeFoundations».«QuasiCoherentAffineTest».«module_tensor_restriction».{v8_closure_7729b44fb8c4f5d7_u0})
