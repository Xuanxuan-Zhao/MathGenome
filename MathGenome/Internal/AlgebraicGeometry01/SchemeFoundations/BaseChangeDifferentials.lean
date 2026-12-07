import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.BaseChangeDifferentials
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.QuasiCoherentDifferentials
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeDifferentialSheaf
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.QuasiCoherentAffineTest
import Batteries.Tactic.OpenPrivate
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.QuasiCoherentDifferentials
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Specs.SchemeFoundations.RelativeDifferentialSheaf
open Specs.SchemeFoundations.BaseChangeDifferentials
open PresheafOfModulesOfCommRing (Derivation Derivation')

open scoped TensorProduct

universe u

namespace SchemeFoundations.BaseChangeDifferentials

noncomputable section

theorem affine_tensor_comparison_conditional : affine_tensor_comparison.{u} := by
  intro A B A' f i
  dsimp only
  let : Algebra A B := f.hom.toAlgebra
  let : Algebra A A' := i.hom.toAlgebra
  let : Algebra A' (B ⊗[A] A') := Algebra.TensorProduct.rightAlgebra
  exact ⟨KaehlerDifferential.tensorKaehlerEquiv A A' B (B ⊗[A] A'),
    KaehlerDifferential.tensorKaehlerEquiv_tmul_D A A' B (B ⊗[A] A')⟩

section Constants

variable {X : Scheme.{u}} {M : X.Modules}
variable (D : ∀ U : X.Opens, Γ(X, U) →+ Γ(M, U))
variable (mul_rule : ∀ U a b, D U (a * b) = a • D U b + b • D U a)
variable (res_rule : ∀ {U V : X.Opens} (r : U ⟶ V) (b : Γ(X, V)),
    D U (X.presheaf.map r.op b) = M.presheaf.map r.op (D V b))

private def constants (U : X.Opens) : Subring Γ(X, U) where
  carrier := { b | D U b = 0 }
  mul_mem' := by
    intro a b ha hb
    change D U a = 0 at ha
    change D U b = 0 at hb
    change D U (a * b) = 0
    simp [mul_rule, ha, hb]
  one_mem' := by simpa using mul_rule U 1 1
  add_mem' := by
    intro a b ha hb
    change D U a = 0 at ha
    change D U b = 0 at hb
    change D U (a + b) = 0
    simp [ha, hb]
  zero_mem' := map_zero _
  neg_mem' := by
    intro a ha
    change D U a = 0 at ha
    change D U (-a) = 0
    simp [ha]

private def constantsPresheaf : X.carrier.Presheaf CommRingCat.{u} where
  obj U := CommRingCat.of (constants D mul_rule U.unop)
  map {U V} r := CommRingCat.ofHom <|
    ((X.presheaf.map r).hom.comp (constants D mul_rule U.unop).subtype).codRestrict
      (constants D mul_rule V.unop) (fun b => by
        change D V.unop (X.presheaf.map r.unop.op b.1) = 0
        rw [res_rule r.unop, show D U.unop b.1 = 0 from b.2, map_zero])
  map_id U := by
    ext a
    change X.presheaf.map (𝟙 U) a.1 = a.1
    simp
  map_comp r s := by
    ext a
    change X.presheaf.map (r ≫ s) a.1 = X.presheaf.map s (X.presheaf.map r a.1)
    simp

private theorem constantsPresheaf_isSheaf :
    (constantsPresheaf D mul_rule res_rule).IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hsf
  have compatible : X.presheaf.IsCompatible U (fun j => (sf j).1) := by
    intro j k
    exact congrArg Subtype.val (hsf j k)
  obtain ⟨b, hb, unique⟩ :=
    (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing X.presheaf).1 X.IsSheaf U _ compatible
  have hz : D (iSup U) b = 0 := by
    apply M.isSheaf.section_ext
    intro x hx
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hx
    refine ⟨U j, le_iSup U j, hj, ?_⟩
    rw [← res_rule (homOfLE (le_iSup U j))]
    rw [show X.presheaf.map (homOfLE (le_iSup U j)).op b = (sf j).1 from hb j, map_zero]
    exact (sf j).2
  refine ⟨⟨b, hz⟩, fun j => Subtype.ext (hb j), ?_⟩
  intro b' hb'
  exact Subtype.ext (unique b'.1 (fun j => congrArg Subtype.val (hb' j)))

private def constantsSheaf : X.carrier.Sheaf CommRingCat.{u} :=
  ⟨constantsPresheaf D mul_rule res_rule, constantsPresheaf_isSheaf D mul_rule res_rule⟩

private def constantsInclusion : constantsSheaf D mul_rule res_rule ⟶ X.sheaf :=
  ⟨{ app U := CommRingCat.ofHom (constants D mul_rule U.unop).subtype }⟩

include mul_rule res_rule in
set_option backward.isDefEq.respectTransparency false in
private theorem vanishes_on_relative_structure {S : Scheme.{u}} (f : X ⟶ S)
    (zero_on_base : ∀ (V : S.Opens) (a : Γ(S, V)), D (f ⁻¹ᵁ V) (f.app V a) = 0)
    (U : X.Opens) (b : (inverseImageStructurePresheaf f).obj (op U)) :
    D U ((relativeStructureMap f).app (op U) b) = 0 := by
  let K := constantsSheaf D mul_rule res_rule
  let j := constantsInclusion D mul_rule res_rule
  let push := TopCat.Sheaf.pushforward CommRingCat.{u} f.base
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} f.base
  let φ : S.sheaf ⟶ push.obj K :=
    ⟨{ app V := CommRingCat.ofHom <|
          (f.app V.unop).hom.codRestrict (constants D mul_rule (f ⁻¹ᵁ V.unop))
            (zero_on_base V.unop)
       naturality V W r := by
         ext a
         apply Subtype.ext
         exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
           (f.c.naturality r)) a }⟩
  have hφ : φ ≫ push.map j = (show S.sheaf ⟶ push.obj X.sheaf from ⟨f.c⟩) := by
    rfl
  let φ' := (adj.homEquiv S.sheaf K).symm φ
  have hφ' : φ' ≫ j =
      (adj.homEquiv S.sheaf X.sheaf).symm (show S.sheaf ⟶ push.obj X.sheaf from ⟨f.c⟩) := by
    apply (adj.homEquiv S.sheaf X.sheaf).injective
    rw [Adjunction.homEquiv_naturality_right]
    change (adj.homEquiv S.sheaf K) ((adj.homEquiv S.sheaf K).symm φ) ≫ push.map j = _
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, hφ]
  have heq := DFunLike.congr_fun
    (congrArg (fun t => (t.hom.app (op U)).hom) hφ') b
  change (φ'.hom.app (op U) b).1 = (relativeStructureMap f).app (op U) b at heq
  rw [← heq]
  exact (φ'.hom.app (op U) b).2

end Constants

section Comparison

variable {X X' S S' : Scheme.{u}}
variable {f : X ⟶ S} {g : X' ⟶ X} {f' : X' ⟶ S'} {i : S' ⟶ S}

set_option backward.isDefEq.respectTransparency false in
private theorem differential_app_zero (V : S'.Opens) (a : Γ(S', V)) :
    (relativeDifferential f').d (f'.app V a) = 0 := by
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} f'.base
  let h : (TopCat.Sheaf.pullback CommRingCat.{u} f'.base).obj S'.sheaf ⟶ X'.sheaf :=
    ⟨relativeStructureMap f'⟩
  have hh := (adj.homEquiv S'.sheaf X'.sheaf).apply_symm_apply ⟨f'.c⟩
  change (adj.homEquiv S'.sheaf X'.sheaf) h = ⟨f'.c⟩ at hh
  rw [Adjunction.homEquiv_unit] at hh
  have ha := DFunLike.congr_fun
    (congrArg (fun t => (t.hom.app (op V)).hom) hh) a
  change (relativeStructureMap f').app (op (f' ⁻¹ᵁ V))
    ((adj.unit.app S'.sheaf).hom.app (op V) a) = f'.app V a at ha
  rw [← ha]
  exact Derivation'.d_app (relativeDifferential f') _

private def comparisonAdd (U : X.Opens) :
    Γ(X, U) →+ Γ((Scheme.Modules.pushforward g).obj (relativeDifferentials f'), U) :=
  (relativeDifferential f').d.comp (g.app U).hom.toAddMonoidHom

set_option backward.isDefEq.respectTransparency false in
private theorem comparisonAdd_mul (U : X.Opens) (a b : Γ(X, U)) :
    comparisonAdd (g := g) (f' := f') U (a * b) =
      a • comparisonAdd U b + b • comparisonAdd U a := by
  change (relativeDifferential f').d (g.app U (a * b)) =
    g.app U a • (relativeDifferential f').d (g.app U b) +
      g.app U b • (relativeDifferential f').d (g.app U a)
  rw [map_mul, Derivation.d_mul]

set_option backward.isDefEq.respectTransparency false in
private theorem comparisonAdd_res {U V : X.Opens} (r : U ⟶ V) (b : Γ(X, V)) :
    comparisonAdd (g := g) (f' := f') U (X.presheaf.map r.op b) =
      ((Scheme.Modules.pushforward g).obj (relativeDifferentials f')).presheaf.map r.op
        (comparisonAdd V b) := by
  have hn := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (g.c.naturality r.op)) b
  change g.app U (X.presheaf.map r.op b) =
    X'.presheaf.map ((Opens.map g.base).map r).op (g.app V b) at hn
  change (relativeDifferential f').d (g.app U (X.presheaf.map r.op b)) = _
  rw [hn]
  exact (relativeDifferential f').d_map ((Opens.map g.base).map r).op (g.app V b)

private theorem equal_appLE {p q : X' ⟶ S} (e : p = q) (V : S.Opens)
    (W : X'.Opens) (hp : W ≤ p ⁻¹ᵁ V) (hq : W ≤ q ⁻¹ᵁ V) :
    p.appLE V W hp = q.appLE V W hq := by cases e; rfl

set_option backward.isDefEq.respectTransparency false in
private theorem comparisonAdd_zero (h : g ≫ f = f' ≫ i) (V : S.Opens) (a : Γ(S, V)) :
    comparisonAdd (g := g) (f' := f') (f ⁻¹ᵁ V) (f.app V a) = 0 := by
  let W := g ⁻¹ᵁ (f ⁻¹ᵁ V)
  have hW : W ≤ f' ⁻¹ᵁ (i ⁻¹ᵁ V) := by
    change (g ≫ f) ⁻¹ᵁ V ≤ (f' ≫ i) ⁻¹ᵁ V
    rw [h]
  have heq : f.app V ≫ g.app (f ⁻¹ᵁ V) =
      i.app V ≫ f'.appLE (i ⁻¹ᵁ V) W hW := by
    calc
      _ = (g ≫ f).app V := (Scheme.Hom.comp_app g f V).symm
      _ = (g ≫ f).appLE V W le_rfl := Scheme.Hom.app_eq_appLE _
      _ = (f' ≫ i).appLE V W hW := equal_appLE h V W le_rfl hW
      _ = _ := Scheme.Hom.comp_appLE _ _ _ _ _
  change (relativeDifferential f').d ((f.app V ≫ g.app (f ⁻¹ᵁ V)) a) = 0
  rw [heq]
  change (relativeDifferential f').d
    (X'.presheaf.map (homOfLE hW).op (f'.app (i ⁻¹ᵁ V) (i.app V a))) = 0
  exact ((relativeDifferential f').d_map (homOfLE hW).op
    (f'.app (i ⁻¹ᵁ V) (i.app V a))).trans (by rw [differential_app_zero, map_zero])

private def comparisonDerivation (h : g ≫ f = f' ≫ i) :
    Derivation' ((Scheme.Modules.pushforward g).obj (relativeDifferentials f')).val
      (relativeStructureMap f) where
  d {U} := comparisonAdd U.unop
  d_mul := comparisonAdd_mul _
  d_map r := comparisonAdd_res r.unop
  d_app {U} := vanishes_on_relative_structure comparisonAdd
    comparisonAdd_mul comparisonAdd_res f (comparisonAdd_zero h) U.unop

private theorem exists_comparison (h : g ≫ f = f' ≫ i) :
    ∃ k : (Scheme.Modules.pullback g).obj (relativeDifferentials f) ⟶ relativeDifferentials f',
      PreservesDifferential f g f' k := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction g
  obtain ⟨τ, hτ, _⟩ := SchemeFoundations.relativeDifferential_isUniversal
    f ((Scheme.Modules.pushforward g).obj (relativeDifferentials f')) (comparisonDerivation h)
  refine ⟨(adj.homEquiv _ _).symm τ, ?_⟩
  intro U b
  have hk := (adj.homEquiv (relativeDifferentials f) (relativeDifferentials f')).apply_symm_apply τ
  rw [Adjunction.homEquiv_unit] at hk
  have heq := DFunLike.congr_fun (congrArg (fun t => (t.app U).hom) hk)
    (show Γ(relativeDifferentials f, U) from (relativeDifferential f).d b)
  have hd := Derivation.congr_d hτ (X := op U) b
  exact heq.trans hd

end Comparison

section AffineCharts

variable {X Y S T : Scheme.{u}} {g : Y ⟶ X} {f' : Y ⟶ T}
  {f : X ⟶ S} {i : T ⟶ S}

/-- A pair of affine charts lying over one affine open of the common base. -/
private structure Chart (f : X ⟶ S) (i : T ⟶ S) where
  source : X.Opens
  base : S.Opens
  newBase : T.Opens
  source_affine : IsAffineOpen source
  base_affine : IsAffineOpen base
  newBase_affine : IsAffineOpen newBase
  source_le : source ≤ f ⁻¹ᵁ base
  newBase_le : newBase ≤ i ⁻¹ᵁ base

private def Chart.openSet (c : Chart f i) (g : Y ⟶ X) (f' : Y ⟶ T) : Y.Opens :=
  g ⁻¹ᵁ c.source ⊓ f' ⁻¹ᵁ c.newBase

private theorem Chart.affine (pb : IsPullback g f' f i) (c : Chart f i) :
    IsAffineOpen (c.openSet g f') := by
  let h := Scheme.Hom.isPullback_resLE pb c.newBase_le c.source_le
    (show c.openSet g f' = g ⁻¹ᵁ c.source ⊓ f' ⁻¹ᵁ c.newBase from rfl)
  let : IsAffine c.base.toScheme := c.base_affine
  let : IsAffine c.source.toScheme := c.source_affine
  let : IsAffine c.newBase.toScheme := c.newBase_affine
  exact .of_isIso h.isoPullback.hom

private theorem Chart.exists_refinement (pb : IsPullback g f' f i) {y : Y}
    {U : X.Opens} {V : S.Opens} {W : T.Opens}
    (hyU : g y ∈ U) (hyV : f (g y) ∈ V) (hyW : f' y ∈ W) :
    ∃ c : Chart f i, y ∈ c.openSet g f' ∧ c.source ≤ U ∧ c.base ≤ V ∧ c.newBase ≤ W := by
  obtain ⟨V₀, hV₀, hyV₀, hVV⟩ := exists_isAffineOpen_mem_and_subset hyV
  obtain ⟨U₀, hU₀, hyU₀, hUU⟩ := exists_isAffineOpen_mem_and_subset
    (show g y ∈ U ⊓ f ⁻¹ᵁ V₀ from ⟨hyU, hyV₀⟩)
  have he : f (g y) = i (f' y) := DFunLike.congr_fun
    (congrArg (fun k : Y ⟶ S => k.base.hom) pb.w) y
  obtain ⟨W₀, hW₀, hyW₀, hWW⟩ := exists_isAffineOpen_mem_and_subset
    (show f' y ∈ W ⊓ i ⁻¹ᵁ V₀ from ⟨hyW, show i (f' y) ∈ V₀ from he ▸ hyV₀⟩)
  exact ⟨⟨U₀, V₀, W₀, hU₀, hV₀, hW₀, le_inf_iff.mp hUU |>.2,
    le_inf_iff.mp hWW |>.2⟩, ⟨hyU₀, hyW₀⟩, le_inf_iff.mp hUU |>.1, hVV,
    le_inf_iff.mp hWW |>.1⟩

set_option backward.isDefEq.respectTransparency false in
private def sectionMap {M : X.Modules} {N : Y.Modules}
    (τ : M ⟶ (Scheme.Modules.pushforward g).obj N) {U : X.Opens} {W : Y.Opens}
    (h : W ≤ g ⁻¹ᵁ U) : Γ(M, U) →ₛₗ[(g.appLE U W h).hom] Γ(N, W) where
  toFun m := N.presheaf.map (homOfLE h).op (τ.app U m)
  map_add' a b := by
    change (N.presheaf.map (homOfLE h).op).hom ((τ.app U).hom (a + b)) = _
    simp only [map_add]
  map_smul' r m := by
    change N.presheaf.map (homOfLE h).op (τ.app U (r • m)) = _
    rw [Scheme.Modules.Hom.app_smul]
    exact N.map_smul (homOfLE h) (g.app U r) (τ.app U m)

set_option backward.isDefEq.respectTransparency false in
private theorem sectionMap_on_differential
    (τ : relativeDifferentials f ⟶ (Scheme.Modules.pushforward g).obj (relativeDifferentials f'))
    (hτ : ∀ (U : X.Opens) (b : Γ(X, U)),
      τ.app U ((relativeDifferential f).d b) = (relativeDifferential f').d (g.app U b))
    {U : X.Opens} {W : Y.Opens} (h : W ≤ g ⁻¹ᵁ U) (b : Γ(X, U)) :
    sectionMap τ h ((relativeDifferential f).d b) =
      (relativeDifferential f').d (g.appLE U W h b) := by
  change (relativeDifferentials f').presheaf.map (homOfLE h).op
    (τ.app U ((relativeDifferential f).d b)) = _
  rw [hτ]
  exact ((relativeDifferential f').d_map (homOfLE h).op (g.app U b)).symm

private def SectionBaseChange {M : X.Modules} {N : Y.Modules}
    (τ : M ⟶ (Scheme.Modules.pushforward g).obj N) {U : X.Opens} {W : Y.Opens}
    (h : W ≤ g ⁻¹ᵁ U) : Prop :=
  letI : Algebra Γ(X, U) Γ(Y, W) := (g.appLE U W h).hom.toAlgebra
  ∃ e : Γ(Y, W) ⊗[Γ(X, U)] Γ(M, U) ≃ₗ[Γ(Y, W)] Γ(N, W),
    ∀ m, e (1 ⊗ₜ m) = sectionMap τ h m

set_option backward.isDefEq.respectTransparency false in
private theorem chart_section_base_change
    (affine_sections : Specs.SchemeFoundations.QuasiCoherentDifferentials.affine_sections.{u})
    (pb : IsPullback g f' f i) (c : Chart f i)
    (τ : relativeDifferentials f ⟶ (Scheme.Modules.pushforward g).obj (relativeDifferentials f'))
    (hτ : ∀ (U : X.Opens) (b : Γ(X, U)),
      τ.app U ((relativeDifferential f).d b) = (relativeDifferential f').d (g.app U b)) :
    SectionBaseChange τ (U := c.source) (W := c.openSet g f') inf_le_left := by
  let W := c.openSet g f'
  let a := f.appLE c.base c.source c.source_le
  let b := i.appLE c.base c.newBase c.newBase_le
  let p := g.appLE c.source W inf_le_left
  let q := f'.appLE c.newBase W inf_le_right
  have hp : IsPushout a b p q :=
    (isIso_pushoutSection_iff pb c.newBase_le c.source_le (show W = _ from rfl)).mp
      (isIso_pushoutSection_of_isAffineOpen pb c.newBase_le c.source_le (show W = _ from rfl)
        c.base_affine c.newBase_affine c.source_affine)
  obtain ⟨e, he⟩ := affine_sections f c.source c.base
    c.source_affine c.base_affine c.source_le
  obtain ⟨e', he'⟩ := affine_sections f' W c.newBase (c.affine pb) c.newBase_affine inf_le_right
  let A := Γ(S, c.base)
  let B := Γ(X, c.source)
  let C := Γ(T, c.newBase)
  let E := Γ(Y, W)
  let : Algebra A B := a.hom.toAlgebra
  let : Algebra A C := b.hom.toAlgebra
  let : Algebra B E := p.hom.toAlgebra
  let : Algebra C E := q.hom.toAlgebra
  let : Algebra A E := (b ≫ q).hom.toAlgebra
  let : IsScalarTower A C E := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower A B E := IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom hp.w.symm)
  let : Algebra.IsPushout A C B E :=
    CommRingCat.isPushout_iff_isPushout.mp hp.flip
  let t := KaehlerDifferential.tensorKaehlerEquiv A C B E
  let eu : KaehlerDifferential A B ≃ₗ[B] Γ(relativeDifferentials f, c.source) :=
    e.toLinearEquiv
  let ew : KaehlerDifferential C E ≃ₗ[E] Γ(relativeDifferentials f', W) :=
    e'.toLinearEquiv
  let comp := t.trans ew
  refine ⟨(TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl E E) eu.symm).trans comp, ?_⟩
  intro m
  change comp (1 ⊗ₜ eu.symm m) = sectionMap τ inf_le_left m
  suffices ∀ z : CommRingCat.KaehlerDifferential a,
      comp (1 ⊗ₜ z) = sectionMap τ inf_le_left (eu z) by
    simpa only [LinearEquiv.apply_symm_apply] using this (eu.symm m)
  let m₁ : CommRingCat.KaehlerDifferential a ⟶
      (ModuleCat.restrictScalars p.hom).obj
        (PresheafOfModulesOfCommRing.obj (relativeDifferentials f').val (op W)) :=
    ModuleCat.ofHom (Y := (ModuleCat.restrictScalars p.hom).obj
      (PresheafOfModulesOfCommRing.obj (relativeDifferentials f').val (op W))) {
      toFun := fun z => comp (1 ⊗ₜ z)
      map_add' := by simp [TensorProduct.tmul_add]
      map_smul' := by
        intro r z
        change comp (1 ⊗ₜ (r • z)) = algebraMap B E r • comp (1 ⊗ₜ z)
        have ht : (1 : E) ⊗ₜ[B] (r • z) =
            algebraMap B E r • ((1 : E) ⊗ₜ[B] z) := by
          rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', algebraMap_smul]
        rw [ht, map_smul] }
  let m₂ : CommRingCat.KaehlerDifferential a ⟶
      (ModuleCat.restrictScalars p.hom).obj
        (PresheafOfModulesOfCommRing.obj (relativeDifferentials f').val (op W)) :=
    ModuleCat.ofHom (Y := (ModuleCat.restrictScalars p.hom).obj
      (PresheafOfModulesOfCommRing.obj (relativeDifferentials f').val (op W))) {
      toFun := fun z => sectionMap τ inf_le_left (eu z)
      map_add' := by simp
      map_smul' := by
        intro r z
        exact (congrArg (sectionMap τ inf_le_left) (eu.map_smul r z)).trans
          ((sectionMap τ inf_le_left).map_smulₛₗ r (eu z)) }
  have hm : m₁ = m₂ := by
    apply CommRingCat.KaehlerDifferential.ext
    intro z
    change ew (t (1 ⊗ₜ KaehlerDifferential.D A B z)) =
      sectionMap τ inf_le_left (e.hom (CommRingCat.KaehlerDifferential.d z))
    rw [KaehlerDifferential.tensorKaehlerEquiv_tmul_D, one_smul, he]
    exact (he' (p z)).trans (sectionMap_on_differential τ hτ inf_le_left z).symm
  intro z
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hm) z

end AffineCharts

section AffineComparison

open Scheme.Modules
open private affineSectionEquiv affineSectionEquiv_apply affineChart_image_top
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.QuasiCoherentAffineTest

variable {B E : CommRingCat.{u}} (p : B ⟶ E)
variable {M : (Spec B).Modules} {N : (Spec E).Modules}

set_option backward.isDefEq.respectTransparency false in
private theorem affine_comparison_isIso (k : (Scheme.Modules.pullback (Spec.map p)).obj M ⟶ N)
    (hM : M.IsQuasicoherent) (hN : N.IsQuasicoherent)
    (e : ((ModuleCat.extendScalars p.hom).obj (moduleSpecΓFunctor.obj M)) ≃ₗ[E]
      moduleSpecΓFunctor.obj N)
    (he : ∀ m : moduleSpecΓFunctor.obj M,
      e (ModuleCat.ExtendRestrictScalarsAdj.Unit.map p.hom m) =
      ((pullbackPushforwardAdjunction (Spec.map p)).homEquiv M N k).app ⊤ m) :
    IsIso k := by
  let M₀ := moduleSpecΓFunctor.obj M
  let E₀ := (ModuleCat.extendScalars p.hom).obj M₀
  let G := moduleSpecΓFunctor (R := E)
  let T := tilde.functor E
  let p' := Spec.map p
  let adj := pullbackPushforwardAdjunction p'
  have : IsIso M.fromTildeΓ := (isQuasicoherent_iff_isIso_fromTildeΓ M).mp hM
  obtain ⟨bc, hbc⟩ := SchemeFoundations.AssociatedAffineSheaves.module_pullback.{u}
  let b := (bc B E p).app M₀
  let q := e.toModuleIso
  let l : T.obj E₀ ⟶ N := (T.map q.hom) ≫ N.fromTildeΓ
  have hl : (tilde.adjunction (R := E)).homEquiv _ _ l = q.hom := by
    apply (tilde.adjunction (R := E)).homEquiv E₀ N |>.symm.injective
    rw [Equiv.symm_apply_apply, Adjunction.homEquiv_counit]
    rfl
  have happ (m : E₀) : l.app ⊤ (tilde.toOpen E₀ ⊤ m) = e m := by
    rw [Adjunction.homEquiv_unit] at hl
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hl) m
  have hleft : (Scheme.Modules.pullback p').map M.fromTildeΓ ≫ k = b.hom ≫ l := by
    apply (adj.homEquiv _ _).injective
    apply (tilde.adjunction (R := B)).homEquiv _ _ |>.injective
    ext m
    have hm : M.fromTildeΓ.app ⊤ (tilde.toOpen M₀ ⊤ m) = m := by
      have H := congrArg (fun z => z m) (Scheme.Modules.toOpen_fromTildeΓ_app M ⊤)
      change M.fromTildeΓ.app ⊤ (tilde.toOpen M₀ ⊤ m) =
        (modulesSpecToSheaf.obj M).obj.map (𝟙 (op ⊤)) m at H
      exact H.trans (by simp)
    have hbc' : (adj.homEquiv (tilde M₀) (tilde E₀) b.hom).app ⊤
        (tilde.toOpen M₀ ⊤ m) = tilde.toOpen E₀ ⊤
          (ModuleCat.ExtendRestrictScalarsAdj.Unit.map p.hom m) := hbc B E p M₀ m
    rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
    change ((adj.homEquiv M N k).app ⊤) (M.fromTildeΓ.app ⊤ (tilde.toOpen M₀ ⊤ m)) =
      l.app ⊤ ((adj.homEquiv (tilde M₀) (tilde E₀) b.hom).app ⊤ (tilde.toOpen M₀ ⊤ m))
    erw [hm, hbc', happ]
    exact (he m).symm
  have : IsIso N.fromTildeΓ := (isQuasicoherent_iff_isIso_fromTildeΓ N).mp hN
  have : IsIso l := by
    dsimp [l]
    infer_instance
  have H : IsIso ((Scheme.Modules.pullback p').map M.fromTildeΓ ≫ k) := by
    rw [hleft]
    infer_instance
  exact IsIso.of_isIso_comp_left ((Scheme.Modules.pullback p').map M.fromTildeΓ) k

variable {X Y : Scheme.{u}} {g : Y ⟶ X}
  {P : X.Modules} {Q : Y.Modules} {U : X.Opens} {W : Y.Opens}
  (hU : IsAffineOpen U) (hW : IsAffineOpen W) (h : W ≤ g ⁻¹ᵁ U)

private abbrev sourceChart := hU.fromSpec
private abbrev targetChart := hW.fromSpec
private abbrev projection := Spec.map (g.appLE U W h)

private theorem chart_square :
    targetChart hW ≫ g = projection h ≫ sourceChart hU :=
  (IsAffineOpen.SpecMap_appLE_fromSpec g hU hW h).symm

private def chartPushforwardIso :
    pushforward (targetChart hW) ⋙ pushforward g ≅
      pushforward (projection h) ⋙ pushforward (sourceChart hU) :=
  pushforwardComp _ _ ≪≫ pushforwardCongr (chart_square hU hW h) ≪≫
    (pushforwardComp _ _).symm

private def chartPullbackIso :
    restrictFunctor (sourceChart hU) ⋙ Scheme.Modules.pullback (projection h) ≅
      Scheme.Modules.pullback g ⋙ restrictFunctor (targetChart hW) :=
  (conjugateIsoEquiv
    ((pullbackPushforwardAdjunction g).comp (restrictAdjunction (targetChart hW)))
    ((restrictAdjunction (sourceChart hU)).comp (pullbackPushforwardAdjunction (projection h)))).symm
      (chartPushforwardIso hU hW h)

private def chartComparison (k : (Scheme.Modules.pullback g).obj P ⟶ Q) :
    (Scheme.Modules.pullback (projection h)).obj (P.restrict (sourceChart hU)) ⟶
      Q.restrict (targetChart hW) :=
  (chartPullbackIso hU hW h).hom.app P ≫ (restrictFunctor (targetChart hW)).map k

set_option backward.isDefEq.respectTransparency false in
private theorem chartComparison_adjoints
    (k : (Scheme.Modules.pullback g).obj P ⟶ Q) :
    let a := sourceChart hU
    let b := targetChart hW
    let p := projection h
    let τ := (pullbackPushforwardAdjunction g).homEquiv P Q k
    let θ := (pullbackPushforwardAdjunction p).homEquiv _ _ (chartComparison hU hW h k)
    (restrictAdjunction a).homEquiv _ _ θ =
      τ ≫ (pushforward g).map ((restrictAdjunction b).unit.app Q) ≫
        (chartPushforwardIso hU hW h).hom.app (Q.restrict b) := by
  dsimp only
  let a := sourceChart hU
  let b := targetChart hW
  let p := projection h
  let adj₁ := (pullbackPushforwardAdjunction g).comp (restrictAdjunction b)
  let adj₂ := (restrictAdjunction a).comp (pullbackPushforwardAdjunction p)
  let e := chartPushforwardIso hU hW h
  let l := (chartPullbackIso hU hW h).hom
  have hu : adj₂.unit.app P ≫ (pushforward p ⋙ pushforward a).map (l.app P) =
      adj₁.unit.app P ≫ e.hom.app _ :=
    (unit_conjugateEquiv_symm adj₁ adj₂ e.hom P).symm
  have hn := e.hom.naturality ((restrictFunctor b).map k)
  calc
    _ = adj₂.homEquiv _ _ (l.app P ≫ (restrictFunctor b).map k) := by
      rw [Adjunction.comp_homEquiv]
      rfl
    _ = adj₁.homEquiv _ _ ((restrictFunctor b).map k) ≫ e.hom.app _ := by
      simp only [Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc, hu]
      rw [Category.assoc]
      exact congrArg (fun t => adj₁.unit.app P ≫ t) hn.symm
    _ = _ := by
      have hh := Adjunction.comp_unit_app (pullbackPushforwardAdjunction g)
        (restrictAdjunction b) P
      have hb := (restrictAdjunction b).unit.naturality k
      rw [Adjunction.homEquiv_unit, hh, Adjunction.homEquiv_unit]
      simp only [Functor.comp_map, Category.assoc, ← Functor.map_comp_assoc]
      change _ ≫ (pushforward g).map
        ((restrictAdjunction b).unit.app ((Scheme.Modules.pullback g).obj P) ≫
          (restrictFunctor b ⋙ pushforward b).map k) ≫ _ = _
      rw [← hb, Functor.id_map, Functor.map_comp, Category.assoc]



set_option backward.isDefEq.respectTransparency false in
private theorem chartPushforwardIso_app (L : (Spec Γ(Y, W)).Modules) (O : X.Opens) :
    let a := sourceChart hU
    let b := targetChart hW
    let p := projection h
    let eq : p ⁻¹ᵁ (a ⁻¹ᵁ O) = b ⁻¹ᵁ (g ⁻¹ᵁ O) :=
      congrArg (fun (v : Spec Γ(Y, W) ⟶ X) => v ⁻¹ᵁ O) (chart_square hU hW h).symm
    ((chartPushforwardIso hU hW h).hom.app L).app O =
      L.presheaf.map (eqToHom eq).op := by
  simp [chartPushforwardIso]

set_option backward.isDefEq.respectTransparency false in
private theorem chart_output_restrict (n : Γ(Q, g ⁻¹ᵁ U)) :
    let a := sourceChart hU
    let b := targetChart hW
    let p := projection h
    let R := (pushforward p).obj (Q.restrict b)
    let s : ⊤ ⟶ a ⁻¹ᵁ U := eqToHom hU.fromSpec_preimage_self.symm
    affineSectionEquiv Q hW (R.presheaf.map s.op
      (((chartPushforwardIso hU hW h).hom.app (Q.restrict b)).app U
        (((restrictAdjunction b).unit.app Q).app (g ⁻¹ᵁ U) n))) =
      Q.presheaf.map (homOfLE h).op n := by
  dsimp only
  rw [chartPushforwardIso_app, restrictAdjunction_unit_app_app, affineSectionEquiv_apply]
  change Q.presheaf.map _ (Q.presheaf.map _ (Q.presheaf.map _ (Q.presheaf.map _ n))) = _
  rw [← Q.presheaf.map_comp_apply, ← Q.presheaf.map_comp_apply, ← Q.presheaf.map_comp_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem chart_input_restrict (m : Γ(P.restrict (sourceChart hU), ⊤)) :
    let a := sourceChart hU
    let r : a ⁻¹ᵁ U ⟶ ⊤ := eqToHom hU.fromSpec_preimage_self
    ((restrictAdjunction a).unit.app P).app U (affineSectionEquiv P hU m) =
      (P.restrict a).presheaf.map r.op m := by
  dsimp only
  rw [restrictAdjunction_unit_app_app, affineSectionEquiv_apply]
  change P.presheaf.map _ (P.presheaf.map _ m) =
    P.presheaf.map ((sourceChart hU).opensFunctor.map _).op m
  rw [← P.presheaf.map_comp_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem chart_adjoint_top
    {R : (Spec Γ(X, U)).Modules} (θ : P.restrict (sourceChart hU) ⟶ R)
    (m : Γ(P.restrict (sourceChart hU), ⊤)) :
    let a := sourceChart hU
    let s : ⊤ ⟶ a ⁻¹ᵁ U := eqToHom hU.fromSpec_preimage_self.symm
    R.presheaf.map s.op (((restrictAdjunction a).homEquiv _ _ θ).app U
      (affineSectionEquiv P hU m)) = θ.app ⊤ m := by
  dsimp only
  let a := sourceChart hU
  let r : a ⁻¹ᵁ U ⟶ ⊤ := eqToHom hU.fromSpec_preimage_self
  let s : ⊤ ⟶ a ⁻¹ᵁ U := eqToHom hU.fromSpec_preimage_self.symm
  have hn := DFunLike.congr_fun (congrArg (fun l => l.hom)
    (θ.mapPresheaf.naturality r.op)) m
  change θ.app (a ⁻¹ᵁ U) ((P.restrict a).presheaf.map r.op m) =
    R.presheaf.map r.op (θ.app ⊤ m) at hn
  rw [Adjunction.homEquiv_unit, Hom.comp_app, pushforward_map_app, ConcreteCategory.comp_apply]
  erw [chart_input_restrict hU m, hn]
  have hrs : r.op ≫ s.op = 𝟙 _ := Subsingleton.elim _ _
  change R.presheaf.map s.op (R.presheaf.map r.op (θ.app ⊤ m)) = _
  rw [← R.presheaf.map_comp_apply, hrs, R.presheaf.map_id, ConcreteCategory.id_apply]

set_option backward.isDefEq.respectTransparency false in
private theorem chartComparison_section
    (k : (Scheme.Modules.pullback g).obj P ⟶ Q) (m : Γ(P.restrict (sourceChart hU), ⊤)) :
    let τ := (pullbackPushforwardAdjunction g).homEquiv P Q k
    let θ := (pullbackPushforwardAdjunction (projection h)).homEquiv _ _
      (chartComparison hU hW h k)
    affineSectionEquiv Q hW (θ.app ⊤ m) =
      sectionMap τ h (affineSectionEquiv P hU m) := by
  dsimp only
  let a := sourceChart hU
  let b := targetChart hW
  let p := projection h
  let τ := (pullbackPushforwardAdjunction g).homEquiv P Q k
  let θ := (pullbackPushforwardAdjunction p).homEquiv _ _ (chartComparison hU hW h k)
  let R := (pushforward p).obj (Q.restrict b)
  let s : ⊤ ⟶ a ⁻¹ᵁ U := eqToHom hU.fromSpec_preimage_self.symm
  let n := affineSectionEquiv P hU m
  calc
    _ = affineSectionEquiv Q hW
        (R.presheaf.map s.op (((restrictAdjunction a).homEquiv _ _ θ).app U n)) :=
      congrArg (affineSectionEquiv Q hW) (chart_adjoint_top hU θ m).symm
    _ = affineSectionEquiv Q hW (R.presheaf.map s.op
        (((chartPushforwardIso hU hW h).hom.app (Q.restrict b)).app U
          (((restrictAdjunction b).unit.app Q).app (g ⁻¹ᵁ U) (τ.app U n)))) := by
      have hadj : (restrictAdjunction a).homEquiv _ _ θ =
          τ ≫ (pushforward g).map ((restrictAdjunction b).unit.app Q) ≫
            (chartPushforwardIso hU hW h).hom.app (Q.restrict b) :=
        chartComparison_adjoints hU hW h k
      have hval := congrArg (fun (t : P ⟶ (pushforward a).obj R) => t.app U n) hadj
      simp only [Hom.comp_app, ConcreteCategory.comp_apply, pushforward_map_app] at hval
      exact congrArg (fun x => affineSectionEquiv Q hW (R.presheaf.map s.op x)) hval
    _ = _ := chart_output_restrict hU hW h (τ.app U n)

include hU in
set_option backward.isDefEq.respectTransparency false in
private theorem isIso_restrict_of_section_base_change
    (k : (Scheme.Modules.pullback g).obj P ⟶ Q)
    (hP : P.IsQuasicoherent) (hQ : Q.IsQuasicoherent)
    (hbc : SectionBaseChange ((pullbackPushforwardAdjunction g).homEquiv P Q k) h) :
    IsIso ((restrictFunctor (targetChart hW)).map k) := by
  let p := g.appLE U W h
  let l := chartComparison hU hW h k
  let : Algebra Γ(X, U) Γ(Y, W) := p.hom.toAlgebra
  let e := (affineSectionEquiv P hU).baseChange Γ(X, U) Γ(Y, W)
    ≪≫ₗ hbc.choose ≪≫ₗ (affineSectionEquiv Q hW).symm
  let : P.IsQuasicoherent := hP
  let : Q.IsQuasicoherent := hQ
  have : IsIso l := affine_comparison_isIso p l inferInstance inferInstance e (by
    intro m
    apply (affineSectionEquiv Q hW).injective
    change (affineSectionEquiv Q hW) (e (1 ⊗ₜ m)) = _
    simp only [e, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
      LinearEquiv.baseChange_tmul, hbc.choose_spec]
    exact (chartComparison_section hU hW h k m).symm)
  change IsIso ((chartPullbackIso hU hW h).hom.app P ≫
    (restrictFunctor (targetChart hW)).map k) at this
  exact IsIso.of_isIso_comp_left ((chartPullbackIso hU hW h).hom.app P) _


end AffineComparison

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_of_affine_restrictions {Y : Scheme.{u}} {P Q : Y.Modules}
    (k : P ⟶ Q)
    (local_iso : ∀ y : Y, ∃ (W : Y.Opens) (hW : IsAffineOpen W), y ∈ W ∧
      IsIso ((Scheme.Modules.restrictFunctor hW.fromSpec).map k)) :
    IsIso k := by
  let F : Y.Modules ⥤ TopCat.Sheaf Ab.{u} Y :=
    { obj := fun M => ⟨M.presheaf, M.isSheaf⟩
      map := fun k => ⟨k.mapPresheaf⟩ }
  have hstalk (y : Y) : IsIso ((TopCat.Presheaf.stalkFunctor Ab.{u} y).map (F.map k).hom) := by
    obtain ⟨W, hW, hy, hk⟩ := local_iso y
    have hrange : y ∈ Set.range hW.fromSpec := by
      rw [hW.range_fromSpec]
      exact hy
    obtain ⟨z, rfl⟩ := hrange
    let a := hW.fromSpec
    let G : (Spec Γ(Y, W)).Modules ⥤ Ab.{u} :=
      Scheme.Modules.toPresheaf _ ⋙ TopCat.Presheaf.stalkFunctor Ab.{u} z
    let H : Y.Modules ⥤ Ab.{u} :=
      Scheme.Modules.toPresheaf Y ⋙ TopCat.Presheaf.stalkFunctor Ab.{u} (a z)
    let e : Scheme.Modules.restrictFunctor a ⋙ G ≅ H :=
      Scheme.Modules.restrictStalkNatIso a z
    have h := e.hom.naturality k
    have h₁ : IsIso ((Scheme.Modules.restrictFunctor a ⋙ G).map k ≫ e.hom.app Q) := by
      change IsIso (G.map ((Scheme.Modules.restrictFunctor a).map k) ≫ e.hom.app Q)
      infer_instance
    rw [h] at h₁
    change IsIso (e.hom.app P ≫ (TopCat.Presheaf.stalkFunctor Ab.{u} (a z)).map (F.map k).hom)
      at h₁
    exact IsIso.of_isIso_comp_left (e.hom.app P) _
  have : IsIso (F.map k) := (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso _).2 hstalk
  have : IsIso ((Scheme.Modules.toPresheaf Y).map k) :=
    (TopCat.Sheaf.forget Ab.{u} Y).map_isIso (F.map k)
  exact isIso_of_reflects_iso k (Scheme.Modules.toPresheaf Y)

/-- The normalized comparison is invertible in every cartesian square,
conditional on the affine section and quasi-coherence identifications. -/
theorem base_change_conditional
    (affineSections : Specs.SchemeFoundations.QuasiCoherentDifferentials.affine_sections.{u})
    (quasicoherent : Specs.SchemeFoundations.QuasiCoherentDifferentials.quasicoherent.{u}) :
    base_change.{u} := by
  intro X Y S T g f' f i pb
  obtain ⟨k, hk⟩ := exists_comparison pb.w
  have hkIso : IsIso k := by
    apply isIso_of_affine_restrictions k
    intro y
    obtain ⟨c, hc, _, _, _⟩ := Chart.exists_refinement pb
      (Opens.mem_top (g y)) (Opens.mem_top (f (g y))) (Opens.mem_top (f' y))
    refine ⟨c.openSet g f', c.affine pb, hc, ?_⟩
    let adj := Scheme.Modules.pullbackPushforwardAdjunction g
    let τ := adj.homEquiv (relativeDifferentials f) (relativeDifferentials f') k
    have hτ (U : X.Opens) (b : Γ(X, U)) :
        τ.app U ((relativeDifferential f).d b) = (relativeDifferential f').d (g.app U b) := by
      have hh := adj.homEquiv_unit (relativeDifferentials f) (relativeDifferentials f') k
      have he := congrArg (fun t => t.app U
        (show Γ(relativeDifferentials f, U) from (relativeDifferential f).d b)) hh
      exact he.trans (hk U b)
    exact isIso_restrict_of_section_base_change c.source_affine (c.affine pb)
      inf_le_left k (quasicoherent f) (quasicoherent f')
        (chart_section_base_change affineSections pb c τ hτ)
  exact ⟨@asIso _ _ _ _ k hkIso, hk⟩

end
end SchemeFoundations.BaseChangeDifferentials

universe v8_closure_ceab5f8742655619_u0
theorem _root_.«SchemeFoundations».«BaseChangeDifferentials».«affine_tensor_comparison» : _root_.«Specs».«SchemeFoundations».«BaseChangeDifferentials».«affine_tensor_comparison».{v8_closure_ceab5f8742655619_u0} :=
  @_root_.«SchemeFoundations».«BaseChangeDifferentials».«affine_tensor_comparison_conditional».{v8_closure_ceab5f8742655619_u0}
theorem _root_.«SchemeFoundations».«BaseChangeDifferentials».«base_change» : _root_.«Specs».«SchemeFoundations».«BaseChangeDifferentials».«base_change».{v8_closure_ceab5f8742655619_u0} :=
  @_root_.«SchemeFoundations».«BaseChangeDifferentials».«base_change_conditional».{v8_closure_ceab5f8742655619_u0} (@_root_.«SchemeFoundations».«QuasiCoherentDifferentials».«affine_sections».{v8_closure_ceab5f8742655619_u0}) (@_root_.«SchemeFoundations».«QuasiCoherentDifferentials».«quasicoherent».{v8_closure_ceab5f8742655619_u0})
