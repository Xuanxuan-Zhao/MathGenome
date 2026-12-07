import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.AssociatedAffineSheaves
import Mathlib.RingTheory.Localization.BaseChange

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open PrimeSpectrum (basicOpen)
open scoped TensorProduct ModuleCat.Algebra

universe u

namespace SchemeFoundations.AssociatedAffineSheaves

open Specs.SchemeFoundations.AssociatedAffineSheaves
  hiding moduleFunctor algebraSheaf module_coordinates module_restriction module_germ
    module_morphisms algebra_coordinates algebra_compatibility algebra_morphisms
    algebra_functorial module_pullback algebra_pullback module_stalk_tensor algebra_stalk_tensor

noncomputable section

set_option linter.style.haveILetI false

def moduleFunctor : moduleFunctorType.{u} := tilde.functor

abbrev algebraSheaf : algebraSheafType.{u} :=
  Specs.SchemeFoundations.AssociatedAffineSheaves.algebraSheaf


theorem module_coordinates : Specs.SchemeFoundations.AssociatedAffineSheaves.module_coordinates.{u} := by
  intro R M
  exact ⟨inferInstance, fun _ => inferInstance, fun _ => inferInstance⟩

theorem module_restriction : Specs.SchemeFoundations.AssociatedAffineSheaves.module_restriction.{u} := by
  intro R M f g h
  exact tilde.toOpen_res _ _ _ _

theorem module_germ : Specs.SchemeFoundations.AssociatedAffineSheaves.module_germ.{u} := by
  intro R M f p hp m
  change (tilde M).presheaf.germ (basicOpen f) p hp (tilde.toOpen M (basicOpen f) m) =
    (tilde M).presheaf.germ ⊤ p trivial (tilde.toOpen M ⊤ m)
  exact ((tilde M).presheaf.germ_res_apply (homOfLE le_top) p hp (tilde.toOpen M ⊤ m))

set_option backward.isDefEq.respectTransparency false in
theorem module_morphisms : Specs.SchemeFoundations.AssociatedAffineSheaves.module_morphisms.{u} := by
  intro R M N φ
  let a := (tilde.fullyFaithfulFunctor (R := R)).preimage φ
  have ha : (tilde.functor R).map a = φ := (tilde.fullyFaithfulFunctor (R := R)).map_preimage φ
  have hglobal : a = (tilde.isoTop M).hom ≫ moduleSpecΓFunctor.map φ ≫
      (tilde.isoTop N).inv := by
    rw [← ha]
    change a = tilde.toOpen M ⊤ ≫ (modulesSpecToSheaf.map (tilde.map a)).hom.app (op ⊤) ≫ _
    rw [tilde.toOpen_map_app_assoc]
    change a = a ≫ (tilde.isoTop N).hom ≫ (tilde.isoTop N).inv
    rw [Iso.hom_inv_id, Category.comp_id]
  exact ⟨a, ⟨ha, hglobal⟩, fun _ hb => hb.2.trans hglobal.symm⟩

private theorem algebra_open_localization (R : CommRingCat.{u}) (B : Under R) (f : R) :
    letI := (algebraToOpen B (basicOpen f)).hom.toAlgebra
    IsLocalization.Away (B.hom f) ((algebraSheaf R B).right.presheaf.obj (op (basicOpen f))) := by
  letI := (algebraToOpen B (basicOpen f)).hom.toAlgebra
  let V := basicOpen (B.hom f)
  have h : IsLocalization.Away (B.hom f) ((Spec.structureSheaf B.right).presheaf.obj (op V)) :=
    inferInstanceAs (IsLocalization.Away (B.hom f)
      ((Spec.structureSheaf B.right).presheaf.obj (op (basicOpen (B.hom f)))))
  have h' := (isLocalization_iff (Submonoid.powers (B.hom f))
    ((Spec.structureSheaf B.right).presheaf.obj (op V))).1 h
  exact (isLocalization_iff _ _).2 h'

set_option backward.isDefEq.respectTransparency false in
theorem algebra_compatibility : Specs.SchemeFoundations.AssociatedAffineSheaves.algebra_compatibility.{u} := by
  intro R B
  refine ⟨?_, ?_, ?_⟩
  · intro U V i
    simp only [algebraToOpen, Category.assoc, ← Functor.map_comp, ← op_comp]
    rfl
  · intro U p hp
    simp only [algebraToOpen, algebraToStalk, Category.assoc, TopCat.Presheaf.Γgerm]
    rw [TopCat.Presheaf.germ_res]
  · exact Scheme.ΓSpecIso_inv_naturality B.hom

set_option backward.isDefEq.respectTransparency false in
private theorem algebra_stalk_localization (R : CommRingCat.{u}) (B : Under R)
    (p : PrimeSpectrum R) :
    letI := (algebraToStalk B p).hom.toAlgebra
    IsLocalization (p.asIdeal.primeCompl.map B.hom.hom) ((algebraSheaf R B).right.presheaf.stalk p) := by
  let F := (algebraSheaf R B).right.presheaf
  letI := (algebraToStalk B p).hom.toAlgebra
  have germ_const (U : (Spec R).Opens) (hp : p ∈ U) (b : B.right) :
      F.germ U p hp (algebraToOpen B U b) = algebraToStalk B p b :=
    congrArg (fun α : B.right ⟶ F.stalk p => α b) ((algebra_compatibility R B).2.1 U p hp)
  refine (isLocalization_iff _ _).2 ⟨?_, ?_, ?_⟩
  · rintro ⟨_, r, hr, rfl⟩
    have hp : p ∈ basicOpen r := (PrimeSpectrum.mem_basicOpen r p).2 hr
    letI := (algebraToOpen B (basicOpen r)).hom.toAlgebra
    letI := algebra_open_localization R B r
    change IsUnit (algebraToStalk B p (B.hom r))
    rw [← germ_const (basicOpen r) hp]
    exact (IsLocalization.Away.algebraMap_isUnit (S := F.obj (op (basicOpen r)))
      (B.hom r)).map (F.germ (basicOpen r) p hp).hom
  · intro z
    obtain ⟨_, hp, ⟨r, rfl⟩, s, rfl⟩ :=
      TopCat.Presheaf.exists_mem_germ_eq_of_isBasis PrimeSpectrum.isBasis_basic_opens F p z
    letI := (algebraToOpen B (basicOpen r)).hom.toAlgebra
    letI := algebra_open_localization R B r
    obtain ⟨⟨b, d⟩, hd⟩ := IsLocalization.surj (Submonoid.powers (B.hom r)) s
    obtain ⟨n, hn⟩ := d.property
    have hpow : r ^ n ∈ p.asIdeal.primeCompl :=
      p.asIdeal.primeCompl.pow_mem ((PrimeSpectrum.mem_basicOpen r p).1 hp) n
    refine ⟨⟨b, ⟨d, r ^ n, hpow, by simpa only [map_pow] using hn⟩⟩, ?_⟩
    change F.germ (basicOpen r) p hp s * algebraToStalk B p d = algebraToStalk B p b
    rw [← germ_const (basicOpen r) hp (d : B.right), ← germ_const (basicOpen r) hp b]
    exact (map_mul (F.germ (basicOpen r) p hp).hom s _).symm.trans
      (congrArg (F.germ (basicOpen r) p hp).hom hd)
  · intro x y hxy
    change F.germ ⊤ p trivial (algebraGlobal B x) =
      F.germ ⊤ p trivial (algebraGlobal B y) at hxy
    obtain ⟨_, hp, ⟨r, rfl⟩, _, _, heq⟩ :=
      TopCat.Presheaf.germ_eq_of_isBasis PrimeSpectrum.isBasis_basic_opens F p (U := ⊤) (V := ⊤) trivial trivial hxy
    letI := (algebraToOpen B (basicOpen r)).hom.toAlgebra
    letI := algebra_open_localization R B r
    have heq' : algebraMap B.right (F.obj (op (basicOpen r))) x =
        algebraMap B.right (F.obj (op (basicOpen r))) y := heq
    obtain ⟨d, hd⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers (B.hom r)) heq'
    obtain ⟨n, hn⟩ := d.property
    have hpow : r ^ n ∈ p.asIdeal.primeCompl :=
      p.asIdeal.primeCompl.pow_mem ((PrimeSpectrum.mem_basicOpen r p).1 hp) n
    exact ⟨⟨d, r ^ n, hpow, by simpa only [map_pow] using hn⟩, hd⟩

theorem algebra_coordinates : Specs.SchemeFoundations.AssociatedAffineSheaves.algebra_coordinates.{u} := by
  intro R B
  exact ⟨inferInstanceAs (IsIso (Scheme.ΓSpecIso B.right).inv),
    algebra_open_localization R B, algebra_stalk_localization R B⟩

set_option backward.isDefEq.respectTransparency false in
private def modulePushforwardΓ {R S : CommRingCat.{u}} (f : R ⟶ S) :
    Scheme.Modules.pushforward (Spec.map f) ⋙ moduleSpecΓFunctor ≅
      moduleSpecΓFunctor ⋙ ModuleCat.restrictScalars f.hom :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (pushforwardCompModulesSpecToSheafIso f)
      (TopCat.Sheaf.forget _ _ ⋙ (evaluation _ _).obj (op ⊤)) ≪≫
    NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by simp; rfl)

/-- Pullback along an affine ring map is extension of scalars for associated modules. -/
def modulePullbackComparison : moduleBaseChangeIsoType.{u} :=
  fun R S f =>
    (conjugateIsoEquiv
      ((ModuleCat.extendRestrictScalarsAdj f.hom).comp (tilde.adjunction (R := S)))
      ((tilde.adjunction (R := R)).comp (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map f)))).symm
      (modulePushforwardΓ f).symm

set_option backward.isDefEq.respectTransparency false in
theorem module_pullback : Specs.SchemeFoundations.AssociatedAffineSheaves.module_pullback.{u} := by
  refine ⟨modulePullbackComparison, ?_⟩
  intro R S f M m
  let a := Scheme.Modules.pullbackPushforwardAdjunction (Spec.map f)
  let b := ModuleCat.extendRestrictScalarsAdj f.hom
  let c := tilde.adjunction (R := R)
  let d := tilde.adjunction (R := S)
  have h := unit_conjugateEquiv_symm (b.comp d) (c.comp a) (modulePushforwardΓ f).inv M
  have hm := congrArg (fun α : M ⟶ _ => α m) h
  change (a.homEquiv _ _ ((modulePullbackComparison R S f).hom.app M)).app ⊤
      (tilde.toOpen M ⊤ m) =
    tilde.toOpen ((ModuleCat.extendScalars f.hom).obj M) ⊤
      (ModuleCat.ExtendRestrictScalarsAdj.Unit.map f.hom (X := M) m)
  rw [a.homEquiv_unit]
  exact hm.symm

private def algebraNumerator {R : CommRingCat.{u}} {B : Under R}
    {F : AlgebraSheaves (Spec R)} (a : B ⟶ (algebraΓ R).obj F) (U : (Spec R).Opens) :
    B.right ⟶ F.right.presheaf.obj (op U) :=
  a.right ≫ F.right.presheaf.map U.leTop.op

set_option backward.isDefEq.respectTransparency false in
private theorem algebraNumerator_base {R : CommRingCat.{u}} {B : Under R}
    {F : AlgebraSheaves (Spec R)} (a : B ⟶ (algebraΓ R).obj F) (U : (Spec R).Opens) :
    B.hom ≫ algebraNumerator a U =
      CommRingCat.ofHom (algebraMap R ((Spec.structureSheaf R).presheaf.obj (op U))) ≫
        F.hom.hom.app (op U) := by
  rw [algebraNumerator, ← Category.assoc, Under.w a]
  change ((Scheme.ΓSpecIso R).inv ≫ F.hom.hom.app (op ⊤)) ≫ F.right.presheaf.map U.leTop.op =
    ((Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.map U.leTop.op) ≫ F.hom.hom.app (op U)
  simp only [Category.assoc]
  congr 1
  exact (F.hom.hom.naturality U.leTop.op).symm

set_option backward.isDefEq.respectTransparency false in
private theorem algebraNumerator_unit {R : CommRingCat.{u}} {B : Under R}
    {F : AlgebraSheaves (Spec R)} (a : B ⟶ (algebraΓ R).obj F) (f : R) :
    IsUnit ((algebraNumerator a (basicOpen f)).hom (B.hom f)) := by
  have hf := congrArg (fun k : R ⟶ _ => k f) (algebraNumerator_base a (basicOpen f))
  change IsUnit ((algebraNumerator a (basicOpen f)) (B.hom f))
  rw [show (algebraNumerator a (basicOpen f)) (B.hom f) =
    F.hom.hom.app (op (basicOpen f))
      (algebraMap R ((Spec.structureSheaf R).presheaf.obj (op (basicOpen f))) f) from hf]
  exact (IsLocalization.Away.algebraMap_isUnit
    (S := (Spec.structureSheaf R).presheaf.obj (op (basicOpen f))) f).map
      (F.hom.hom.app (op (basicOpen f))).hom

set_option backward.isDefEq.respectTransparency false in
private def algebraBasisMap {R : CommRingCat.{u}} {B : Under R}
    {F : AlgebraSheaves (Spec R)} (a : B ⟶ (algebraΓ R).obj F) (f : R) :
    (algebraSheaf R B).right.presheaf.obj (op (basicOpen f)) ⟶
      F.right.presheaf.obj (op (basicOpen f)) := by
  letI := (algebraToOpen B (basicOpen f)).hom.toAlgebra
  letI := algebra_open_localization R B f
  exact CommRingCat.ofHom (IsLocalization.Away.lift (B.hom f)
    (S := (algebraSheaf R B).right.presheaf.obj (op (basicOpen f))) (algebraNumerator_unit a f))

set_option backward.isDefEq.respectTransparency false in
private theorem algebraBasisMap_const {R : CommRingCat.{u}} {B : Under R}
    {F : AlgebraSheaves (Spec R)} (a : B ⟶ (algebraΓ R).obj F) (f : R) :
    algebraToOpen B (basicOpen f) ≫ algebraBasisMap a f = algebraNumerator a (basicOpen f) := by
  apply CommRingCat.hom_ext
  letI := (algebraToOpen B (basicOpen f)).hom.toAlgebra
  letI := algebra_open_localization R B f
  unfold algebraBasisMap
  exact IsLocalization.Away.lift_comp _ (algebraNumerator_unit a f)

set_option backward.isDefEq.respectTransparency false in
private theorem algebraBasisMap_ext {R : CommRingCat.{u}} {B : Under R} (f : R)
    {C : CommRingCat.{u}}
    {g h : (algebraSheaf R B).right.presheaf.obj (op (basicOpen f)) ⟶ C}
    (w : algebraToOpen B (basicOpen f) ≫ g = algebraToOpen B (basicOpen f) ≫ h) : g = h := by
  letI := (algebraToOpen B (basicOpen f)).hom.toAlgebra
  letI := algebra_open_localization R B f
  exact CommRingCat.hom_ext (IsLocalization.ringHom_ext (Submonoid.powers (B.hom f))
    (congrArg CommRingCat.Hom.hom w))

set_option backward.isDefEq.respectTransparency false in
private def algebraBasisNat {R : CommRingCat.{u}} {B : Under R}
    {F : AlgebraSheaves (Spec R)} (a : B ⟶ (algebraΓ R).obj F) :
    (inducedFunctor (fun f : R => (basicOpen f : (Spec R).Opens))).op ⋙
      (algebraSheaf R B).right.presheaf ⟶
    (inducedFunctor (fun f : R => (basicOpen f : (Spec R).Opens))).op ⋙ F.right.presheaf where
  app f := algebraBasisMap a f.unop
  naturality f g i := by
    let j := (inducedFunctor (fun f : R => (basicOpen f : (Spec R).Opens))).map i.unop
    change (algebraSheaf R B).right.presheaf.map j.op ≫ algebraBasisMap a g.unop =
      algebraBasisMap a f.unop ≫ F.right.presheaf.map j.op
    apply algebraBasisMap_ext f.unop
    rw [← Category.assoc, (algebra_compatibility R B).1]
    change algebraToOpen B (basicOpen g.unop) ≫ algebraBasisMap a g.unop =
      (algebraToOpen B (basicOpen f.unop) ≫ algebraBasisMap a f.unop) ≫
        F.right.presheaf.map j.op
    rw [algebraBasisMap_const, algebraBasisMap_const]
    simp only [algebraNumerator, Category.assoc, ← Functor.map_comp, ← op_comp]
    rfl

private def algebraLiftPresheaf {R : CommRingCat.{u}} {B : Under R}
    {F : AlgebraSheaves (Spec R)} (a : B ⟶ (algebraΓ R).obj F) :
    (algebraSheaf R B).right.presheaf ⟶ F.right.presheaf :=
  TopCat.Sheaf.restrictHomEquivHom _ _ PrimeSpectrum.isBasis_basic_opens (algebraBasisNat a)

set_option backward.isDefEq.respectTransparency false in
private theorem algebraLiftPresheaf_const {R : CommRingCat.{u}} {B : Under R}
    {F : AlgebraSheaves (Spec R)} (a : B ⟶ (algebraΓ R).obj F) (f : R) :
    algebraToOpen B (basicOpen f) ≫ (algebraLiftPresheaf a).app (op (basicOpen f)) =
      algebraNumerator a (basicOpen f) := by
  rw [algebraLiftPresheaf, TopCat.Sheaf.extend_hom_app]
  exact algebraBasisMap_const a f

private def algebraGlobalUnder {R : CommRingCat.{u}} (B : Under R) :
    B ⟶ (algebraΓ R).obj (algebraSheaf R B) :=
  Under.homMk (algebraGlobal B) (algebra_compatibility R B).2.2

set_option backward.isDefEq.respectTransparency false in
private def algebraLift {R : CommRingCat.{u}} {B : Under R}
    {F : AlgebraSheaves (Spec R)} (a : B ⟶ (algebraΓ R).obj F) :
    algebraSheaf R B ⟶ F := by
  refine Under.homMk ⟨algebraLiftPresheaf a⟩ ?_
  apply CategoryTheory.Sheaf.hom_ext
  apply TopCat.Sheaf.hom_ext _ _ PrimeSpectrum.isBasis_basic_opens
  intro f
  change (algebraSheaf R B).hom.hom.app (op (basicOpen f)) ≫
    (algebraLiftPresheaf a).app (op (basicOpen f)) = F.hom.hom.app (op (basicOpen f))
  apply CommRingCat.hom_ext
  letI : Algebra R ((Spec R).sheaf.presheaf.obj (op (basicOpen f))) :=
    inferInstanceAs (Algebra R ((Spec.structureSheaf R).presheaf.obj (op (basicOpen f))))
  letI : IsLocalization.Away f ((Spec R).sheaf.presheaf.obj (op (basicOpen f))) :=
    inferInstanceAs (IsLocalization.Away f ((Spec.structureSheaf R).presheaf.obj (op (basicOpen f))))
  apply IsLocalization.ringHom_ext (Submonoid.powers f)
  let u := CommRingCat.ofHom (algebraMap R ((Spec.structureSheaf R).presheaf.obj (op (basicOpen f))))
  suffices w : u ≫ (algebraSheaf R B).hom.hom.app (op (basicOpen f)) ≫
      (algebraLiftPresheaf a).app (op (basicOpen f)) =
      u ≫ F.hom.hom.app (op (basicOpen f)) by
    exact congrArg CommRingCat.Hom.hom w
  rw [← Category.assoc, ← algebraNumerator_base (algebraGlobalUnder B), ← algebraNumerator_base a]
  change (B.hom ≫ algebraToOpen B (basicOpen f)) ≫ _ = B.hom ≫ algebraNumerator a (basicOpen f)
  rw [Category.assoc, algebraLiftPresheaf_const]

set_option backward.isDefEq.respectTransparency false in
private theorem algebraLift_global {R : CommRingCat.{u}} {B : Under R}
    {F : AlgebraSheaves (Spec R)} (a : B ⟶ (algebraΓ R).obj F) :
    algebraGlobal B ≫ ((algebraΓ R).map (algebraLift a)).right = a.right := by
  change algebraGlobal B ≫ (algebraLiftPresheaf a).app (op ⊤) = a.right
  have h := algebraLiftPresheaf_const a (1 : R)
  rw [PrimeSpectrum.basicOpen_one] at h
  have ht : (⊤ : (Spec R).Opens).leTop.op = 𝟙 _ := Subsingleton.elim _ _
  unfold algebraToOpen algebraNumerator at h
  rw [ht] at h
  let U : (Spec R).Opens := ⊤
  change (algebraGlobal B ≫ (algebraSheaf R B).right.presheaf.map (𝟙 (op U))) ≫
    (algebraLiftPresheaf a).app (op U) = a.right ≫ F.right.presheaf.map (𝟙 (op U)) at h
  rw [(algebraSheaf R B).right.presheaf.map_id, F.right.presheaf.map_id] at h
  exact ((Category.comp_id (algebraGlobal B)).symm ▸ h).trans (Category.comp_id a.right)

set_option backward.isDefEq.respectTransparency false in
private theorem algebraHom_ext {R : CommRingCat.{u}} {B : Under R}
    {F : AlgebraSheaves (Spec R)} {t s : algebraSheaf R B ⟶ F}
    (h : algebraGlobal B ≫ ((algebraΓ R).map t).right =
      algebraGlobal B ≫ ((algebraΓ R).map s).right) : t = s := by
  apply Under.UnderMorphism.ext
  apply CategoryTheory.Sheaf.hom_ext
  apply TopCat.Sheaf.hom_ext _ _ PrimeSpectrum.isBasis_basic_opens
  intro f
  apply algebraBasisMap_ext f
  change algebraGlobal B ≫ (algebraSheaf R B).right.presheaf.map (basicOpen f).leTop.op ≫
      t.right.hom.app (op (basicOpen f)) =
    algebraGlobal B ≫ (algebraSheaf R B).right.presheaf.map (basicOpen f).leTop.op ≫
      s.right.hom.app (op (basicOpen f))
  have ht := t.right.hom.naturality (basicOpen f).leTop.op
  have hs := s.right.hom.naturality (basicOpen f).leTop.op
  rw [ht, hs, ← Category.assoc, ← Category.assoc]
  let i : op (⊤ : (Spec R).Opens) ⟶ op (basicOpen f : (Spec R).Opens) :=
    (homOfLE le_top).op
  exact congrArg (fun k : B.right ⟶ F.right.presheaf.obj (op ⊤) =>
    k ≫ F.right.presheaf.map i) h

theorem algebra_morphisms : Specs.SchemeFoundations.AssociatedAffineSheaves.algebra_morphisms.{u} := by
  intro R B F a
  exact ⟨algebraLift a, algebraLift_global a, fun t ht =>
    algebraHom_ext (ht.trans (algebraLift_global a).symm)⟩

set_option backward.isDefEq.respectTransparency false in
def algebraFunctor (R : CommRingCat.{u}) : Under R ⥤ AlgebraSheaves (Spec R) where
  obj := algebraSheaf R
  map {B C} g := algebraLift (g ≫ algebraGlobalUnder C)
  map_id B := by
    apply algebraHom_ext
    rw [algebraLift_global]
    simp [algebraGlobalUnder]
  map_comp {B C D} g h := by
    apply algebraHom_ext
    rw [algebraLift_global, Functor.map_comp]
    simp only [Under.comp_right]
    rw [← Category.assoc, algebraLift_global]
    simp only [Under.comp_right, Category.assoc]
    change g.right ≫ h.right ≫ algebraGlobal D =
      g.right ≫ algebraGlobal C ≫ ((algebraΓ R).map (algebraLift (h ≫ algebraGlobalUnder D))).right
    rw [algebraLift_global]
    rfl

theorem algebra_functorial : Specs.SchemeFoundations.AssociatedAffineSheaves.algebra_functorial.{u} := by
  refine ⟨algebraFunctor, fun _ _ => Iso.refl _, ?_⟩
  intro R B C g
  have h : (Iso.refl ((algebraFunctor R).obj B)).inv ≫ (algebraFunctor R).map g ≫
      (Iso.refl ((algebraFunctor R).obj C)).hom = (algebraFunctor R).map g := by simp
  change algebra_map_type R B C g
    ((Iso.refl ((algebraFunctor R).obj B)).inv ≫ (algebraFunctor R).map g ≫
      (Iso.refl ((algebraFunctor R).obj C)).hom)
  exact h.symm ▸ (algebraLift_global (g ≫ algebraGlobalUnder C) :
    algebra_map_type R B C g ((algebraFunctor R).map g))

open TensorProduct in
set_option backward.isDefEq.respectTransparency false in
theorem module_stalk_tensor : Specs.SchemeFoundations.AssociatedAffineSheaves.module_stalk_tensor.{u} := by
  intro R S f M q
  let p := contracted f q
  let P := Localization.AtPrime p.asIdeal
  let Q := Localization.AtPrime q.asIdeal
  letI : Algebra R S := f.hom.toAlgebra
  letI : Algebra P Q := (localMap f q).toAlgebra
  letI : Algebra R Q := ((algebraMap S Q).comp f.hom).toAlgebra
  letI : Module R Q := Algebra.toModule
  letI : Module S Q := Algebra.toModule
  letI : Module P Q := Algebra.toModule
  letI : Module Q Q := Algebra.toModule
  letI : SMul R Q := Algebra.toSMul
  letI : SMul S Q := Algebra.toSMul
  letI : SMul P Q := Algebra.toSMul
  letI : SMul Q Q := Algebra.toSMul
  haveI : IsScalarTower R Q Q := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower S Q Q := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower P Q Q := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower R S Q := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower R P Q := IsScalarTower.of_algebraMap_eq fun r =>
    (Localization.localRingHom_to_map p.asIdeal q.asIdeal f.hom rfl r).symm
  let e₁ := LocalizedModule.equivTensorProduct q.asIdeal.primeCompl (S ⊗[R] M)
  let e₂ := AlgebraTensorModule.cancelBaseChange R S Q Q M
  let e₃ := AlgebraTensorModule.cancelBaseChange R P Q Q M
  let e₄ := AlgebraTensorModule.congr (R := P) (A := Q) (M := Q) (P := Q) (LinearEquiv.refl Q Q)
    (LocalizedModule.equivTensorProduct p.asIdeal.primeCompl M).symm
  refine ⟨e₁.trans (e₂.trans (e₃.symm.trans e₄)), fun s m => ?_⟩
  change e₄ (e₃.symm (e₂ (e₁ (LocalizedModule.mkLinearMap _ _ (s ⊗ₜ[R] m))))) = _
  have h₁ : e₁ (LocalizedModule.mkLinearMap _ _ (s ⊗ₜ[R] m)) = (1 : Q) ⊗ₜ[S] (s ⊗ₜ[R] m) :=
    ((e₁.symm_apply_eq).mp (LocalizedModule.equivTensorProduct_symm_apply_tmul_one _ _)).symm
  have h₂ : e₂ (1 ⊗ₜ[S] (s ⊗ₜ[R] m)) = (algebraMap S Q s) ⊗ₜ[R] m := by
    dsimp only [e₂]
    rw [AlgebraTensorModule.cancelBaseChange_tmul, Algebra.smul_def, mul_one]
  have h₃ : e₃.symm (algebraMap S Q s ⊗ₜ[R] m) =
      algebraMap S Q s ⊗ₜ[P] (1 ⊗ₜ[R] m) :=
    AlgebraTensorModule.cancelBaseChange_symm_tmul R P Q _ _
  rw [h₁, h₂, h₃]
  dsimp only [e₄]
  rw [AlgebraTensorModule.congr_tmul]
  exact congrArg (fun m' : LocalizedModule p.asIdeal.primeCompl M =>
    algebraMap S Q s ⊗ₜ[P] m') (LocalizedModule.equivTensorProduct_symm_apply_tmul_one _ _)

set_option backward.isDefEq.respectTransparency false in
private theorem localizedAlgebra_isLocalization {R : Type u} [CommRing R]
    (s : Submonoid R) (B : Type u) [CommRing B] [Algebra R B] :
    letI : Algebra B (LocalizedModule s B) := LocalizedModule.numeratorRingHom.toAlgebra
    IsLocalization (s.map (algebraMap R B)) (LocalizedModule s B) := by
  letI : Algebra B (LocalizedModule s B) := LocalizedModule.numeratorRingHom.toAlgebra
  haveI : IsScalarTower R B (LocalizedModule s B) := IsScalarTower.of_algebraMap_eq' rfl
  let φ := (IsScalarTower.toAlgHom R B (LocalizedModule s B)).toLinearMap
  have h := (isLocalizedModule_iff s (LocalizedModule.mkLinearMap s B)).1
    (inferInstance : IsLocalizedModule s (LocalizedModule.mkLinearMap s B))
  exact isLocalizedModule_iff_isLocalization.mp ((isLocalizedModule_iff s φ).2 h)

set_option backward.isDefEq.respectTransparency false in
private def localizedAlgebraTensor {R : Type u} [CommRing R] (s : Submonoid R)
    (B : Type u) [CommRing B] [Algebra R B] :
    letI := LocalizedModule.algebraOfIsLocalization (S := s) (Localization s) (A := B)
    Localization s ⊗[R] B ≃ₐ[Localization s] LocalizedModule s B := by
  letI := LocalizedModule.algebraOfIsLocalization (S := s) (Localization s) (A := B)
  letI : Algebra B (LocalizedModule s B) := LocalizedModule.numeratorRingHom.toAlgebra
  haveI : IsScalarTower R B (LocalizedModule s B) := IsScalarTower.of_algebraMap_eq' rfl
  letI : Algebra.IsPushout R (Localization s) B (LocalizedModule s B) := by
    constructor
    let φ := (IsScalarTower.toAlgHom R B (LocalizedModule s B)).toLinearMap
    haveI : IsLocalizedModule s φ :=
      isLocalizedModule_iff_isLocalization.mpr (localizedAlgebra_isLocalization s B)
    exact @IsLocalizedModule.isBaseChange R _ s (Localization s) _ _ _
      B _ _ (LocalizedModule s B) _ _ Algebra.toModule _ φ inferInstance
  exact Algebra.IsPushout.equiv R (Localization s) B (LocalizedModule s B)

set_option backward.isDefEq.respectTransparency false in
private theorem localizedAlgebraTensor_one_tmul {R : Type u} [CommRing R] (s : Submonoid R)
    (B : Type u) [CommRing B] [Algebra R B] (b : B) :
    localizedAlgebraTensor s B (1 ⊗ₜ[R] b) = LocalizedModule.mkLinearMap s B b := by
  unfold localizedAlgebraTensor
  rw [Algebra.IsPushout.equiv_tmul, map_one, one_mul]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem algebra_stalk_tensor : Specs.SchemeFoundations.AssociatedAffineSheaves.algebra_stalk_tensor.{u} := by
  intro R S f B q
  let p := contracted f q
  let P := Localization.AtPrime p.asIdeal
  let Q := Localization.AtPrime q.asIdeal
  letI : Algebra R S := f.hom.toAlgebra
  letI : Algebra P Q := (localMap f q).toAlgebra
  letI : Algebra R Q := ((algebraMap S Q).comp f.hom).toAlgebra
  letI : Module R Q := Algebra.toModule
  letI : Module S Q := Algebra.toModule
  letI : Module P Q := Algebra.toModule
  letI : Module Q Q := Algebra.toModule
  letI : SMul R Q := Algebra.toSMul
  letI : SMul S Q := Algebra.toSMul
  letI : SMul P Q := Algebra.toSMul
  letI : SMul Q Q := Algebra.toSMul
  haveI : IsScalarTower R Q Q := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower S Q Q := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower P Q Q := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower R S Q := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower R P Q := IsScalarTower.of_algebraMap_eq fun r =>
    (Localization.localRingHom_to_map p.asIdeal q.asIdeal f.hom rfl r).symm
  letI : Algebra P (LocalizedModule p.asIdeal.primeCompl B.right) :=
    LocalizedModule.algebraOfIsLocalization P
  letI : Algebra Q (LocalizedModule q.asIdeal.primeCompl (S ⊗[R] B.right)) :=
    LocalizedModule.algebraOfIsLocalization Q
  letI : Module P (LocalizedModule p.asIdeal.primeCompl B.right) := Algebra.toModule
  letI : Module Q (LocalizedModule q.asIdeal.primeCompl (S ⊗[R] B.right)) := Algebra.toModule
  let e₁ := localizedAlgebraTensor q.asIdeal.primeCompl (S ⊗[R] B.right)
  let e₂ := Algebra.TensorProduct.cancelBaseChange R S Q Q B.right
  let e₃ := Algebra.TensorProduct.cancelBaseChange R P Q Q B.right
  let e₄ := Algebra.TensorProduct.congr (AlgEquiv.refl (R := Q) (A₁ := Q))
    (localizedAlgebraTensor p.asIdeal.primeCompl B.right)
  refine ⟨e₁.symm.trans (e₂.trans (e₃.symm.trans e₄)), fun s b => ?_⟩
  change e₄ (e₃.symm (e₂ (e₁.symm (LocalizedModule.mkLinearMap _ _ (s ⊗ₜ[R] b))))) = _
  have h₁ : e₁ (1 ⊗ₜ[S] (s ⊗ₜ[R] b)) = LocalizedModule.mkLinearMap _ _ (s ⊗ₜ[R] b) :=
    localizedAlgebraTensor_one_tmul q.asIdeal.primeCompl _ _
  rw [← h₁, AlgEquiv.symm_apply_apply]
  have h₂ : e₂ (1 ⊗ₜ[S] (s ⊗ₜ[R] b)) = (algebraMap S Q s) ⊗ₜ[R] b := by
    dsimp only [e₂]
    rw [Algebra.TensorProduct.cancelBaseChange_tmul, Algebra.smul_def, mul_one]
  have h₃ : e₃.symm (algebraMap S Q s ⊗ₜ[R] b) =
      algebraMap S Q s ⊗ₜ[P] (1 ⊗ₜ[R] b) :=
    Algebra.TensorProduct.cancelBaseChange_symm_tmul R P Q Q B.right _ _
  rw [h₂, h₃]
  change (Algebra.TensorProduct.map (AlgHom.id Q Q)
    (localizedAlgebraTensor p.asIdeal.primeCompl B.right).toAlgHom)
      (algebraMap S Q s ⊗ₜ[P] (1 ⊗ₜ[R] b)) = _
  rw [Algebra.TensorProduct.map_tmul]
  exact congrArg (fun b' : LocalizedModule p.asIdeal.primeCompl B.right => algebraMap S Q s ⊗ₜ[P] b')
    (localizedAlgebraTensor_one_tmul p.asIdeal.primeCompl B.right b)

set_option backward.isDefEq.respectTransparency false in
private def algebraAdjunction (R : CommRingCat.{u}) : algebraFunctor R ⊣ algebraΓ R :=
  Adjunction.mkOfHomEquiv {
    homEquiv B F := {
      toFun t := algebraGlobalUnder B ≫ (algebraΓ R).map t
      invFun := algebraLift
      left_inv t := algebraHom_ext (algebraLift_global _)
      right_inv a := Under.UnderMorphism.ext (algebraLift_global a) }
    homEquiv_naturality_left_symm {B C F} g a := by
      apply algebraHom_ext
      change algebraGlobal B ≫ ((algebraΓ R).map (algebraLift (g ≫ a))).right =
        algebraGlobal B ≫ ((algebraΓ R).map (algebraLift (g ≫ algebraGlobalUnder C) ≫ algebraLift a)).right
      rw [algebraLift_global, Functor.map_comp]
      simp only [Under.comp_right]
      rw [← Category.assoc, algebraLift_global]
      simp only [Under.comp_right, Category.assoc]
      rw [show (algebraGlobalUnder C).right = algebraGlobal C from rfl, algebraLift_global]
    homEquiv_naturality_right t k := by
      simp only [Equiv.coe_fn_mk, Functor.map_comp, Category.assoc] }

set_option backward.isDefEq.respectTransparency false in
private def algebraPushforwardΓ {R S : CommRingCat.{u}} (f : R ⟶ S) :
    algebraPushforward (Spec.map f) ⋙ algebraΓ R ≅ algebraΓ S ⋙ Under.map f :=
  NatIso.ofComponents (fun A => Under.isoMk (Iso.refl _) <| by
    change ((Scheme.ΓSpecIso R).inv ≫ ((Spec.map f).appTop ≫ A.hom.hom.app (op ⊤))) ≫ 𝟙 _ =
      f ≫ (Scheme.ΓSpecIso S).inv ≫ A.hom.hom.app (op ⊤)
    rw [Category.comp_id, Scheme.ΓSpecIso_inv_naturality_assoc]) <| by
    intro A B t
    apply Under.UnderMorphism.ext
    change t.right.hom.app (op ⊤) ≫ 𝟙 _ = 𝟙 _ ≫ t.right.hom.app (op ⊤)
    simp

private def algebraTensorAdj {R S : CommRingCat.{u}} (f : R ⟶ S) :
    letI := f.hom.toAlgebra
    CommRingCat.tensorProd R S ⊣ Under.map f :=
  letI := f.hom.toAlgebra
  (Under.mapPushoutAdj f).ofNatIsoLeft (CommRingCat.tensorProdIsoPushout R S).symm

set_option backward.isDefEq.respectTransparency false in
private theorem algebraTensorAdj_unit {R S : CommRingCat.{u}} (f : R ⟶ S) (B : Under R) (b : B.right) :
    letI := f.hom.toAlgebra
    ((algebraTensorAdj f).unit.app B).right b = (1 : S) ⊗ₜ[R] (b : B) := by
  letI := f.hom.toAlgebra
  change (Limits.pushout.inl B.hom f ≫ ((CommRingCat.tensorProdIsoPushout R S).inv.app B).right) b = _
  change (Limits.pushout.inl B.hom f ≫ ((CommRingCat.tensorProdIsoPushout R S).app B).inv.right) b = _
  rw [CommRingCat.tensorProdIsoPushout_app]
  exact congrArg (fun k : B.right ⟶ CommRingCat.of (S ⊗[R] B.right) => k b)
    (CommRingCat.pushout_inl_tensorProdObjIsoPushoutObj_inv_right (S := S) B)

/-- Pullback along an affine ring map is the tensor product for associated algebras. -/
def algebraPullbackComparison : algebraBaseChangeIsoType algebraFunctor.{u} :=
  fun R S f =>
    (conjugateIsoEquiv
      ((algebraTensorAdj f).comp (algebraAdjunction S))
      ((algebraAdjunction R).comp (algebraPullbackAdj (Spec.map f)))).symm
      (algebraPushforwardΓ f).symm

set_option backward.isDefEq.respectTransparency false in
theorem algebra_pullback : Specs.SchemeFoundations.AssociatedAffineSheaves.algebra_pullback.{u} := by
  refine ⟨algebraFunctor, fun _ _ => Iso.refl _, algebraPullbackComparison, ?_, ?_⟩
  · intro R B C g
    have h : (Iso.refl ((algebraFunctor R).obj B)).inv ≫ (algebraFunctor R).map g ≫
        (Iso.refl ((algebraFunctor R).obj C)).hom = (algebraFunctor R).map g := by simp
    change algebra_map_type R B C g
      ((Iso.refl ((algebraFunctor R).obj B)).inv ≫ (algebraFunctor R).map g ≫
        (Iso.refl ((algebraFunctor R).obj C)).hom)
    exact h.symm ▸ (algebraLift_global (g ≫ algebraGlobalUnder C) :
      algebra_map_type R B C g ((algebraFunctor R).map g))
  · intro R S f B b
    letI := f.hom.toAlgebra
    let a := algebraPullbackAdj (Spec.map f)
    let c := algebraAdjunction R
    let d := algebraAdjunction S
    let C := (CommRingCat.tensorProd R S).obj B
    have h := unit_conjugateEquiv_symm ((algebraTensorAdj f).comp d) (c.comp a)
      (algebraPushforwardΓ f).inv B
    have hm := congrArg (fun t : B ⟶ _ => t.right b) h
    have hcomp : (algebraPullback (Spec.map f)).map (𝟙 ((algebraFunctor R).obj B)) ≫
        (algebraPullbackComparison R S f).hom.app B ≫ 𝟙 _ =
        (algebraPullbackComparison R S f).hom.app B := by simp
    dsimp only
    erw [hcomp]
    change ((algebraΓ R).map (a.homEquiv _ _ ((algebraPullbackComparison R S f).hom.app B))).right
        (algebraGlobal B b) = algebraGlobal C ((1 : S) ⊗ₜ[R] (b : B))
    rw [a.homEquiv_unit]
    have hval := algebraTensorAdj_unit f B b
    change algebraGlobal C (((algebraTensorAdj f).unit.app B).right b) = _ at hm
    rw [← hval]
    exact hm.symm

theorem affine_stalk_map : Specs.SchemeFoundations.AssociatedAffineSheaves.affine_stalk_map.{u} := by
  intro R S f q
  exact Scheme.localRingHom_comp_stalkIso f q


theorem algebra_stalk_identification :
    Specs.SchemeFoundations.AssociatedAffineSheaves.algebra_stalk_identification.{u} := by
  intro R B p
  letI : Algebra B.right (LocalizedModule p.asIdeal.primeCompl B.right) :=
    LocalizedModule.numeratorRingHom.toAlgebra
  letI := (algebraToStalk B p).hom.toAlgebra
  haveI : IsLocalization (p.asIdeal.primeCompl.map B.hom.hom)
      (LocalizedModule p.asIdeal.primeCompl B.right) :=
    localizedAlgebra_isLocalization p.asIdeal.primeCompl B.right
  haveI := algebra_stalk_localization R B p
  let e := IsLocalization.algEquiv (p.asIdeal.primeCompl.map B.hom.hom)
    (LocalizedModule p.asIdeal.primeCompl B.right) ((algebraSheaf R B).right.presheaf.stalk p)
  exact ⟨e.toRingEquiv, e.commutes⟩

set_option backward.isDefEq.respectTransparency false in
theorem module_pullback_stalk : Specs.SchemeFoundations.AssociatedAffineSheaves.module_pullback_stalk.{u} := by
  obtain ⟨e, he⟩ := module_pullback
  refine ⟨e, ?_⟩
  intro R S f M q m
  let N := (ModuleCat.extendScalars f.hom).obj M
  let p := contracted f q
  let t := (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map f)).homEquiv _ _ ((e R S f).hom.app M)
  change (TopCat.Presheaf.stalkPushforward AddCommGrpCat.{u} (Spec.map f).base
      (moduleSheaf N).presheaf q)
    (((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (X := (Spec R : TopCat)) p).map t.mapPresheaf)
      ((moduleSheaf M).presheaf.germ ⊤ p trivial (tilde.toOpen M ⊤ m))) = _
  erw [TopCat.Presheaf.stalkFunctor_map_germ_apply,
    TopCat.Presheaf.stalkPushforward_germ_apply]
  have ht := he R S f M m
  change (moduleSheaf N).presheaf.germ ⊤ q trivial (t.app ⊤ (tilde.toOpen M ⊤ m)) = _
  erw [ht]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem algebra_pullback_stalk : Specs.SchemeFoundations.AssociatedAffineSheaves.algebra_pullback_stalk.{u} := by
  obtain ⟨F, e, i, -, hi⟩ := algebra_pullback
  refine ⟨F, e, i, ?_⟩
  intro R S f B q b
  letI := f.hom.toAlgebra
  let C := (CommRingCat.tensorProd R S).obj B
  let p := contracted f q
  let adj := algebraPullbackAdj (Spec.map f)
  let iB := (algebraPullback _).map (e R B).inv ≫ (i R S f).hom.app B ≫ (e S C).hom
  let t := adj.homEquiv _ _ iB
  change (TopCat.Presheaf.stalkPushforward CommRingCat.{u} (Spec.map f).base
      (algebraSheaf S C).right.presheaf q)
    (((TopCat.Presheaf.stalkFunctor CommRingCat.{u} (X := (Spec R : TopCat)) p).map t.right.hom)
      ((algebraSheaf R B).right.presheaf.germ ⊤ p trivial (algebraGlobal B b))) = _
  erw [TopCat.Presheaf.stalkFunctor_map_germ_apply,
    TopCat.Presheaf.stalkPushforward_germ_apply]
  have ht := hi R S f B b
  change (algebraSheaf S C).right.presheaf.germ ⊤ q trivial
    (((algebraΓ R).map t).right (algebraGlobal B b)) = _
  erw [ht]
  rfl

end

end SchemeFoundations.AssociatedAffineSheaves
