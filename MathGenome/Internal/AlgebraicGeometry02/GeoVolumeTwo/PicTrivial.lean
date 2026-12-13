import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperPerfectCohomologyModel
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteTwistPresentations
import MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.ArithmeticCohomologyBaseChange
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.SimpleModule.Basic
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.PicTrivial
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Av
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.RigidPic
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MODA02
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.OrderedCechComparison

universe u
noncomputable section
namespace GeoVolumeTwo.PicTrivial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000


/- A map of nonnegative complexes inducing an isomorphism on cohomology
identifies the degree-zero kernels. For the Čech target we also track the
augmentation, since we need the values of the resulting global sections. -/
section ZeroCycles
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open SchemeFoundations.ProperPerfectCohomologyModel
open Specs.SchemeFoundations.ProperPerfectCohomologyModel
open LinearAlgebraicGroups.Specs.OrderedCechComparison
open LinearAlgebraicGroups.OrderedCechComparison
open scoped TensorProduct
open private cechZeroCycleAugmentation from MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.OrderedCechComparison
section Cy
variable {R : Type u} [CommRing R]
abbrev CC (R : Type u) [CommRing R] := CochainComplex (ModuleCat.{u} R) ℤ

lemma cycles_iso_zero {K L : CC R} (f : K ⟶ L) [QuasiIso f]
    (hK : IsZero (K.X (-1))) (hL : IsZero (L.X (-1))) :
    IsIso (cyclesMap f 0) := by
  have : IsIso (K.homologyπ 0) := K.isIso_homologyπ (-1) 0 (by simp) (hK.eq_of_src _ _)
  have : IsIso (L.homologyπ 0) := L.isIso_homologyπ (-1) 0 (by simp) (hL.eq_of_src _ _)
  have : IsIso (cyclesMap f 0 ≫ L.homologyπ 0) := by
    rw [← homologyπ_naturality]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (L.homologyπ 0)

abbrev zeroKer (K : CC R) := LinearMap.ker (K.d 0 1).hom

def intoCycles (K : CC R) : ModuleCat.of R (zeroKer K) ≅ K.cycles 0 :=
  IsLimit.conePointUniqueUpToIso (ModuleCat.kernelIsLimit (K.d 0 1)) (K.cyclesIsKernel 0 1 (by simp))

lemma intoCycles_val (K : CC R) (z : zeroKer K) :
    K.iCycles 0 ((intoCycles K).hom z) = z.val :=
  ConcreteCategory.congr_hom ((K.cyclesIsKernel 0 1 (by simp)).fac (ModuleCat.kernelCone (K.d 0 1)) WalkingParallelPair.zero) z

lemma emb0 : intEmbedding.f 0 = (0 : ℤ) := by simp [intEmbedding]

variable {Y : Scheme.{u}} {J : Type u} [LinearOrder J]
lemma cycles_sections (q : Y ⟶ Spec (CommRingCat.of R)) (U : J → Y.Opens)
    (hU : (⨆ i, U i) = ⊤) (F : Y.Modules) (K : CC R) (hK : IsZero (K.X (-1)))
    (f : K ⟶ (groundCech q U F).obj) [QuasiIso f] :
    ∃ e : zeroKer K ≃ₗ[R] (sectionsFunctor (Over.mk q)).obj F,
      ∀ z, sectionAugmentation (X := Over.mk q) U F (e z) =
        ((cechNat q U F).extendXIso intEmbedding emb0).hom (f.f 0 z.val) := by
  let C := cechNat q U F
  let a := cechZeroCycleAugmentation (Over.mk q) U F
  have : IsIso a := cechZeroCycleAugmentation_isIso _ _ hU _
  have : IsIso (cyclesMap f 0) := cycles_iso_zero f hK
    (C.isZero_extend_X intEmbedding (-1) (by intro i; simp [intEmbedding]))
  let i := C.extendCyclesIso intEmbedding emb0
  let e := intoCycles K ≪≫ asIso (cyclesMap f 0) ≪≫ i ≪≫ (asIso a).symm
  refine ⟨e.toLinearEquiv,fun z => ?_⟩
  have ha : a ≫ C.iCycles 0 = sectionAugmentation (X := Over.mk q) U F :=
    C.liftCycles_i _ 1 ((ComplexShape.up ℕ).next_eq' (by decide))
      (cechZeroAugmentation_closed _ _ _)
  have he : e.hom ≫ sectionAugmentation (X := Over.mk q) U F =
      (intoCycles K).hom ≫ K.iCycles 0 ≫ f.f 0 ≫ (C.extendXIso intEmbedding emb0).hom := by
    rw [← ha]
    simp [e,i,extendCyclesIso_hom_iCycles]
    exact cyclesMap_i f 0
  exact (ConcreteCategory.congr_hom he z).trans
    (congrArg (fun v => (C.extendXIso intEmbedding emb0).hom (f.f 0 v)) (intoCycles_val K z))
end Cy
end ZeroCycles

/- Pull back a finite affine cover of the variety. One member contains
the entire marked section, even when the base is nonreduced. -/
section FlatCover
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open SchemeFoundations.ProperPerfectCohomologyModel
open Specs.SchemeFoundations.ProperPerfectCohomologyModel
open LinearAlgebraicGroups.Specs.OrderedCechComparison
open LinearAlgebraicGroups.OrderedCechComparison
open scoped TensorProduct
open SchemeFoundations.LineBundles
open private frameStalkEquiv from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private coherent_isQuasicoherent from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules

section Charts
variable {R : CommRingCat.{u}} {X : Scheme.{u}} (q : X ⟶ Spec R) [Flat q]
lemma line_flat (L : X.Modules) (hL : SchemeFoundations.LineBundleSpecs.IsLineBundle L) :
    RelativelyFlat q L := by
  intro x
  obtain ⟨V,hx,⟨e⟩⟩ := hL x
  let t := (sectionEquiv L V).symm e.inv
  have ht : IsIso (sectionMap t) := by
    change IsIso ((sectionEquiv L V) t)
    rw [Equiv.apply_symm_apply]
    infer_instance
  let E := frameStalkEquiv t ht x hx
  let S := X.presheaf.stalk x
  let F := ModuleCat.restrictScalars (q.stalkMap x).hom
  let M := Specs.SchemeFoundations.HigherImageBaseChangeMap.moduleAtPoint x L
  let b : ModuleCat.of S S ≅ M := E.toModuleIso
  have : Module.Flat ((Spec R).presheaf.stalk (q x)) (F.obj (ModuleCat.of S S)) :=
    Flat.stalkMap q x
  exact Module.Flat.of_linearEquiv (F.mapIso b.symm).toLinearEquiv

variable [IsProper q] [IsNoetherianRing R]
lemma perfect_on_cover (L : X.Modules) (hL : SchemeFoundations.LineBundleSpecs.IsLineBundle L)
    {n : ℕ} (U : ULift.{u} (Fin n) → X.Opens) (hc : (⨆ j, U j) = ⊤)
    (hu : ∀ j, IsAffineOpen (U j)) :
    ∃ (K : CC (↑R)) (f : K ⟶ (groundCech q U L).obj),
      IsZero (K.X (-1)) ∧ (∀ i, Module.Finite R (K.X i) ∧ Module.Projective R (K.X i)) ∧
      ∀ {B : CommRingCat.{u}} (φ : R ⟶ B), QuasiIso ((extendComplex φ).map f) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian q
  have h := SchemeFoundations.FiniteTwistPresentations.lineBundle_coherent L hL
  have := coherent_isQuasicoherent h
  have hi := SchemeFoundations.AffineCoverCohomology.affineIntersections q U hu
  obtain ⟨K,f,hb,hp,_,ht⟩ := exists_perfect_cech_complex q L h U hc hi
    (fun m e => flat_affine_sections q L (line_flat q L hL) (hi m e))
  exact ⟨K,f,hb _ (Or.inl (by decide)),hp,ht⟩
end Charts

section ChartChoice
variable {k : Type u} [Field k] {X : Scheme.{u}} (q : X ⟶ Spec (CommRingCat.of k))
  [IsProper q] (e : Spec (CommRingCat.of k) ⟶ X)
  {R : CommRingCat.{u}} (b : Spec R ⟶ Spec (CommRingCat.of k))
lemma marked_cover (j : Spec R ⟶ pullback q b) (hj : j ≫ pullback.fst q b = b ≫ e) :
    ∃ (n : ℕ) (U : ULift.{u} (Fin n) → (pullback q b).Opens),
      (⨆ a, U a) = ⊤ ∧ (∀ a, IsAffineOpen (U a)) ∧
      ∃ a : Fin 1 ↪o ULift.{u} (Fin n), ⊤ ≤ j ⁻¹ᵁ tupleOpen U a := by
  obtain ⟨n,V,hV,ha⟩ := exists_finite_affine_cover q
  have : IsAffineHom b := isAffineHom_of_isAffine b
  let g := pullback.fst q b
  have : IsAffineHom g := MorphismProperty.of_isPullback (IsPullback.of_hasPullback q b).flip (show IsAffineHom b from inferInstance)
  let U := fun a => g ⁻¹ᵁ V a
  refine ⟨n,U,g.iSup_preimage_eq_top hV,fun a => (ha a).preimage g,?_⟩
  let x := Classical.arbitrary (Spec (CommRingCat.of k))
  obtain ⟨a,hx⟩ := TopologicalSpace.Opens.mem_iSup.mp (hV.ge (show e x ∈ (⊤ : X.Opens) from trivial))
  let t : Fin 1 ↪o ULift.{u} (Fin n) :=
    ⟨⟨fun _ => a,Function.injective_of_subsingleton _⟩,by intro i l; simp [Subsingleton.elim i l]⟩
  refine ⟨t,?_⟩
  have he : tupleOpen U t = U a := by simp [tupleOpen,t]
  rw [he]
  change ⊤ ≤ j ⁻¹ᵁ (pullback.fst q b ⁻¹ᵁ V a)
  rw [← Scheme.Hom.comp_preimage,hj]
  intro y _
  change e (b y) ∈ V a
  rwa [Subsingleton.elim (b y) x]
end ChartChoice
end FlatCover

section EvaluationAtMark
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open SchemeFoundations.ProperPerfectCohomologyModel
open Specs.SchemeFoundations.ProperPerfectCohomologyModel
open LinearAlgebraicGroups.Specs.OrderedCechComparison
open LinearAlgebraicGroups.OrderedCechComparison
open scoped TensorProduct
open SchemeFoundations.LineBundles
open private pullbackSection_map pullbackSection_comp_hom pullbackSection_comp
  pullbackUnitIso_section unitHom_ext_top globalSectionEquiv from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

section Eval
variable {X Y Z : Scheme.{u}} (g : Y ⟶ X) {F G : X.Modules} {W V : X.Opens}

def pullTop (h : ⊤ ≤ g ⁻¹ᵁ W) (s : Section F W) :
    Section ((Scheme.Modules.pullback g).obj F) ⊤ :=
  restrictSection (homOfLE h) (pullbackSection g s)

lemma pullTop_map (t : F ⟶ G) (h : ⊤ ≤ g ⁻¹ᵁ W) (s : Section F W) :
    ((Scheme.Modules.pullback g).map t).app ⊤ (pullTop g h s) =
      pullTop g h (t.app W s) := by
  unfold pullTop
  rw [← pullbackSection_map g t W s]
  exact ConcreteCategory.congr_hom
    (((Scheme.Modules.pullback g).map t).mapPresheaf.naturality (homOfLE h).op) _

lemma pullTop_res (i : V ⟶ W) (h : ⊤ ≤ g ⁻¹ᵁ V) (s : Section F W) :
    pullTop g h (restrictSection i s) =
      pullTop g (h.trans (g.preimage_mono (leOfHom i))) s := by
  let a := (Scheme.Modules.pullbackPushforwardAdjunction g).unit.app F
  have he := ConcreteCategory.congr_hom (a.mapPresheaf.naturality i.op) s
  let M := (Scheme.Modules.pullback g).obj F
  let j := homOfLE (g.preimage_mono (leOfHom i))
  change a.app V (restrictSection i s) = M.presheaf.map j.op (a.app W s) at he
  change M.presheaf.map _ (a.app V _) = M.presheaf.map _ (a.app W s)
  rw [he]
  exact ConcreteCategory.congr_hom (M.presheaf.map_comp j.op (homOfLE h).op).symm (a.app W s)

lemma pullTop_comp (f : Z ⟶ Y) (h : ⊤ ≤ (f ≫ g) ⁻¹ᵁ W) (s : Section F W) :
    ((Scheme.Modules.pullbackComp f g).hom.app F).app ⊤
      (pullTop f (W := g ⁻¹ᵁ W) h (pullbackSection g s)) =
      pullTop (f ≫ g) h s := by
  unfold pullTop
  rw [← pullbackSection_comp_hom f g W s]
  exact ConcreteCategory.congr_hom
    (((Scheme.Modules.pullbackComp f g).hom.app F).mapPresheaf.naturality (homOfLE h).op) _

lemma pullTop_congr {g' : Y ⟶ X} (e : g = g') (h : ⊤ ≤ g ⁻¹ᵁ W)
    (h' : ⊤ ≤ g' ⁻¹ᵁ W) (s : Section F W) :
    ((Scheme.Modules.pullbackCongr e).hom.app F).app ⊤ (pullTop g h s) =
      pullTop g' h' s := by
  subst g'
  simp [Scheme.Modules.pullbackCongr]
end Eval

section Value
variable {R : CommRingCat.{u}} {X : Scheme.{u}} {F : X.Modules} (q : X ⟶ Spec R)
  (j : Spec R ⟶ X) (w : j ≫ q = 𝟙 _) (t : (Scheme.Modules.pullback j).obj F ≅ unit _)
  {W : X.Opens} (h : ⊤ ≤ j ⁻¹ᵁ W)
open private appLE_top_hom from
  MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.ArithmeticCohomologyBaseChange

def value (s : Section F W) : R :=
  (Scheme.ΓSpecIso R).hom (t.hom.app ⊤ (pullTop j h s))

include w in
lemma ground_at_mark (a : R) :
    j.appLE W ⊤ h (groundRingHomOpen (Over.mk q) W a) =
      (Scheme.ΓSpecIso R).inv a := by
  have hh : CommRingCat.ofHom (groundRingHomOpen (Over.mk q) W) ≫ j.appLE W ⊤ h =
      (Scheme.ΓSpecIso R).inv := by
    rw [← appLE_top_hom,Category.assoc,Scheme.Hom.appLE_comp_appLE]
    simp [w]
    change (Scheme.ΓSpecIso R).inv ≫ Scheme.Hom.appLE (𝟙 (Spec R)) ⊤ ⊤ le_top = _
    simp [Scheme.Hom.appLE]
  exact ConcreteCategory.congr_hom hh a

include w in
def valueLinear : localSections (X := Over.mk q) F W →ₗ[R] R where
  toFun := fun s => value j t h s
  map_add' := by
    intro x y
    unfold value pullTop restrictSection SchemeFoundations.LineBundleSpecs.restrictSection pullbackSection
    simp only [map_add]
  map_smul' := by
    intro a s
    let r := groundRingHomOpen (Over.mk q) W a
    have he : pullTop j h (F.smul r |>.asHom.hom s) =
        (j.appLE W ⊤ h r) • pullTop j h s := by
      let b := (Scheme.Modules.pullbackPushforwardAdjunction j).unit.app F
      have hh := b.app_smul r s
      change b.app W (r • s) = (j.app W r) • (show Γ((Scheme.Modules.pullback j).obj F, j ⁻¹ᵁ W) from b.app W s) at hh
      unfold pullTop restrictSection SchemeFoundations.LineBundleSpecs.restrictSection pullbackSection
      erw [hh,Scheme.Modules.map_smul]
      rfl
    change value j t h (F.smul r |>.asHom.hom s) = a * value j t h s
    unfold value
    rw [he,Scheme.Modules.Hom.app_smul,ground_at_mark q j w h]
    change (Scheme.ΓSpecIso R).hom ((Scheme.ΓSpecIso R).inv a * _) = _
    rw [map_mul,← CommRingCat.comp_apply,Iso.inv_hom_id]
    rfl
end Value

section Square
variable {R B : CommRingCat.{u}} {X Y : Scheme.{u}} {F : X.Modules}
  (j : Spec R ⟶ X) (t : (Scheme.Modules.pullback j).obj F ≅ unit _)
  (φ : R ⟶ B) (g : Y ⟶ X) (i : Spec B ⟶ Y)
  (w : i ≫ g = Spec.map φ ≫ j)

def frameAfter :
    (Scheme.Modules.pullback i).obj ((Scheme.Modules.pullback g).obj F) ≅ unit _ :=
  (Scheme.Modules.pullbackComp i g).app F ≪≫
  (Scheme.Modules.pullbackCongr w).app F ≪≫
  (Scheme.Modules.pullbackComp (Spec.map φ) j).symm.app F ≪≫
  (Scheme.Modules.pullback (Spec.map φ)).mapIso t ≪≫ pullbackUnitIso (Spec.map φ)

lemma value_after {W : X.Opens} (h : ⊤ ≤ j ⁻¹ᵁ W) (h' : ⊤ ≤ i ⁻¹ᵁ (g ⁻¹ᵁ W))
    (s : Section F W) :
    value i (frameAfter j t φ g i w) h' (pullbackSection g s) = φ (value j t h s) := by
  have hh : ⊤ ≤ (Spec.map φ ≫ j) ⁻¹ᵁ W := by
    rw [Scheme.Hom.comp_preimage,top_unique h,Scheme.Hom.preimage_top]
  let f := Spec.map φ
  have hp : ((Scheme.Modules.pullbackComp f j).inv.app F).app ⊤
      (pullTop (f ≫ j) hh s) = pullTop f le_top (pullTop j h s) := by
    have hr := pullTop_res f (homOfLE h) le_top (pullbackSection j s)
    refine Eq.trans ?_ hr.symm
    rw [← pullTop_comp j f hh s]
    exact ConcreteCategory.congr_hom (congrArg (fun z => Scheme.Modules.Hom.app z ⊤)
      ((Scheme.Modules.pullbackComp f j).hom_inv_id_app F)) _
  have hu (r : Γ(Spec R,⊤)) :
      (pullbackUnitIso f).hom.app ⊤ (pullTop f le_top (F := unit _) r) = f.appTop r := by
    have he : pullTop f le_top (F := unit _) r = pullbackSection f (M := unit _) r := by
      unfold pullTop restrictSection SchemeFoundations.LineBundleSpecs.restrictSection
      rw [show (homOfLE (show (⊤ : (Spec B).Opens) ≤ f ⁻¹ᵁ ⊤ from le_top)).op = 𝟙 _ from Subsingleton.elim _ _]
      simp
    rw [he]
    exact pullbackUnitIso_section f ⊤ r
  have e : f.appTop ≫ (Scheme.ΓSpecIso B).hom = (Scheme.ΓSpecIso R).hom ≫ φ := by
    rw [← cancel_epi (Scheme.ΓSpecIso R).inv,Iso.inv_hom_id_assoc,
      ← Category.assoc,← Scheme.ΓSpecIso_inv_naturality,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  let c := (Scheme.Modules.pullbackComp i g).hom.app F
  let d := (Scheme.Modules.pullbackCongr w).hom.app F
  let b := (Scheme.Modules.pullbackComp f j).inv.app F
  let m := (Scheme.Modules.pullback f).map t.hom
  let u := (pullbackUnitIso f).hom
  let v := pullTop i h' (pullbackSection g s)
  have h1 : c.app ⊤ v = pullTop (i ≫ g) h' s := pullTop_comp g i h' s
  have h2 : d.app ⊤ (c.app ⊤ v) = pullTop (f ≫ j) hh s :=
    (congrArg (d.app ⊤) h1).trans (pullTop_congr _ w _ hh s)
  have h3 := (congrArg (b.app ⊤) h2).trans hp
  have h4 := (congrArg (m.app ⊤) h3).trans (pullTop_map f t.hom le_top (pullTop j h s))
  have h5 := (congrArg (u.app ⊤) h4).trans (hu _)
  exact (congrArg (fun r : Γ(Spec B,⊤) => (Scheme.ΓSpecIso B).hom r) h5).trans
    (ConcreteCategory.congr_hom e (t.hom.app ⊤ (pullTop j h s)))
end Square
end EvaluationAtMark

section MarkedCoordinate
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open SchemeFoundations.ProperPerfectCohomologyModel
open Specs.SchemeFoundations.ProperPerfectCohomologyModel
open LinearAlgebraicGroups.Specs.OrderedCechComparison
open LinearAlgebraicGroups.OrderedCechComparison
open scoped TensorProduct
open SchemeFoundations.LineBundles
section Coord
variable {R B : CommRingCat.{u}} {X : Scheme.{u}} (q : X ⟶ Spec R)
    {J : Type u} [LinearOrder J] (U : J → X.Opens) (F : X.Modules)
    (j : Spec R ⟶ X) (w : j ≫ q = 𝟙 _) (t : (Scheme.Modules.pullback j).obj F ≅ unit _)
    (a : Fin 1 ↪o J) (h : ⊤ ≤ j ⁻¹ᵁ tupleOpen U a)
def coord :
    ((cechNat q U F).X 0) →ₗ[R] localSections (X := Over.mk q) F (tupleOpen U a) where
  toFun x := x a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include w in
def markedForm : ((groundCech q U F).obj.X 0) →ₗ[R] (↑R) :=
  (valueLinear q j w t h).comp ((coord q U F a).comp
    ((cechNat q U F).extendXIso intEmbedding emb0).hom.hom)

include w in
lemma markedForm_aug (z : (groundCech q U F).obj.X 0)
    (s : (sectionsFunctor (Over.mk q)).obj F)
    (hs : sectionAugmentation (X := Over.mk q) U F s =
      ((cechNat q U F).extendXIso intEmbedding emb0).hom z) :
    markedForm q U F j w t a h z = value j t (W := ⊤) le_top s := by
  change value j t h (coord q U F a (((cechNat q U F).extendXIso intEmbedding emb0).hom z)) = _
  rw [← hs]
  unfold value
  exact congrArg (fun x => (Scheme.ΓSpecIso R).hom (t.hom.app ⊤ x))
    (pullTop_res j (tupleOpen U a).leTop h s)

variable {φ : R ⟶ B} (T : BaseExtension q φ) (i : Spec B ⟶ T.scheme)
    (hi : i ≫ T.structureMap = 𝟙 _) (hs : i ≫ T.projection = Spec.map φ ≫ j)
include hs h in
lemma marked_after : ⊤ ≤ i ⁻¹ᵁ tupleOpen (T.cover U) a := by
  have he := tupleOpen_pullback (X := Over.mk q) (Y := Over.mk T.structureMap)
    T.projection U a
  change tupleOpen (T.cover U) a = _ at he
  rw [he,← Scheme.Hom.comp_preimage,hs,Scheme.Hom.comp_preimage,top_unique h,Scheme.Hom.preimage_top]

end Coord
end MarkedCoordinate

/- The cokernel of the transpose of the first differential corepresents
degree-zero cycles under arbitrary scalar extension. A linear form on degree
zero determines a distinguished element of that cokernel. -/
section DualPresentation
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open SchemeFoundations.ProperPerfectCohomologyModel
open Specs.SchemeFoundations.ProperPerfectCohomologyModel
open LinearAlgebraicGroups.Specs.OrderedCechComparison
open LinearAlgebraicGroups.OrderedCechComparison
open scoped TensorProduct
section Evaluation
open Module
section Complex
variable {R P Q : Type u} [CommRing R] [AddCommGroup P] [Module R P]
    [AddCommGroup Q] [Module R Q]
    [Module.Finite R P] [Projective R P] [Module.Finite R Q] [Projective R Q]
    (d : P →ₗ[R] Q) (B : Type u) [CommRing B] [Algebra R B]
def evaluateTensor (P : Type u) [AddCommGroup P] [Module R P]
    [Module.Finite R P] [Projective R P] :
    B ⊗[R] P ≃ₗ[R] (Dual R P →ₗ[R] B) :=
  TensorProduct.comm R B P ≪≫ₗ
    TensorProduct.congr (Module.evalEquiv R P) (LinearEquiv.refl R B) ≪≫ₗ
    dualTensorHomEquiv R (Dual R P) B

lemma eval_natural (z : B ⊗[R] P) :
    evaluateTensor (R := R) B Q (d.baseChange B z) =
      (evaluateTensor (R := R) B P z).comp d.dualMap := by
  induction z using TensorProduct.inductionOn with
  | tmul b x => ext; rfl
  | add a b ha hb => simp [ha,hb,LinearMap.add_comp]

abbrev sectionModule := Dual R P ⧸ LinearMap.range d.dualMap

def sectionEquiv : LinearMap.ker (d.baseChange B) ≃ (sectionModule d →ₗ[R] B) :=
  (Equiv.subtypeEquiv (evaluateTensor (R := R) B P).toEquiv
    (p := fun z => z ∈ LinearMap.ker (d.baseChange B))
    (q := fun t => (LinearMap.range d.dualMap).mkQ.ker ≤ LinearMap.ker t)
    (by
      intro z
      rw [LinearMap.mem_ker,Submodule.ker_mkQ,LinearMap.range_le_ker_iff]
      change _ ↔ (evaluateTensor (R := R) B P z).comp d.dualMap = 0
      rw [← eval_natural,map_eq_zero_iff _ (evaluateTensor (R := R) B Q).injective])).trans
    (LinearMap.liftOfSurjective (LinearMap.range d.dualMap).mkQ_surjective)

lemma sectionEquiv_eval (z : LinearMap.ker (d.baseChange B)) (v : Dual R P) :
    sectionEquiv d B z (Submodule.Quotient.mk v) = evaluateTensor (R := R) B P z.val v := by
  exact LinearMap.equivOfSurjective_apply (LinearMap.range d.dualMap).mkQ_surjective
    (g := evaluateTensor (R := R) B P z.val) (by
      rw [Submodule.ker_mkQ,LinearMap.range_le_ker_iff,← eval_natural,LinearMap.mem_ker.mp z.2,map_zero])
end Complex
section Complex
variable {R P Q : Type u} [CommRing R] [AddCommGroup P] [Module R P]
    [AddCommGroup Q] [Module R Q]
    [Module.Finite R P] [Projective R P] [Module.Finite R Q] [Projective R Q]
    (d : P →ₗ[R] Q) (B : Type u) [CommRing B] [Algebra R B]

lemma sectionEquiv_zero : sectionEquiv d B 0 = 0 := by
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := (LinearMap.range d.dualMap).mkQ_surjective x
  change sectionEquiv d B 0 (Submodule.Quotient.mk v) = 0
  rw [sectionEquiv_eval]
  simp

end Complex

/-- A differential and a linear form recording the value at the section. -/
structure PointedDifferential (R : Type u) [CommRing R] where
  P : Type u
  Q : Type u
  [addP : AddCommGroup P]
  [modP : Module R P]
  [addQ : AddCommGroup Q]
  [modQ : Module R Q]
  [finP : Module.Finite R P]
  [projP : Module.Projective R P]
  [finQ : Module.Finite R Q]
  [projQ : Module.Projective R Q]
  d : P →ₗ[R] Q
  value : Module.Dual R P

namespace PointedDifferential
attribute [instance] addP modP addQ modQ finP projP finQ projQ
variable {R : Type u} [CommRing R] (C : PointedDifferential R)
abbrev M := sectionModule C.d
def point : C.M := Submodule.Quotient.mk C.value
variable (B : Type u) [CommRing B] [Algebra R B]
abbrev cycles := LinearMap.ker (C.d.baseChange B)
abbrev toCycles := (sectionEquiv C.d B).symm
def atMark (z : C.cycles B) := evaluateTensor (R := R) B C.P z.val C.value
lemma eval_point (l : C.M →ₗ[R] B) : l C.point = C.atMark B (C.toCycles B l) := by
  unfold atMark toCycles
  rw [← sectionEquiv_eval, Equiv.apply_symm_apply]
  rfl
lemma toCycles_zero : C.toCycles B 0 = 0 := by
  exact (sectionEquiv C.d B).symm_apply_eq.mpr (sectionEquiv_zero C.d B).symm
end PointedDifferential

end Evaluation
section Diff
variable {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
def diffOf (K : CC R) (hp : ∀ i, Module.Finite R (K.X i) ∧ Module.Projective R (K.X i))
    (v : Module.Dual R (K.X 0)) : PointedDifferential R where
  P := K.X 0
  Q := K.X 1
  finP := (hp 0).1
  finQ := (hp 1).1
  projP := (hp 0).2
  projQ := (hp 1).2
  d := (K.d 0 1).hom
  value := v

abbrev baseφ (R B : Type u) [CommRing R] [CommRing B] [Algebra R B] :=
  CommRingCat.ofHom (algebraMap R B)

lemma tensor_form {P : Type u} [AddCommGroup P] [Module R P] [Module.Finite R P]
    [Module.Projective R P] (v : Module.Dual R P) (u : B ⊗[R] P →ₗ[B] B)
    (hu : ∀ x, u (1 ⊗ₜ[R] x) = algebraMap R B (v x)) (z : B ⊗[R] P) :
    evaluateTensor (R := R) B P z v = u z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp [hx,hy]
  | tmul b x =>
    change (v x) • b = _
    rw [show b ⊗ₜ[R] x = b • ((1 : B) ⊗ₜ[R] x) by rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one],
        map_smul,hu,smul_eq_mul,Algebra.smul_def,mul_comm]

lemma extend_form {S T : CommRingCat.{u}} (φ : S ⟶ T)
    {K L : CC (↑S)} (f : K ⟶ L)
    (hp : ∀ i, Module.Finite S (K.X i) ∧ Module.Projective S (K.X i))
    (v : Module.Dual (↑S) (L.X 0))
    (u : Module.Dual (↑T) (((extendComplex φ).obj L).X 0))
    (hu : ∀ x, u (((ModuleCat.extendRestrictScalarsAdj φ.hom).unit.app (L.X 0)) x) = φ (v x)) :
    letI := φ.hom.toAlgebra
    let D := diffOf K hp (v.comp (f.f 0).hom)
    ∀ z : D.cycles (↑T), D.atMark (↑T) z = u (((extendComplex φ).map f).f 0 z.val) := by
  let := φ.hom.toAlgebra
  have := (hp 0).1
  have := (hp 0).2
  intro D z
  exact tensor_form (v.comp (f.f 0).hom)
    (u.comp (((extendComplex φ).map f).f 0).hom) (fun x => hu (f.f 0 x)) z.val
end Diff
end DualPresentation

section ExtensionOfScalars
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open SchemeFoundations.ProperPerfectCohomologyModel
open Specs.SchemeFoundations.ProperPerfectCohomologyModel
open LinearAlgebraicGroups.Specs.OrderedCechComparison
open LinearAlgebraicGroups.OrderedCechComparison
open scoped TensorProduct
open SchemeFoundations.LineBundles
section BC
variable {R B : CommRingCat.{u}} {X : Scheme.{u}} (q : X ⟶ Spec R)
    {J : Type u} [LinearOrder J] (U : J → X.Opens) (F : X.Modules)
    (j : Spec R ⟶ X) (w : j ≫ q = 𝟙 _) (t : (Scheme.Modules.pullback j).obj F ≅ unit _)
    (a : Fin 1 ↪o J) (h : ⊤ ≤ j ⁻¹ᵁ tupleOpen U a)
    {φ : R ⟶ B} (T : BaseExtension q φ) (i : Spec B ⟶ T.scheme)
    (hi : i ≫ T.structureMap = 𝟙 _) (hs : i ≫ T.projection = Spec.map φ ≫ j)

include w hi hs in
lemma marked_base
    (c : (extendComplex φ).obj (groundCech q U F).obj ≅
      (groundCech T.structureMap (T.cover U) (T.coefficient F)).obj)
    (hc : IsCechTensorComparison φ q T.structureMap T.projection T.cartesian.w U
      (F := F) (G := T.coefficient F)
      ((Scheme.Modules.pullbackPushforwardAdjunction T.projection).unit.app F) c.hom)
    (h' : ⊤ ≤ i ⁻¹ᵁ tupleOpen (T.cover U) a) (x : (groundCech q U F).obj.X 0) :
    markedForm T.structureMap (T.cover U) (T.coefficient F) i hi
      (frameAfter j t φ T.projection i hs) a h'
      (c.hom.f 0 (((ModuleCat.extendRestrictScalarsAdj φ.hom).unit.app _) x)) =
    φ (markedForm q U F j w t a h x) := by
  let C := cechNat q U F
  let D := cechNat T.structureMap (T.cover U) (T.coefficient F)
  let α := (Scheme.Modules.pullbackPushforwardAdjunction T.projection).unit.app F
  let e := C.extendXIso intEmbedding emb0
  let d := D.extendXIso intEmbedding emb0
  let y := e.hom x
  let adj := ModuleCat.extendRestrictScalarsAdj φ.hom
  let m := cechRestriction φ q T.structureMap T.projection T.cartesian.w U
    (F := F) (G := T.coefficient F) α
  have he : adj.homEquiv _ _ (c.hom.f 0 ≫ d.hom) = e.hom ≫ m.f 0 := by
    have hz : adj.homEquiv _ _ ((extension φ).map e.inv ≫ c.hom.f 0 ≫ d.hom) = m.f 0 := hc 0
    rw [Adjunction.homEquiv_naturality_left] at hz
    rw [← hz, Iso.hom_inv_id_assoc]
  have ha : d.hom (c.hom.f 0 (adj.unit.app _ x)) = m.f 0 y :=
    ConcreteCategory.congr_hom he x
  let b := pullbackToIntersection (X := Over.mk q) (Y := Over.mk T.structureMap) T.projection U a
  have hv : ⊤ ≤ i ⁻¹ᵁ (T.projection ⁻¹ᵁ tupleOpen U a) :=
    h'.trans (i.preimage_mono (leOfHom b))
  let t' := frameAfter j t φ T.projection i hs
  change value i t' h' (coord T.structureMap (T.cover U) (T.coefficient F) a
    (d.hom (c.hom.f 0 (adj.unit.app _ x)))) = φ (value j t h (y a))
  rw [ha]
  refine Eq.trans ?_ (value_after j t φ T.projection i hs h hv (y a))
  exact congrArg (fun z => (Scheme.ΓSpecIso B).hom (t'.hom.app ⊤ z))
    (pullTop_res i b h' (pullbackSection T.projection (y a)))
end BC
end ExtensionOfScalars

section GlobalSections
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open SchemeFoundations.ProperPerfectCohomologyModel
open Specs.SchemeFoundations.ProperPerfectCohomologyModel
open LinearAlgebraicGroups.Specs.OrderedCechComparison
open LinearAlgebraicGroups.OrderedCechComparison
open scoped TensorProduct
open SchemeFoundations.LineBundles
open private globalSectionEquiv unitHom_ext_top pullbackSection_map pullbackUnitIso_section from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
section Globals
variable {X : Scheme.{u}} (F : X.Modules)
def globalEquiv : (unit X ⟶ F) ≃ Section F ⊤ :=
  (SheafOfModules.unitHomEquiv (show SheafOfModules X.ringCatSheaf from F)).trans
    (globalSectionEquiv F)
lemma global_at (s : unit X ⟶ F) : globalEquiv F s = s.app ⊤ (1 : Γ(X,⊤)) := rfl
lemma global_zero : (globalEquiv F).symm 0 = 0 :=
  (globalEquiv F).symm_apply_eq.mpr rfl

variable {B : CommRingCat.{u}} (i : Spec B ⟶ X) (t : (Scheme.Modules.pullback i).obj F ≅ unit _)

lemma global_value (s : unit X ⟶ F) :
    value i t (W := ⊤) le_top (globalEquiv F s) =
      (Scheme.ΓSpecIso B).hom ((pullbackUnitIso i).inv ≫ (Scheme.Modules.pullback i).map s ≫
        t.hom |>.app ⊤ (1 : Γ(Spec B,⊤))) := by
  have h (v : Section F ⊤) : pullTop i le_top v = pullbackSection i v := by
    unfold pullTop restrictSection SchemeFoundations.LineBundleSpecs.restrictSection
    rw [show (homOfLE (show (⊤ : (Spec B).Opens) ≤ i ⁻¹ᵁ ⊤ from le_top)).op = 𝟙 _ from Subsingleton.elim _ _]
    simp
  have hu : (pullbackUnitIso i).inv.app ⊤ (1 : Γ(Spec B,⊤)) =
      pullbackSection i (M := unit _) (U := ⊤) (1 : Γ(X,⊤)) := by
    have hh := pullbackUnitIso_section i ⊤ (1 : Γ(X,⊤))
    rw [map_one] at hh
    exact (congrArg ((pullbackUnitIso i).inv.app ⊤) hh.symm).trans
      (ConcreteCategory.congr_hom (congrArg (fun f => Scheme.Modules.Hom.app f ⊤)
        (pullbackUnitIso i).hom_inv_id) _)
  unfold value
  rw [global_at,h,← pullbackSection_map i s ⊤ (1 : Γ(X,⊤)),← hu]
  rfl

lemma value_properties (v : Section F ⊤) :
    (value i t (W := ⊤) le_top v = 0 →
      (Scheme.Modules.pullback i).map ((globalEquiv F).symm v) = 0) ∧
    (value i t (W := ⊤) le_top v = 1 ↔
      (Scheme.Modules.pullback i).map ((globalEquiv F).symm v) =
        (pullbackUnitIso i).hom ≫ t.inv) := by
  obtain ⟨s,rfl⟩ := (globalEquiv F).surjective v
  rw [Equiv.symm_apply_apply,global_value]
  let m := (Scheme.Modules.pullback i).map s
  let u := pullbackUnitIso i
  let r := u.inv ≫ m ≫ t.hom
  have inj := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso B).hom).1
  constructor
  · intro hz
    have he : r = 0 := unitHom_ext_top (inj (hz.trans (map_zero (Scheme.ΓSpecIso B).hom.hom).symm))
    change m = 0
    rw [← cancel_epi u.inv,← cancel_mono t.hom,Category.assoc,comp_zero,zero_comp]
    exact he
  · constructor
    · intro ho
      have he : r = 𝟙 _ := unitHom_ext_top (inj (ho.trans (map_one (Scheme.ΓSpecIso B).hom.hom).symm))
      change m = u.hom ≫ t.inv
      rw [← cancel_epi u.inv,← cancel_mono t.hom,Category.assoc,u.inv_hom_id_assoc,t.inv_hom_id]
      exact he
    · intro hm
      rw [hm,Category.assoc,Iso.inv_hom_id_assoc,Iso.inv_hom_id]
      exact map_one (Scheme.ΓSpecIso B).hom.hom
end Globals
end GlobalSections

section SectionComparison
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open SchemeFoundations.ProperPerfectCohomologyModel
open Specs.SchemeFoundations.ProperPerfectCohomologyModel
open LinearAlgebraicGroups.Specs.OrderedCechComparison
open LinearAlgebraicGroups.OrderedCechComparison
open scoped TensorProduct
open SchemeFoundations.LineBundles
section Single
def Realizes {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    (D : PointedDifferential R) {Y : Scheme.{u}} (G : Y.Modules)
    (i : Spec (CommRingCat.of B) ⟶ Y) (t : (Scheme.Modules.pullback i).obj G ≅ unit _) : Prop :=
  ∃ s : D.cycles B ≃ (unit Y ⟶ G), s 0 = 0 ∧
    ∀ l, (D.atMark B l = 0 → (Scheme.Modules.pullback i).map (s l) = 0) ∧
      (D.atMark B l = 1 ↔ (Scheme.Modules.pullback i).map (s l) =
        (pullbackUnitIso i).hom ≫ t.inv)

variable {R B : CommRingCat.{u}} {X : Scheme.{u}} (q : X ⟶ Spec R)
    {J : Type u} [LinearOrder J] [Fintype J] (U : J → X.Opens) (F : X.Modules)
    (j : Spec R ⟶ X) (w : j ≫ q = 𝟙 _) (t : (Scheme.Modules.pullback j).obj F ≅ unit _)
    (a : Fin 1 ↪o J) (h : ⊤ ≤ j ⁻¹ᵁ tupleOpen U a)
    {φ : R ⟶ B} (T : BaseExtension q φ) (i : Spec B ⟶ T.scheme)
    (hi : i ≫ T.structureMap = 𝟙 _) (hs : i ≫ T.projection = Spec.map φ ≫ j)

include hi hs in
lemma realize_base [F.IsQuasicoherent] (hU : (⨆ l, U l) = ⊤)
    (ha : Specs.SchemeFoundations.AffineCoverCohomology.AffineIntersections U)
    (K : CC (↑R)) (f : K ⟶ (groundCech q U F).obj)
    (hb : IsZero (K.X (-1))) (hp : ∀ l, Module.Finite R (K.X l) ∧ Module.Projective R (K.X l))
    (hf : QuasiIso ((extendComplex φ).map f)) :
    letI := φ.hom.toAlgebra
    Realizes (diffOf K hp ((markedForm q U F j w t a h).comp (f.f 0).hom))
      (T.coefficient F) i (frameAfter j t φ T.projection i hs) := by
  let := φ.hom.toAlgebra
  obtain ⟨c,hc⟩ := exists_cech_base_tensor q T F U ha
  let H := (extendComplex φ).obj K
  let m := (extendComplex φ).map f ≫ c.hom
  have hm : QuasiIso m := by unfold m; infer_instance
  have hH : IsZero (H.X (-1)) := (extension φ).map_isZero hb
  obtain ⟨e,he⟩ := cycles_sections T.structureMap (T.cover U)
    (T.projection.iSup_preimage_eq_top hU) (T.coefficient F) H hH m
  let D := diffOf K hp ((markedForm q U F j w t a h).comp (f.f 0).hom)
  let G := T.coefficient F
  let t' := frameAfter j t φ T.projection i hs
  have h' := marked_after q U j a h T i hs
  let v := markedForm T.structureMap (T.cover U) G i hi t' a h'
  let s : D.cycles (↑B) ≃ (unit _ ⟶ G) := e.toEquiv.trans (globalEquiv G).symm
  refine ⟨s, ?_, fun z => ?_⟩
  · change (globalEquiv G).symm (e 0) = 0
    rw [map_zero,global_zero]
  · have heq : D.atMark (↑B) z = value i t' (W := ⊤) le_top (e z) := by
      refine Eq.trans (extend_form φ f hp (markedForm q U F j w t a h)
        (v.comp (c.hom.f 0).hom) (marked_base q U F j w t a h T i hi hs c hc h') z) ?_
      exact markedForm_aug T.structureMap (T.cover U) G i hi t' a h' _ _ (he z)
    change (D.atMark (↑B) z = 0 → _) ∧ (D.atMark (↑B) z = 1 ↔ _)
    rw [heq]
    exact value_properties G i t' (e z)
end Single
end SectionComparison

section TensorPairing
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open SchemeFoundations.LineBundles GeoVolumeTwo.Rigid
open GeoVolumeTwo.PicFunctor (forgetFrame forget_injective forget_pull)

section Tensor
open private tensorUnitLeft_section pullbackTensorHom_naturality from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
variable {Y Z : Scheme.{u}}
lemma tensor_inj_unit {M N P : Y.Modules} (b : M ≅ unit Y) (r s : N ⟶ P)
    (h : tensorMap (𝟙 M) r = tensorMap (𝟙 M) s) : r = s := by
  let E (L : Y.Modules) := tensorIso b (Iso.refl L) ≪≫ tensorUnitLeft L
  have eq (u : N ⟶ P) : tensorMap (𝟙 M) u ≫ (E P).hom = (E N).hom ≫ u := by
    apply tensor_hom_ext
    intro U a c
    change ((tensorMap b.hom (𝟙 P)) ≫ (tensorUnitLeft P).hom).app U
      ((tensorMap (𝟙 M) u).app U (tensorSection M N U a c)) =
      u.app U (((tensorMap b.hom (𝟙 N)) ≫ (tensorUnitLeft N).hom).app U
        (tensorSection M N U a c))
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, tensorMap_section,
      Scheme.Modules.Hom.id_app, tensorUnitLeft_section]
    exact (u.app_smul _ _).symm
  rw [← cancel_epi (E N).hom, ← eq, ← eq,h]

lemma tensor_inj_line (L : LineBundle Y) {N P : Y.Modules} (r s : N ⟶ P)
    (h : tensorMap (𝟙 L.val) r = tensorMap (𝟙 L.val) s)
    (hN : SchemeFoundations.LineBundleSpecs.IsLineBundle N) : r = s := by
  apply DesModules.map_ext_open
  intro x
  obtain ⟨U,hx,⟨b⟩⟩ := L.property x
  refine ⟨_,U.ι,inferInstance,⟨x,hx⟩,rfl,?_⟩
  apply tensor_inj_unit ((Scheme.Modules.restrictFunctorIsoPullback U.ι).symm.app _ ≪≫ b)
  have := isIso_pullbackTensorHom U.ι L.property hN
  apply (cancel_epi (pullbackTensorHom U.ι L.val N)).mp
  have hr := pullbackTensorHom_naturality U.ι (𝟙 L.val) r
  have hs := pullbackTensorHom_naturality U.ι (𝟙 L.val) s
  rw [CategoryTheory.Functor.map_id,h] at hr
  rw [CategoryTheory.Functor.map_id] at hs
  exact hr.symm.trans hs

variable (L H : LineBundle Y) (e : tensor L.val H.val ≅ unit Y)
def contract (r : unit Y ⟶ H.val) : L.val ⟶ unit Y :=
  (tensorUnitRight L.val).inv ≫ tensorMap (𝟙 L.val) r ≫ e.hom

lemma contract_ne (r : unit Y ⟶ H.val) (hr : r ≠ 0) :
    contract L H e r ≠ 0 := by
  intro he
  apply hr
  apply tensor_inj_line L _ _ _ (unitIsLineBundle Y)
  have hz : tensorMap (𝟙 L.val) (0 : unit Y ⟶ H.val) = 0 := by
    apply tensor_hom_ext
    intro U a b
    rw [tensorMap_section]
    change tensorSection _ _ _ _ (0 : Section H.val U) = 0
    simp [tensorSection, SchemeFoundations.LineBundleSpecs.tensorSection]
  rw [hz,← cancel_epi (tensorUnitRight L.val).inv,← cancel_mono e.hom,Category.assoc,
    comp_zero,zero_comp]
  exact he

lemma contract_iso (i : Z ⟶ Y) (r : unit Y ⟶ H.val)
    [IsIso ((Scheme.Modules.pullback i).map r)] :
    IsIso ((Scheme.Modules.pullback i).map (contract L H e r)) := by
  let b := (Scheme.Modules.pullback i).map r
  have : IsIso (tensorMap (𝟙 ((Scheme.Modules.pullback i).obj L.val)) b) :=
    (tensorIso (Iso.refl _) (asIso b)).isIso_hom
  have ht := pullbackTensorHom_naturality i (𝟙 L.val) r
  rw [CategoryTheory.Functor.map_id] at ht
  have := isIso_pullbackTensorHom i L.property (unitIsLineBundle Y)
  have := isIso_pullbackTensorHom i L.property H.property
  have : IsIso ((Scheme.Modules.pullback i).map (tensorMap (𝟙 L.val) r) ≫ pullbackTensorHom i L.val H.val) := by
    rw [ht]
    infer_instance
  have : IsIso ((Scheme.Modules.pullback i).map (tensorMap (𝟙 L.val) r)) :=
    IsIso.of_isIso_comp_right _ (pullbackTensorHom i L.val H.val)
  unfold contract
  rw [Functor.map_comp,Functor.map_comp]
  infer_instance
end Tensor

section Inverse
variable {S : Scheme.{u}} {X T U : Over S} {e : Over.mk (𝟙 S) ⟶ X}
lemma inverse_pair (D : Pair e T) :
    ∃ H : Pair e T, picClass D.line * picClass H.line = 1 := by
  have hd : pullbackPic (mark e T) (picClass D.line) = 1 := Quotient.sound ⟨D.frame⟩
  have ht : pullbackPic (mark e T) (picClass (dualLineBundle D.line)) = 1 := by
    change pullbackPic _ (picClass D.line)⁻¹ = _
    rw [map_inv,hd,inv_one]
  obtain ⟨b⟩ := Quotient.exact (s := SchemeFoundations.LineBundleSpecs.lineBundleIso _)
    (a := pullbackLineBundle (mark e T) (dualLineBundle D.line))
    (b := ⟨unit _,unitIsLineBundle _⟩) ht
  exact ⟨⟨dualLineBundle D.line,b⟩,mul_inv_cancel (picClass D.line)⟩

lemma inverse_pull (D H : Pair e T) (h : picClass D.line * picClass H.line = 1) (f : U ⟶ T) :
    picClass (pullPair f D).line * picClass (pullPair f H).line = 1 := by
  change pullbackPic (testMap X f) (picClass D.line) * pullbackPic (testMap X f) (picClass H.line) = _
  rw [← map_mul,h,map_one]

lemma pair_iso (D H : Pair e T) (h : picClass D.line * picClass H.line = 1) :
    Nonempty (tensor D.line.val H.line.val ≅ unit _) :=
  Quotient.exact (s := SchemeFoundations.LineBundleSpecs.lineBundleIso _)
    (a := tensorLineBundle D.line H.line) (b := ⟨unit _,unitIsLineBundle _⟩) h
end Inverse
end TensorPairing

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open SchemeFoundations.LineBundles GeoVolumeTwo.Rigid
open GeoVolumeTwo.PicFunctor (forgetFrame forget_injective forget_pull)

variable {S : Scheme.{u}} {X T U : Over S} {e : Over.mk (𝟙 S) ⟶ X}

def Closed (a : PicRigid e T) : Prop :=
  ∃ (Z : Scheme.{u}) (i : Z ⟶ T.left), IsClosedImmersion i ∧
    ∀ (V : Over S) (f : V ⟶ T), (∃ j : V.left ⟶ Z, j ≫ i = f.left) ↔
      forgetFrame (pull f a) = 1

lemma Closed.baseChange {a : PicRigid e T} (ha : Closed a) (g : U ⟶ T) :
    Closed (pull g a) := by
  obtain ⟨Z,i,hi,h⟩ := ha
  refine ⟨_,pullback.fst g.left i,inferInstance,fun V f => ?_⟩
  rw [← (PicFunctor.functorial g f a).2, ← h]
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨j ≫ pullback.snd _ _, by rw [Category.assoc, ← pullback.condition,
      ← Category.assoc, hj, Over.comp_left]⟩
  · rintro ⟨j,hj⟩
    exact ⟨pullback.lift f.left j hj.symm, pullback.lift_fst ..⟩

lemma trivial_iff (N : Pair e T) :
    forgetFrame (classOfPair N) = 1 ↔
      ∃ b : N.line.val ≅ unit (space X T),
        (Scheme.Modules.pullback (mark e T)).map b.hom ≫
          (pullbackUnitIso (mark e T)).hom = N.frame.hom := by
  let B : Pair e T := ⟨⟨unit _, unitIsLineBundle _⟩, pullbackUnitIso _⟩
  change forgetFrame (classOfPair N) = forgetFrame (classOfPair B) ↔ EquivPair N B
  rw [forget_injective.eq_iff]
  exact ⟨Quotient.exact (s := relation e T), Quotient.sound (s := relation e T)⟩

open Specs.GeoVolumeTwo.MODA02
variable {k : Type u} [Field k] {A : SchemeOverRing k}
  {p : Over.mk (𝟙 _) ⟶ A}

def FiniteCase (p : Over.mk (𝟙 _) ⟶ A) : Prop :=
  ∀ (R : Type u) [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
    (M : Pair p (Over.mk (baseMap R))), Closed (classOfPair M)

lemma affine [IsProper A.hom] (h : FiniteCase p)
    (R : Type u) [CommRing R] [Algebra k R] (N : Pair p (Over.mk (baseMap R))) :
    Closed (classOfPair N) := by
  obtain ⟨B,hB,M,i,s,_⟩ := MODA02.pointedDescent k R A p.left (Over.w p) N.line N.frame
  let := B.fg_iff_finiteType.mp hB
  let g : Over.mk (baseMap (k := k) R) ⟶ Over.mk (baseMap (k := k) B) :=
    Over.homMk (inclusion B) (by
      change inclusion B ≫ baseMap (k := k) B = baseMap (k := k) R
      rw [inclusion, baseMap, baseMap, ← Spec.map_comp]; rfl)
  let D : Pair p (Over.mk (baseMap B)) := ⟨M,s⟩
  have ht : testMap A g = change A B := by
    apply pullback.hom_ext
    · simp [testMap,change]
    · simp [testMap,change,proj,g]
  have he : pull g (classOfPair D) = classOfPair N := by
    rw [(PicFunctor.onPairs g D D).1]
    apply PicFunctor.sameClass
    exact (Scheme.Modules.pullbackCongr ht).app M.val ≪≫ i
  rw [← he]
  exact (h B D).baseChange g

section Glue
variable {Y : Scheme.{u}} (P : ∀ {W : Scheme.{u}}, (W ⟶ Y) → Prop)

def equations (V : Y.affineOpens) : Ideal Γ(Y,V) :=
  ⨅ (W : Scheme.{u}) (f : W ⟶ Y) (_ : P f), RingHom.ker (f.app V).hom

lemma restrictKer {W : Scheme.{u}} (f : W ⟶ Y) (U : Y.Opens) (V : U.toScheme.Opens) :
    RingHom.ker ((f ∣_ U).app V).hom = RingHom.ker (f.app (U.ι ''ᵁ V)).hom := by
  rw [morphismRestrict_app, CommRingCat.hom_comp]
  ext x
  exact map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso
    (W.presheaf.map (eqToHom (image_morphismRestrict_preimage f U V)).op)).1

lemma ker_le_factor {Z W : Scheme.{u}} (i : Z ⟶ Y) (f : W ⟶ Y)
    (hf : ∃ j : W ⟶ Z, j ≫ i = f) (U : Y.Opens) :
    RingHom.ker (i.app U).hom ≤ RingHom.ker (f.app U).hom := by
  obtain ⟨j,rfl⟩ := hf
  rw [Scheme.Hom.comp_app, CommRingCat.hom_comp, ← RingHom.comap_ker]
  exact Ideal.ker_le_comap _

variable (stable : ∀ {W Z : Scheme.{u}} (f : W ⟶ Y) (g : Z ⟶ W), P f → P (g ≫ f))
include stable in
lemma equations_image (U : Y.Opens) {Z : Scheme.{u}} (i : Z ⟶ U.toScheme)
    [IsClosedImmersion i]
    (hi : ∀ {W : Scheme.{u}} (g : W ⟶ U.toScheme), (∃ j, j ≫ i = g) ↔ P (g ≫ U.ι))
    (V : U.toScheme.affineOpens) :
    equations P ⟨U.ι ''ᵁ V, V.2.image_of_isOpenImmersion _⟩ = i.ker.ideal V := by
  rw [Scheme.Hom.ker_apply]
  apply le_antisymm
  · have h := (hi i).mp ⟨𝟙 _,Category.id_comp _⟩
    refine le_trans (iInf_le_of_le Z (iInf_le_of_le (i ≫ U.ι) (iInf_le _ h))) ?_
    rw [← restrictKer (i ≫ U.ι) U V.1]
    have pb := isPullback_morphismRestrict (i ≫ U.ι) U
    exact ker_le_factor _ _ ⟨pb.lift i (𝟙 _) (by simp), by simp⟩ _
  · refine le_iInf fun W => le_iInf fun f => le_iInf fun hf => ?_
    have ht : P ((f ∣_ U) ≫ U.ι) := by
      rw [morphismRestrict_ι]
      exact stable f _ hf
    rw [← restrictKer f U V.1]
    exact ker_le_factor _ _ ((hi _).mpr ht) _

lemma affine_image_of_le {U : Y.Opens} (V : Y.affineOpens) (h : V.1 ≤ U) :
    ∃ W : U.toScheme.affineOpens, (⟨U.ι ''ᵁ W, W.2.image_of_isOpenImmersion _⟩ : Y.affineOpens) = V := by
  refine ⟨⟨_,V.2.preimage_of_isOpenImmersion U.ι (by simpa using h)⟩,Subtype.ext ?_⟩
  exact (U.ι.image_preimage_eq_opensRange_inf V).trans (by simp [inf_eq_right.mpr h])

variable (loc : ∀ U : Y.affineOpens, ∃ (Z : Scheme.{u}) (i : Z ⟶ U.1.toScheme),
  IsClosedImmersion i ∧ ∀ {W : Scheme.{u}} (g : W ⟶ U.1.toScheme), (∃ j, j ≫ i = g) ↔ P (g ≫ U.1.ι))

include stable loc in
lemma equations_map (U V : Y.affineOpens) (h : V ≤ U) :
    (equations P U).map (Y.presheaf.map (homOfLE h).op).hom = equations P V := by
  obtain ⟨Z,i,hi,H⟩ := loc U
  suffices ∀ (B C : Y.affineOpens) (h' : C ≤ B), B.1 ≤ U.1 → C.1 ≤ U.1 →
      (equations P B).map (Y.presheaf.map (homOfLE h').op).hom = equations P C from
    this U V h le_rfl h
  intro B C h' hB hC
  obtain ⟨B,rfl⟩ := affine_image_of_le _ hB
  obtain ⟨C,rfl⟩ := affine_image_of_le _ hC
  have hCB : C ≤ B := by
    change C.1 ≤ B.1
    rw [← U.1.ι.preimage_image_eq C.1, ← U.1.ι.preimage_image_eq B.1]
    exact U.1.ι.preimage_mono h'
  rw [equations_image P stable _ i H B, equations_image P stable _ i H C]
  exact i.ker.map_ideal hCB

include stable loc in
lemma glue
    (locality : ∀ {W : Scheme.{u}} (f : W ⟶ Y),
      (∀ U : Y.affineOpens, P ((f ⁻¹ᵁ U.1).ι ≫ f)) → P f) :
    ∃ (Z : Scheme.{u}) (i : Z ⟶ Y), IsClosedImmersion i ∧
      ∀ {W : Scheme.{u}} (f : W ⟶ Y), (∃ j, j ≫ i = f) ↔ P f := by
  let I : Y.IdealSheafData := ⟨equations P,fun U s => equations_map P stable loc U (Y.affineBasicOpen s) (Y.basicOpen_le s),_,rfl⟩
  refine ⟨_,I.subschemeι,inferInstance,fun {W} f => ⟨?_,?_⟩⟩
  · rintro ⟨j,rfl⟩
    apply stable _ j
    apply locality
    intro U
    obtain ⟨Z,i,hi,H⟩ := loc U
    rw [← morphismRestrict_ι, ← H]
    have h : i.ker = (I.subschemeι ∣_ U.1).ker := by
      apply Scheme.IdealSheafData.ext
      funext V
      rw [Scheme.ker_morphismRestrict_ideal, I.ker_subschemeι]
      exact (equations_image P stable _ i H V).symm
    exact ⟨IsClosedImmersion.lift _ _ h.le, IsClosedImmersion.lift_fac ..⟩
  · intro hf
    have h : I.subschemeι.ker ≤ f.ker := by
      rw [I.ker_subschemeι]
      apply Scheme.IdealSheafData.le_ofIdeals_iff.mpr
      intro U
      exact iInf_le_of_le W (iInf_le_of_le f (iInf_le _ hf))
    exact ⟨IsClosedImmersion.lift _ _ h, IsClosedImmersion.lift_fac ..⟩
end Glue
lemma of_affine [IsProper A.hom] (h : FiniteCase p)
    {V : SchemeOverRing k} [IsAffine V.left] (a : PicRigid p V) : Closed a := by
  let R := Γ(V.left,⊤)
  let b : Spec R ⟶ Spec (CommRingCat.of k) := V.left.isoSpec.inv ≫ V.hom
  let φ := Scheme.Spec.preimage b
  let : Algebra k R := φ.unop.hom.toAlgebra
  have hb : baseMap (k := k) R = b := Scheme.Spec.map_preimage b
  let j : Over.mk (baseMap (k := k) R) ≅ V := Over.isoMk V.left.isoSpec.symm hb.symm
  have ha : Closed (pull j.hom a) := by
    obtain ⟨N,hN⟩ := Quotient.exists_rep (s := relation p _) (pull j.hom a)
    rw [← hN]
    exact affine h R N
  have hr := ha.baseChange j.inv
  rw [← (PicFunctor.functorial _ _ _).2, j.inv_hom_id, (PicFunctor.functorial (𝟙 V) (𝟙 V) _).1] at hr
  exact hr

variable {V : SchemeOverRing k}
def test {W : Scheme.{u}} (f : W ⟶ V.left) : Over.mk (f ≫ V.hom) ⟶ V :=
  Over.homMk f rfl

def vanishes (a : PicRigid p V) {W : Scheme.{u}} (f : W ⟶ V.left) :=
  forgetFrame (pull (test f) a) = 1

lemma vanishes_left (a : PicRigid p V) {D : SchemeOverRing k} (f : D ⟶ V) :
    vanishes a f.left ↔ forgetFrame (pull f a) = 1 := by
  obtain ⟨W,b,rfl⟩ := Over.mk_surjective D
  obtain ⟨g,hg,rfl⟩ := Over.homMk_surjective f
  change W ⟶ V.left at g
  change g ≫ V.hom = b at hg
  subst b
  rfl

lemma vanishes_comp (a : PicRigid p V) {W Z : Scheme.{u}} (f : W ⟶ V.left)
    (g : Z ⟶ W) :
    vanishes a (g ≫ f) ↔ vanishes (pull (test f) a) g := by
  have H := vanishes_left a (test (V := Over.mk (f ≫ V.hom)) g ≫ test f)
  rw [(PicFunctor.functorial _ _ _).2] at H
  exact H

lemma stable_vanishes (a : PicRigid p V) {W Z : Scheme.{u}} (f : W ⟶ V.left)
    (g : Z ⟶ W) (h : vanishes a f) : vanishes a (g ≫ f) := by
  unfold vanishes at h
  rw [vanishes_comp,vanishes,forget_pull,h]
  exact map_one (pullbackPic _)

variable [IsProper A.hom] [GeometricallyIntegral A.hom]

lemma local_vanishes
    (a : PicRigid p V) {W : Scheme.{u}} (f : W ⟶ V.left)
    (h : ∀ U : V.left.affineOpens, vanishes a ((f ⁻¹ᵁ U.1).ι ≫ f)) :
    vanishes a f := by
  let D := Over.mk (f ≫ V.hom)
  let B : Pair p D := ⟨⟨unit _,unitIsLineBundle _⟩,pullbackUnitIso _⟩
  let C := W.openCoverOfIsOpenCover (fun U : V.left.affineOpens => f ⁻¹ᵁ U.1)
    (by rw [TopologicalSpace.IsOpenCover, ← f.preimage_iSup,iSup_affineOpens_eq_top]; rfl)
  let r (i : C.I₀) := test (V := D) (C.f i)
  change forgetFrame (pull (test f) a) = forgetFrame (classOfPair B)
  apply congrArg forgetFrame
  apply RigidPic.sep r (Scheme.zariskiPrecoverage_le_fpqcPrecoverage _ C.mem₀)
  intro i
  apply forget_injective
  have hi := (vanishes_comp a f (C.f i)).mp (h i)
  rw [PicFunctor.forget_pull (r i) (classOfPair B)]
  change _ = pullbackPic (testMap A (r i)) 1
  rw [map_one]
  exact hi

omit [GeometricallyIntegral A.hom] in
lemma global_of_affine (a : PicRigid p V)
    (hl : ∀ {W : Scheme.{u}} (f : W ⟶ V.left),
      (∀ U : V.left.affineOpens, vanishes a ((f ⁻¹ᵁ U.1).ι ≫ f)) → vanishes a f)
    (h : FiniteCase p) : Closed a := by
  have loc : ∀ U : V.left.affineOpens, ∃ (Z : Scheme.{u}) (i : Z ⟶ U.1.toScheme),
      IsClosedImmersion i ∧ ∀ {W : Scheme.{u}} (g : W ⟶ U.1.toScheme),
        (∃ j, j ≫ i = g) ↔ vanishes a (g ≫ U.1.ι) := by
    intro U
    let : IsAffine (Over.mk (U.1.ι ≫ V.hom)).left := U.2
    obtain ⟨Z,i,hi,H⟩ := of_affine h (pull (test U.1.ι) a)
    refine ⟨Z,i,hi,fun {W} g => ?_⟩
    rw [vanishes_comp]
    exact H _ (test g)
  obtain ⟨Z,i,hi,H⟩ := glue (vanishes a) (stable_vanishes a) loc hl
  exact ⟨Z,i,hi,fun _ f => (H f.left).trans (vanishes_left a f)⟩

section AffineTest
variable {R : Type u} [CommRing R] [Algebra k R]
    (a : PicRigid p (Over.mk (baseMap R)))

omit [IsProper A.hom] [GeometricallyIntegral A.hom] in
lemma closed_of_equations (I : Ideal R)
    (h : ∀ (B : CommRingCat.{u}) (φ : CommRingCat.of R ⟶ B),
      vanishes a (Spec.map φ) ↔ I ≤ RingHom.ker φ.hom) : Closed a := by
  let π := CommRingCat.ofHom (Ideal.Quotient.mk I)
  let i := Spec.map π
  have hi : IsClosedImmersion i :=
    IsClosedImmersion.spec_of_surjective π Ideal.Quotient.mk_surjective
  have hv : vanishes a i := (h _ π).mpr (fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr hx)
  refine ⟨_,i,hi,fun D f => ?_⟩
  rw [← vanishes_left]
  constructor
  · rintro ⟨j,hj⟩
    rw [← hj]
    exact stable_vanishes a i j hv
  intro hf
  let C := D.left.affineCover
  have lifts (x : C.I₀) : ∃ j, j ≫ i = C.f x ≫ f.left := by
    obtain ⟨φ,hφ⟩ := Spec.map_surjective (C.f x ≫ f.left)
    have H := stable_vanishes a f.left (C.f x) hf
    rw [← hφ] at H ⊢
    let ψ := Ideal.Quotient.lift I φ.hom ((h _ φ).mp H)
    refine ⟨Spec.map (CommRingCat.ofHom ψ), ?_⟩
    dsimp only [i]
    rw [← Spec.map_comp]
    rfl
  choose j hj using lifts
  have compat (x y : C.I₀) :
      pullback.fst (C.f x) (C.f y) ≫ j x = pullback.snd _ _ ≫ j y := by
    rw [← cancel_mono i,Category.assoc,Category.assoc,hj,hj,pullback.condition_assoc]
  refine ⟨C.glueMorphisms j compat, C.hom_ext _ _ fun x => ?_⟩
  rw [← Category.assoc,C.ι_glueMorphisms,hj]
end AffineTest
section Algebra
variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]

lemma cyclic_of_fields [Module.Finite R M] (x : M)
    (h : ∀ (K : Type u) [Field K] [Algebra R K] (l : M →ₗ[R] K), l x = 0 → l = 0) :
    Function.Surjective (LinearMap.toSpanSingleton R M x) := by
  let f := LinearMap.toSpanSingleton R M x
  rw [← LinearMap.range_eq_top]
  by_contra hn
  obtain ⟨m,hm,hle⟩ := (eq_top_or_exists_le_coatom f.range).resolve_left hn
  obtain ⟨I,hI,⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp
    (isSimpleModule_iff_isCoatom.mpr hm)
  let : Field (R ⧸ I) := Ideal.Quotient.field I
  have hx : x ∈ m := hle ⟨1, by simp [f]⟩
  have he := h (R ⧸ I) (e.toLinearMap.comp m.mkQ) (by simp [hx])
  apply hm.1
  refine top_unique fun y _ => (Submodule.Quotient.mk_eq_zero _).mp ?_
  apply e.injective
  simpa using LinearMap.congr_fun he y

lemma normalized_iff (x : M) (hx : Function.Surjective (LinearMap.toSpanSingleton R M x))
    (B : Type u) [CommRing B] [Algebra R B] :
    (∃ l : M →ₗ[R] B, l x = 1) ↔
      LinearMap.ker (LinearMap.toSpanSingleton R M x) ≤ RingHom.ker (algebraMap R B) := by
  constructor
  · rintro ⟨l,hl⟩ r hr
    have h : r • x = 0 := hr
    simpa [hl,Algebra.smul_def,RingHom.mem_ker] using congrArg l h
  · intro h
    let g := Algebra.linearMap R B
    let f := LinearMap.toSpanSingleton R M x
    have hg : f.ker ≤ g.ker := h
    refine ⟨LinearMap.liftOfSurjective hx ⟨g,hg⟩,?_⟩
    simpa [f,g] using (LinearMap.equivOfSurjective_apply hx hg (m := 1))
end Algebra

open scoped TensorProduct
/- Over fields, simultaneous nonzero sections force nonzero marked values.
Thus the tensor of the distinguished elements generates the tensor product.
The annihilator of this generator then gives equations over all algebras. -/
section Paired
variable {R M N : Type u} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (x : M) (y : N)

def TwoSections : Prop :=
  ∀ (K : Type u) [Field K] [Algebra R K] (l : M →ₗ[R] K) (r : N →ₗ[R] K),
    l ≠ 0 → r ≠ 0 → l x ≠ 0 ∧ r y ≠ 0

lemma paired_cyclic [Module.Finite R M] [Module.Finite R N] (h : TwoSections (R := R) x y) :
    Function.Surjective (LinearMap.toSpanSingleton R _ (x ⊗ₜ[R] y)) := by
  apply cyclic_of_fields
  intro K _ _ l hl
  apply TensorProduct.ext'
  intro m n
  let b := TensorProduct.curry l
  change b m n = 0
  by_contra hn
  have hm : b m ≠ 0 := fun e => hn (by rw [e]; rfl)
  have hn' : b.flip n ≠ 0 := fun e => hn (LinearMap.congr_fun e m)
  have hx : b x n ≠ 0 := (h K _ _ hn' hm).1
  exact (h K _ (b x) hn' (fun e => hx (by rw [e]; rfl))).2 hl

lemma normalized_pair (B : Type u) [CommRing B] [Algebra R B] :
    ((∃ l : M →ₗ[R] B, l x = 1) ∧ (∃ r : N →ₗ[R] B, r y = 1)) ↔
    ∃ t : M ⊗[R] N →ₗ[R] B, t (x ⊗ₜ[R] y) = 1 := by
  constructor
  · rintro ⟨⟨l,hl⟩,⟨r,hr⟩⟩
    refine ⟨TensorProduct.lift (((LinearMap.mul R B).comp l).compl₂ r), ?_⟩
    change l x * r y = 1
    rw [hl,hr,one_mul]
  · rintro ⟨t,ht⟩
    exact ⟨⟨(TensorProduct.curry t).flip y,ht⟩,⟨TensorProduct.curry t x,ht⟩⟩

omit [IsProper A.hom] [GeometricallyIntegral A.hom] in
lemma closed_of_paired [Module.Finite R M] [Module.Finite R N] [Algebra k R]
    (a : PicRigid p (Over.mk (baseMap R))) (h : TwoSections (R := R) x y)
    (H : ∀ (B : Type u) [CommRing B] [Algebra R B],
      vanishes a (Spec.map (CommRingCat.ofHom (algebraMap R B))) ↔
      ((∃ l : M →ₗ[R] B, l x = 1) ∧ (∃ r : N →ₗ[R] B, r y = 1))) : Closed a := by
  apply closed_of_equations a (LinearMap.ker (LinearMap.toSpanSingleton R _ (x ⊗ₜ[R] y)))
  intro B φ
  let : Algebra R B := φ.hom.toAlgebra
  exact (H B).trans ((normalized_pair x y B).trans
    (normalized_iff _ (paired_cyclic x y h) B))
end Paired
section Mark
variable (D : Pair p V)

def Normalized : Prop :=
  (∃ s : unit (space A V) ⟶ D.line.val,
    (Scheme.Modules.pullback (mark p V)).map s =
      (pullbackUnitIso (mark p V)).hom ≫ D.frame.inv) ∧
  (∃ t : D.line.val ⟶ unit (space A V),
    (Scheme.Modules.pullback (mark p V)).map t =
      D.frame.hom ≫ (pullbackUnitIso (mark p V)).inv)

lemma normalized_iff_trivial : Normalized D ↔ forgetFrame (classOfPair D) = 1 := by
  have hc : IsIso (proj A V).c := ProperConstants.universal A.hom V.hom
  rw [trivial_iff]
  constructor
  · rintro ⟨⟨s,hs⟩,⟨t,ht⟩⟩
    have hst : s ≫ t = 𝟙 _ := by
      apply RigidPic.unit_detect _ _ (mark_proj p V)
      change (Scheme.Modules.pullback _).map _ = _
      simp [hs,ht]
    have hts : t ≫ s = 𝟙 _ := by
      apply RigidPic.detect_line _ _ (mark_proj p V) D.line
      change (Scheme.Modules.pullback _).map _ = _
      simp [hs,ht]
    exact ⟨⟨t,s,hts,hst⟩,by dsimp; simp [ht]⟩
  · rintro ⟨i,hi⟩
    refine ⟨⟨i.inv,?_⟩,⟨i.hom,(Iso.eq_comp_inv _).mpr hi⟩⟩
    rw [Iso.eq_comp_inv,← hi,← Category.assoc,← Functor.map_comp,i.inv_hom_id]
    simp

lemma unit_zero (b : unit (space A V) ⟶ unit (space A V))
    (hb : (Scheme.Modules.pullback (mark p V)).map b = 0) : b = 0 := by
  have hc : IsIso (proj A V).c := ProperConstants.universal A.hom V.hom
  have h : b + 𝟙 _ = 𝟙 _ := by
    apply RigidPic.unit_detect _ _ (mark_proj p V)
    change (Scheme.Modules.pullback _).map _ = _
    simp [hb]
  exact add_right_cancel (h.trans (zero_add _).symm)

lemma detect_sections (s : unit (space A V) ⟶ D.line.val)
    (t : D.line.val ⟶ unit (space A V)) (hs : s ≠ 0) (ht : t ≠ 0)
    (i : D.line.val ≅ unit (space A V)) :
    (Scheme.Modules.pullback (mark p V)).map s ≠ 0 ∧
    (Scheme.Modules.pullback (mark p V)).map t ≠ 0 := by
  constructor
  · intro h
    apply hs
    apply (cancel_mono i.hom).mp
    rw [zero_comp]
    exact unit_zero (p := p) _ (by simp [h])
  · intro h
    apply ht
    apply (cancel_epi i.inv).mp
    rw [comp_zero]
    exact unit_zero (p := p) _ (by simp [h])
end Mark

section Models
variable {R : Type u} [CommRing R] [Algebra k R]
  (D : Pair p (Over.mk (baseMap R)))

abbrev stageMap (B : Type u) [CommRing B] [Algebra R B] :=
  Spec.map (CommRingCat.ofHom (algebraMap R B))

abbrev stagePair (B : Type u) [CommRing B] [Algebra R B] :=
  pullPair (test (V := Over.mk (baseMap (k := k) R)) (stageMap (R := R) B)) D

open Specs.SchemeFoundations.ProperPerfectCohomologyModel
open private coherent_isQuasicoherent from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules
def RepresentsSections (C : PointedDifferential R) : Prop :=
  ∀ (B : Type u) [CommRing B] [Algebra R B],
    Realizes (R := R) (B := B) C (stagePair D B).line.val
      (mark p (Over.mk (stageMap (R := R) B ≫ baseMap (k := k) R))) (stagePair D B).frame

omit [GeometricallyIntegral A.hom] in
lemma one_model [Algebra.FiniteType k R]
    (test_square : ∀ {U T : SchemeOverRing k} (f : U ⟶ T),
      IsPullback (testMap A f) (proj A U) (proj A T) f.left) :
    ∃ C, RepresentsSections D C := by
  let T := Over.mk (baseMap (k := k) R)
  let q := proj A T
  let j := mark p T
  have hw : j ≫ q = 𝟙 _ := mark_proj p T
  have : Flat A.hom := by infer_instance
  have : Flat q := inferInstanceAs (Flat (pullback.snd A.hom (baseMap (k := k) R)))
  have : IsProper q := inferInstanceAs (IsProper (pullback.snd A.hom (baseMap (k := k) R)))
  have : IsNoetherianRing (CommRingCat.of R) := Algebra.FiniteType.isNoetherianRing k R
  obtain ⟨n,U,hU,hu,a,h⟩ := marked_cover A.hom p.left T.hom j (by simp [j,mark])
  obtain ⟨K,f,hb,hp,hf⟩ := perfect_on_cover q D.line.val D.line.property U hU hu
  let C := diffOf K hp ((markedForm q U D.line.val j hw D.frame a h).comp (f.f 0).hom)
  refine ⟨C,?_⟩
  have : IsLocallyNoetherian T.left := inferInstanceAs (IsLocallyNoetherian (Spec (CommRingCat.of R)))
  have : IsLocallyNoetherian (space A T) := LocallyOfFiniteType.isLocallyNoetherian q
  have := coherent_isQuasicoherent
    (SchemeFoundations.FiniteTwistPresentations.lineBundle_coherent _ D.line.property)
  have ha := SchemeFoundations.AffineCoverCohomology.affineIntersections q U hu
  intro B _ _
  let φ := baseφ R B
  let b := test (V := T) (stageMap (R := R) B)
  let S := Over.mk (stageMap (R := R) B ≫ T.hom)
  let E : BaseExtension q φ := ⟨space A S,testMap A b,proj A S,test_square b⟩
  have hr := realize_base q U D.line.val j hw D.frame a h E (mark p S)
    (mark_proj p S) (mark_testMap p b) hU ha K f hb hp (hf φ)
  have he : φ.hom.toAlgebra = ‹Algebra R B› := toAlgebra_algebraMap
  dsimp only at hr
  rw [he] at hr
  exact hr
end Models

/- Contract with a normalized section of an inverse line bundle. The
pairing may use a different frame, so correct the resulting map by a unit
pulled back from the base. -/
section Pairing
open private extendUnit extendUnit_frame from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.PicFunctor

def HasSection (D : Pair p V) : Prop :=
  ∃ s : unit (space A V) ⟶ D.line.val,
    (Scheme.Modules.pullback (mark p V)).map s =
      (pullbackUnitIso (mark p V)).hom ≫ D.frame.inv

lemma paired_trivial (D H : Pair p V) (h : picClass D.line * picClass H.line = 1) :
    forgetFrame (classOfPair D) = 1 ↔ HasSection D ∧ HasSection H := by
  constructor
  · intro hd
    have hl : picClass D.line = 1 := hd
    rw [hl,one_mul] at h
    exact ⟨((normalized_iff_trivial D).mpr hd).1,((normalized_iff_trivial H).mpr h).1⟩
  · rintro ⟨s,⟨r,hr⟩⟩
    obtain ⟨e⟩ := pair_iso D H h
    let j := mark p V
    have : IsIso ((Scheme.Modules.pullback (mark p V)).map r) := by rw [hr]; infer_instance
    let t := contract D.line H.line e r
    have : IsIso ((Scheme.Modules.pullback j).map t) := contract_iso D.line H.line e j r
    let u := pullbackUnitIso j
    let a := u.symm ≪≫ (asIso ((Scheme.Modules.pullback j).map t)).symm ≪≫ D.frame
    refine (normalized_iff_trivial D).mp ⟨s,⟨t ≫ (extendUnit (proj A V) (unit _) a).hom,?_⟩⟩
    rw [Functor.map_comp, Iso.eq_comp_inv, Category.assoc, extendUnit_frame _ _ (mark_proj p V)]
    simp [a,u,j]

lemma detect_both {K : Type u} [Field K] (b : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k))
    (D H : Pair p (Over.mk b)) (h : picClass D.line * picClass H.line = 1)
    (s : unit _ ⟶ D.line.val) (r : unit _ ⟶ H.line.val) (hs : s ≠ 0) (hr : r ≠ 0) :
    (Scheme.Modules.pullback (mark p (Over.mk b))).map s ≠ 0 ∧
    (Scheme.Modules.pullback (mark p (Over.mk b))).map r ≠ 0 := by
  obtain ⟨e⟩ := pair_iso D H h
  have ht := contract_ne D.line H.line e r hr
  obtain ⟨i⟩ := (ProperConstants.triviality (k := K) (pullback.snd A.hom b)
    D.line.val D.line.property).mpr ⟨⟨_,_,hs⟩,⟨_,_,ht⟩⟩
  refine ⟨(detect_sections D _ _ hs ht i).1,?_⟩
  have hl : picClass D.line = 1 := Quotient.sound ⟨i⟩
  rw [hl,one_mul] at h
  obtain ⟨v⟩ := Quotient.exact (s := SchemeFoundations.LineBundleSpecs.lineBundleIso _)
    (a := H.line) (b := ⟨unit _,unitIsLineBundle _⟩) h
  intro hz
  apply hr
  apply (cancel_mono v.hom).mp
  rw [zero_comp]
  exact unit_zero (p := p) _ (by simp [hz])
end Pairing

section Conclusion
variable {R : Type u} [CommRing R] [Algebra k R]
    (D H : Pair p (Over.mk (baseMap R)))

omit [IsProper A.hom] [GeometricallyIntegral A.hom] in
lemma functionals (C : PointedDifferential R) (hc : RepresentsSections D C)
    (B : Type u) [CommRing B] [Algebra R B] :
    let E := stagePair D B
    let j := mark p (Over.mk (stageMap (R := R) B ≫ baseMap (k := k) R))
    ∃ s : (C.M →ₗ[R] B) ≃ (unit _ ⟶ E.line.val), s 0 = 0 ∧
      ∀ l, (l C.point = 0 → (Scheme.Modules.pullback j).map (s l) = 0) ∧
        (l C.point = 1 ↔ (Scheme.Modules.pullback j).map (s l) =
          (pullbackUnitIso j).hom ≫ E.frame.inv) := by
  obtain ⟨s,hs,S⟩ := hc B
  refine ⟨(C.toCycles B).trans s,?_,?_⟩
  · rw [Equiv.trans_apply,C.toCycles_zero,hs]
  · intro l
    rw [C.eval_point]
    exact S _

omit [IsProper A.hom] [GeometricallyIntegral A.hom] in
lemma inverse_stage (h : picClass D.line * picClass H.line = 1)
    (B : Type u) [CommRing B] [Algebra R B] :
    picClass (stagePair D B).line * picClass (stagePair H B).line = 1 :=
  inverse_pull D H h (test (V := Over.mk (baseMap (k := k) R)) (stageMap (R := R) B))

lemma closed_inverse (h : picClass D.line * picClass H.line = 1)
    (C F : PointedDifferential R) (hC : RepresentsSections D C) (hF : RepresentsSections H F) :
    Closed (classOfPair D) := by
  apply closed_of_paired (R := R) C.point F.point
  · intro K _ _ l r hl hr
    obtain ⟨s,hs,S⟩ := functionals D C hC K
    obtain ⟨t,ht,T⟩ := functionals H F hF K
    have sl : s l ≠ 0 := fun e => hl (s.injective (e.trans hs.symm))
    have tr : t r ≠ 0 := fun e => hr (t.injective (e.trans ht.symm))
    let b := stageMap (R := R) K ≫ baseMap (k := k) R
    have hd := detect_both b (stagePair D K) (stagePair H K)
      (inverse_stage D H h K) (s l) (t r) sl tr
    exact ⟨fun e => hd.1 ((S l).1 e),fun e => hd.2 ((T r).1 e)⟩
  · intro B _ _
    obtain ⟨s,_,S⟩ := functionals D C hC B
    obtain ⟨t,_,T⟩ := functionals H F hF B
    unfold vanishes
    rw [(PicFunctor.onPairs _ D D).1]
    change forgetFrame (classOfPair (stagePair D B)) = 1 ↔ _
    rw [paired_trivial (stagePair D B) (stagePair H B) (inverse_stage D H h B)]
    constructor
    · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
      obtain ⟨l,rfl⟩ := s.surjective a
      obtain ⟨r,rfl⟩ := t.surjective b
      exact ⟨⟨l,(S l).2.mpr ha⟩,⟨r,(T r).2.mpr hb⟩⟩
    · rintro ⟨⟨l,hl⟩,⟨r,hr⟩⟩
      exact ⟨⟨s l,(S l).2.mp hl⟩,⟨t r,(T r).2.mp hr⟩⟩
end Conclusion

theorem representable : Specs.GeoVolumeTwo.PicTrivial.representable.{u} := by
  intro k _ A _ h T D
  let := h.1
  let := h.2
  have hf : FiniteCase (groupUnit A) := by
    intro R _ _ _ E
    obtain ⟨H,hH⟩ := inverse_pair E
    obtain ⟨C,hC⟩ := one_model E (RigidPic.test_square A)
    obtain ⟨F,hF⟩ := one_model H (RigidPic.test_square A)
    exact closed_inverse E H hH C F hC hF
  obtain ⟨Z,i,hi,H⟩ := global_of_affine (classOfPair D)
    (local_vanishes (classOfPair D)) hf
  refine ⟨Z,i,hi,fun U f => ?_⟩
  rw [H,(PicFunctor.onPairs f D D).1,trivial_iff]

end GeoVolumeTwo.PicTrivial
