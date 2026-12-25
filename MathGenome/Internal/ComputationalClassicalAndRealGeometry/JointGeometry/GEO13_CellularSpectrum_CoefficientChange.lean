import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_CellularSpectrum_CoefficientChange
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableChains
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.CategoryTheory.Limits.Final
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.CellularComparison
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CellStructures
import Batteries.Tactic.OpenPrivate

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open JointGeometry.Spectra.Specs
open JointGeometry.StableChains.Specs

universe u v

namespace JointGeometry.CellularSpectrum.CoefficientChange

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

private abbrev Z₂ := ZMod 2
private abbrev restrict : ModuleCat.{u} Z₂ ⥤ ModuleCat.{u} ℤ :=
  ModuleCat.restrictScalars (Int.castRingHom Z₂)
private abbrev extend : ModuleCat.{u} ℤ ⥤ ModuleCat.{u} Z₂ :=
  ModuleCat.extendScalars (Int.castRingHom Z₂)

private instance : (restrict.{u}).Full where
  map_surjective {X Y} f := by
    refine ⟨ModuleCat.ofHom (R := Z₂) {
      toFun := fun x => f x
      map_add' := f.hom.map_add
      map_smul' := ?_ }, ?_⟩
    · intro a x
      obtain ⟨n, rfl⟩ := ZMod.intCast_surjective a
      exact f.hom.map_smul n x
    · rfl

attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryCoproducts

private instance : extend.{u}.Additive :=
  Functor.additive_of_preservesBinaryBiproducts extend

private lemma two_eq_zero (X : ModuleCat.{u} Z₂) : (2 : ℤ) • 𝟙 X = 0 := by
  apply ModuleCat.hom_ext
  ext x
  change (2 : ℤ) • x = 0
  rw [← Int.cast_smul_eq_zsmul Z₂]
  rw [show ((2 : ℤ) : Z₂) = 0 by decide, zero_smul]

private abbrev extensionAdjunction : extend.{u} ⊣ restrict.{u} :=
  ModuleCat.extendRestrictScalarsAdj (Int.castRingHom Z₂)

/-- A reduction map presenting the cokernel of multiplication by two gives an
isomorphism after extension of scalars, via the extension–restriction adjunction. -/
private def extensionIso {X : ModuleCat.{u} ℤ} {Y : ModuleCat.{u} Z₂}
    (r : X ⟶ restrict.obj Y) (w : ((2 : ℤ) • 𝟙 X) ≫ r = 0)
    (h : IsColimit (CokernelCofork.ofπ (f := (2 : ℤ) • 𝟙 X) r w)) : extend.obj X ≅ Y := by
  have hm : extend.map ((2 : ℤ) • 𝟙 X) = 0 := by
    rw [Functor.map_zsmul, extend.map_id, two_eq_zero]
  let c := CokernelCofork.ofπ (f := extend.map ((2 : ℤ) • 𝟙 X)) (extend.map r)
    (by rw [← Functor.map_comp, w, Functor.map_zero])
  have hc : IsColimit c := isColimitCoforkMapOfIsColimit' extend w h
  have he : IsIso (extend.map r) := CokernelCofork.IsColimit.isIso_π c hc hm
  exact asIso (extend.map r) ≪≫ asIso (extensionAdjunction.counit.app Y)

private theorem extensionIso_natural {X X' : ModuleCat.{u} ℤ} {Y Y' : ModuleCat.{u} Z₂}
    {r : X ⟶ restrict.obj Y} {r' : X' ⟶ restrict.obj Y'} {w w'}
    (h : IsColimit (CokernelCofork.ofπ (f := (2 : ℤ) • 𝟙 X) r w))
    (h' : IsColimit (CokernelCofork.ofπ (f := (2 : ℤ) • 𝟙 X') r' w'))
    {f : X ⟶ X'} {g : Y ⟶ Y'} (comm : f ≫ r' = r ≫ restrict.map g) :
    extend.map f ≫ (extensionIso r' w' h').hom = (extensionIso r w h).hom ≫ g := by
  have hnat : extend.map (restrict.map g) ≫ extensionAdjunction.counit.app Y' =
      extensionAdjunction.counit.app Y ≫ g := extensionAdjunction.counit.naturality g
  change extend.map f ≫ extend.map r' ≫ extensionAdjunction.counit.app Y' =
    (extend.map r ≫ extensionAdjunction.counit.app Y) ≫ g
  rw [← Category.assoc, ← extend.map_comp, comm, extend.map_comp, Category.assoc,
    hnat, Category.assoc]

private lemma homologyMap_two (C : Chains.{u,0} ℤ) (k : ℤ) :
    homologyMap ((2 : ℤ) • 𝟙 C) k = (2 : ℤ) • 𝟙 (C.homology k) := by
  let F := homologyFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℤ) k
  change F.map ((2 : ℤ) • 𝟙 C) = (2 : ℤ) • 𝟙 (F.obj C)
  rw [Functor.map_zsmul, F.map_id]

private lemma homologyReduction_zero {C D : Chains.{u,0} ℤ} (r : C ⟶ D)
    (w : ((2 : ℤ) • 𝟙 C) ≫ r = 0) (k : ℤ) :
    ((2 : ℤ) • 𝟙 (C.homology k)) ≫ homologyMap r k = 0 := by
  rw [← homologyMap_two, ← homologyMap_comp, w, homologyMap_zero]

/-- The long exact sequence identifies the reduced homology as a cokernel
when the preceding integral homology group vanishes. -/
private def homologyReductionCokernel
    {C D : Chains.{u,0} ℤ} (r : C ⟶ D) (w : ((2 : ℤ) • 𝟙 C) ≫ r = 0)
    (hs : (ShortComplex.mk ((2 : ℤ) • 𝟙 C) r w).ShortExact) (k : ℤ)
    (hz : IsZero (C.homology (k - 1))) :
    IsColimit (CokernelCofork.ofπ (homologyMap r k) (homologyReduction_zero r w k)) := by
  have h := hs.homology_exact₂ k
  have he := hs.homology_exact₃ k (k-1) (by change k - 1 + 1 = k; omega)
  have hepi : Epi (homologyMap r k) := he.epi_f (hz.eq_of_tgt _ _)
  let S := ShortComplex.mk ((2 : ℤ) • 𝟙 (C.homology k)) (homologyMap r k)
    (homologyReduction_zero r w k)
  let T := ShortComplex.mk (homologyMap ((2 : ℤ) • 𝟙 C) k) (homologyMap r k)
    (by rw [← homologyMap_comp, w, homologyMap_zero])
  have hT : T.Exact := h
  have e : T ≅ S := ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simpa [S, T] using (homologyMap_two C k).symm) (by simp [S, T])
  have hS := ShortComplex.exact_of_iso e hT
  exact hS.gIsCokernel

open P202Specs.SingularChains

private def intReduction : ℤ →ₛₗ[Int.castRingHom Z₂] Z₂ :=
  { (Int.castRingHom Z₂).toAddMonoidHom with
    map_smul' := fun a x => (Int.castRingHom Z₂).map_mul a x }

private def freeReduction (I : Type u) :
    (finsuppFunctor ℤ ℤ).obj I ⟶ restrict.obj ((finsuppFunctor Z₂ Z₂).obj I) :=
  ModuleCat.semilinearMapAddEquiv (Int.castRingHom Z₂)
    ((finsuppFunctor ℤ ℤ).obj I) ((finsuppFunctor Z₂ Z₂).obj I)
    (Finsupp.mapRange.linearMap intReduction)

@[simp]
private lemma freeReduction_apply {I : Type u} (x : I →₀ ℤ) (i : I) :
    (show I →₀ Z₂ from freeReduction I x) i = (x i : Z₂) :=
  @Finsupp.mapRange_apply I ℤ Z₂ _ _ intReduction intReduction.map_zero x i

private lemma freeReduction_natural {I J : Type u} (f : I ⟶ J) :
    (finsuppFunctor ℤ ℤ).map f ≫ freeReduction J =
      freeReduction I ≫ restrict.map ((finsuppFunctor Z₂ Z₂).map f) := by
  apply ModuleCat.hom_ext
  apply Finsupp.lhom_ext
  intro i a
  change Finsupp.mapRange intReduction intReduction.map_zero (Finsupp.mapDomain f (Finsupp.single i a)) =
    Finsupp.mapDomain f (Finsupp.mapRange intReduction intReduction.map_zero (Finsupp.single i a))
  simp

private lemma freeReduction_zero (I : Type u) :
    ((2 : ℤ) • 𝟙 ((finsuppFunctor ℤ ℤ).obj I)) ≫ freeReduction I = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro (x : I →₀ ℤ)
  apply Finsupp.ext
  intro i
  change (show I →₀ Z₂ from freeReduction I ((2 : ℤ) • x)) i = 0
  rw [freeReduction_apply, Finsupp.smul_apply, zsmul_eq_mul, Int.cast_mul]
  change ((2 : ℤ) : Z₂) * (x i : Z₂) = 0
  rw [show ((2 : ℤ) : Z₂) = 0 by decide, zero_mul]

private theorem freeReduction_shortExact (I : Type u) :
    (ShortComplex.mk _ (freeReduction I) (freeReduction_zero I)).ShortExact where
  mono_f := (ModuleCat.mono_iff_injective _).mpr (by
    intro (x : I →₀ ℤ) (y : I →₀ ℤ) hxy
    apply Finsupp.ext
    intro i
    have hi := DFunLike.congr_fun (show (2 : ℤ) • x = (2 : ℤ) • y from hxy) i
    change (2 : ℤ) * x i = (2 : ℤ) * y i at hi
    omega)
  epi_g := (ModuleCat.epi_iff_surjective _).mpr
    (Finsupp.mapRange_surjective _ intReduction.map_zero ZMod.intCast_surjective)
  exact := by
    apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr
    intro (x : I →₀ ℤ)
    change (show I →₀ Z₂ from freeReduction I x) = 0 ↔ ∃ y : I →₀ ℤ, (2 : ℤ) • y = x
    constructor
    · intro hx
      let y := Finsupp.mapRange (fun a : ℤ => a / 2) (by decide) x
      refine ⟨y, ?_⟩
      ext i
      have hi := congrArg (fun z : I →₀ Z₂ => z i) hx
      change (show I →₀ Z₂ from freeReduction I x) i = 0 at hi
      rw [freeReduction_apply, ZMod.intCast_zmod_eq_zero_iff_dvd] at hi
      change 2 * y i = x i
      dsimp [y]
      omega
    · rintro ⟨y, rfl⟩
      exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (freeReduction_zero I)) y

open P202.PrismHomotopy
open scoped Simplicial
open Opposite (op)

private lemma freeReduction_chainMap {X Y : TopCat.{u}} (f : X ⟶ Y) (i : ℕ) :
    (chainMap ℤ ℤ f).f i ≫ freeReduction (Simplex Y i) =
      freeReduction (Simplex X i) ≫ restrict.map ((chainMap Z₂ Z₂ f).f i) :=
  freeReduction_natural ((TopCat.toSSet.map f).app (op ⦋i⦌))

private lemma freeReduction_chainPrism {X Y : TopCat.{u}} {f g : X ⟶ Y}
    (H : TopCat.Homotopy f g) (i j : ℕ) :
    (chainPrism ℤ ℤ H).hom i j ≫ freeReduction (Simplex Y j) =
      freeReduction (Simplex X i) ≫ restrict.map ((chainPrism Z₂ Z₂ H).hom i j) := by
  by_cases hij : i+1 = j
  · subst j
    simp only [chainPrism, Homotopy.symm_hom,
      CategoryTheory.SimplicialObject.Homotopy.toChainHomotopy,
      CategoryTheory.SimplicialObject.Homotopy.ToChainHomotopy.hom_eq,
      neg_neg, Preadditive.sum_comp, Functor.map_sum, Preadditive.comp_sum,
      Preadditive.zsmul_comp, Functor.map_zsmul, Preadditive.comp_zsmul]
    apply Finset.sum_congr rfl
    intro k _
    congr 1
    exact freeReduction_natural _
  · rw [(chainPrism ℤ ℤ H).zero i j (by simpa using hij),
      (chainPrism Z₂ Z₂ H).zero i j (by simpa using hij)]
    simp

private abbrev restrictComplex {ι : Type*} (c : ComplexShape ι) :=
  restrict.{u}.mapHomologicalComplex c

private lemma freeReduction_boundary (X : TopCat.{u}) (i : ℕ) :
    (complex ℤ ℤ X).d (i+1) i ≫ freeReduction (Simplex X i) =
      freeReduction (Simplex X (i+1)) ≫ restrict.map ((complex Z₂ Z₂ X).d (i+1) i) := by
  change (AlgebraicTopology.AlternatingFaceMapComplex.obj (simplicialChains ℤ ℤ X)).d _ _ ≫ _ =
    _ ≫ restrict.map ((AlgebraicTopology.AlternatingFaceMapComplex.obj
      (simplicialChains Z₂ Z₂ X)).d _ _)
  simp only [AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq, Preadditive.sum_comp,
    Functor.map_sum, Preadditive.comp_sum, Preadditive.zsmul_comp, Functor.map_zsmul,
    Preadditive.comp_zsmul]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  exact freeReduction_natural _

private def augmentationReduction :
    coefficientModule.{0,0,u} ℤ ℤ ⟶ restrict.obj (coefficientModule.{0,0,u} Z₂ Z₂) :=
  ModuleCat.semilinearMapAddEquiv (Int.castRingHom Z₂) _ _
    ((ULift.moduleEquiv.symm : Z₂ ≃ₗ[Z₂] ULift.{u} Z₂).toLinearMap.comp
      (intReduction.comp (ULift.moduleEquiv : ULift.{u} ℤ ≃ₗ[ℤ] ℤ).toLinearMap))

private lemma freeReduction_augmentation (X : TopCat.{u}) :
    augmentation ℤ ℤ X ≫ augmentationReduction =
      freeReduction (Simplex X 0) ≫ restrict.map (augmentation Z₂ Z₂ X) := by
  apply ModuleCat.hom_ext
  apply Finsupp.lhom_ext
  intro i a
  change ULift.up ((sumCoefficients ℤ ℤ _) (Finsupp.single i a) : Z₂) =
    ULift.up ((sumCoefficients Z₂ Z₂ _)
      (Finsupp.mapRange intReduction intReduction.map_zero (Finsupp.single i a)))
  simp [sumCoefficients, intReduction]

/-- Reduction of the augmented finite singular chain complex. -/
private def augmentedReduction (X : TopCat.{u}) :
    augmentedShifted ℤ ℤ X ⟶ (restrictComplex (.down ℕ)).obj (augmentedShifted Z₂ Z₂ X) :=
  ChainComplex.ofHom (fun n => match n with
    | 0 => augmentationReduction
    | n+1 => freeReduction (Simplex X n)) (by
    intro n
    cases n with
    | zero => exact (freeReduction_augmentation X).symm
    | succ n => exact (freeReduction_boundary X n).symm)

private lemma augmentedReduction_natural {X Y : TopCat.{u}} (f : X ⟶ Y) :
    augmentedShiftedMap ℤ ℤ f ≫ augmentedReduction Y =
      augmentedReduction X ≫ (restrictComplex (.down ℕ)).map (augmentedShiftedMap Z₂ Z₂ f) := by
  apply HomologicalComplex.Hom.ext
  funext n
  cases n with
  | zero =>
    change 𝟙 _ ≫ augmentationReduction = augmentationReduction ≫ restrict.map (𝟙 _)
    rw [restrict.map_id, Category.id_comp, Category.comp_id]
  | succ n => exact freeReduction_chainMap f n

private lemma augmentedReduction_prism {X Y : TopCat.{u}} {f g : X ⟶ Y}
    (H : TopCat.Homotopy f g) (i j : ℕ) :
    (augmentedPrism ℤ ℤ H).hom i j ≫ (augmentedReduction Y).f j =
      (augmentedReduction X).f i ≫ restrict.map ((augmentedPrism Z₂ Z₂ H).hom i j) := by
  cases i <;> cases j
  all_goals try simp [augmentedPrism]
  exact freeReduction_chainPrism H _ _

@[reassoc]
private lemma restrict_map_inv_hom {A B : ModuleCat.{u} Z₂} (e : A ≅ B) :
    restrict.map e.inv ≫ restrict.map e.hom = 𝟙 (restrict.obj B) :=
  (restrict.mapIso e).inv_hom_id

section ExtendIndex

variable {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
  (e : c.Embedding c') {K : HomologicalComplex (ModuleCat.{u} ℤ) c}
  {L : HomologicalComplex (ModuleCat.{u} Z₂) c}

private def extendReductionComponent (r : K ⟶ (restrictComplex c).obj L) (i' : ι') :
    (K.extend e).X i' ⟶ restrict.obj ((L.extend e).X i') := by
  classical
  exact if h : ∃ i, e.f i = i' then
    (K.extendXIso e h.choose_spec).hom ≫ r.f h.choose ≫
      restrict.map (L.extendXIso e h.choose_spec).inv
  else 0

private lemma extendReductionComponent_eq (r : K ⟶ (restrictComplex c).obj L)
    {i' : ι'} {i : ι} (hi : e.f i = i') :
    extendReductionComponent e r i' = (K.extendXIso e hi).hom ≫ r.f i ≫
      restrict.map (L.extendXIso e hi).inv := by
  unfold extendReductionComponent
  have h : ∃ i, e.f i = i' := ⟨i, hi⟩
  rw [dite_eq_left h]
  have eq : h.choose = i := e.injective_f (h.choose_spec.trans hi.symm)
  subst i
  rfl

private def extendReduction (r : K ⟶ (restrictComplex c).obj L) :
    K.extend e ⟶ (restrictComplex c').obj (L.extend e) where
  f := extendReductionComponent e r
  comm' i j _ := by
    change extendReductionComponent e r i ≫ restrict.map ((L.extend e).d i j) =
      (K.extend e).d i j ≫ extendReductionComponent e r j
    by_cases hi : ∃ a, e.f a = i
    · by_cases hj : ∃ b, e.f b = j
      · obtain ⟨a, ha⟩ := hi
        obtain ⟨b, hb⟩ := hj
        rw [extendReductionComponent_eq e r ha, extendReductionComponent_eq e r hb,
          K.extend_d_eq e ha hb, L.extend_d_eq e ha hb]
        have h := r.comm a b
        change r.f a ≫ restrict.map (L.d a b) = K.d a b ≫ r.f b at h
        rw [restrict.map_comp, restrict.map_comp]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        rw [restrict_map_inv_hom_assoc, reassoc_of% h]
      · have hz : IsZero ((L.extend e).X j) :=
          L.isZero_extend_X e j (fun b hb => hj ⟨b, hb⟩)
        have hz' : IsZero (restrict.obj ((L.extend e).X j)) := Functor.map_isZero restrict hz
        exact hz'.eq_of_tgt _ _
    · have hz : IsZero ((K.extend e).X i) :=
        K.isZero_extend_X e i (fun a ha => hi ⟨a, ha⟩)
      exact hz.eq_of_src _ _

end ExtendIndex

private def reducedReduction (X : TopCat.{u}) :
    reducedComplex ℤ ℤ X ⟶ (restrictComplex (.down ℤ)).obj (reducedComplex Z₂ Z₂ X) :=
  extendReduction (degreeEmbedding (-1)) (augmentedReduction X)

private lemma reducedReduction_natural {X Y : TopCat.{u}} (f : X ⟶ Y) :
    (reducedFunctor ℤ ℤ).map f ≫ reducedReduction Y =
      reducedReduction X ≫ (restrictComplex (.down ℤ)).map ((reducedFunctor Z₂ Z₂).map f) := by
  apply HomologicalComplex.Hom.ext
  funext i
  let e := degreeEmbedding (-1)
  change (extendMap (augmentedShiftedMap ℤ ℤ f) e).f i ≫
      extendReductionComponent e (augmentedReduction Y) i =
    extendReductionComponent e (augmentedReduction X) i ≫
      restrict.map ((extendMap (augmentedShiftedMap Z₂ Z₂ f) e).f i)
  by_cases hi : ∃ a, e.f a = i
  · obtain ⟨a, ha⟩ := hi
    rw [extendReductionComponent_eq e _ ha, extendReductionComponent_eq e _ ha,
      extendMap_f _ e ha, extendMap_f _ e ha, restrict.map_comp, restrict.map_comp]
    have h := congrArg (fun p => HomologicalComplex.Hom.f p a) (augmentedReduction_natural f)
    change (augmentedShiftedMap ℤ ℤ f).f a ≫ (augmentedReduction Y).f a =
      (augmentedReduction X).f a ≫ restrict.map ((augmentedShiftedMap Z₂ Z₂ f).f a) at h
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [restrict_map_inv_hom_assoc, reassoc_of% h]
  · exact ((augmentedShifted ℤ ℤ X).isZero_extend_X e i
      (fun a ha => hi ⟨a, ha⟩)).eq_of_src _ _

private lemma reducedReduction_prism {X Y : TopCat.{u}} {f g : X ⟶ Y}
    (H : TopCat.Homotopy f g) (i j : ℤ) :
    (reducedPrism ℤ ℤ H).hom i j ≫ (reducedReduction Y).f j =
      (reducedReduction X).f i ≫ restrict.map ((reducedPrism Z₂ Z₂ H).hom i j) := by
  let e := degreeEmbedding (-1)
  change ((augmentedPrism ℤ ℤ H).extend e).hom i j ≫
      extendReductionComponent e (augmentedReduction Y) j =
    extendReductionComponent e (augmentedReduction X) i ≫
      restrict.map (((augmentedPrism Z₂ Z₂ H).extend e).hom i j)
  by_cases hi : ∃ a, e.f a = i
  · by_cases hj : ∃ b, e.f b = j
    · obtain ⟨a, ha⟩ := hi
      obtain ⟨b, hb⟩ := hj
      rw [extendReductionComponent_eq e _ ha, extendReductionComponent_eq e _ hb,
        Homotopy.extend_hom_eq _ e ha hb, Homotopy.extend_hom_eq _ e ha hb,
        restrict.map_comp, restrict.map_comp]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [restrict_map_inv_hom_assoc, reassoc_of% augmentedReduction_prism H a b]
    · have hz : IsZero ((reducedComplex Z₂ Z₂ Y).X j) :=
        (augmentedShifted Z₂ Z₂ Y).isZero_extend_X e j (fun b hb => hj ⟨b, hb⟩)
      exact (Functor.map_isZero restrict hz).eq_of_tgt _ _
  · exact ((augmentedShifted ℤ ℤ X).isZero_extend_X e i
      (fun a ha => hi ⟨a, ha⟩)).eq_of_src _ _

private def stageReduction (E : Spectrum.{u}) (n : ℕ) :
    (chainsDiagram ℤ E).obj n ⟶ (restrictComplex (.down ℤ)).obj ((chainsDiagram Z₂ E).obj n) where
  f i := (reducedReduction (E.stage n).space).f (i+n)
  comm' i j _ := by
    change (reducedReduction (E.stage n).space).f (i+n) ≫
        restrict.map (_ • (reducedComplex Z₂ Z₂ (E.stage n).space).d (i+n) (j+n)) =
      (_ • (reducedComplex ℤ ℤ (E.stage n).space).d (i+n) (j+n)) ≫
        (reducedReduction (E.stage n).space).f (j+n)
    rw [Functor.map_zsmul, Preadditive.comp_zsmul, Preadditive.zsmul_comp]
    exact congrArg (_ • ·) ((reducedReduction (E.stage n).space).comm (i+n) (j+n))

private def diagramReduction (E : Spectrum.{u}) :
    chainsDiagram ℤ E ⟶ chainsDiagram Z₂ E ⋙ restrictComplex (.down ℤ) :=
  NatTrans.ofSequence (stageReduction E) (by
    intro n
    simp only [Functor.comp_map, chainsDiagram, Functor.ofSequence_map_homOfLE_succ]
    apply HomologicalComplex.Hom.ext
    funext i
    exact (reducedReduction_prism (structureCylinder E n) (i+n) (i+(n+1 : ℕ))))

private lemma diagramReduction_natural {E F : Spectrum.{u}} (f : E ⟶ F) :
    chainsDiagramMap ℤ f ≫ diagramReduction F =
      diagramReduction E ≫ Functor.whiskerRight (chainsDiagramMap Z₂ f) (restrictComplex (.down ℤ)) := by
  apply NatTrans.ext
  funext n
  apply HomologicalComplex.Hom.ext
  funext i
  exact congrArg (fun p => HomologicalComplex.Hom.f p (i+n))
    (reducedReduction_natural (TopCat.ofHom (f.level n).hom))

private instance : PreservesColimitsOfShape ℕ (restrict.{u}) where
  preservesColimit := inferInstance

private instance : PreservesColimitsOfShape ℕ (restrictComplex.{u} (.down ℤ)) :=
  HomologicalComplex.preservesColimitsOfShape_of_eval _ (fun _ =>
    comp_preservesColimitsOfShape _ _)

private def assembledReduction (E : Spectrum.{u}) :
    assembledChains ℤ E ⟶ (restrictComplex (.down ℤ)).obj (assembledChains Z₂ E) :=
  colimMap (diagramReduction E) ≫
    (preservesColimitIso (restrictComplex (.down ℤ)) (chainsDiagram Z₂ E)).inv

@[reassoc]
private lemma stage_assembledReduction (E : Spectrum.{u}) (n : ℕ) :
    colimit.ι (chainsDiagram ℤ E) n ≫ assembledReduction E =
      stageReduction E n ≫ (restrictComplex (.down ℤ)).map (colimit.ι (chainsDiagram Z₂ E) n) := by
  unfold assembledReduction
  rw [ι_colimMap_assoc, ι_preservesColimitIso_inv]
  rfl

private lemma assembledReduction_natural {E F : Spectrum.{u}} (f : E ⟶ F) :
    assembledMap ℤ f ≫ assembledReduction F =
      assembledReduction E ≫ (restrictComplex (.down ℤ)).map (assembledMap Z₂ f) := by
  apply colimit.hom_ext
  intro n
  unfold assembledMap
  rw [ι_colimMap_assoc, stage_assembledReduction, stage_assembledReduction_assoc]
  rw [← (restrictComplex (.down ℤ)).map_comp, ι_colimMap,
    (restrictComplex (.down ℤ)).map_comp]
  have h := congrArg (fun p => NatTrans.app p n) (diagramReduction_natural f)
  change _ ≫ stageReduction F n = stageReduction E n ≫ _ at h
  rw [reassoc_of% h]
  rfl

private lemma restrict_two (Y : ModuleCat.{u} Z₂) : (2 : ℤ) • 𝟙 (restrict.obj Y) = 0 := by
  rw [← restrict.map_id, ← Functor.map_zsmul, two_eq_zero, restrict.map_zero]

private def moduleReductionSequence {X : ModuleCat.{u} ℤ} {Y : ModuleCat.{u} Z₂}
    (r : X ⟶ restrict.obj Y) : ShortComplex (ModuleCat.{u} ℤ) :=
  ShortComplex.mk ((2 : ℤ) • 𝟙 X) r (by
    rw [Preadditive.zsmul_comp, Category.id_comp, ← Category.comp_id r,
      ← Preadditive.comp_zsmul, restrict_two, comp_zero])

private abbrev complexReductionSequence {K : Chains.{u,0} ℤ} {L : Chains.{u,0} Z₂}
    (r : K ⟶ (restrictComplex (.down ℤ)).obj L) : ShortComplex (Chains.{u,0} ℤ) :=
  ShortComplex.mk ((2 : ℤ) • 𝟙 K) r (by
    apply HomologicalComplex.Hom.ext
    funext i
    exact (moduleReductionSequence (r.f i)).zero)

private lemma augmentationReduction_shortExact :
    (moduleReductionSequence (augmentationReduction.{u})).ShortExact where
  mono_f := (ModuleCat.mono_iff_injective _).mpr (by
    intro (x : ULift.{u} ℤ) (y : ULift.{u} ℤ) h
    apply ULift.ext
    have hh : 2 * x.down = 2 * y.down := congrArg (fun z : ULift.{u} ℤ => z.down) h
    omega)
  epi_g := (ModuleCat.epi_iff_surjective _).mpr (by
    intro (y : ULift.{u} Z₂)
    obtain ⟨a, ha⟩ := ZMod.intCast_surjective y.down
    exact ⟨ULift.up a, ULift.ext ha⟩)
  exact := by
    apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr
    intro (x : ULift.{u} ℤ)
    change ULift.up (x.down : Z₂) = (ULift.up 0 : ULift.{u} Z₂) ↔
      ∃ y : ULift.{u} ℤ, (2 : ℤ) • y = x
    constructor
    · intro hx
      have hx' : (x.down : Z₂) = 0 := congrArg ULift.down hx
      obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x.down 2).mp hx'
      exact ⟨ULift.up a, ULift.ext ha.symm⟩
    · rintro ⟨y, rfl⟩
      exact congrArg (fun f => ModuleCat.Hom.hom f y)
        (moduleReductionSequence (augmentationReduction.{u})).zero

private lemma augmentedReduction_shortExact (X : TopCat.{u}) (i : ℕ) :
    (moduleReductionSequence ((augmentedReduction X).f i)).ShortExact := by
  cases i with
  | zero => exact augmentationReduction_shortExact
  | succ i => exact freeReduction_shortExact (Simplex X i)

private lemma two_natural {C : Type*} [Category C] [Preadditive C] {A B : C} (f : A ⟶ B) :
    f ≫ ((2 : ℤ) • 𝟙 B) = ((2 : ℤ) • 𝟙 A) ≫ f := by
  rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp, Category.comp_id, Category.id_comp]

private lemma reducedReduction_shortExact (X : TopCat.{u}) (i : ℤ) :
    (moduleReductionSequence ((reducedReduction X).f i)).ShortExact := by
  let e := degreeEmbedding (-1)
  by_cases hi : ∃ a, e.f a = i
  · obtain ⟨a, ha⟩ := hi
    let ei := (augmentedShifted ℤ ℤ X).extendXIso e ha
    let em := restrict.mapIso ((augmentedShifted Z₂ Z₂ X).extendXIso e ha)
    refine ShortComplex.shortExact_of_iso
      (ShortComplex.isoMk ei ei em (by
        exact two_natural ei.hom) ?_).symm (augmentedReduction_shortExact X a)
    change ei.hom ≫ (augmentedReduction X).f a =
      extendReductionComponent e (augmentedReduction X) i ≫ em.hom
    rw [extendReductionComponent_eq e _ ha]
    change _ = (ei.hom ≫ (augmentedReduction X).f a ≫ em.inv) ≫ em.hom
    simp [Category.assoc]
  · let A := moduleReductionSequence ((reducedReduction X).f i)
    have hz : IsZero A.X₁ :=
      (augmentedShifted ℤ ℤ X).isZero_extend_X e i (fun a ha => hi ⟨a, ha⟩)
    have hm : IsZero A.X₃ := Functor.map_isZero restrict
      ((augmentedShifted Z₂ Z₂ X).isZero_extend_X e i (fun a ha => hi ⟨a, ha⟩))
    exact
      { mono_f := hz.mono _
        epi_g := hm.epi _
        exact := ShortComplex.exact_of_isZero_X₂ _ hz }

private lemma stageReduction_shortExact (E : Spectrum.{u}) (n : ℕ) :
    (complexReductionSequence (stageReduction E n)).ShortExact :=
  (HomologicalComplex.shortExact_iff_degreewise_shortExact _).2
    (fun i => reducedReduction_shortExact (E.stage n).space (i+n))

private instance : HasExactColimitsOfShape ℕ (ModuleCat.{u} ℤ) := by
  let : AB5OfSize.{0,0} AddCommGrpCat.{u} :=
    AB5OfSize_shrink.{0,0,u,u} AddCommGrpCat.{u}
  exact HasExactColimitsOfShape.domain_of_functor ℕ
    (forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u})

private def diagramReductionSequence (E : Spectrum.{u}) :
    ShortComplex (ℕ ⥤ Chains.{u,0} ℤ) :=
  ShortComplex.mk ((2 : ℤ) • 𝟙 _) (diagramReduction E) (by
    apply NatTrans.ext
    funext n
    exact (complexReductionSequence (stageReduction E n)).zero)

private lemma diagramReduction_shortExact (E : Spectrum.{u}) :
    (diagramReductionSequence E).ShortExact := by
  let evals := fun n : ℕ => (evaluation ℕ (Chains.{u,0} ℤ)).obj n
  have he : JointlyReflectIsomorphisms evals :=
    ⟨fun f h => by
      have : ∀ n, IsIso (f.app n) := h
      exact NatIso.isIso_of_isIso_app f⟩
  exact (he.shortExact_iff _).mpr (stageReduction_shortExact E)

private lemma assembledReduction_shortExact (E : Spectrum.{u}) :
    (complexReductionSequence (assembledReduction E)).ShortExact := by
  have h := (diagramReduction_shortExact E).map_of_exact colim
  refine ShortComplex.shortExact_of_iso
    (ShortComplex.isoMk (S₁ := (diagramReductionSequence E).map colim)
      (Iso.refl _) (Iso.refl _) (preservesColimitIso (restrictComplex (.down ℤ)) (chainsDiagram Z₂ E)).symm ?_ ?_) h
  · change 𝟙 _ ≫ ((2 : ℤ) • 𝟙 (assembledChains ℤ E)) =
      colim.map ((2 : ℤ) • 𝟙 (chainsDiagram ℤ E)) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id, Functor.map_zsmul,
      (colim : (ℕ ⥤ Chains.{u,0} ℤ) ⥤ _).map_id]
    rfl
  · exact (Category.id_comp _).trans rfl

private abbrev restriction := restrictComplex.{u} (.down ℤ)

/-- Reduction on the assembled relative chains is induced by the square of
assembled absolute reduction maps. -/
private def relativeReduction {E F : Spectrum.{u}} (f : E ⟶ F) :
    relativeChains ℤ f ⟶ restriction.obj (relativeChains Z₂ f) :=
  cokernel.map (assembledMap ℤ f) (restriction.map (assembledMap Z₂ f))
    (assembledReduction E) (assembledReduction F) (assembledReduction_natural f) ≫
      (PreservesCokernel.iso restriction (assembledMap Z₂ f)).inv

@[reassoc]
private lemma relativeReduction_projection {E F : Spectrum.{u}} (f : E ⟶ F) :
    cokernel.π (assembledMap ℤ f) ≫ relativeReduction f =
      assembledReduction F ≫ restriction.map (cokernel.π (assembledMap Z₂ f)) := by
  unfold relativeReduction
  rw [cokernel.π_desc_assoc]
  simp

/-- In a reduction square between short exact rows, short exactness of the
first two reduction sequences implies short exactness of the third. -/
private lemma relativeModuleReduction_shortExact {S : ShortComplex (ModuleCat.{u} ℤ)}
    {T : ShortComplex (ModuleCat.{u} Z₂)} (φ : S ⟶ T.map restrict)
    (hS : S.ShortExact) (hT : T.ShortExact)
    (h₁ : (moduleReductionSequence φ.τ₁).ShortExact)
    (h₂ : (moduleReductionSequence φ.τ₂).ShortExact) :
    (moduleReductionSequence φ.τ₃).ShortExact := by
  have hT' : (T.map restrict).ShortExact := hT.map_of_exact restrict
  have hcomm₁ (a : S.X₁) : (T.map restrict).f (φ.τ₁ a) = φ.τ₂ (S.f a) :=
    congrArg (fun p => ModuleCat.Hom.hom p a) φ.comm₁₂
  have hcomm₂ (b : S.X₂) : (T.map restrict).g (φ.τ₂ b) = φ.τ₃ (S.g b) :=
    congrArg (fun p => ModuleCat.Hom.hom p b) φ.comm₂₃
  have hlift := (ShortComplex.moduleCat_exact_iff (moduleReductionSequence φ.τ₂)).mp h₂.exact
  have hzero₂ (b : S.X₂) : φ.τ₂ ((2 : ℤ) • b) = 0 :=
    (moduleReductionSequence φ.τ₂).zero_apply b
  refine { mono_f := ?mono, epi_g := ?epi, exact := ?exactness }
  case mono =>
    apply (ModuleCat.mono_iff_injective _).mpr
    change Function.Injective (fun c : S.X₃ => (2 : ℤ) • c)
    suffices hz : ∀ c : S.X₃, (2 : ℤ) • c = 0 → c = 0 by
      intro x y h
      exact sub_eq_zero.mp (hz (x - y) (by rw [zsmul_sub, sub_eq_zero.mpr h]))
    intro c hc
    obtain ⟨b, rfl⟩ := hS.moduleCat_surjective_g c
    have hb : S.g ((2 : ℤ) • b) = 0 := by
      exact (map_zsmul S.g.hom (2 : ℤ) b).trans hc
    obtain ⟨a, ha⟩ := (ShortComplex.moduleCat_exact_iff S).mp hS.exact _ hb
    have hred : φ.τ₁ a = 0 := by
      apply hT'.moduleCat_injective_f
      rw [hcomm₁, ha, hzero₂, (T.map restrict).f.hom.map_zero]
    obtain ⟨a', ha'⟩ := (ShortComplex.moduleCat_exact_iff _).mp h₁.exact _ hred
    change (2 : ℤ) • a' = a at ha'
    have hbb : S.f a' = b := by
      apply h₂.moduleCat_injective_f
      change (2 : ℤ) • S.f a' = (2 : ℤ) • b
      exact (map_zsmul S.f.hom (2 : ℤ) a').symm.trans (ha' ▸ ha)
    rw [← hbb, ShortComplex.moduleCat_zero_apply]
  case epi =>
    apply (ModuleCat.epi_iff_surjective _).mpr
    intro c
    obtain ⟨b, hb⟩ := hT'.moduleCat_surjective_g c
    obtain ⟨x, rfl⟩ := h₂.moduleCat_surjective_g b
    exact ⟨S.g x, (hcomm₂ x).symm.trans hb⟩
  case exactness =>
    apply (ShortComplex.moduleCat_exact_iff _).mpr
    intro c hc
    obtain ⟨b, rfl⟩ := hS.moduleCat_surjective_g c
    have hb : (T.map restrict).g (φ.τ₂ b) = 0 := (hcomm₂ b).trans hc
    obtain ⟨a, ha⟩ := (ShortComplex.moduleCat_exact_iff _).mp hT'.exact _ hb
    obtain ⟨x, rfl⟩ := h₁.moduleCat_surjective_g a
    have hz : φ.τ₂ (b - S.f x) = 0 := by
      change φ.τ₂.hom (b - S.f x) = 0
      rw [φ.τ₂.hom.map_sub]
      exact sub_eq_zero.mpr (ha.symm.trans (hcomm₁ x))
    obtain ⟨y, hy⟩ := hlift _ hz
    change (2 : ℤ) • y = b - S.f x at hy
    refine ⟨S.g y, ?_⟩
    change (2 : ℤ) • S.g y = S.g b
    calc
      _ = S.g ((2 : ℤ) • y) := (map_zsmul S.g.hom (2 : ℤ) y).symm
      _ = S.g (b - S.f x) := congrArg S.g hy
      _ = S.g b := (S.g.hom.map_sub b (S.f x)).trans
        (by rw [ShortComplex.moduleCat_zero_apply, sub_zero])

private abbrev pairSequence (R : Type) [CommRing R] {E F : Spectrum.{u}} (f : E ⟶ F) :=
  ShortComplex.cokernelSequence (assembledMap R f)

private lemma pairSequence_shortExact (R : Type) [CommRing R] {E F : Spectrum.{u}} (f : E ⟶ F)
    (hf : ∀ n, Topology.IsEmbedding (f.level n).hom) :
    (pairSequence R f).ShortExact := by
  have := assembledMap_mono R f hf
  exact { exact := ShortComplex.cokernelSequence_exact _
          mono_f := ‹Mono (assembledMap R f)›
          epi_g := by change Epi (cokernel.π (assembledMap R f)); infer_instance }

private def pairReduction {E F : Spectrum.{u}} (f : E ⟶ F) :
    pairSequence ℤ f ⟶ (pairSequence Z₂ f).map restriction :=
  ShortComplex.Hom.mk (assembledReduction E) (assembledReduction F) (relativeReduction f)
    (assembledReduction_natural f).symm (relativeReduction_projection f).symm

private lemma relativeReduction_shortExact {E F : Spectrum.{u}} (f : E ⟶ F)
    (hf : ∀ n, Topology.IsEmbedding (f.level n).hom) :
    (complexReductionSequence (relativeReduction f)).ShortExact := by
  apply (HomologicalComplex.shortExact_iff_degreewise_shortExact _).mpr
  intro i
  let evZ := HomologicalComplex.eval (ModuleCat.{u} ℤ) (ComplexShape.down ℤ) i
  let evF := HomologicalComplex.eval (ModuleCat.{u} Z₂) (ComplexShape.down ℤ) i
  let S := (pairSequence ℤ f).map evZ
  let T := (pairSequence Z₂ f).map evF
  let φ : S ⟶ T.map restrict := evZ.mapShortComplex.map (pairReduction f)
  have h₁ : (moduleReductionSequence ((assembledReduction E).f i)).ShortExact :=
    (HomologicalComplex.shortExact_iff_degreewise_shortExact _).mp
      (assembledReduction_shortExact E) i
  have h₂ : (moduleReductionSequence ((assembledReduction F).f i)).ShortExact :=
    (HomologicalComplex.shortExact_iff_degreewise_shortExact _).mp
      (assembledReduction_shortExact F) i
  exact relativeModuleReduction_shortExact φ
    ((pairSequence_shortExact ℤ f hf).map_of_exact evZ)
    ((pairSequence_shortExact Z₂ f hf).map_of_exact evF) h₁ h₂

private def restrictedHomology (C : Chains.{u,0} Z₂) (k : ℤ) :
    (restriction.obj C).homology k ≅ restrict.obj (C.homology k) :=
  (C.sc k).mapHomologyIso restrict

@[reassoc]
private lemma restrictedHomology_natural {C D : Chains.{u,0} Z₂} (f : C ⟶ D) (k : ℤ) :
    homologyMap (restriction.map f) k ≫ (restrictedHomology D k).hom =
      (restrictedHomology C k).hom ≫ restrict.map (homologyMap f k) :=
  ShortComplex.mapHomologyIso_hom_naturality ((shortComplexFunctor _ _ k).map f) restrict

private lemma restrictedHomology_cycle (C : Chains.{u,0} Z₂) {k l : ℤ}
    (hl : (ComplexShape.down ℤ).next k = l) (x : C.X k) (hx : C.d k l x = 0) :
    (restrictedHomology C k).hom ((restriction.obj C).homologyπ k
      ((restriction.obj C).cyclesMk x l hl hx)) =
      C.homologyπ k (C.cyclesMk x l hl hx) := by
  let S := C.sc k
  let h := S.homologyData.left
  let h' := h.map restrict
  let x₁ := (restriction.obj C).cyclesMk x l hl hx
  let x₂ := C.cyclesMk x l hl hx
  have he : h'.cyclesIso.hom x₁ = h.cyclesIso.hom x₂ := by
    have hm : Mono (restrict.map h.i) := inferInstance
    apply (ModuleCat.mono_iff_injective _).mp hm
    exact (congrArg (fun p => ModuleCat.Hom.hom p x₁) h'.cyclesIso_hom_comp_i).trans
      ((i_cyclesMk (restriction.obj C) x l hl hx).trans
        ((i_cyclesMk C x l hl hx).symm.trans
          (congrArg (fun p => ModuleCat.Hom.hom p x₂) h.cyclesIso_hom_comp_i).symm))
  have eq := h'.homologyπ_comp_homologyIso_hom
  have eq' := h.homologyπ_comp_homologyIso_hom
  change _ ≫ h.homologyIso.hom = _ at eq'
  have hId : h.homologyIso.hom = 𝟙 S.homology := by
    exact S.leftHomologyIso.inv_hom_id
  rw [hId, Category.comp_id] at eq'
  exact (congrArg (fun p => ModuleCat.Hom.hom p x₁) eq).trans
    ((congrArg (fun z => (restrict.map h.π) z) he).trans
      (congrArg (fun p => ModuleCat.Hom.hom p x₂) eq').symm)

private lemma restrictedConnecting (S : ShortComplex (Chains.{u,0} Z₂))
    (hs : S.ShortExact) {k l : ℤ} (hkl : (ComplexShape.down ℤ).Rel k l) :
    (hs.map_of_exact restriction).δ k l hkl ≫ (restrictedHomology S.X₁ l).hom =
      (restrictedHomology S.X₃ k).hom ≫ restrict.map (hs.δ k l hkl) := by
  let T := S.map restriction
  have ht : T.ShortExact := hs.map_of_exact restriction
  apply (cancel_epi (T.X₃.homologyπ k)).mp
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  let x : S.X₃.X k := T.X₃.iCycles k z
  have hl := (ComplexShape.down ℤ).next_eq' hkl
  have hx : S.X₃.d k l x = 0 := by
    have eq := T.X₃.iCycles_d k l
    exact congrArg (fun p => ModuleCat.Hom.hom p z) eq
  have hz : T.X₃.cyclesMk x l hl hx = z :=
    (ModuleCat.mono_iff_injective (T.X₃.iCycles k)).mp inferInstance (i_cyclesMk T.X₃ x l hl hx)
  obtain ⟨b, hb⟩ := ((HomologicalComplex.shortExact_iff_degreewise_shortExact _).mp hs k).surjective_g x
  have hkb : S.g.f l (S.X₂.d k l b) = 0 := by
    have eq := S.g.comm k l
    exact (congrArg (fun p => ModuleCat.Hom.hom p b) eq).symm.trans
      ((congrArg (fun v => S.X₃.d k l v) hb).trans hx)
  obtain ⟨a, ha⟩ := (ShortComplex.moduleCat_exact_iff _).mp
    ((HomologicalComplex.shortExact_iff_degreewise_shortExact _).mp hs l).exact _ hkb
  let j := (ComplexShape.down ℤ).next l
  have ha₀ := hs.d_eq_zero_of_f_eq_d_apply k l b a ha j
  have hS := hs.δ_apply k l hkl x hx b hb a ha j rfl
  have hT := ht.δ_apply k l hkl x hx b hb a ha j rfl
  change (restrictedHomology S.X₁ l).hom (ht.δ k l hkl (T.X₃.homologyπ k z)) =
    hs.δ k l hkl ((restrictedHomology S.X₃ k).hom (T.X₃.homologyπ k z))
  rw [← hz]
  exact (congrArg (fun v => (restrictedHomology S.X₁ l).hom v) hT).trans
    ((restrictedHomology_cycle S.X₁ rfl a ha₀).trans
      (hS.symm.trans (congrArg (fun v => hs.δ k l hkl v)
        (restrictedHomology_cycle S.X₃ hl x hx).symm)))

private abbrev skeletalStep (E : FilteredCW.{u}) (k : ℤ) :=
  E.skelInclusion (show k - 1 ≤ k by omega)

private def layerReduction (E : FilteredCW.{u}) (k : ℤ) :
    E.layer ℤ k ⟶ restrict.obj (E.layer Z₂ k) :=
  homologyMap (relativeReduction (skeletalStep E k)) k ≫
    (restrictedHomology (relativeChains Z₂ (skeletalStep E k)) k).hom

private lemma layerReduction_zero (E : FilteredCW.{u}) (k : ℤ) :
    ((2 : ℤ) • 𝟙 (E.layer ℤ k)) ≫ layerReduction E k = 0 :=
  (moduleReductionSequence (layerReduction E k)).zero

private def layerReduction_cokernel (E : FilteredCW.{u}) (k : ℤ)
    (hz : IsZero (relativeHomology ℤ (skeletalStep E k) (k - 1))) :
    IsColimit (CokernelCofork.ofπ (layerReduction E k) (layerReduction_zero E k)) :=
  IsCokernel.cokernelIso _ _ (homologyReductionCokernel
    (relativeReduction (skeletalStep E k)) _
    (relativeReduction_shortExact (skeletalStep E k) (E.skelInclusion_embedding _))
    k hz) (restrictedHomology (relativeChains Z₂ (skeletalStep E k)) k) rfl

@[reassoc]
private lemma relativeReduction_connecting {E F : Spectrum.{u}} (f : E ⟶ F)
    (hf : ∀ n, Topology.IsEmbedding (f.level n).hom) (k : ℤ) :
    relativeConnecting ℤ f hf k ≫ homologyMap (assembledReduction E) (k-1) ≫
        (restrictedHomology (assembledChains Z₂ E) (k-1)).hom =
      homologyMap (relativeReduction f) k ≫ (restrictedHomology (relativeChains Z₂ f) k).hom ≫
        restrict.map (relativeConnecting Z₂ f hf k) := by
  let hZ := pairSequence_shortExact ℤ f hf
  let hM := pairSequence_shortExact Z₂ f hf
  have hk : (ComplexShape.down ℤ).Rel k (k-1) := by change k-1+1=k; omega
  have hn := HomologicalComplex.HomologySequence.δ_naturality (pairReduction f)
    hZ (hM.map_of_exact restriction) k (k-1) hk
  change hZ.δ k (k-1) hk ≫ homologyMap (assembledReduction E) (k-1) =
    homologyMap (relativeReduction f) k ≫ (hM.map_of_exact restriction).δ k (k-1) hk at hn
  change hZ.δ k (k-1) hk ≫ _ ≫ _ = _ ≫ _ ≫ restrict.map (hM.δ k (k-1) hk)
  rw [reassoc_of% hn]
  exact congrArg (homologyMap (relativeReduction f) k ≫ ·)
    (restrictedConnecting _ hM hk)

@[reassoc]
private lemma relativeProjection_reduction {E F : Spectrum.{u}} (f : E ⟶ F) (k : ℤ) :
    relativeProjection ℤ f k ≫ homologyMap (relativeReduction f) k ≫
      (restrictedHomology (relativeChains Z₂ f) k).hom =
    homologyMap (assembledReduction F) k ≫ (restrictedHomology (assembledChains Z₂ F) k).hom ≫
      restrict.map (relativeProjection Z₂ f k) := by
  unfold relativeProjection
  rw [← homologyMap_comp_assoc, relativeReduction_projection, homologyMap_comp, Category.assoc]
  exact congrArg (homologyMap (assembledReduction F) k ≫ ·)
    (restrictedHomology_natural (cokernel.π (assembledMap Z₂ f)) k)

private lemma layerReduction_boundary (E : FilteredCW.{u}) (k : ℤ) :
    E.boundary ℤ k ≫ layerReduction E (k-1) =
      layerReduction E k ≫ restrict.map (E.boundary Z₂ k) := by
  unfold FilteredCW.boundary layerReduction
  rw [restrict.map_comp, Category.assoc, relativeProjection_reduction,
    relativeReduction_connecting_assoc]
  exact (Category.assoc _ _ _).symm

open JointGeometry.CellularSpectrum.Specs (cellularComplex)

private lemma cellular_d_pred (R : Type) [CommRing R] (E : FilteredCW.{u}) (k : ℤ) :
    (cellularComplex R E).d k (k-1) = E.boundary R k := by
  change (if h : k - 1 = k - 1 then E.boundary R k ≫ eqToHom (congrArg (E.layer R) h) else 0) = _
  simp

/-- Exact coefficient reduction and concentration of the integral relative
layers give the chain isomorphism, via the actual cellular boundaries. -/
private theorem coefficientChange_of_layerVanishing
    (hv : JointGeometry.CellularSpectrum.Specs.Expected.layerVanishing.{u,0}) :
    Specs.Expected.coefficientChange.{u} := by
  intro E _
  let e (k : ℤ) := extensionIso (layerReduction E k) (layerReduction_zero E k)
    (layerReduction_cokernel E k (hv ℤ E k (k - 1) (by omega)))
  refine ⟨HomologicalComplex.Hom.isoOfComponents e (fun i j hij => ?_)⟩
  have hj : i - 1 = j := by change j+1=i at hij; omega
  subst j
  have he := extensionIso_natural
    (layerReduction_cokernel E i (hv ℤ E i (i - 1) (by omega)))
    (layerReduction_cokernel E (i-1) (hv ℤ E (i-1) (i-1-1) (by omega)))
    (layerReduction_boundary E i)
  change (e i).hom ≫ (cellularComplex Z₂ E).d i (i-1) =
    extend.map ((cellularComplex ℤ E).d i (i-1)) ≫ (e (i-1)).hom
  rw [cellular_d_pred, cellular_d_pred]
  exact he.symm

section PointedCW

open Metric Set Topology
open JointGeometry.StableChains.Specs (FilteredCW)

variable {X : Type u} [TopologicalSpace X] (x : X)
variable [RelCWComplex (univ : Set X) {x}]

private abbrev basedCell (n : ℕ) :=
  RelCWComplex.cell (univ : Set X) n ⊕ PLift (n = 0)

private def vertexChart (n : ℕ) (h : n = 0) : PartialEquiv (Fin n → ℝ) X where
  toFun := fun _ => x
  invFun := fun _ => 0
  source := ball 0 1
  target := {x}
  map_source' _ _ := rfl
  map_target' _ _ := mem_ball_self zero_lt_one
  left_inv' y _ := by subst n; exact Subsingleton.elim _ _
  right_inv' y hy := (mem_singleton_iff.mp hy).symm

private def basedChart (n : ℕ) (c : basedCell x n) : PartialEquiv (Fin n → ℝ) X :=
  match c with
  | Sum.inl a => RelCWComplex.map n a
  | Sum.inr h => vertexChart x n h.down

omit [TopologicalSpace X] [RelCWComplex (univ : Set X) {x}] in
private lemma vertexChart_image (n : ℕ) (h : n = 0) (s : Set (Fin n → ℝ))
    (hs : (0 : Fin n → ℝ) ∈ s) : vertexChart x n h '' s = {x} := by
  ext y
  simp only [mem_image, mem_singleton_iff]
  exact ⟨fun ⟨_, _, e⟩ => e.symm, fun e => ⟨0, hs, e.symm⟩⟩

private lemma basedChart_disjoint [T2Space X] (a b : Σ n, basedCell x n) (hne : a ≠ b) :
    Disjoint (basedChart x a.1 a.2 '' ball 0 1) (basedChart x b.1 b.2 '' ball 0 1) := by
  rcases a with ⟨n, a | a⟩ <;> rcases b with ⟨m, b | b⟩
  · exact RelCWComplex.pairwiseDisjoint (C := (univ : Set X)) (mem_univ ⟨n,a⟩)
      (mem_univ ⟨m,b⟩) (fun he => hne (congrArg
        (fun z : Σ n, RelCWComplex.cell (univ : Set X) n =>
          (⟨z.1, Sum.inl z.2⟩ : Σ n, basedCell x n)) he))
  · change Disjoint (RelCWComplex.openCell (C := (univ : Set X)) n a)
      (vertexChart x m b.down '' ball 0 1)
    rw [vertexChart_image x m b.down _ (mem_ball_self zero_lt_one)]
    exact RelCWComplex.disjointBase _ _
  · change Disjoint (vertexChart x n a.down '' ball 0 1)
      (RelCWComplex.openCell (C := (univ : Set X)) m b)
    rw [vertexChart_image x n a.down _ (mem_ball_self zero_lt_one)]
    exact (RelCWComplex.disjointBase _ _).symm
  · exact False.elim (hne (by obtain ⟨rfl⟩ := a; obtain ⟨rfl⟩ := b; rfl))

private lemma basedChart_boundary (n : ℕ) (c : basedCell x n) :
    ∃ F : ∀ m, Finset (basedCell x m),
      MapsTo (basedChart x n c) (sphere 0 1)
        (⋃ (m < n) (i ∈ F m), basedChart x m i '' closedBall 0 1) := by
  classical
  rcases c with c | ⟨hzero⟩
  · obtain ⟨F, hF⟩ := RelCWComplex.mapsTo n c
    let G (m : ℕ) : Finset (basedCell x m) :=
      if h : m = 0 then insert (.inr ⟨h⟩) ((F m).image Sum.inl) else (F m).image Sum.inl
    refine ⟨G, fun y hy => ?_⟩
    rcases hF hy with hy' | hy'
    · have hn : 0 < n := by
        by_contra h
        have hzero : n = 0 := by omega
        subst n
        have eq : y = 0 := Subsingleton.elim _ _
        rw [eq] at hy
        exact zero_ne_one (dist_self (0 : Fin 0 → ℝ) ▸ (Metric.mem_sphere.mp hy))
      refine mem_iUnion₂.mpr ⟨0, hn, mem_iUnion₂.mpr ⟨.inr ⟨rfl⟩, by simp [G], ?_⟩⟩
      change _ ∈ vertexChart x 0 rfl '' closedBall 0 1
      rwa [vertexChart_image x 0 rfl _ (mem_closedBall_self zero_le_one)]
    · obtain ⟨m, hm, i, hi, hmem⟩ := by
        simpa only [mem_iUnion, exists_prop] using hy'
      have hi' : Sum.inl i ∈ G m := by
        have he : Sum.inl i ∈ (F m).image (Sum.inl : _ → basedCell x m) := Finset.mem_image_of_mem _ hi
        by_cases h : m = 0 <;> simp [G, h, he]
      exact mem_iUnion₂.mpr ⟨m, hm, mem_iUnion₂.mpr ⟨.inl i, hi', hmem⟩⟩
  · have hn := hzero.down
    subst n
    refine ⟨fun _ => ∅, fun y hy => ?_⟩
    have eq : y = 0 := Subsingleton.elim _ _
    rw [eq] at hy
    exact (zero_ne_one (dist_self (0 : Fin 0 → ℝ) ▸ (Metric.mem_sphere.mp hy))).elim

/-- Adjoin the distinguished point as a zero-cell to the relative CW structure. -/
@[instance_reducible] private def basedCWComplex [T2Space X] : CWComplex (univ : Set X) where
  cell := basedCell x
  map := basedChart x
  source_eq n c := by cases c with
    | inl c => exact RelCWComplex.source_eq n c
    | inr _ => rfl
  continuousOn n c := by cases c with
    | inl c => exact RelCWComplex.continuousOn n c
    | inr _ => exact continuousOn_const
  continuousOn_symm n c := by cases c with
    | inl c => exact RelCWComplex.continuousOn_symm n c
    | inr _ => exact continuousOn_const
  pairwiseDisjoint' := fun a _ b _ hab => basedChart_disjoint x a b hab
  mapsTo' := basedChart_boundary x
  closed' A hA h := by
    apply RelCWComplex.closed' A hA
    refine ⟨fun n j => h n (.inl j), ?_⟩
    have h0 := h 0 (.inr ⟨rfl⟩)
    change IsClosed (A ∩ (vertexChart x 0 rfl '' closedBall 0 1)) at h0
    rwa [vertexChart_image x 0 rfl _ (mem_closedBall_self zero_le_one)] at h0
  union' := by
    apply eq_univ_of_univ_subset
    intro y _
    have hy : y ∈ ({x} : Set X) ∪ ⋃ (n : ℕ) (j : RelCWComplex.cell (univ : Set X) n),
        RelCWComplex.closedCell n j := by rw [RelCWComplex.union (C := (univ : Set X))]; trivial
    rcases hy with hy | hy
    · refine mem_iUnion₂.mpr ⟨0, .inr ⟨rfl⟩, ?_⟩
      rwa [show basedChart x 0 (.inr ⟨rfl⟩) '' closedBall 0 1 = {x} from
        vertexChart_image x 0 rfl _ (mem_closedBall_self zero_le_one)]
    · obtain ⟨n, c, hc⟩ := mem_iUnion₂.mp hy
      exact mem_iUnion₂.mpr ⟨n, .inl c, hc⟩

private lemma positiveSkeleton_eq [T2Space X] (d : ℕ) :
    letI := basedCWComplex x
    (@RelCWComplex.skeletonLT X _ ‹T2Space X› (univ : Set X) ∅
      (CWComplex.instRelCWComplex _) ((d + 1 : ℕ) : ℕ∞) : Set X) =
      @RelCWComplex.skeletonLT X _ ‹T2Space X› (univ : Set X) {x} _ ((d + 1 : ℕ) : ℕ∞) := by
  let old := ‹RelCWComplex (univ : Set X) {x}›
  let := basedCWComplex x
  ext y
  change y ∈ @RelCWComplex.skeletonLT X _ ‹T2Space X› (univ : Set X) ∅
    (CWComplex.instRelCWComplex _) ((d + 1 : ℕ) : ℕ∞) ↔
    y ∈ @RelCWComplex.skeletonLT X _ ‹T2Space X› (univ : Set X) {x} old ((d + 1 : ℕ) : ℕ∞)
  refine (CWComplex.mem_skeletonLT_iff (C := (univ : Set X)) (x := y)).trans ?_
  refine Iff.trans ?_ (@RelCWComplex.mem_skeletonLT_iff X _ (univ : Set X) {x}
    ‹T2Space X› old ((d + 1 : ℕ) : ℕ∞) y).symm
  constructor
  · rintro ⟨m, hm, c | ⟨hzero⟩, hy⟩
    · exact Or.inr ⟨m, hm, c, hy⟩
    · have hm0 := hzero.down
      subst m
      apply Or.inl
      change y ∈ vertexChart x 0 rfl '' ball 0 1 at hy
      rwa [vertexChart_image x 0 rfl _ (mem_ball_self zero_lt_one)] at hy
  · rintro (hy | ⟨m, hm, c, hy⟩)
    · refine ⟨0, by exact_mod_cast Nat.zero_lt_succ d, Sum.inr ⟨rfl⟩, ?_⟩
      change y ∈ vertexChart x 0 rfl '' ball 0 1
      rwa [vertexChart_image x 0 rfl _ (mem_ball_self zero_lt_one)]
    · exact ⟨m, hm, Sum.inl c, hy⟩

end PointedCW

section EuclideanCharts

open Set Metric Topology

private theorem euclideanCubeChart (n : ℕ) :
    ∃ e : EuclideanSpace ℝ (Fin n) ≃ₜ (Fin n → ℝ),
      e '' ball 0 1 = ball 0 1 ∧ e '' closedBall 0 1 = closedBall 0 1 ∧
      e '' sphere 0 1 = sphere 0 1 := by
  let p := EuclideanSpace.equiv (Fin n) ℝ
  let B := ball (0 : Fin n → ℝ) 1
  let C := p.symm '' B
  have hc : Convex ℝ C := (convex_ball _ _).linear_image p.symm.toLinearMap
  have ho : IsOpen C := p.symm.toHomeomorph.isOpenMap B isOpen_ball
  have hne : (interior C).Nonempty :=
    ho.interior_eq.symm ▸ (nonempty_ball.mpr (by norm_num : (0 : ℝ) < 1)).image _
  have hb : Bornology.IsBounded C :=
    ((isCompact_closedBall (0 : Fin n → ℝ) 1).image p.symm.continuous).isBounded.subset
      (Set.image_mono ball_subset_closedBall)
  obtain ⟨g, hg₁, hg₂, hg₃⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hne hb
  have h₁ : g '' (p.symm '' B) = ball 0 1 := by rwa [ho.interior_eq] at hg₁
  have h₂ : g '' (p.symm '' closedBall 0 1) = closedBall 0 1 := by
    rwa [show closure C = p.symm '' closedBall 0 1 by
      change closure (p.symm.toHomeomorph '' B) = _
      rw [← p.symm.toHomeomorph.image_closure, closure_ball _ one_ne_zero]; rfl] at hg₂
  have h₃ : g '' (p.symm '' sphere 0 1) = sphere 0 1 := by
    rwa [show frontier C = p.symm '' sphere 0 1 by
      change frontier (p.symm.toHomeomorph '' B) = _
      rw [← p.symm.toHomeomorph.image_frontier, frontier_ball _ one_ne_zero]; rfl] at hg₃
  refine ⟨g.symm.trans p.toHomeomorph, ?_, ?_, ?_⟩
  all_goals simp only [Homeomorph.trans_apply, ← Set.image_image]
  · rw [← h₁]
    simp [Set.image_image, B]
  · rw [← h₂]
    simp [Set.image_image]
  · rw [← h₃]
    simp [Set.image_image]

private def euclideanChart (n : ℕ) := (euclideanCubeChart n).choose

private lemma euclideanChart_ball (n : ℕ) :
    euclideanChart n '' ball 0 1 = ball 0 1 :=
  (euclideanCubeChart n).choose_spec.1

private lemma euclideanChart_closedBall (n : ℕ) :
    euclideanChart n '' closedBall 0 1 = closedBall 0 1 :=
  (euclideanCubeChart n).choose_spec.2.1

private lemma euclideanChart_sphere (n : ℕ) :
    euclideanChart n '' sphere 0 1 = sphere 0 1 :=
  (euclideanCubeChart n).choose_spec.2.2

end EuclideanCharts

section CellularCharts

open Set Metric Topology
open P202.Cellular (Disk OpenDisk Sphere)

variable {X : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]

private abbrev stageCell (n : ℕ) := RelCWComplex.cell (univ : Set X) n

private def diskCoordinates (n : ℕ) : Disk n ≃ₜ closedBall (0 : Fin n → ℝ) 1 :=
  ((euclideanChart n).image _).trans (Homeomorph.setCongr (euclideanChart_closedBall n))

@[instance_reducible] private def cubeCellStructure : P202.Cellular.CellStructure X where
  Cell := stageCell (X := X)
  characteristic n c :=
    ⟨fun x => Topology.CWComplex.map n c (diskCoordinates n x),
      (Topology.CWComplex.continuousOn n c).comp_continuous (continuous_subtype_val.comp
        (diskCoordinates n).continuous) (fun x => (diskCoordinates n x).property)⟩

local instance : P202.Cellular.CellStructure X := cubeCellStructure

omit [T2Space X] in
private lemma cubeOpenCell (n : ℕ) (c : stageCell (X := X) n) :
    P202.Cellular.openCell X n c = RelCWComplex.openCell (C := (univ : Set X)) n c := by
  change Set.range (fun x : OpenDisk n => Topology.CWComplex.map n c (euclideanChart n x)) =
    Topology.CWComplex.map n c '' ball 0 1
  rw [← euclideanChart_ball n, Set.image_image]
  ext y
  exact ⟨fun ⟨x, hx⟩ => ⟨x.val, x.property, hx⟩, fun ⟨x, hx, hy⟩ => ⟨⟨x, hx⟩, hy⟩⟩

omit [T2Space X] in
private lemma cubeClosedCell (n : ℕ) (c : stageCell (X := X) n) :
    P202.Cellular.closedCell X n c = RelCWComplex.closedCell (C := (univ : Set X)) n c := by
  change Set.range (fun x : Disk n => Topology.CWComplex.map n c (euclideanChart n x)) =
    Topology.CWComplex.map n c '' closedBall 0 1
  rw [← euclideanChart_closedBall n, Set.image_image]
  ext y
  exact ⟨fun ⟨x, hx⟩ => ⟨x.val, x.property, hx⟩, fun ⟨x, hx, hy⟩ => ⟨⟨x, hx⟩, hy⟩⟩

omit [T2Space X] in
private lemma cubeInteriorEmbedding (n : ℕ) (c : stageCell (X := X) n) :
    IsEmbedding (P202.Cellular.interiorMap X n c) := by
  let p : PartialHomeomorph (Fin n → ℝ) X :=
    { toPartialEquiv := Topology.CWComplex.map n c
      continuousOn_toFun := by
        rw [Topology.CWComplex.source_eq]
        exact (Topology.CWComplex.continuousOn n c).mono ball_subset_closedBall
      continuousOn_invFun := Topology.CWComplex.continuousOn_symm n c }
  let e := ((euclideanChart n).image (ball 0 1)).trans
    (Homeomorph.setCongr ((euclideanChart_ball n).trans (Topology.CWComplex.source_eq n c).symm))
  exact p.isEmbedding_restrict.comp e.isEmbedding

omit [T2Space X] in
private lemma cubeBoundary (n : ℕ) (c : stageCell (X := X) n) (x : Sphere n) :
    P202.Cellular.boundaryMap X n c x ∈ RelCWComplex.cellFrontier n c := by
  exact ⟨euclideanChart n x, euclideanChart_sphere n ▸ ⟨x.val, x.property, rfl⟩, rfl⟩

private lemma cubeSkeleton (n : ℕ) :
    P202.Cellular.skeletonLT X n =
      (Topology.CWComplex.skeletonLT (univ : Set X) (n : ℕ∞) : Set X) := by
  ext x
  refine Iff.trans ?_ (CWComplex.mem_skeletonLT_iff (C := (univ : Set X)) (x := x)).symm
  simp only [P202.Cellular.skeletonLT, mem_iUnion, cubeOpenCell, ENat.natCast_lt_natCast]
  rfl

@[instance_reducible] private def cubeCWStructure : P202.Cellular.CWStructure X := by
  refine P202.Topology.cwStructureOfWeak cubeInteriorEmbedding ?_ ?_ ?_ ?_ ?_
  · intro a ha b hb hab
    change Disjoint (P202.Cellular.openCell X a.1 a.2) (P202.Cellular.openCell X b.1 b.2)
    rw [cubeOpenCell, cubeOpenCell]
    exact RelCWComplex.pairwiseDisjoint (C := (univ : Set X)) ha hb hab
  · simp only [cubeOpenCell]
    exact CWComplex.iUnion_openCell_eq_complex (C := (univ : Set X))
  · intro n c x _
    obtain ⟨I, hI⟩ := CWComplex.cellFrontier_subset_finite_openCell n c
    obtain ⟨m, hm, a, _, ha⟩ := by
      simpa only [mem_iUnion, exists_prop] using hI (cubeBoundary n c x)
    simp only [P202.Cellular.skeletonLT, mem_iUnion, cubeOpenCell]
    exact ⟨m, hm, a, ha⟩
  · intro n c
    classical
    obtain ⟨I, hI⟩ := CWComplex.cellFrontier_subset_finite_openCell n c
    let F : Finset (Σ m, stageCell (X := X) m) :=
      insert ⟨n,c⟩ ((Finset.range n).sigma I)
    refine ⟨F, fun x hx => ?_⟩
    rw [cubeClosedCell, ← RelCWComplex.cellFrontier_union_openCell_eq_closedCell] at hx
    rcases hx with hx | hx
    · obtain ⟨m, hm, a, ha, hxa⟩ := by simpa only [mem_iUnion, exists_prop] using hI hx
      exact mem_iUnion₂.mpr ⟨⟨m,a⟩, by simp [F, hm, ha], (cubeOpenCell m a).symm ▸ hxa⟩
    · exact mem_iUnion₂.mpr ⟨⟨n,c⟩, by simp [F], (cubeOpenCell n c).symm ▸ hx⟩
  · intro A
    constructor
    · exact fun h n c => h.preimage (P202.Cellular.characteristic X n c).continuous
    · intro h
      apply (CWComplex.closed (univ : Set X) A (subset_univ _)).mpr
      intro n c
      let f := P202.Cellular.characteristic X n c
      have hf : f '' (f ⁻¹' A) = A ∩ RelCWComplex.closedCell n c := by
        rw [Set.image_preimage_eq_inter_range]
        exact congrArg (A ∩ ·) (cubeClosedCell n c)
      rw [← hf]
      exact ((h n c).isCompact.image f.continuous).isClosed

end CellularCharts

private theorem stagePresentation : JointGeometry.CellularSpectrum.Specs.Expected.stagePresentation.{u} := by
  intro E n
  let X := E.spectrum.stage n
  let := E.hausdorff n
  let := E.cells n
  let := basedCWComplex X.point
  refine ⟨⟨cubeCWStructure, fun d => ?_⟩⟩
  change @P202.Cellular.skeletonLT X _ (cubeCellStructure (X := X)) (d+1) =
    (@Topology.RelCWComplex.skeletonLT _ _ (E.hausdorff n) Set.univ {X.point} (E.cells n)
      (((↑d - ↑n + ↑n + 1 : ℤ).toNat : ℕ) : ℕ∞) : Set X)
  rw [show (↑d - ↑n + ↑n + 1 : ℤ).toNat = d + 1 by omega]
  exact (cubeSkeleton (X := X) (d+1)).trans (positiveSkeleton_eq X.point d)

open JointGeometry.CellularSpectrum.Specs (StageCW)

open private stageWindow evaluateWindow colimitWindow
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableChains
/-- The canonical homology isomorphism for sequential colimits of complexes. -/
private def homologyColimitIso (R : Type v) [CommRing R] (D : ℕ ⥤ Chains.{u,v} R) (q : ℤ) :
    colimit (D ⋙ homologyFunctor _ _ q) ≅ (colimit D).homology q :=
  (colim.mapIso (evaluateWindow R D q)).symm ≪≫
    ((stageWindow R D q).mapHomologyIso colim).symm ≪≫
      (ShortComplex.homologyMapIso (colimitWindow R D q)).symm

private lemma isIso_colimMap_of_eventually_isIso {C : Type*} [Category C]
    [HasColimitsOfShape ℕ C] {F G : ℕ ⥤ C} (α : F ⟶ G) (N : ℕ)
    (h : ∀ n, N ≤ n → IsIso (α.app n)) : IsIso (colimMap α) := by
  let T : ℕ ⥤ ℕ := (show Monotone (fun n : ℕ => n + N) from fun _ _ h => Nat.add_le_add_right h N).functor
  let L : ℕ ⥤ ℕ := (show Monotone (fun n : ℕ => n - N) from fun _ _ h => Nat.sub_le_sub_right h N).functor
  let adj : L ⊣ T := Adjunction.mkOfHomEquiv {
    homEquiv a b := {
      toFun f := homOfLE (show a ≤ b + N by have := leOfHom f; change a - N ≤ b at this; omega)
      invFun f := homOfLE (show a - N ≤ b by have := leOfHom f; change a ≤ b + N at this; omega)
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _ }
    homEquiv_naturality_left_symm := fun _ _ => Subsingleton.elim _ _
    homEquiv_naturality_right := fun _ _ => Subsingleton.elim _ _ }
  let : T.Final := Functor.final_of_adjunction adj
  have : ∀ n, IsIso ((Functor.whiskerLeft T α).app n) := fun n =>
    h (n + N) (Nat.le_add_left N n)
  have : IsIso (Functor.whiskerLeft T α) := NatIso.isIso_of_isIso_app _
  have he : colimit.pre F T ≫ colimMap α =
      colimMap (Functor.whiskerLeft T α) ≫ colimit.pre G T := by
    apply colimit.hom_ext
    intro n
    simp
  have : IsIso (colimit.pre F T ≫ colimMap α) := he.symm ▸ inferInstance
  exact IsIso.of_isIso_comp_left (colimit.pre F T) _

open JointGeometry.StableChains.Specs (regrade regradeMap)
open private signIso from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableChains

private def regradeWindowIso (R : Type v) [CommRing R] (n : ℕ)
    (K : Chains.{u,v} R) (a q b : ℤ) :
    (regrade R n K).sc' a q b ≅ K.sc' (a+n) (q+n) (b+n) :=
ShortComplex.isoMk (signIso R n (K.X (a+n))) (Iso.refl _) (signIso R n (K.X (b+n)))
      (by
        change (((Int.negOnePow (n : ℤ) : ℤˣ) : ℤ) • 𝟙 (K.X (a+n))) ≫ K.d (a+n) (q+n) =
          (((Int.negOnePow (n : ℤ) : ℤˣ) : ℤ) • K.d (a+n) (q+n)) ≫ 𝟙 (K.X (q+n))
        rw [Preadditive.zsmul_comp, Category.id_comp, Category.comp_id])
      (by
        change 𝟙 _ ≫ K.d (q+n) (b+n) =
          (((Int.negOnePow (n : ℤ) : ℤˣ) : ℤ) • K.d (q+n) (b+n)) ≫
            (((Int.negOnePow (n : ℤ) : ℤˣ) : ℤ) • 𝟙 (K.X (b+n)))
        rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.comp_id,
          ← mul_smul, ← Units.val_mul, Int.units_mul_self, Category.id_comp]
        simp)

private lemma regrade_homology_isZero (R : Type v) [CommRing R] (n : ℕ)
    (K : Chains.{u,v} R) (q : ℤ) (hz : IsZero (K.homology (q+n))) :
    IsZero ((regrade R n K).homology q) := by
  let a := q + 1
  let b := q - 1
  have ha : (ComplexShape.down ℤ).prev q = a :=
    (ComplexShape.down ℤ).prev_eq' rfl
  have hb : (ComplexShape.down ℤ).next q = b :=
    (ComplexShape.down ℤ).next_eq' (by change q - 1 + 1 = q; omega)
  have ha' : (ComplexShape.down ℤ).prev (q+n) = a+n :=
    (ComplexShape.down ℤ).prev_eq' (by change q + n + 1 = a + n; dsimp [a]; omega)
  have hb' : (ComplexShape.down ℤ).next (q+n) = b+n :=
    (ComplexShape.down ℤ).next_eq' (by change b + n + 1 = q + n; dsimp [b]; omega)
  let e := (regrade R n K).homologyIsoSc' a q b ha hb ≪≫
    ShortComplex.homologyMapIso (regradeWindowIso R n K a q b) ≪≫
    (K.homologyIsoSc' (a+n) (q+n) (b+n) ha' hb').symm
  exact e.isZero_iff.mpr hz

private def regradeFunctor (R : Type v) [CommRing R] (n : ℕ) : Chains.{u,v} R ⥤ Chains.{u,v} R where
  obj := regrade R n
  map := regradeMap R n

private def regradeCokernelIso (R : Type v) [CommRing R] (n : ℕ)
    {K L : Chains.{u,v} R} (f : K ⟶ L) [Mono f] :
    cokernel (regradeMap R n f) ≅ regrade R n (cokernel f) := by
  have hz : regradeMap R n f ≫ regradeMap R n (cokernel.π f) = 0 := by
    apply HomologicalComplex.Hom.ext
    funext i
    exact congrArg (fun (g : K ⟶ cokernel f) => g.f (i+n)) (cokernel.condition f)
  let S := ShortComplex.mk (regradeMap R n f) (regradeMap R n (cokernel.π f)) hz
  have hp : (ShortComplex.cokernelSequence f).ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact f
      mono_f := by change Mono f; infer_instance }
  have hs : S.ShortExact := by
    apply (HomologicalComplex.shortExact_iff_degreewise_shortExact S).mpr
    intro i
    exact ((HomologicalComplex.shortExact_iff_degreewise_shortExact _).mp hp) (i+n)
  exact (colimit.isColimit _).coconePointUniqueUpToIso hs.gIsCokernel

open P202Specs.RelativeSingularChains (Pair)
open P202Specs.CellularChains (skeletalPair lowerHomeomorph)
open P202.Cellular (CWStructure)
open JointGeometry.Homology.Specs (reducedChains)

private def stagedPair (E : FilteredCW.{u}) (k : ℤ) (n : ℕ) (A : StageCW E n) : Pair.{u} :=
  letI := A.cw
  skeletalPair (E.spectrum.stage n) (k+n).toNat

private def stageTopIso (E : FilteredCW.{u}) (k : ℤ) (n : ℕ) (A : StageCW E n)
    (hk : 0 ≤ k+n) : (E.skeletalStage k n).space ≅ (stagedPair E k n A).space := by
  let d := (k+n).toNat
  have h : (d : ℤ) - n = k := by dsimp [d]; omega
  have hU := A.skeletal d
  rw [h] at hU
  exact TopCat.isoOfHomeo (Homeomorph.setCongr hU.symm)

private def stageBottomIso (E : FilteredCW.{u}) (k : ℤ) (n : ℕ) (A : StageCW E n)
    (hk : 0 < k+n) : (E.skeletalStage (k-1) n).space ≅ (stagedPair E k n A).sub := by
  let := A.cw
  let d := (k+n).toNat
  have h : (k-1+n).toNat+1 = d := by dsimp [d]; omega
  let e := stageTopIso E (k-1) n A (by omega)
  let e' : (stagedPair E (k-1) n A).space ≃ₜ
      P202Specs.CellularChains.skeletalSpace (E.spectrum.stage n) d :=
    Homeomorph.setCongr (congrArg (P202.Cellular.skeletonLT (E.spectrum.stage n)) h)
  exact e ≪≫ TopCat.isoOfHomeo
    (e'.trans (lowerHomeomorph (E.spectrum.stage n) d).symm)

private def stageRelativeIso (R : Type v) [CommRing R] (E : FilteredCW.{u})
    (k : ℤ) (n : ℕ) (A : StageCW E n) (hk : 0 < k + n) :
    letI := A.cw
    cokernel ((chainsDiagramMap R (E.skelInclusion (show k - 1 ≤ k by omega))).app n) ≅
      regrade R n (JointGeometry.Homology.Specs.relativeChains R
        (skeletalPair (E.spectrum.stage n) (k+n).toNat)) := by
  let := A.cw
  let X := E.spectrum.stage n
  let d := (k+n).toNat
  let P := skeletalPair X d
  let e₁ := stageBottomIso E k n A hk
  let e₂ := stageTopIso E k n A hk.le
  let f : (E.skeletalStage (k-1) n).space ⟶ (E.skeletalStage k n).space :=
    TopCat.ofHom ((E.skelInclusion (show k-1 ≤ k by omega)).level n).hom
  have hcomm : f ≫ e₂.hom = e₁.hom ≫ P.inclusion := by ext z; rfl
  have hchain : (reducedChains R).map f ≫ ((reducedChains R).mapIso e₂).hom =
      ((reducedChains R).mapIso e₁).hom ≫ (reducedChains R).map P.inclusion := by
    change _ ≫ (reducedChains R).map e₂.hom = (reducedChains R).map e₁.hom ≫ _
    rw [← Functor.map_comp, ← Functor.map_comp, hcomm]
  let e := cokernel.mapIso ((reducedChains R).map f) ((reducedChains R).map P.inclusion)
    ((reducedChains R).mapIso e₁) ((reducedChains R).mapIso e₂) hchain
  let er := P202.GoodPairQuotient.relativeComparison R P
  have : Mono ((reducedChains R).map f) :=
    JointGeometry.StableChains.Specs.reducedChains_map_mono R f
      (E.skelInclusion_embedding (show k-1 ≤ k by omega) n)
  exact regradeCokernelIso R n ((reducedChains R).map f) ≪≫
    (regradeFunctor R n).mapIso (e ≪≫ er)

open scoped ZeroObject in
private lemma colimit_isZero_of_eventually_isZero {C : Type*} [Category C]
    [HasZeroMorphisms C] [HasZeroObject C] [HasColimitsOfShape ℕ C]
    (F : ℕ ⥤ C) (N : ℕ) (h : ∀ n, N ≤ n → IsZero (F.obj n)) :
    IsZero (colimit F) := by
  let T : ℕ ⥤ C := (Functor.const ℕ).obj (0 : C)
  let α : F ⟶ T := 0
  have hα (n : ℕ) (hn : N ≤ n) : IsIso (α.app n) := by
    have eq : α.app n = ((h n hn).iso (isZero_zero C)).hom := (h n hn).eq_of_src _ _
    rw [eq]
    infer_instance
  have := isIso_colimMap_of_eventually_isIso α N hα
  apply (asIso (colimMap α)).isZero_iff.mpr
  apply (IsZero.iff_id_eq_zero _).mpr
  apply colimit.hom_ext
  intro n
  exact (isZero_zero C).eq_of_src _ _

private theorem layerVanishing : JointGeometry.CellularSpectrum.Specs.Expected.layerVanishing.{u,v} := by
  intro R _ E k q hqk
  let f := E.skelInclusion (show k-1 ≤ k by omega)
  let D := cokernel (chainsDiagramMap R f)
  let e := homologyColimitIso R D q ≪≫ homologyMapIso
    (JointGeometry.StableChains.relativeChainsAssemblyIso R f) q
  apply e.isZero_iff.mp
  apply colimit_isZero_of_eventually_isZero _ (max (1-k).toNat (-q).toNat)
  intro n hn
  have hn1 := (le_max_left (1-k).toNat (-q).toNat).trans hn
  have hn2 := (le_max_right (1-k).toNat (-q).toNat).trans hn
  obtain ⟨A⟩ := stagePresentation E n
  let := A.cw
  let evn := (evaluation ℕ (Chains.{u,v} R)).obj n
  let ec := PreservesCokernel.iso evn (chainsDiagramMap R f) ≪≫
    stageRelativeIso R E k n A (by omega)
  apply (homologyMapIso ec q).isZero_iff.mpr
  apply regrade_homology_isZero
  have eq : (((q+n).toNat : ℕ) : ℤ) = q+n := by omega
  rw [← eq]
  exact P202.Homology.cellularRelativeVanishing
    (E.spectrum.stage n) R R (k+n).toNat (q+n).toNat (by omega)

/-- Extension of scalars to the field of two elements commutes with the cellular
chains of the bounded-below filtered CW spectrum. -/
theorem coefficientChange : Specs.Expected.coefficientChange.{u} :=
  coefficientChange_of_layerVanishing layerVanishing

end JointGeometry.CellularSpectrum.CoefficientChange
