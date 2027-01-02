import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.DualTest
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result2_1
import Mathlib.CategoryTheory.Preadditive.Transfer
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Preadditive.Biproducts
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result2_2
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed
open HomotopicalAlgebra JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs
namespace IndexGeometry.TOP05.FiniteDual
open DualTestSpec FiniteDualSpec
universe u v w

section
variable {C : Type v} [Category.{w} C] [MonoidalCategory C] [MonoidalClosed C]

set_option maxHeartbeats 1000000 in
lemma snake (X : C) (d : 𝟙_ C ⟶ dual X ⊗ X)
    (h : X ◁ d ≫ (α_ _ _ _).inv ≫ (ihom.ev X).app (𝟙_ C) ▷ X =
      (ρ_ X).hom ≫ (λ_ X).inv) :
    d ▷ dual X ≫ (α_ _ _ _).hom ≫ dual X ◁ (ihom.ev X).app (𝟙_ C) =
      (λ_ (dual X)).hom ≫ (ρ_ (dual X)).inv := by
  let D := dual X
  let e : X ⊗ D ⟶ 𝟙_ C := (ihom.ev X).app (𝟙_ C)
  rw [Iso.eq_comp_inv, ← Iso.inv_comp_eq_id]
  apply uncurry_injective
  rw [uncurry_eq, uncurry_eq]
  calc
    _ = 𝟙 (X ⊗ D) ⊗≫ (X ◁ d) ▷ D ⊗≫ ((X ⊗ D) ◁ e ≫ e ▷ (𝟙_ C)) ⊗≫ 𝟙 _ := by
      dsimp [e,D]
      monoidal
    _ = 𝟙 (X ⊗ D) ⊗≫ (X ◁ d ≫ (α_ _ _ _).inv ≫ e ▷ X) ▷ D ⊗≫ e := by
      rw [whisker_exchange]
      monoidal
    _ = X ◁ 𝟙 D ≫ e := by
      dsimp [e,D]
      rw [h]
      monoidal

lemma dualPair (X : C) [IsIso (theta X X)] :
    ∃ p : ExactPairing (dual X) X, p.evaluation' = (ihom.ev X).app (𝟙_ C) := by
  let d := curry (ρ_ X).hom ≫ inv (theta X X)
  have k : d ≫ theta X X = curry (ρ_ X).hom := by simp [d]
  unfold theta at k
  rw [← curry_natural_left, curry_injective.eq_iff] at k
  rw [← Category.assoc, ← Category.assoc, ← Iso.eq_comp_inv] at k
  rw [Category.assoc] at k
  exact ⟨⟨d,_,k,snake X d k⟩,rfl⟩

variable [SymmetricCategory C]

lemma bidualIso (X : C) (p : ExactPairing X (dual X)) (hp : p.evaluation' = evaluation X) :
    IsIso (bidual X) := by
  let a := tensorLeftAdjunction X (dual X)
  let b := ihom.adjunction (dual X)
  let i := a.rightAdjointUniq b
  have k : uncurry (i.hom.app (𝟙_ C)) = a.counit.app (𝟙_ C) :=
    a.homEquiv_symm_rightAdjointUniq_hom_app b _
  have h : bidual X = (ρ_ X).inv ≫ i.hom.app (𝟙_ C) := by
    apply uncurry_injective
    rw [bidual,uncurry_curry,uncurry_natural_left,k,← hp]
    change p.evaluation' = _ ◁ _ ≫ _ ◁ 𝟙 _ ≫ (α_ _ _ _).inv ≫ p.evaluation' ▷ _ ≫ (λ_ _).hom
    monoidal
  rw [h]
  infer_instance
end

section
variable {C : Type v} [Category.{w} C] [MonoidalCategory C] [MonoidalClosed C]
  [SymmetricCategory C] [Preadditive C] [HasBinaryProducts C]

def changeHom {A B U V : C} (a : A ≅ U) (b : B ≅ V) :
    (A ⟶ B) ≃+ (U ⟶ V) where
  toFun f := a.inv ≫ f ≫ b.hom
  invFun g := a.hom ≫ g ≫ b.inv
  left_inv f := by simp
  right_inv g := by simp
  map_add' f g := by simp

def moveShift (S T X E : C) [(tensorLeft S).IsEquivalence] (k : S ⊗ T ≅ 𝟙_ C) :
    (X ⟶ T ⊗ E) ≃+ (X ⊗ S ⟶ E) :=
  let F := tensorLeft S
  letI : F.Additive := Functor.additive_of_preserves_binary_products F
  let a : (X ⟶ T ⊗ E) ≃+ (S ⊗ X ⟶ S ⊗ T ⊗ E) :=
    { F.asEquivalence.fullyFaithfulFunctor.homEquiv with map_add' := fun _ _ => F.map_add }
  a.trans (changeHom (β_ S X) ((α_ S T E).symm ≪≫
    (tensorRight E).mapIso k ≪≫ λ_ E))

def comparison (X Y S E : C) [ExactPairing Y X] :
    (X ⊗ S ⟶ E) ≃+ (S ⟶ E ⊗ Y) :=
  let a := tensorLeftAdjunction Y X
  letI : (tensorLeft Y).IsRightAdjoint := ⟨_,⟨a⟩⟩
  letI : (tensorLeft Y).Additive := Functor.additive_of_preserves_binary_products _
  letI := a.left_adjoint_additive
  (a.homAddEquiv S E).trans (changeHom (Iso.refl _) (β_ Y E))
end

section
variable [MonoidalCategory Ho.{u}] [SymmetricCategory Ho.{u}] [MonoidalClosed Ho.{u}]
  [Preadditive Ho.{u}] [HasBinaryProducts Ho.{u}]

lemma formulas (S : ℤ → Ho.{u}) (he : ∀ i, (tensorLeft (S i)).IsEquivalence)
    (k : ∀ i, Nonempty (S i ⊗ S (-i) ≅ 𝟙_ Ho.{u}))
    (X : Ho.{u}) [IsIso (theta X X)] :
    pairing X ∧ graded S X := by
  obtain ⟨p,hp⟩ := dualPair X
  let q := BraidedCategory.exactPairing_swap (dual X) X
  have hq : q.evaluation' = evaluation X := by
    change (β_ _ _).hom ≫ p.evaluation' = _
    rw [hp]
    rfl
  refine ⟨⟨⟨q,hq⟩,bidualIso X q hq⟩,?_⟩
  intro E i
  let := he i
  let := he (-i)
  let a := (k i).some
  exact ⟨⟨(moveShift _ _ X E ((β_ _ _) ≪≫ a)).trans (comparison X (dual X) _ E)⟩,
    ⟨((moveShift _ _ (dual X) E a).trans (comparison (dual X) X _ E)).symm⟩⟩
end

open OrthogonalComparison ConvolutionSpec OrthogonalSpec LevelSpec StableModelSpec

section
variable [MonoidalCategory Ho.{u}] [MonoidalClosed Ho.{u}]

omit [MonoidalClosed Ho.{u}] in
lemma shifted (L : ConvenientSpectrum.{u} ⥤ Ho.{u}) (A : ConvenientSpectrum.{u})
    (unit : L.obj A ≅ 𝟙_ Ho.{u}) (s : Ho.{u} ≌ Ho.{u})
    (step : ∀ E i, s.functor.obj (L.obj (convenientShift i E)) ≅
      L.obj (convenientShift (i+1) E))
    (h : ∀ X, Nonempty (tensorLeft (s.functor.obj X) ≅ tensorLeft X ⋙ s.functor))
    (i j : ℤ) (E : ConvenientSpectrum.{u}) :
    Nonempty (L.obj (convenientShift i A) ⊗ L.obj (convenientShift j E) ≅
      L.obj (convenientShift (i+j) E)) := by
  let P (n : ℤ) := Nonempty (L.obj (convenientShift n A) ⊗ L.obj (convenientShift j E) ≅
    L.obj (convenientShift (n+j) E))
  have next (n : ℤ) : P (n+1) ↔ P n := by
    let a := (tensorRight (L.obj (convenientShift j E))).mapIso (step A n).symm ≪≫
      (h _).some.app (L.obj (convenientShift j E))
    let b := step E (n+j) ≪≫ (L.mapIso (eqToIso
      (congrArg (fun k => convenientShift k E) (show n+j+1 = n+1+j by omega))))
    exact ⟨fun ⟨k⟩ => ⟨s.functor.preimageIso (a.symm ≪≫ k ≪≫ b.symm)⟩,
      fun ⟨k⟩ => ⟨a ≪≫ s.functor.mapIso k ≪≫ b⟩⟩
  change P i
  induction i using Int.induction_on with
  | zero =>
    unfold P
    rw [zero_add]
    exact ⟨(tensorRight _).mapIso unit ≪≫ λ_ _⟩
  | succ n ih => exact (next _).mpr ih
  | pred n ih => exact (next _).mp (by simpa using ih)

variable [ModelCategory Sp.{u}] [MonoidalCategory Sp.{u}] [MonoidalClosed Sp.{u}]

lemma identify (R : CofibrantObject Sp.{u} → Ho.{u} ⥤ Ho.{u})
    (a : ∀ X, tensorLeft (orthQ.obj X.obj) ⊣ R X)
    (b : ∀ X, ihom X.obj ⋙ orthQ ⟶ orthQ ⋙ R X)
    (iso : ∀ X Z, IsFibrant Z → IsIso ((b X).app Z))
    (nat : ∀ {X Y : CofibrantObject Sp.{u}} (f : X ⟶ Y) (Z : Sp.{u}),
      orthQ.map ((pre f.hom).app Z) ≫ (b X).app Z =
      (b Y).app Z ≫ (conjugateEquiv (a Y) (a X)
        ((tensoringLeft Ho).map (orthQ.map f.hom))).app (orthQ.obj Z))
    (Z : Sp.{u}) (hz : IsFibrant Z) (z : orthQ.obj Z ≅ 𝟙_ Ho.{u}) :
    ∃ c : ∀ X : CofibrantObject Sp.{u}, orthQ.obj ((ihom X.obj).obj Z) ≅ dual (orthQ.obj X.obj),
      ∀ {X Y : CofibrantObject Sp.{u}} (f : X ⟶ Y),
        orthQ.map ((pre f.hom).app Z) ≫ (c X).hom =
          (c Y).hom ≫ (pre (orthQ.map f.hom)).app (𝟙_ Ho.{u}) := by
  let t (X : CofibrantObject Sp.{u}) := (a X).rightAdjointUniq (ihom.adjunction _)
  have inst (X) := iso X Z hz
  refine ⟨fun X => asIso ((b X).app Z) ≪≫ (t X).app _ ≪≫ (ihom _).mapIso z, ?_⟩
  intro X Y f
  let r := conjugateEquiv (a Y) (a X) ((tensoringLeft Ho).map (orthQ.map f.hom))
  have h : r ≫ (t X).hom = (t Y).hom ≫ pre (orthQ.map f.hom) := by
    simp only [r,t,Adjunction.rightAdjointUniq,conjugateIsoEquiv_apply_hom,Iso.refl_hom,
      pre,conjugateEquiv_comp,Category.id_comp,Category.comp_id]
  have k := NatTrans.congr_app h (orthQ.obj Z)
  simp only [NatTrans.comp_app] at k
  simp only [Iso.trans_hom,asIso_hom,Iso.app_hom,Functor.mapIso_hom,Category.assoc]
  rw [← Category.assoc, nat, Category.assoc, ← Category.assoc (r.app _),k,
    Category.assoc, NatTrans.naturality]
end

lemma bidual_natural {C : Type v} [Category.{w} C] [MonoidalCategory C]
    [MonoidalClosed C] [SymmetricCategory C] {X Y : C} (f : X ⟶ Y) :
    f ≫ bidual Y = bidual X ≫ (pre ((pre f).app (𝟙_ C))).app (𝟙_ C) := by
  unfold bidual FiniteDualSpec.evaluation
  rw [← curry_natural_left, curry_pre_app, BraidedCategory.braiding_naturality_right_assoc,
    BraidedCategory.braiding_naturality_left_assoc, id_tensor_pre_app_comp_ev]

open JointGeometry.StableModels.SuspensionGeometry.Specs
open private forwardShift_convenientShift from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact

section
variable [MonoidalCategory Ho.{u}] (L : ConvenientSpectrum.{u} ⥤ Ho.{u})
  (A : ConvenientSpectrum.{u}) (unit : L.obj A ≅ 𝟙_ Ho.{u}) (s : Ho.{u} ≌ Ho.{u})
  (step : ∀ E, s.functor.obj (L.obj E) ≅ L.obj (forwardShiftFunctor.obj E))
  (h : ∀ X, Nonempty (tensorLeft (s.functor.obj X) ≅ tensorLeft X ⋙ s.functor))

include unit step h in
lemma shifts :
    (∀ i E, Nonempty (L.obj (convenientShift i A) ⊗ L.obj E ≅ L.obj (convenientShift i E))) ∧
    ∀ i, Nonempty (L.obj (convenientShift i A) ⊗ L.obj (convenientShift (-i) A) ≅ 𝟙_ Ho.{u}) := by
  have t := shifted L A unit s (fun E i =>
    step _ ≪≫ L.mapIso (eqToIso (forwardShift_convenientShift E i))) h
  constructor
  · intro i E
    have b := t i 0 E
    rw [add_zero] at b
    exact b
  · intro i
    obtain ⟨b⟩ := t i (-i) A
    rw [add_neg_cancel] at b
    exact ⟨b ≪≫ unit⟩
end

section
variable [Preadditive stableCategory.{u}] [HasBinaryBiproducts stableCategory.{u}]
  [Preadditive Ho.{u}]

omit [Preadditive Ho.{u}] in
lemma products (e : stableCategory.{u} ≌ Ho.{u}) : HasBinaryProducts Ho.{u} :=
  Adjunction.hasLimitsOfShape_of_equivalence e.inverse

/-- Identification of the represented groups used in the formulas with
the colimit stable homotopy groups of a sequential representative. -/
def stableGroups (e : stableCategory.{u} ≌ Ho.{u}) (A E : ConvenientSpectrum.{u}) (i : ℤ)
    (r : (stableLocalization.obj (convenientShift i A) ⟶ stableLocalization.obj E) ≃+
      stablePi E.obj i) :
    ((stableLocalization ⋙ e.functor).obj (convenientShift i A) ⟶
      (stableLocalization ⋙ e.functor).obj E) ≃+ stablePi E.obj i :=
  letI : e.functor.Additive := Functor.additive_of_preserves_binary_products _
  let a : (stableLocalization.obj (convenientShift i A) ⟶ stableLocalization.obj E) ≃+
      ((stableLocalization ⋙ e.functor).obj (convenientShift i A) ⟶
      (stableLocalization ⋙ e.functor).obj E) :=
    { e.fullyFaithfulFunctor.homEquiv with map_add' := fun _ _ => e.functor.map_add }
  a.symm.trans r
end

open DualTest JointGeometry.StableModels
open JointGeometry.StableExact.Biproducts

lemma reverseBoundary [MonoidalCategory Ho.{u}] [SymmetricCategory Ho.{u}]
    [MonoidalClosed Ho.{u}] [Preadditive Ho.{u}]
    (e : stableCategory.{u} ≌ Ho.{u}) : FiniteDualSpec.rotations (transfer e) := by
  intro s A B f
  obtain ⟨p,_⟩ := Triangles.additive.{u}
  obtain ⟨a,b,c⟩ := Triangles.exactness p f
  let G := e.functor ⋙ s.functor
  exact ⟨functionRow G _ _ (fun T => (a T).1) (𝟙_ _),
    functionRow G _ _ (fun T => (b T).1) (𝟙_ _),
    functionRow G _ _ (fun T => (c T).1) (𝟙_ _)⟩

lemma sphereGroups [Preadditive Ho.{u}] (e : stableCategory.{u} ≌ Ho.{u}) :
    ∃ A : ConvenientSpectrum.{u}, A.obj = sphereSpectrum ∧
      ∀ i E, Nonempty (((transfer e).obj (convenientShift i A) ⟶ (transfer e).obj E) ≃+
        stablePi E.obj i) := by
  obtain ⟨A,h,p,r⟩ := Triangles.spheres.{u}
  let : HasFiniteBiproducts stableCategory.{u} := stableHasFiniteBiproducts _
  let : HasBinaryBiproducts stableCategory.{u} := hasBinaryBiproducts_of_finite_biproducts _
  refine ⟨A,h,fun i E => ?_⟩
  obtain ⟨a,_⟩ := r i
  exact ⟨stableGroups e A E i (a E)⟩

set_option maxHeartbeats 1600000 in
theorem result : FiniteDualSpec.result.{u} := by
  obtain ⟨M,T,B,C,I,d,b,hb,ha,hm,hw,hc,_,ex,H,J,K,R,a,m,iso,nat,rep,fib⟩ :=
    DerivedSmash.result.{u}
  let cl : MonoidalClosed Ho.{u} := ⟨fun X =>
    ⟨R (rep X).choose, (a (rep X).choose).ofNatIsoLeft
      ((tensoringLeft _).mapIso (rep X).choose_spec.some)⟩⟩
  let t : orthQ ⋙ stableComparison.inverse ≅ OrthogonalSpec.restriction ⋙ stableLocalization :=
    Localization.fac _ invertRestriction orthQ
  obtain ⟨Z,hz,⟨z⟩⟩ := fib (𝟙_ _)
  obtain ⟨p,_⟩ := Triangles.additive.{u}
  let add := Preadditive.ofFullyFaithful stableComparison.{u}.fullyFaithfulInverse
  let : HasFiniteBiproducts stableCategory.{u} := stableHasFiniteBiproducts _
  let : HasBinaryBiproducts stableCategory.{u} := hasBinaryBiproducts_of_finite_biproducts _
  let : HasBinaryProducts Ho.{u} := products stableComparison
  obtain ⟨A,hA,_groups⟩ := sphereGroups stableComparison.{u}
  have co := Suspension.stableSuspension hw hc (DerivedSmash.boxOfDay hw hc d hm)
  let α := stableShiftEquivalence_forward.{u}.some
  let σ := SuspensionStableComparison.suspensionLocalizationIso.{u}.some ≪≫ α
  have unit := transferUnit stableComparison t (sphereFree _ b hb ha).some
  obtain ⟨shift,inverses⟩ := shifts _ A (unit A hA).some _
    (compareShift _ _ α) co
  refine ⟨M,T,B,C,I,d,b,hb,ha,hm,hw,hc,H,J,K,cl,stableComparison,⟨t⟩,ex,
    ⟨Z,hz,⟨z⟩,identify R a m iso nat Z hz z⟩,add,A,hA,shift,reverseBoundary _,?_⟩
  intro X hx
  have sp := allSpheres _ _ α unit co
  have test : IsIso (theta X X) :=
    inductionStep _ susp (Iso.refl _) (fun n _ h => (susp n).map_isZero h)
      (fun n E => (susp n).mapIso (compareShift _ _ σ E)) sp
      (completeRows ExactPairs.rotations) X hx X
  exact formulas _ (sp 0 A hA) inverses X

end IndexGeometry.TOP05.FiniteDual
