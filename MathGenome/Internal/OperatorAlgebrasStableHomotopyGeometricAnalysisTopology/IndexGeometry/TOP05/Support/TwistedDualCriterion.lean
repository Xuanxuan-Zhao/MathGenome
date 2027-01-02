import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.TwistedDualCriterion
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import Mathlib.CategoryTheory.Yoneda

open CategoryTheory MonoidalCategory MonoidalClosed
namespace IndexGeometry.TOP05.TwistedDualCriterion
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {X T S I : C}

private def rightCancel (i : S ⊗ I ≅ 𝟙_ C) : tensorRight S ⋙ tensorRight I ≅ 𝟭 C :=
  (tensorRightTensor S I).symm ≪≫ (curriedTensor C).flip.mapIso i ≪≫ rightUnitorNatIso C

private def leftCancel (i : S ⊗ I ≅ 𝟙_ C) : tensorLeft I ⋙ tensorLeft S ≅ 𝟭 C :=
  (tensorLeftTensor S I).symm ≪≫ (curriedTensor C).mapIso i ≪≫ leftUnitorNatIso C

private lemma rightBij (i : S ⊗ I ≅ 𝟙_ C) (A B : C) :
    Function.Bijective (fun f : A ⟶ B => f ▷ I) :=
  (CategoryTheory.Equivalence.mk (tensorRight I) (tensorRight S)
    (rightCancel ((β_ I S) ≪≫ i)).symm (rightCancel i)).fullyFaithfulFunctor.map_bijective A B

private lemma leftBij (i : S ⊗ I ≅ 𝟙_ C) (A B : C) :
    Function.Bijective (fun f : A ⟶ B => S ◁ f) :=
  (CategoryTheory.Equivalence.mk (tensorLeft S) (tensorLeft I)
    (leftCancel ((β_ I S) ≪≫ i)).symm (leftCancel i)).fullyFaithfulFunctor.map_bijective A B

omit [SymmetricCategory C] in
set_option maxHeartbeats 1000000 in
private lemma slide (c : S ⟶ T ⊗ X) (e : X ⊗ T ⟶ S) {A : C} (h : X ⊗ A ⟶ S) :
    X ◁ (c ▷ A ≫ (α_ _ _ _).hom ≫ T ◁ h) ≫ (α_ _ _ _).inv ≫ e ▷ S =
      (α_ _ _ _).inv ≫ (X ◁ c ≫ (α_ _ _ _).inv ≫ e ▷ X) ▷ A ≫
        (α_ _ _ _).hom ≫ S ◁ h := by
  calc
    _ = (X ◁ c ▷ A) ⊗≫ ((X ⊗ T) ◁ h ≫ e ▷ S) := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

private lemma pairingBij (i : S ⊗ I ≅ 𝟙_ C) (c : S ⟶ T ⊗ X) (e : X ⊗ T ⟶ S)
    (hx : IsIso (X ◁ c ≫ (α_ _ _ _).inv ≫ e ▷ X))
    (ht : IsIso (c ▷ T ≫ (α_ _ _ _).hom ≫ T ◁ e)) (A : C) :
    Function.Bijective (fun f : A ⟶ T => X ◁ f ≫ e) := by
  let g := fun h : X ⊗ A ⟶ S => c ▷ A ≫ (α_ _ _ _).hom ≫ T ◁ h
  apply Function.Bijective.of_comp_left (f := g)
  · have eq : g ∘ (fun f : A ⟶ T => X ◁ f ≫ e) =
        (asIso (c ▷ T ≫ (α_ _ _ _).hom ≫ T ◁ e)).homToEquiv ∘
          (fun f : A ⟶ T => S ◁ f) := by
      funext f
      change c ▷ A ≫ (α_ _ _ _).hom ≫ T ◁ (X ◁ f ≫ e) =
        S ◁ f ≫ c ▷ T ≫ (α_ _ _ _).hom ≫ T ◁ e
      rw [whisker_exchange_assoc]
      monoidal
    rw [eq]
    exact Equiv.bijective _ |>.comp (leftBij i A T)
  · intro h k hk
    have w := congrArg (fun u : S ⊗ A ⟶ T ⊗ S =>
      X ◁ u ≫ (α_ _ _ _).inv ≫ e ▷ S) hk
    dsimp only [g] at w
    rw [slide, slide, cancel_epi, cancel_epi, cancel_epi] at w
    exact (leftBij i _ _).1 w

variable [MonoidalClosed C]

private lemma test (i : S ⊗ I ≅ 𝟙_ C) (e : X ⊗ T ⟶ S)
    (A : C) (h : Function.Bijective (fun f : A ⟶ T => X ◁ f ≫ e)) :
    Function.Bijective (fun f : A ⊗ I ⟶ T ⊗ I =>
      f ≫ curry ((α_ X T I).inv ≫ e ▷ I ≫ i.hom)) := by
  apply (Function.Bijective.of_comp_iff _ (rightBij i A T)).mp
  let q := (α_ X A I).homCongr i
  have b : Function.Bijective (curry ∘ q ∘ (fun f : X ⊗ A ⟶ S => f ▷ I) ∘
      (fun f : A ⟶ T => X ◁ f ≫ e)) :=
    ((ihom.adjunction X).homEquiv _ _).bijective.comp
      (q.bijective.comp ((rightBij i _ _).comp h))
  convert b using 1
  funext f
  change f ▷ I ≫ curry _ = curry ((α_ X A I).inv ≫ (X ◁ f ≫ e) ▷ I ≫ i.hom)
  rw [← curry_natural_left]
  congr 1
  monoidal

theorem result {X T S I : C} (i : S ⊗ I ≅ 𝟙_ C) (c : S ⟶ T ⊗ X) (e : X ⊗ T ⟶ S)
    (hx : IsIso (X ◁ c ≫ (α_ _ _ _).inv ≫ e ▷ X))
    (ht : IsIso (c ▷ T ≫ (α_ _ _ _).hom ≫ T ◁ e)) :
    IsIso (curry ((α_ X T I).inv ≫ e ▷ I ≫ i.hom) : T ⊗ I ⟶ DualTestSpec.dual X) := by
  apply isIso_of_yoneda_map_bijective
  intro A
  let j : (A ⊗ S) ⊗ I ≅ A := (rightCancel i).app A
  apply (Function.Bijective.of_comp_iff' (j.symm.homFromEquiv.bijective) _).mp
  have b := (test i e (A ⊗ S) (pairingBij i c e hx ht _)).comp
    (j.symm.homFromEquiv.bijective)
  simpa only [Function.comp_def, Iso.homFromEquiv_apply, Iso.symm_inv, Category.assoc] using b

end IndexGeometry.TOP05.TwistedDualCriterion
