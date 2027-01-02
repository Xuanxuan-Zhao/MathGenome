import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.JamesPowerLowering

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
open JointGeometry.StableExact.Specs JointGeometry.StableModels.Specs
open JointGeometry.StableModels.SuspensionGeometry.Specs
namespace IndexGeometry.TOP05.JamesPowerOperations.JamesFilteredPowersSpec
open TriangleSpec JamesPowerOperationsSpec ModOperationsSpec TheoriesSpec MonoidalCategory MilnorSpec Lowering
set_option maxHeartbeats 1500000

def Adjacent (p i k : ℕ) (P : Presentation.{0}) [Preadditive Ho.{0}]
    (E X : Ho.{0}) (S : ℤ → Ho.{0}) {J : Type} :
    letI := P.derived
    (J → (S k ⟶ E ⊗ X)) → (J → (S ↑(k-1 : ℕ) ⟶ E ⊗ X)) → Prop :=
  letI := P.derived
  fun x z =>
  let s := i*(p*2-2)
  let F := (U s).inverse ⋙ P.comparison.functor
  let l := (s : ℤ) + k - 1
  ∃ _add : Preadditive stableCategory.{0},
  (∀ e : stableCategory.{0} ≌ stableCategory.{0}, e.functor.Additive) ∧
  ∃ R : ConvenientSpectrum.{0}, R.obj = sphereSpectrum ∧
  let D := fun j : ℤ => L.obj (convenientShift j R)
  (∀ j, Nonempty (F.obj (D j) ≅ S (j-s))) ∧
  ∃ (A B : ConvenientSpectrum.{0}) (f : A ⟶ B)
    (α : suspensionFunctor ⋙ L ≅ L ⋙ T.functor)
    (V : stableCategory.{0}) (g : L.obj A ⟶ V) (hB : F.obj (L.obj B) ⟶ X),
  (∃ (I : Type) (legs : I → (D l ⟶ V)), Nonempty (IsColimit (Cofan.mk _ legs))) ∧
  (∀ Y, (F.obj Y ≅ S ↑(k-1 : ℕ) ⊗ E) →
    Function.Surjective (fun y : V ⟶ Y => g ≫ y)) ∧
  let K := L.obj (convenientMappingCofiber f)
  let inc := L.map (convenientCofiberInclusion f)
  let δ := L.map (convenientBoundary f) ≫ α.hom.app A
  ∃ (t : D (l+1) ≅ T.functor.obj (D l))
    (e₁ : S k ⟶ E ⊗ F.obj (D (l+1))) (e₀ : S ↑(k-1 : ℕ) ⟶ E ⊗ F.obj (D l)),
    e₁ ≠ 0 ∧ e₀ ≠ 0 ∧
    ∀ j, ∃ (v : D (l+1) ⟶ K) (w : D l ⟶ V)
      (b : S k ⟶ E ⊗ F.obj (L.obj B)) (a : S ↑(k-1 : ℕ) ⟶ E ⊗ F.obj (L.obj A)),
      v ≫ δ ≫ T.functor.map g = (p : ℤ) • (t.hom ≫ T.functor.map w) ∧
      b ≫ E ◁ F.map inc = e₁ ≫ E ◁ F.map v ∧
      a ≫ E ◁ F.map g = e₀ ≫ E ◁ F.map w ∧
      x j = b ≫ E ◁ hB ∧ z j = a ≫ E ◁ (F.map (L.map f) ≫ hB)

def result : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
  ∀ (P : Presentation.{0}) [Preadditive Ho.{0}],
    letI := P.derived
    letI := P.braiding
    ∀ hF : OrthogonalSpec.IsSpectrum (LinearizeSpec.HB (field.{0} p)),
    let E := underlying P (OrthogonalSpec.restrict (EMSpec.HSp hF))
    ∀ [M : MonObj E] [IsCommMonObj E] (S : ℤ → Ho.{0})
      (π : ∀ j X, (S j ⟶ X) ≃+ (homotopy j).obj X)
      (u : S 0 ≅ 𝟙_ Ho.{0}) (m : Join S) (a : Words E S p),
      (∀ j X Y (f : X ⟶ Y) x, π j Y (x ≫ f) = (homotopy j).map f (π j X x)) →
      derivedProduct P p hF M →
      Duality E S (field.{0} p) → presentation E S u m p a →
      ∀ i : ℕ, 0 < i →
        ∀ h : IsCGWH (JamesSplittingSpec.power (p*i) 1),
        let W := L.obj (Sequential.suspensionSpectrumOf ⟨JamesSplittingSpec.power (p*i) 1,h⟩)
        let X := P.comparison.functor.obj ((U (i*(p*2-2))).inverse.obj W)
        ∃ v : ∀ k, Index p k → (S (k : ℕ) ⟶ E ⊗ X),
          (∀ l z, ∃ n : ℕ, z = n • v 0 l) ∧
          ∀ k, 0 < k → k ≤ i → ∀ l : Index p k,
          let r := l.val.1.length
          if 0 < r ∧ ¬(p = 2 ∧ r = 1) then
            ∃ d < k, ∃ (T : Ho.{0}) (_ : (tensorLeft T).Additive)
              (a : S d ⟶ T ⊗ S k) (b : T ⊗ E ⟶ E) (w : Index p k → Vec p d),
              ∀ j : Index p k, j.val.1.length ≤ r →
                Pattern r j (w j) ∧
                act (S := S) X a b (v k j) = ∑ z ∈ (w j).support, (w j z).val • v d z
          else
            ∃ w : Index p k → Vec p (k-1),
              (∀ j : Index p k, j.val.1.length ≤ r → Pattern r j (w j)) ∧
              Adjacent p i k P E X S (J := {j : Index p k // j.val.1.length ≤ r})
                (fun j => v k j.val)
                (fun j => ∑ z ∈ (w j.val).support, (w j.val z).val • v (k-1) z)

end IndexGeometry.TOP05.JamesPowerOperations.JamesFilteredPowersSpec
