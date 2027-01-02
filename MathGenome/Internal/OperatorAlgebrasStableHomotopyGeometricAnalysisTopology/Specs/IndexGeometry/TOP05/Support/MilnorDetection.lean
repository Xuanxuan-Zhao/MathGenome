import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Milnor
noncomputable section
open CategoryTheory MonoidalCategory
namespace IndexGeometry.TOP05.MilnorDetectionSpec
open MilnorSpec UniversalHomologySpec ModOperationsSpec SteenrodBasisSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
section
variable {C : Type 1} [Category.{1} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {E : C} [MonObj E] {S : ℤ → C} {p : ℕ}
def CoordinatesOnWords (a : Words E S p) : Prop :=
  ∀ j, ∃ (c : (S (j : ℕ) ⟶ S j ⊗ E) ≃+ ZMod p)
    (d : HH E S j ≃+ (StableWord p j → ZMod p)),
    c ((ρ_ (S j)).inv ≫ S j ◁ MonObj.one) = 1 ∧
    ∀ x v, d x v = c (x ≫ evalMap E (a j v))

def CoordinatesType := ∀ {C : Type 1} [Category.{1} C] [MonoidalCategory C]
  [SymmetricCategory C] [Preadditive C] {E : C} [MonObj E] {S : ℤ → C} {p : ℕ},
  Words E S p → Prop

def detection : Prop :=
  ∀ {C : Type 1} [Category.{1} C] [MonoidalCategory C] [SymmetricCategory C]
    [Preadditive C] {E : C} [MonObj E] {S : ℤ → C} {p : ℕ}
    [∀ Z : C, (tensorRight Z).Additive] [∀ Z : C, (tensorLeft Z).Additive]
    [Fact p.Prime], Duality E S (field.{0} p) →
    Nonempty (S 0 ≅ 𝟙_ C) → (∀ i j, Nonempty (S i ⊗ S j ≅ S (i+j))) →
    (∀ i : ℤ, i < 0 → Subsingleton (S i ⟶ E ⊗ E)) →
    ∀ a : Words E S p, CoordinatesOnWords a → (∀ j, Finite (StableWord p j)) →
    ∀ (n : ℕ) (x y : S n ⟶ E ⊗ E ⊗ E),
    (∀ i j, i+j = n → ∀ v w,
      x ≫ contract E (a i v) (a j w) = y ≫ contract E (a i v) (a j w)) → x = y

def mismatch : Prop :=
  ∀ {C : Type 1} [Category.{1} C] [MonoidalCategory C] [SymmetricCategory C]
    [Preadditive C] {E : C} [MonObj E] [IsCommMonObj E] {S : ℤ → C} {p : ℕ}
    [∀ Z : C, (tensorRight Z).Additive] [∀ Z : C, (tensorLeft Z).Additive],
    Duality E S (field.{0} p) → ∀ (a : Words E S p) (m : Join S)
    {i j n k l : ℕ} (x : HH E S i) (y : HH E S j) (e : i+j = n)
    (v : StableWord p k) (w : StableWord p l), i ≠ k ∨ j ≠ l →
    pureTensor E S m x y e ≫ contract E (a k v) (a l w) = 0

def matching : Prop :=
  ∀ {C : Type 1} [Category.{1} C] [MonoidalCategory C] [SymmetricCategory C]
    [Preadditive C] {E : C} [MonObj E] [IsCommMonObj E] {S : ℤ → C} {p : ℕ}
    [∀ Z : C, (tensorRight Z).Additive] [∀ Z : C, (tensorLeft Z).Additive]
    [Fact p.Prime], ∀ (a : Words E S p) (m : Join S)
    {i j n : ℕ} (x : HH E S i) (y : HH E S j) (e : i+j = n)
    (v : StableWord p i) (w : StableWord p j)
    (c : (S i ⟶ S i ⊗ E) ≃+ ZMod p) (d : (S j ⟶ S j ⊗ E) ≃+ ZMod p),
    c ((ρ_ (S i)).inv ≫ S i ◁ MonObj.one) = 1 →
    d ((ρ_ (S j)).inv ≫ S j ◁ MonObj.one) = 1 →
    pureTensor E S m x y e ≫ contract E (a i v) (a j w) =
      ((c (x ≫ evalMap E (a i v))).val * (d (y ≫ evalMap E (a j w))).val) •
        castGrade S e ((m i j).hom ≫ (β_ (S i) (S j)).hom ≫
          (ρ_ (S j ⊗ S i)).inv ≫ (S j ⊗ S i) ◁ MonObj.one)
end
end IndexGeometry.TOP05.MilnorDetectionSpec
