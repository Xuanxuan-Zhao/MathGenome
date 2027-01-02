import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.MilnorConvolution
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.MilnorDetection
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.MilnorExpansion

noncomputable section
open CategoryTheory MonoidalCategory JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.MilnorProductSpec
open UniversalHomologySpec EMRepresentSpec ModOperationsSpec TheoriesSpec MilnorSpec
open OrdinarySpectrumSpec ExactSpec IndexGeometry.TOP05.Sequential OddPowerSpec
open Cohomology ProductSpec SmashSpec MilnorDetectionSpec MilnorExpansionSpec MilnorConvolutionSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

section
variable {C : Type 1} [Category.{1} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {E : C} [MonObj E] {S : ℤ → C} {p : ℕ}
  {ι : Family.{0}} {A : ∀ n, Action p n} {a : Words E S p}

open scoped Classical in
def wordPair (ex : Expansion ι A) (coord : CoordinatesOnWords a)
    {d : ℕ} (x : HH E S d) (W : Word) : ZMod p :=
  if h : p = 2 → 0 ∉ W then
    if e : weight p W = d then
      (ex W h).choose.sum fun v r =>
        r * (coord _).choose (castGrade S e.symm x ≫ evalMap E (a _ v))
    else 0
  else 0

def wordPairType := ∀ {C : Type 1} [Category.{1} C] [MonoidalCategory C]
  [SymmetricCategory C] [Preadditive C] {E : C} [MonObj E] {S : ℤ → C} {p : ℕ}
  {ι : Family.{0}} {A : ∀ n, Action p n} {a : Words E S p},
  Expansion ι A → CoordinatesOnWords a → ∀ {d}, HH E S d → Fn p

def unitLaw : Prop :=
  ∀ {C : Type 1} [Category.{1} C] [MonoidalCategory C]
  [SymmetricCategory C] [Preadditive C] {E : C} [MonObj E] {S : ℤ → C} {p : ℕ}
  [∀ Z : C, (tensorLeft Z).Additive] [Fact p.Prime]
  {ι : Family.{0}} {A : ∀ n, Action p n} {a : Words E S p}
  (ex : Expansion ι A) (coord : CoordinatesOnWords a) (u : S 0 ≅ 𝟙_ C),
    ∃ r : ZMod p, r ≠ 0 ∧ ∀ W, wordPair ex coord (unit E S u) W = r * delta p [] W
end

def ProductLaw {p : ℕ} (ι : Family.{0}) (A : ∀ n, Action p n) : Prop :=
  ∀ (ex : Expansion ι A) (P : Presentation.{0}) [Preadditive Ho.{0}]
    (h : OrthogonalSpec.IsSpectrum (LinearizeSpec.HB (field.{0} p))),
    letI := P.derived
    letI := P.braiding
    let R := OrthogonalSpec.restrict (EMSpec.HSp h)
    let E := underlying P R
    let D := fun X : CW.{0} => underlying P (suspensionSpectrumOf (ExactSpec.space X))
    ∀ [∀ Z : Ho.{0}, (tensorRight Z).Additive] [∀ Z : Ho.{0}, (tensorLeft Z).Additive]
      [M : MonObj E] [IsCommMonObj E] (S : ℤ → Ho.{0})
      (π : ∀ j X, (S j ⟶ X) ≃+ (homotopy j).obj X)
      (u : S 0 ≅ 𝟙_ Ho.{0}) (a : Words E S p)
      (s : ∀ n : ℕ, underlying P (levelShift n R) ≅ S n ⊗ E)
      (e : ∀ (n : ℕ) X, H (Subtype.val (X : CW.{0})) (field.{0} p) n ≃+ (D X ⟶ S n ⊗ E))
      (g : Grades S) (w : Operations E S (field.{0} p)) (t : Join S),
      (∀ j X Y (f : X ⟶ Y) x, π j Y (x ≫ f) = (homotopy j).map f (π j X x)) →
      (∀ i j, Nonempty (S i ⊗ S j ≅ S (i+j))) →
      derivedProduct P p h M → Duality E S (field.{0} p) →
      (∀ n (X : CW.{0}) (f : BasedMap X.val (K (field.{0} p) n)),
        e n X (ev ι f) = P.comparison.functor.map (extend X n R f) ≫ (s n).hom) →
      (∀ k l b n (X : CW.{0}) x,
          e (l+n) X ((w k l b).val n X.val X.property.2 x) =
            composeOp E b (e (k+n) X x) ≫ (g (k+n) ((l : ℤ) - k) (l+n) (by omega)).hom ▷ E) →
      Cartan E S g p ι w →
      (∀ n, ∃ hx : IsObject (K (ZMod p) n),
        let X : CW.{0} := ⟨K (ZMod p) n,hx⟩
        ∃ x : H X.val (field.{0} p) n, liftClass (ι (ZMod p) n) x ∧
          ∀ j (v : StableWord p j), ∃ y : H X.val (field.{0} p) (n+j),
            liftClass (stableValue (A n) (ι (ZMod p) n) v) y ∧
            e (n+j) X y = composeOp E (a j v) (e n X x) ≫ (t n j).inv ▷ E) →
      ∀ (coord : CoordinatesOnWords a) (m : Join S) (i j : ℕ) (x : HH E S i) (y : HH E S j),
        ∃ r : ZMod p, r ≠ 0 ∧ ∀ W,
          wordPair ex coord (mul E S m x y) W =
            r * convolution p (wordPair ex coord x) (wordPair ex coord y) W

def result : Prop :=
  ∀ ι : Family.{0}, Normalized ι → Represents ι → SuspensionLaw ι → Products ι →
    (∀ S : SteenrodSpec.Squares, ProductLaw ι (squares S)) ∧
    ∀ p : ℕ, Nat.Prime p → Odd p → ∀ (hp : p ≠ 2)
      (P : Powers.{0} p) (B : Beta.{0} p), Laws P → IsBeta B →
        ProductLaw ι (fun n => powers P B n hp)
end IndexGeometry.TOP05.MilnorProductSpec
