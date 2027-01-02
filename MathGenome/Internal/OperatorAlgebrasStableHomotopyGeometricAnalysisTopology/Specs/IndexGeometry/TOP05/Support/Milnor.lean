import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.SteenrodBasis

noncomputable section
open CategoryTheory MonoidalCategory JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.MilnorSpec
open UniversalHomologySpec EMRepresentSpec ModOperationsSpec TheoriesSpec
open OrdinarySpectrumSpec ExactSpec IndexGeometry.TOP05.Sequential OddPowerSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

def xiDeg (p k : ℕ) := if p = 2 then 2^k - 1 else 2*(p^k - 1)
def tauDeg (p k : ℕ) := 2*p^k - 1

def tower (p : ℕ) : ℕ → Word
  | 0 => []
  | k+1 => p^k :: tower p k

/-- Indices in the first list start at one. -/
abbrev Index (p d : ℕ) := {l : List ℕ × List ℕ //
  (∀ i ∈ l.1, 0 < i) ∧ l.1.Pairwise (· ≤ ·) ∧ l.2.Pairwise (· < ·) ∧
  (p = 2 → l.2 = []) ∧ (l.1.map (xiDeg p)).sum + (l.2.map (tauDeg p)).sum = d}

section
variable {C : Type 1} [Category.{1} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] (E : C) [MonObj E] (S : ℤ → C)

abbrev HH (d : ℕ) := S d ⟶ E ⊗ E
abbrev Join (S : ℤ → C) := ∀ i j : ℕ, S (↑(i+j : ℕ)) ≅ S i ⊗ S j
variable (u : S 0 ≅ 𝟙_ C) (m : Join S)

def unit : HH E S 0 :=
  u.hom ≫ MonObj.one (X := E) ≫ RightBasisSpec.etaL E

def mul {i j : ℕ} (x : HH E S i) (y : HH E S j) : HH E S (i+j) :=
  (m i j).hom ≫ (x ⊗ₘ y) ≫ homCross E E E ≫ E ◁ MonObj.mul

def castGrade {i j : ℕ} {Y : C} (e : i = j) (x : S i ⟶ Y) : S j ⟶ Y := e ▸ x

def prod {d : ℕ → ℕ} (x : ∀ i, HH E S (d i)) :
    ∀ l : List ℕ, HH E S (l.map d).sum
  | [] => unit E S u
  | i :: l => mul E S m (x i) (prod x l)

def power {d : ℕ} (x : HH E S d) : ∀ r : ℕ, HH E S (r*d)
  | 0 => castGrade S (Nat.zero_mul d).symm (unit E S u)
  | r+1 => castGrade S (Nat.succ_mul r d).symm (mul E S m (power x r) x)

/-- Multiply the two middle H factors. -/
def pureTensor {i j d : ℕ} (x : HH E S i) (y : HH E S j) (e : i+j = d) :
    S d ⟶ E ⊗ E ⊗ E :=
  castGrade S e ((m i j).hom ≫ (x ⊗ₘ y) ≫ (α_ (E ⊗ E) E E).inv ≫ RightBasisSpec.extend E (𝟙 (E ⊗ E)) ▷ E
    ≫ (α_ E E E).hom)

variable (p : ℕ)
abbrev Words := ∀ j, StableWord p j → (E ⟶ S (j : ℕ) ⊗ E)

def dualTo (a : Words E S p) {d : ℕ} (x : HH E S d) (w : Word) : Prop :=
  ∀ v : StableWord p d, x ≫ evalMap E (a d v) =
    if v.val = w then (ρ_ (S d)).inv ≫ S d ◁ MonObj.one else 0

def presentation (a : Words E S p) : Prop :=
  (∀ i : ℤ, i < 0 → Subsingleton (S i ⟶ E ⊗ E)) ∧
  (∀ i (x : HH E S i), p • x = 0) ∧
  (∀ i j (x : HH E S i) (y : HH E S j),
    mul E S m x y = (-1 : ℤ)^(i*j) • castGrade S (Nat.add_comm j i) (mul E S m y x)) ∧
  (∀ i j k (x : HH E S i) (y : HH E S j) (z : HH E S k),
    castGrade S (Nat.add_assoc i j k) (mul E S m (mul E S m x y) z) =
      mul E S m x (mul E S m y z)) ∧
  (∀ i (x : HH E S i), mul E S m x (unit E S u) = x) ∧
  ∃ (ξ : ∀ k, HH E S (xiDeg p k)) (τ : ∀ k, HH E S (tauDeg p k)),
    castGrade S (show xiDeg p 0 = 0 by simp [xiDeg]) (ξ 0) = unit E S u ∧
    (∀ k, dualTo E S p a (ξ k) (tower p k)) ∧
    (p ≠ 2 → ∀ k, dualTo E S p a (τ k) (tower p k ++ [0]) ∧
      mul E S m (τ k) (τ k) = 0) ∧
    (∀ d, Function.Bijective (fun c : Index p d →₀ ZMod p =>
      c.sum fun l r => r.val • castGrade S l.property.2.2.2.2
        (mul E S m (prod E S u m ξ l.val.1) (prod E S u m τ l.val.2)))) ∧
    (∀ k, ∃ h : ∀ i : Fin (k+1), p^i.val * xiDeg p (k-i.val) + xiDeg p i.val = xiDeg p k,
      ξ k ≫ coact E E = ∑ i : Fin (k+1),
        pureTensor E S m (power E S u m (ξ (k-i.val)) (p^i.val)) (ξ i.val) (h i)) ∧
    (p ≠ 2 → ∀ k, ∃ h : ∀ i : Fin (k+1), p^i.val * xiDeg p (k-i.val) + tauDeg p i.val = tauDeg p k,
      τ k ≫ coact E E = pureTensor E S m (τ k) (unit E S u) rfl +
        ∑ i : Fin (k+1),
          pureTensor E S m (power E S u m (ξ (k-i.val)) (p^i.val)) (τ i.val) (h i))
end

open Cohomology ProductSpec SmashSpec
/-- Transport to the universe-lifted coefficient group used by ModOperations. -/
def liftClass {p n : ℕ} {X : BasedSpace.{0}} (x : H X (ZMod p) n)
    (y : H X (field.{0} p) n) : Prop :=
  ∃ (a : (RC (pt X) (ZMod p)).cycles (n : ℤ))
    (b : (RC (pt X) (field.{0} p)).cycles (n : ℤ)),
      rClass _ _ n a = x ∧ rClass _ _ n b = y ∧
      ∀ z, (rVal _ _ n b z).down = rVal _ _ n a z

def computation (ι : Family.{0}) (p : ℕ) (A : ∀ n, Action p n) : Prop :=
  ∃ (P : Presentation.{0}) (_ : Preadditive Ho.{0})
    (h : OrthogonalSpec.IsSpectrum (LinearizeSpec.HB (field.{0} p))),
    letI := P.derived
    letI := P.braiding
    let R := OrthogonalSpec.restrict (EMSpec.HSp h)
    let E := underlying P R
    let D := fun X : CW.{0} => underlying P (suspensionSpectrumOf (ExactSpec.space X))
    ∃ (M : MonObj E) (_ : IsCommMonObj E) (S : ℤ → Ho.{0})
      (π : ∀ j X, (S j ⟶ X) ≃+ (homotopy j).obj X)
      (u : S 0 ≅ 𝟙_ Ho.{0}) (m : Join S) (a : Words E S p)
      (s : ∀ n : ℕ, underlying P (levelShift n R) ≅ S n ⊗ E)
      (e : ∀ (n : ℕ) X, H (Subtype.val (X : CW.{0})) (field.{0} p) n ≃+ (D X ⟶ S n ⊗ E))
      (t : Join S),
      (∀ j X Y (f : X ⟶ Y) x, π j Y (x ≫ f) = (homotopy j).map f (π j X x)) ∧
      derivedProduct P p h M ∧ Duality E S (field.{0} p) ∧
      (∀ n (X : CW.{0}) (f : BasedMap X.val (K (field.{0} p) n)),
        e n X (ev ι f) = P.comparison.functor.map (extend X n R f) ≫ (s n).hom) ∧
      (∀ n, ∃ hx : IsObject (K (ZMod p) n),
        let X : CW.{0} := ⟨K (ZMod p) n,hx⟩
        ∃ x : H X.val (field.{0} p) n, liftClass (ι (ZMod p) n) x ∧
          ∀ j (v : StableWord p j), ∃ y : H X.val (field.{0} p) (n+j),
            liftClass (stableValue (A n) (ι (ZMod p) n) v) y ∧
            e (n+j) X y = composeOp E (a j v) (e n X x) ≫ (t n j).inv ▷ E) ∧
      presentation E S u m p a

def result : Prop :=
  ∃ ι : Family.{0}, Normalized ι ∧ Represents ι ∧ SuspensionLaw ι ∧ Products ι ∧
    (∀ S : SteenrodSpec.Squares, computation ι 2 (squares S)) ∧
    ∀ p : ℕ, Nat.Prime p → Odd p → ∀ (hp : p ≠ 2)
      (P : Powers.{0} p) (B : Beta.{0} p), Laws P → IsBeta B →
        computation ι p (fun n => powers P B n hp)

end IndexGeometry.TOP05.MilnorSpec
