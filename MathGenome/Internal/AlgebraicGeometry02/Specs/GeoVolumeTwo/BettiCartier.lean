import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BettiPush
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BettiCap
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.GraphOrders
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Cohomology.UniversalCoefficientsCohomology

noncomputable section
open CategoryTheory AlgebraicGeometry Topology Set
open P202Specs P202Specs.RelativeSingularChains P202Specs.LocalOrientation
open GeoVolumeTwo.Analytification
namespace GeoVolumeTwo.Betti.Cartier
open Fundamental
attribute [local instance] specializationOrder

abbrev plane := localPair (E 1) 0

def PositiveOrigin (a : HC plane 2) : Prop :=
  ∀ z : H plane 2, Represents plane 2 (Finsupp.single (positiveSimplex 1 0) 1) z →
    UniversalCoefficientsCohomology.evaluation ℚ ℚ (ordinary ℚ ℚ plane) 2 a z = 1

def generator : Prop := ∃! a, PositiveOrigin a

/-- The local pair is the germ of a transverse disk. Units need only be
continuous. Restriction to any open disk is included. -/
def winding : Prop :=
  ∀ (V : Set (E 1)) (hV : IsOpen V) (h : 0 ∈ V) (m : ℕ), 0 < m →
    ∀ (u : V → ℂ), Continuous u → (∀ z, u z ≠ 0) →
    ∀ (t : localPair V ⟨0,h⟩ ⟶ plane),
    (∀ z : V, t.map z 0 = u z * z.val 0 ^ m) →
    ∀ a, PositiveOrigin a →
      pull t 2 a = (m : ℚ) • pull (localMap Subtype.val hV.isOpenEmbedding_subtypeVal ⟨0,h⟩) 2 a

/-- Integral components, with presentations mapping to the support pair. -/
structure Components (X : Variety) (D : Cap.Data) (M : Model X D.rightPair)
    (d : ℕ) (I : Type) where
  C : I → Component (Cap.out D) d
  i : ∀ r, (C r).scheme ⟶ X
  closed : ∀ r, IsClosedImmersion (i r).left
  η : I → X.left
  distinct : Function.Injective η
  codim : ∀ r, Order.coheight (η r) = 1
  image : ∀ r, range (i r).left.base = closure {η r}
  presents : ∀ r x, ((C r).inclusion.map ((C r).model.incl x)).val =
    M.incl (Analytification.push (i r) x)
  support : ∀ x, M.incl x ∈ D.left ↔ ∃ r, underlying x ∈ closure {η r}

variable {X : Variety} {D : Cap.Data} {M : Model X D.rightPair} {d : ℕ} {I : Type}

def chartPair (M : Model X D.rightPair) {U : Variety} (j : U ⟶ X) : Pair :=
  ⟨TopCat.of (Points U), {x | M.incl (Analytification.push j x) ∉ D.left}⟩

/-- On a Zariski neighbourhood of every scheme point the local equation
cuts out the given support and induces the given supported cohomology class.
At every generic point in that chart take the quotient length. -/
def LocalEquations (B : Components X D M d I) (n : I → ℕ)
    (a : HC plane 2) (b : HC (Cap.co D) 2) : Prop :=
  ∀ x : X.left, ∃ (U : Variety) (j : U ⟶ X) (_ : IsOpenImmersion j.left)
    (s : Γ(U.left,⊤)) (k : chartPair (D := D) M j ⟶ Cap.co D)
    (t : chartPair (D := D) M j ⟶ plane),
    x ∈ range j.left.base ∧
    (∀ y : U.left, U.left.presheaf.germ ⊤ y trivial s ∈ nonZeroDivisors (U.left.presheaf.stalk y)) ∧
    (∀ y : U.left, ¬ IsUnit (U.left.presheaf.germ ⊤ y trivial s) ↔
      ∃ r, j.left y ∈ closure {B.η r}) ∧
    (∀ y : Points U, k.map y = M.incl (Analytification.push j y) ∧
      t.map y 0 = value (X := U) s y) ∧ pull k 2 b = pull t 2 a ∧
    ∀ r (y : U.left), j.left y = B.η r →
      n r = (Module.length (U.left.presheaf.stalk y)
        ((U.left.presheaf.stalk y) ⧸ Ideal.span {U.left.presheaf.germ ⊤ y trivial s})).toNat

def divisor : Prop :=
  ∀ (L : Mixed.{0}) (c : Cap.Operation), Cap.formula L c →
  ∀ (X : Variety) (d : ℕ), IntegralDim X (d+1) →
  ∀ (D : Cap.Data) (h : Cap.Good D) (M : Model X D.rightPair)
    (I : Type) [Fintype I] (B : Components X D M d I) (n : I → ℕ)
    (a : HC plane 2) (b : HC (Cap.co D) 2), PositiveOrigin a → LocalEquations B n a b →
    ∀ z, Positive M (d+1) z → ∀ w : ∀ r, H (B.C r).pair (2*d : ℕ), (∀ r, Positive (B.C r).model d (w r)) →
    HEq (c D h 2 (2*(d+1) : ℕ) b z)
      (∑ r, (n r : ℚ) • Betti.push (B.C r).inclusion (2*d : ℕ) (w r))

end GeoVolumeTwo.Betti.Cartier
