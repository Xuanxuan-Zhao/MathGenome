import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.AdamsCompletion
import Mathlib.RingTheory.AdicCompletion.Basic

noncomputable section
open CategoryTheory
namespace IndexGeometry.TOP05.PrimeCompleteSpec
open TheoriesSpec AdamsSpec TowerSpec AdamsCompletionSpec
universe u

abbrev ideal (p : Nat.Primes) : Ideal ℤ := Ideal.span {(p.val : ℤ)}

def Identifies (p : Nat.Primes) {X Y : Ho.{u}} (i : X ⟶ Y) : Prop :=
  ∀ j : ℤ, ∃ e : group Y j ≃+ AdicCompletion (ideal p) (group X j),
    ∀ x : group X j, e ((homotopy j).map i x) = AdicCompletion.of (ideal p) _ x

def moore : Prop :=
  ∀ (P : Presentation.{u}) (p : Nat.Primes) (X : Ho.{u}), Input P X →
    ∀ (W : Moore P p X) (N : Limit W), Identifies p N.compare

def result : Prop :=
  ∀ (P : Presentation.{u}) (p : Nat.Primes) (X : Ho.{u}), Input P X →
    ∃ (W : Moore P p X) (N : Limit W), Identifies p N.compare ∧
      ∀ (E : Ho.{u}) (R : StableRing P E), ModPrime p E →
        ∃ (F : Fiber P R) (_ : IsIso F.loc) (D : Resolution F X)
          (T : Quotients D) (L : Completion T) (a : N.target ≅ L.target),
          derivedVanishes T ∧ N.compare ≫ a.hom = L.compare ∧ Identifies p L.compare

end IndexGeometry.TOP05.PrimeCompleteSpec
