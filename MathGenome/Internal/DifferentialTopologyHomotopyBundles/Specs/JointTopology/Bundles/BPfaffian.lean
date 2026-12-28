import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BInvariantRules
import Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.Real.Pi.Bounds

namespace JointTopology.Bundles.Pfaffian
open Specs.Geo0702.Core.Principal Specs.Geo0702.Euler.ExteriorCalculus
open InvariantData FormData ExteriorAlgebra
noncomputable section
universe u
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev V (n : ℕ) := Fin n → ℝ
abbrev E (n : ℕ) := ExteriorAlgebra ℝ (V n)
def basis (n : ℕ) := Pi.basisFun ℝ (Fin n)
def gen {n : ℕ} (i : Fin n) := ι ℝ (basis n i)
def coeff (n : ℕ) : E n →ₗ[ℝ] ℝ :=
  liftAlternating (fun k => if h : k = n then (by subst k; exact (basis n).det) else 0)

def twoForm {n : ℕ} (A : Mat n) : E n :=
  (2 : ℝ)⁻¹ • ∑ i, ∑ j, A i j • (gen i * gen j)

def pf (m : ℕ) {n : ℕ} (A : Mat n) : ℝ :=
  coeff n (twoForm A ^ m) / m.factorial

def signedEmpty (positive : Bool) : ℝ :=
  (if positive then 1 else -1) * pf 0 (0 : Mat 0)

def block {n k : ℕ} (A : Mat n) (B : Mat k) : Mat (n+k) :=
  (Matrix.fromBlocks A 0 0 B).reindex finSumFinEquiv finSumFinEquiv

def congruenceType : Prop := ∀ {m n : ℕ}, n = 2*m → ∀ A Q : Mat n,
  pf m (Q * A * Q.transpose) = Q.det * pf m A

def blockType : Prop := ∀ {m l n k : ℕ}, n = 2*m → k = 2*l → ∀ (A : Mat n) (B : Mat k),
  pf (m+l) (block A B) = pf m A * pf l B

def normalizationType : Prop :=
  (∀ a : ℝ, pf 1 !![0,a; -a,0] = a) ∧ signedEmpty true = 1 ∧ signedEmpty false = -1

variable {d n m : ℕ} {G : Type u} [TopologicalSpace G] [Group G]
  {L : Manifold d .euclidean G}

def mixed (m : ℕ) (ρ : PrincipalLieAlgebra L →ₗ[ℝ] Mat n)
    (v : Fin m → PrincipalLieAlgebra L) : ℝ :=
  coeff n (List.ofFn (fun i => twoForm ((2 * Real.pi)⁻¹ • ρ (v i)))).prod / m.factorial

/-- The matrix model sends adjoint action to oriented orthogonal conjugation. -/
def formType : Prop :=
  ∀ {d n m : ℕ} {G : Type u} [TopologicalSpace G] [Group G]
    {L : Manifold d .euclidean G} (H : LieStructure L), n = 2*m →
    ∀ ρ : PrincipalLieAlgebra L →ₗ[ℝ] Mat n,
    (∀ g : G, ∃ Q : Mat n, Q.transpose * Q = 1 ∧ Q.det = 1 ∧
      ∀ x, ρ (Ad L H g x) = Q * ρ x * Q.transpose) →
    ∃ P : homogeneous H m,
      (∀ x, P.val x = pf m ((2 * Real.pi)⁻¹ • ρ x)) ∧
      (∀ v, polarization P v = mixed m ρ v) ∧
      ∀ {r : ℕ} {M : Type u} [TopologicalSpace M] {S : Manifold r .euclidean M}
        (A : LieForm S L 1),
        characteristicForm (S := S) P A =
          FormRules.shift (by simp [Nat.mul_comm] : (∑ _ : Fin m, (2 : ℕ)) = 2*m)
            (∑ j : Fin m → Fin d, mixed m ρ (fun i => lieBasisVector L (j i)) •
              Specs.Geo0702.Euler.Pfaffian.wedgeProductValue (S := S) (fun _ : Fin m => 2)
                (fun i => localCurvature H A (j i)))

abbrev pfType := type_of% @pf
abbrev pfValue : pfType := @pf
abbrev signedEmptyType := type_of% signedEmpty
abbrev signedEmptyValue : signedEmptyType := signedEmpty
end
end JointTopology.Bundles.Pfaffian
